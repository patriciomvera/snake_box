import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2687881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 8191210140627843104910) (lf 138552693194836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356244511) (lf 12986944728738600517664)) (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8412490009117514285188) (lf 118210990497927) (lf 8855486620552901755048)) (node (node (lf 1204243) (lf 14362574876) (lf 1204243) (lf 1204243)) (lf 3288719375) (lf 14966972615) (lf 9445818463007429755056)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (lf 1466519) (lf 14295793812) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3490121) (lf 1409359877) (lf 1409359877)) (node (lf 35736342732817) (lf 15436906596) (lf 35736342732817) (lf 35736342732817)) (lf 35738356260913) (lf 59930430971941)) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128485) (lf 128106595147973) (lf 110016382146554406048989228)) (node (node (lf 46732801122323) (lf 14362591262) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 53331750395921) (lf 208915598770268)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 2039961) (lf 14967070931) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938201) (lf 16913358972) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 128108608413863)) (node (node (lf 918828891648401540) (lf 131951059927056) (lf 918828891648401540) (lf 918828891648401540)) (lf 876591) (lf 1794243) (lf 1957999)) (node (node (lf 117108525670547) (lf 13422362659) (lf 117108525670547) (lf 117108525670547)) (lf 97318524493969) (lf 132506252353741) (lf 210014103650366)) (node (node (lf 103914386186389) (lf 1753155) (lf 103914386186389) (lf 103914386186389)) (lf 1548349) (lf 53332555702301) (lf 3522845))) (node (node (node (lf 11208417415) (lf 3506533) (lf 11208417415) (lf 11208417415)) (lf 29140078370853) (lf 125908377215173) (lf 136904835916005)) (node (node (lf 44533509398541) (lf 125354526933016) (lf 44533509398541) (lf 44533509398541)) (lf 3020201997) (lf 13758931085) (lf 62129856913489)) (node (node (lf 17044108140551) (lf 2031651) (lf 17044108140551) (lf 17044108140551)) (lf 1532083) (lf 14698569875) (lf 3162371)) (node (node (lf 52228882882575) (lf 123158724870216) (lf 52228882882575) (lf 52228882882575)) (lf 106115557187741) (lf 12913153249393756454942) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 1753195) (lf 18144022470681) (lf 18144022470681)) (lf 4362592287) (lf 141302345490641)) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (lf 1324083581831888902) (lf 127007486173319) (lf 893035)) (node (node (lf 10403094675) (lf 10469859356) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 14966972559) (lf 1859795)) (node (node (lf 10330573015638421454856) (lf 12080144436) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819259559) (lf 122060220809366) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293657) (lf 16644866148) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779502624) (lf 1603338648727093284)) (node (node (lf 9887797121270329483268) (lf 10939924496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331929636) (lf 8560226109437932765320) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 10604077086) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446959) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 837756402579759250) (lf 14362869824) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358203) (lf 16846119067) (lf 3326231))) (node (node (node (lf 4764803079) (lf 3342685) (lf 4764803079) (lf 4764803079)) (lf 123705863905425) (lf 1613893) (lf 1071984270166999206)) (node (node (lf 9961593105863934074886) (lf 86871619387416) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925293) (lf 6241787981) (lf 13503521126143666798638)) (node (node (lf 117108257235077) (lf 1753123) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849681) (lf 123709085524113) (lf 141304224686305)) (node (node (lf 720662262378037388) (lf 15302418532) (lf 720662262378037388) (lf 720662262378037388)) (lf 33539064504349) (lf 68725718556701) (lf 3309861))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 55528088969221) (lf 117111747289221) (lf 132506789404873)) (node (node (lf 82209907429036952849055752) (lf 131951596797976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685025453) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 48933972254741) (lf 3227907)) (node (node (lf 86441664369572614550765582) (lf 15772221512) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021021) (lf 123710025162911) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 18144022437905) (lf 16913186940) (lf 18144022437905) (lf 18144022437905)) (lf 106115691405471) (lf 123709957996704)) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (lf 127004935774343) (lf 1646665) (lf 1925347)) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 53331750412361) (lf 17249018089)) (node (node (lf 720660063086346376) (lf 14362771508) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482921) (lf 53332287332425) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 16108011632) (lf 106113677910173) (lf 106113677910173)) (lf 12953559201) (lf 130307766132933)) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (lf 11342766245) (lf 647245) (lf 132507057627309)) (node (node (lf 46732801187861) (lf 11274616867) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 132505178595529) (lf 139105067180221)) (node (node (lf 1286173) (lf 12885778496) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 53332555816989) (lf 3473689))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (lf 1335331) (lf 46734143692805) (lf 1908841)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 1532067) (lf 7315497029) (lf 131407143362735)) (node (node (lf 117110136348821) (lf 15301640227) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607917) (lf 8855378520966094717072) (lf 141303956250817)) (node (node (lf 846764701413179532) (lf 16107044931) (lf 846764701413179532) (lf 846764701413179532)) (lf 68723839311925) (lf 1826911) (lf 3326247))) (node (node (node (lf 40134925950983) (lf 3285391) (lf 40134925950983) (lf 40134925950983)) (lf 95119098552453) (lf 8412634141899923931268) (lf 128108608430249)) (node (node (lf 114910844559503) (lf 10469269532) (lf 114910844559503) (lf 114910844559503)) (lf 15906218149) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 14429659287) (lf 109962437656616) (lf 14429659287) (lf 14429659287)) (lf 169328347742228) (lf 1531274456747122708) (lf 3318163)) (node (node (lf 122606352326799) (lf 14363033684) (lf 122606352326799) (lf 122606352326799)) (lf 139101174472861) (lf 1008928926708973774) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 53330676293663) (lf 15772418144) (lf 53330676293663) (lf 53330676293663)) (lf 12819325087) (lf 140752589553824)) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (lf 15503515783) (lf 99135754527523827993837576) (lf 68727060930637)) (node (node (lf 15944596496403) (lf 10603749406) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 53331750412305) (lf 16846119099)) (node (node (lf 50029859676187) (lf 12080472116) (lf 50029859676187) (lf 50029859676187)) (lf 1581209) (lf 1794139) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910161) (lf 16108052592) (lf 106113677910161) (lf 106113677910161)) (lf 17248559265) (lf 1044961022799544484)) (node (node (lf 95118293049477) (lf 123154966773776) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 1679555) (lf 9298240007368016167084)) (node (node (lf 86321931657363) (lf 12885426211) (lf 86321931657363) (lf 86321931657363)) (lf 62125695639569) (lf 132505178595473) (lf 140754468946108)) (node (node (lf 85837127537679366701088780) (lf 138551351017536) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16845889723) (lf 53332555767885) (lf 3326235))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 1368227) (lf 97926681115943859833552900) (lf 62129453998121)) (node (node (lf 927837190414786694) (lf 109961363914776) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094042157) (lf 14027432133) (lf 1974385)) (node (node (lf 7822230218758660702340) (lf 1335403) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7084346957107568115856) (lf 14698586323) (lf 1157563659344281792)) (node (node (lf 52229017165847) (lf 16912449603) (lf 52229017165847) (lf 52229017165847)) (lf 33538661785629) (lf 53332689936415) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565637) (lf 1468216364241534982) (lf 136904835899593)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488437388) (lf 14027448519) (lf 141303419347121)) (node (node (lf 10671546503) (lf 125355600674856) (lf 10671546503) (lf 10671546503)) (lf 12685058197) (lf 14295908548) (lf 3449251)) (node (node (lf 122608365592719) (lf 14227955796) (lf 122608365592719) (lf 122608365592719)) (lf 139100905906333) (lf 53332690051153) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 15034138720) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362592315) (lf 12986944728738600452128)) (node (node (lf 79791760605864921497911300) (lf 3539313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412526037914533249156) (lf 127007083520135) (lf 9150634525732254580904)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 16040714439) (lf 2056419)) (node (node (lf 10330320810210796666888) (lf 16644374568) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1564839) (lf 122609976631495) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3539273) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293661) (lf 15301697636) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779502624) (lf 59930162274341)) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 57727112224777) (lf 128107132035271) (lf 110016824881924623630434348)) (node (node (lf 15944596496389) (lf 123155906297886) (lf 15944596496389) (lf 15944596496389)) (lf 26941189333009) (lf 62128917192777) (lf 208915598770236)) (node (node (lf 102814874558611) (lf 13087801408) (lf 102814874558611) (lf 102814874558611)) (lf 16711688345) (lf 16846151899) (lf 3227927))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (node (lf 106113677893777) (lf 16644964464) (lf 106113677893777) (lf 106113677893777)) (lf 1630403) (lf 127008828350631)) (node (node (lf 1171471) (lf 16644177936) (lf 1171471) (lf 1171471)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 7584211023)) (node (node (lf 117110136283283) (lf 13423108168) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 123709085556881) (lf 141304224751857)) (node (node (lf 103914386186381) (lf 1753283) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026805) (lf 68725987057693) (lf 3359007))) (node (node (node (lf 13355901063) (lf 3539301) (lf 13355901063) (lf 13355901063)) (lf 55528357437477) (lf 117111478853765) (lf 128108608659657)) (node (node (lf 44533509398537) (lf 15436283928) (lf 44533509398537) (lf 44533509398537)) (lf 4094009357) (lf 15906480269) (lf 62129856716849)) (node (node (lf 1252013892092182534) (lf 2031779) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1466515) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 52231030431767) (lf 125357748158536) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472891) (lf 123710025195735) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 18144022470673) (lf 1925334) (lf 18144022470673) (lf 18144022470673)) (lf 4228243487) (lf 123710025113761)) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 127008023044231) (lf 909419)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 16040714383) (lf 1859763)) (node (node (lf 10330573015638421438472) (lf 13087703092) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12013854871) (lf 118211594469526) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (node (lf 53330676293649) (lf 138553766936676) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047604256) (lf 13134568226422339960868)) (node (node (lf 9887797121271134789636) (lf 92368640737296) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940888539839889416) (lf 1044945627757707400) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 131951999451166) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605737) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (node (lf 981886983952629915) (lf 123158187999296) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124059) (lf 1126021967331868826) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3211615) (lf 1543626759) (lf 1543626759)) (lf 123708011454617) (lf 46734412161093) (lf 1044962122311188646)) (node (node (lf 9961593105864873598982) (lf 10200834072) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433763) (lf 7315529805) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 1753251) (lf 117110136316053) (lf 117110136316053)) (lf 97318390276241) (lf 132505178546321) (lf 141304224686273)) (node (node (lf 846764701413228692) (lf 1884227) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570860085) (lf 68725718491165) (lf 3211559))) (node (node (node (lf 13745036271623) (lf 3244397) (lf 13745036271623) (lf 13745036271623)) (lf 55528894341157) (lf 125907840311429) (lf 132506789404841)) (node (node (lf 97316511015053) (lf 16644243480) (lf 97316511015053) (lf 97316511015053)) (lf 15906250925) (lf 7449747535) (lf 111225344864161882050265136)) (node (node (lf 87421443301511) (lf 105564391079976) (lf 87421443301511) (lf 87421443301511)) (lf 1387141674136010772) (lf 51132995510293) (lf 3252619)) (node (node (lf 88521357615255) (lf 131954818023496) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472885) (lf 123710025097375) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 12953575599) (lf 140752589668512)) (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (lf 11745419399) (lf 57729796874249) (lf 2056427)) (node (node (lf 14161240211) (lf 92369580261406) (lf 14161240211) (lf 14161240211)) (lf 11745419407) (lf 62127843434569) (lf 17181909224)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 1482905) (lf 53332287332377) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954589) (lf 2031846) (lf 123705863954589) (lf 123705863954589)) (lf 17248559293) (lf 130307766132901)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 11879653543) (lf 745551) (lf 139104127590605)) (node (node (lf 46732801122309) (lf 11275624488) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 114912858284177) (lf 141304224653501)) (node (node (lf 33537051025429) (lf 15772155968) (lf 33537051025429) (lf 33537051025429)) (lf 12685107355) (lf 68725718605909) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (lf 303139) (lf 55530236715013) (lf 62129454227529)) (node (node (lf 113810124972175) (lf 105563317338136) (lf 113810124972175) (lf 113810124972175)) (lf 1053944579064430754) (lf 5167947789) (lf 1080995317913796814)) (node (node (lf 117110136283269) (lf 15302156388) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833297) (lf 8855446076609906966672) (lf 141303956119745)) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (lf 35738221912093) (lf 6510338139) (lf 3375401))) (node (node (node (lf 13745036271621) (lf 3309935) (lf 13745036271621) (lf 13745036271621)) (lf 125905692598437) (lf 8412670170696942895236) (lf 136905372803301)) (node (node (lf 97317584773257) (lf 10940022812) (lf 97317584773257) (lf 97317584773257)) (lf 12684992653) (lf 5302181903) (lf 141303419363565)) (node (node (lf 10671546515) (lf 116559507521576) (lf 10671546515) (lf 10671546515)) (lf 1387141674136010772) (lf 1531272257522401300) (lf 3326211)) (node (node (lf 122606218076311) (lf 123159530176596) (lf 122606218076311) (lf 122606218076311)) (lf 103915996946589) (lf 1008928926708908190) (lf 3473717)))) (node (node (node (node (lf 873787397950718084) (lf 3408201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18143888220177) (lf 131956428636256) (lf 18143888220177) (lf 18143888220177)) (lf 12819226783) (lf 15504023779)) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 68727060930605)) (node (node (lf 29138736029715) (lf 13087522846) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 53331750395977) (lf 1135045110511911098)) (node (node (lf 10404369013426366930962) (lf 15772057652) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 2040001) (lf 6376104027) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954577) (lf 2031723) (lf 123705863954577) (lf 123705863954577)) (lf 9445602264933595480224) (lf 1062975421309026468)) (node (node (lf 112710479093893) (lf 125353990062096) (lf 112710479093893) (lf 112710479093893)) (lf 385069) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446929) (lf 123709085556937) (lf 139105000063164)) (node (node (lf 85837127663781805736280084) (lf 13422362691) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824091) (lf 68725987057749) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (lf 1466531) (lf 117111747322053) (lf 1621357445551784008)) (node (node (lf 927837191354310790) (lf 116558433779736) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288702989) (lf 15906513101) (lf 62129856946281)) (node (node (lf 7822230220957885309060) (lf 1925283) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8855301943827497320616) (lf 14295916691) (lf 1157563659344150720)) (node (node (lf 17044242358287) (lf 16913031292) (lf 17044242358287) (lf 17044242358287)) (lf 68723570810925) (lf 6510338079) (lf 3506473))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (lf 125906229436549) (lf 118211393167559) (lf 136905372803273)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 14966989007) (lf 9445818464107210014928)) (node (node (lf 118208171532423) (lf 15436415016) (lf 118208171532423) (lf 118208171532423)) (lf 12148056213) (lf 14295908500) (lf 3457285)) (node (node (lf 7010483411371519295630) (lf 15772319828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7084401006900703232156) (lf 53332690051105) (lf 3178813))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 8191210140077751713934) (lf 15302574180) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356146207) (lf 12986944728738332016672)) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 127008023109831) (lf 9150666052579047833768)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 13893165199) (lf 2056403)) (node (node (lf 10330573015638421454868) (lf 138549740404776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1564823) (lf 122609976533143) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 35736342700049) (lf 15772450916) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047702576) (lf 1603340847951945796)) (node (node (lf 15944059559941) (lf 83572547584016) (lf 15944059559941) (lf 15944059559941)) (lf 57727649128457) (lf 1044949476249747652) (lf 110016824868412175078228012)) (node (node (lf 29139004497941) (lf 125354929586206) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 53331750363153) (lf 208915598639164)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 1116998272785121432) (lf 14967070875) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3277149) (lf 1543577607) (lf 1543577607)) (node (lf 123705863938193) (lf 138554572243056) (lf 123705863938193) (lf 123705863938193)) (lf 1728707) (lf 131407143297191)) (node (node (lf 17043571204103) (lf 138548129792016) (lf 17043571204103) (lf 17043571204103)) (lf 1433773) (lf 1679437) (lf 7584210991)) (node (node (lf 86321931657349) (lf 14227767331) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783057) (lf 132505178579089) (lf 141304224751841)) (node (node (lf 103914654638229) (lf 15033983072) (lf 103914654638229) (lf 103914654638229)) (lf 35738222026781) (lf 68725718556749) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (lf 29139809902597) (lf 125907571875973) (lf 128108608659625)) (node (node (lf 82208726765350394861289480) (lf 10201423896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315365933) (lf 1062963875027648652) (lf 62129722499121)) (node (node (lf 1252017190627065862) (lf 16912449571) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12550824083) (lf 1744981) (lf 3195139)) (node (node (lf 86441664369572614550798358) (lf 15436677192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 123710025195679) (lf 3260715)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 35736342749213) (lf 16107880560) (lf 35736342749213) (lf 35736342749213)) (lf 11732417495893935505438) (lf 141302345490593)) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (lf 11342766215) (lf 7896134315035445444742) (lf 1941739)) (node (node (lf 14161191059) (lf 16644276252) (lf 14161191059) (lf 14161191059)) (lf 11879702671) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 10805780631) (lf 109963242962996) (lf 10805780631) (lf 10805780631)) (lf 104465551376534) (lf 122060220711062) (lf 3326221))) (node (node (node (lf 78582687194285503361908741) (lf 3293515) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88521357631641) (lf 1884267) (lf 88521357631641) (lf 88521357631641)) (lf 1441187618913386528) (lf 128108474425541)) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 10920940892388331929608) (lf 1044949476249747592) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 16644292638) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 101553901350691461298487312) (lf 141304224768237)) (node (node (lf 981886983818403986) (lf 125357211287616) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341787) (lf 53332555817045) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (lf 123708011454609) (lf 55530505183301) (lf 1071984270166769830)) (node (node (lf 87420906365063) (lf 10939990040) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 5436448781) (lf 132507192058031)) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833321) (lf 132506252353681) (lf 141304224555201)) (node (node (lf 846764701413228684) (lf 1884355) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3227943))) (node (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (lf 55528894275589) (lf 125908377182341) (lf 136904835915977)) (node (node (lf 88520417992841) (lf 138548666662936) (lf 88520417992841) (lf 88520417992841)) (lf 12684992677) (lf 5436465167) (lf 13577312605488510795824)) (node (node (lf 118208171548823) (lf 11274838056) (lf 118208171548823) (lf 118208171548823)) (lf 169328817643556) (lf 1531274456747122756) (lf 3260675)) (node (node (lf 122606352326811) (lf 16644636744) (lf 122606352326811) (lf 122606352326811)) (lf 106115557073053) (lf 122610245099679) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 53328528793625) (lf 15436873824) (lf 53328528793625) (lf 53328528793625)) (lf 12953575583) (lf 1153045214564843680)) (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (lf 15503581351) (lf 99135754527527676485877828) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 44535523123217) (lf 16980599003)) (node (node (lf 17044376608787) (lf 125356405981236) (lf 17044376608787) (lf 17044376608787)) (lf 2039989) (lf 48933972287513) (lf 3440913))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 88521357598865) (lf 16913318012) (lf 88521357598865) (lf 88521357598865)) (lf 106115557105825) (lf 1062977070778040516)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 11342766217) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 12080021539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416572945) (lf 132506252353743) (lf 140754468946156)) (node (node (lf 51129237069845) (lf 131954281152576) (lf 51129237069845) (lf 51129237069845)) (lf 16845873339) (lf 51133398294557) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (lf 319523) (lf 55531042086981) (lf 62129454227497)) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 6641530511650192507012) (lf 1884195) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030800529) (lf 8855446076609906933904) (lf 141303419248833)) (node (node (lf 18144022454295) (lf 2031683) (lf 18144022454295) (lf 18144022454295)) (lf 68723839311917) (lf 53332690034719) (lf 3408169))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 8412670172895966150788) (lf 132506789388489)) (node (node (lf 6493974569610265067656) (lf 92369446043676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 7449731087) (lf 141303419363537)) (node (node (lf 118208171532435) (lf 14362673192) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674136010772) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 105014032031887) (lf 125358553464916) (lf 105014032031887) (lf 105014032031887)) (lf 139100905971885) (lf 1843297) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (node (lf 35736342732825) (lf 16644833376) (lf 35736342732825) (lf 35736342732825)) (lf 864796144299262110) (lf 8634112179769926238370)) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 99135754527527676485861384) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 109961766567966) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715618958) (lf 62127843418185) (lf 2072701)) (node (node (lf 87421711769747) (lf 131953475846196) (lf 87421711769747) (lf 87421711769747)) (lf 1384601) (lf 6241869851) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454623) (lf 2031851) (lf 123708011454623) (lf 123708011454623)) (lf 565315) (lf 1062977070777794724)) (node (node (lf 112711552966797) (lf 15436218384) (lf 112711552966797) (lf 112711552966797)) (lf 483373) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 117108257235091) (lf 1597475) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 132505178579145) (lf 140754468831420)) (node (node (lf 85837127663781805736230924) (lf 13423370312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845856923) (lf 53332555767837) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 1859747) (lf 125907840344261) (lf 1621357445551554600)) (node (node (lf 1187857) (lf 14362542104) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 14027432077) (lf 62129856946257)) (node (node (lf 1237015) (lf 16107044899) (lf 1237015) (lf 1237015)) (lf 1482931) (lf 14698602707) (lf 1157563658807279808)) (node (node (lf 34636696870935) (lf 116561655005256) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 6376087583) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (lf 6641602578041397330052) (lf 127007486189767) (lf 132506789159081)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719399) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 14429708439) (lf 11275165736) (lf 14429708439) (lf 14429708439)) (lf 846776247694688404) (lf 117112082825364) (lf 3482023)) (node (node (lf 8191075032088930599054) (lf 131955623329876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298023808194401697964) (lf 53332689952801) (lf 3277117))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1318945) (lf 1884374) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 12986944727638820388896)) (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (lf 25841275035655) (lf 118211393151111) (lf 9150666052578913616040)) (node (node (lf 10134659219) (lf 15436316700) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 16040845519) (lf 2056371)) (node (node (lf 10330573011789929414664) (lf 105565196386356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1368215) (lf 122060220809414) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 53328528744465) (lf 131956697071716) (lf 53328528744465) (lf 53328528744465)) (lf 1441187619047702560) (lf 1603340847951945764)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (lf 10920688686960707141640) (lf 936859236700815496) (lf 139104396091621)) (node (node (lf 46731190542357) (lf 15436333086) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622097) (lf 62127843385361) (lf 1711436585126035516)) (node (node (lf 102815008776339) (lf 116561118134336) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 14698569883) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3293533) (lf 2617319431) (lf 2617319431)) (node (lf 123708011454621) (lf 16913465468) (lf 123708011454621) (lf 123708011454621)) (lf 1859779) (lf 1071984270166999238)) (node (node (lf 25840603766799) (lf 85772107743256) (lf 25840603766799) (lf 25840603766799)) (lf 1532077) (lf 5436448837) (lf 7449731119)) (node (node (lf 117108525703317) (lf 14228414548) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607919) (lf 132506252353737) (lf 141304224751809)) (node (node (lf 6936696433977169445004) (lf 15301640259) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311931) (lf 51132995575837) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528894308389) (lf 125908377247941) (lf 136905372803303)) (node (node (lf 82209907429036952849072136) (lf 15771828248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686309) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 87421443301523) (lf 16912769148) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 51133264076821) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 13422649416) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021045) (lf 123710025162959) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 53328528793629) (lf 2031830) (lf 53328528793629) (lf 53328528793629)) (lf 12953575611) (lf 140752589668560)) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 15503532199) (lf 8486430125394151096454) (lf 1958123)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1712209) (lf 137454121795762)) (node (node (lf 10268876937) (lf 116560312827956) (lf 10268876937) (lf 10268876937)) (lf 1581237) (lf 999917328870719638) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631633) (lf 1925350) (lf 88521357631633) (lf 88521357631633)) (lf 106115691421857) (lf 130307497681093)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 1044949476249731208) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 138549069316126) (lf 29139004465157) (lf 29139004465157)) (lf 62125695672361) (lf 123709085573321) (lf 141304224768189)) (node (node (lf 981886983952621714) (lf 15436611648) (lf 981886983952621714) (lf 981886983952621714)) (lf 1414164371881811994) (lf 68725987057755) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (lf 7084274890716363292816) (lf 55531042054213) (lf 1071983720075411622)) (node (node (lf 96216999387271) (lf 92369177608216) (lf 96216999387271) (lf 96216999387271)) (lf 1925295) (lf 6241755205) (lf 132507191861423)) (node (node (lf 117108525670533) (lf 15033720928) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766673) (lf 8855446076609906966728) (lf 141303956250849)) (node (node (lf 846763051944411276) (lf 1597547) (lf 846763051944411276) (lf 846763051944411276)) (lf 35738221977629) (lf 105181121517887267174711324) (lf 3309863))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 40133852209159) (lf 40133852209159)) (lf 88255274378863047984037892) (lf 7822338331541218279556) (lf 136904835915945)) (node (node (lf 114909770817679) (lf 86871887822876) (lf 114909770817679) (lf 114909770817679)) (lf 11611185293) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 118207768879239) (lf 13087604776) (lf 118207768879239) (lf 118207768879239)) (lf 169328817643540) (lf 12544200349672429617172) (lf 3293443)) (node (node (lf 122606352326807) (lf 138551887888456) (lf 122606352326807) (lf 122606352326807)) (lf 139101174472877) (lf 122609976598687) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 35736342749201) (lf 15033262176) (lf 35736342749201) (lf 35736342749201)) (lf 106115691307167) (lf 1153045214564843680)) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427527) (lf 99135164195684672269221896) (lf 68727060930661)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 62128917192783) (lf 16980598971)) (node (node (lf 32437673631771) (lf 15436513332) (lf 32437673631771) (lf 32437673631771)) (lf 1581225) (lf 53332287234073) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954585) (lf 16107044971) (lf 123705863954585) (lf 123705863954585)) (lf 17248559281) (lf 1062977070778040484)) (node (node (lf 112711552868493) (lf 14362476560) (lf 112711552868493) (lf 112711552868493)) (lf 11342749833) (lf 1695949) (lf 139104127393965)) (node (node (lf 83418980840616371454885892) (lf 12080930868) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62126769446953) (lf 123709085573265) (lf 1153060609606910140)) (node (node (lf 33537050976269) (lf 16644571200) (lf 33537050976269) (lf 33537050976269)) (lf 12819325107) (lf 68725718605853) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (lf 1351843) (lf 97926681079912863791333380) (lf 57731139051561)) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (lf 3288703013) (lf 7315496973) (lf 1076488969238724782)) (node (node (lf 7822230220957885309074) (lf 1884323) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 132504104607889) (lf 14430150867) (lf 1157563659344281824)) (node (node (lf 34636831121431) (lf 2031811) (lf 34636831121431) (lf 34636831121431)) (lf 68723839311901) (lf 6510338127) (lf 3424553))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (lf 125906229502117) (lf 1630279) (lf 132506789388457)) (node (node (lf 7674566190327676371080) (lf 98966515908636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 100949364644900102929432590) (lf 132507057856721)) (node (node (lf 14429642899) (lf 123156577386536) (lf 14429642899) (lf 14429642899)) (lf 12685058213) (lf 12544200349672429617172) (lf 3416479)) (node (node (lf 122606218076303) (lf 15436775508) (lf 122606218076303) (lf 122606218076303)) (lf 139100905971869) (lf 53332690051161) (lf 3522869)))) (node (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 1876069)) (node (node (lf 6198790635083801870468) (lf 3473791) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786647049) (lf 114912455614661) (lf 68726792429613)) (node (node (lf 29139004465171) (lf 116558836432926) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 16644472884) (lf 102815008792731) (lf 102815008792731)) (lf 2039977) (lf 1558297154291458074) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 16912449643) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 131407277777095)) (node (node (lf 774704907479523460) (lf 9664552976) (lf 774704907479523460) (lf 774704907479523460)) (lf 483375) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 99516339626131) (lf 1597603) (lf 99516339626131) (lf 99516339626131)) (lf 91882494649641645491191824) (lf 114912724066449) (lf 7449862207)) (node (node (lf 103914654638235) (lf 14228676692) (lf 103914654638235) (lf 103914654638235)) (lf 9224227824150620029082) (lf 68725987057741) (lf 3490077))) (node (node (node (lf 13355835527) (lf 3457381) (lf 13355835527) (lf 13355835527)) (lf 1351717) (lf 112713432342661) (lf 132506789404901)) (node (node (lf 26939175837705) (lf 123155503644696) (lf 26939175837705) (lf 26939175837705)) (lf 4094009381) (lf 15906480325) (lf 62129856946225)) (node (node (lf 17044108140563) (lf 16107462768) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 14430134419) (lf 1157561459784024256)) (node (node (lf 34636696838159) (lf 14362935368) (lf 34636696838159) (lf 34636696838159)) (lf 95509714816837451367415836) (lf 6375989279) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 8412526040113757855906) (lf 127008023060679) (lf 9150666052579048063144)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 14027448463) (lf 9445818464107209818288)) (node (node (lf 14429642887) (lf 15771959336) (lf 14429642887) (lf 14429642887)) (lf 1466535) (lf 117112082825364) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 16644735060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 12986944728738600517712) (lf 3211583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a524c3c10e75 0x1804525c7af110e 0xbb417781c6949b 0x2946447885c949f) (w 0xdba060c4e10181 0x223c4464a53825a 0x1c8452bc85114ab 0x1d40034a598c02)) (q (w 0xc6c06c4a5b80da 0x297e385864894bb 0x15ec353803d08e1 0x156438a87350af2) (w 0x7441d981ae94c3 0x50400d4a638392 0x29962bc857b007a 0x299e39a87050af5))) (q (q (w 0x71a534c89b1131 0x6a535c19d027e 0x16320b5c16702d6 0x15f2536c5e708f6) (w 0x29c60a98a6f88c6 0x4941b74a738e0a 0x2684353899494eb 0x1d144d54a77933a)) (q (w 0x105c1694a798e8e 0x223c3dd4a7b8822 0x1fc444387bc8f77 0x29fe447880494fb) (w 0x1e3c540c88b104d 0x1400080cb096a 0x226444d884e800b 0x221c3f840cb8c0a)))) (q (q (q (w 0x2a1644788369507 0x29f41b94a8790a2 0xa3c3254a7d837a 0x2a2e23f864a9513) (w 0x202c546c85910ad 0x10a4548c605151f 0x2a4e53f87ee8853 0x162a1b5c36b0846)) (q (w 0x221c41c4a9588fe 0x1dfc3fa8370952f 0x17a42c44a99907a 0x1ddc42886069537) (w 0x116c2bc4a9d906e 0x2a86548842c953f 0x200a551c4810b19 0x116c2c04aa59136))) (q (q (w 0x2aa611681fc954f 0x10aa555c5470c31 0x226c43b4aad87fe 0x2ac6353873c955f) (w 0x1efa3b8c7710f4d 0x213441647a78efe 0x1efe16184b50fce 0x6a559c1430035)) (q (w 0x1dd43f44ab58902 0x20dc2b947e98586 0x155c2bd4ab78eee 0x2aee1fb87389573) (w 0x1e8a55ec71705a5 0x202c21547a3910a 0x77c30288570efe 0x136425641df83c2))))) (q (q (q (q (w 0x1dd43d441e18956 0x215e44787ee8f53 0x275e4b189d70035 0x1fd255fc6ad0e79) (w 0x2b0e41e8ac190b2 0x162a54cca990ae5 0x2a9444c4ac58902 0x2b1e549842c954b)) (q (w 0x20f22bbca9d0aed 0x110c55a483d90b2 0x2b2634a873c956b 0x16aa565c5e90b19) (w 0x1f9c1614acd8e2a 0x226655788988fcf 0x2abe2b081a50b55 0x246e488891b0035))) (q (q (w 0x2b3e0b6816f02d2 0x252c4e1816b1241 0x11f44ef416b959e 0xe1c2c44acf890a) (w 0x2a0c4484ad18aae 0x1c9456ac36f15a7 0x1c9256cc3dd15af 0x2b761ba8adb95a6)) (q (w 0xf741cf897104ce 0x2ace0a98ab295bf 0xdd256fc5c315bd 0x2b1e1338337158e) (w 0xacc15882f905a5 0xf3c56389710516 0x1c5c39789a513d6 0x2b7c4f787470e86)))) (q (q (q (w 0x119c26f84e113c6 0x263438785a30986 0xf400d81430216 0x87c2bd8579022e) (w 0x1c4c5688a6511fa 0x27a424689dd0aae 0x190403282590886 0x170c39242b38c86)) (q (w 0x1d0c56fca1115a3 0x26a43a38ade95c3 0x22445708a0d158e 0x99c1ba87f10ef2) (w 0x26a256fc28f12ea 0xf741e78a110e8e 0x2b8e01d858095c3 0x18e415882f104fa))) (q (q (w 0x2b7c50284610c6a 0x9644c8812515c2 0x130a56fc21f0e26 0x2acc2bd8559154e) (w 0x2a9e505825915be 0x6c22d814f0b01 0x29942ac855b0986 0x2a9e55389011567)) (q (w 0xacc23f8a0b13e2 0x110c2cb8593159e 0x190c320806504b2 0x52409e801a95cb) (w 0x2ba604c819095cf 0x2b94575c3a111b9 0x2b9c2bd4aed88fe 0xb342d1871a95cf)))))) (q (q (q (q (q (w 0x16444c742cf859e 0x18dc4fa4aef931a 0x2b9e2ab8ae695e3 0x2bce1d0839511a1) (w 0x238257ac25915cd 0x143c13386fd0d52 0x10b43018375063e 0x1de440288510fe2)) (q (w 0x130c44688910eee 0x168c39281170eba 0x88c2e185d10af6 0xdfc46385890e1e) (w 0x23b453283d1070e 0x17d42ab8af511ce 0x2bd6579841f04b2 0x236257bc3a111b5))) (q (q (w 0x2bd457b85910742 0x238257cc0650886 0x2bee2bc8ac708ce 0x15ec2d181170986) (w 0xe1c1bf85890e1e 0x231c1118af3079e 0x164446d855714ca 0xe8447388d911d2)) (q (w 0x9642218af90e86 0x164446d4af980ca 0x1fc41b64afd91b2 0x1c943f8c8910ef2) (w 0x2c06133836c95ff 0xe8c4d28591134d 0x2b9c4694b0395fa 0x2be4581839b04b2)))) (q (q (q (w 0x2bac24280650886 0x19143218ae515da 0x18dc4704ae78c82 0x2be614788ce95db) (w 0x2b965738ae50742 0x2b9e4b8859112e5 0x109c581ca7f1119 0x19045728712960b)) (q (w 0x2c1e44787d495cb 0x221c4034b098fde 0x118431c4b0b8fae 0x2c3e38c870e961b) (w 0x2c461ee85c315fd 0x23b2589c47f11b9 0xf3c1ee88d30e8e 0xf4083801a962b))) (q (q (w 0x168c2bc857b0b12 0xdfc3874b178aae 0x12142ab84c3162e 0x19412c844311ba) (w 0x23a258cc8e70c86 0x88c57a874315f6 0x15ec08b839b11a6 0x155c25b8713162a)) (q (w 0x2c6425b848d15f2 0x190c32280650886 0x2bd646886411626 0x299257dc2191191) (w 0x964221848d0aae 0x121446e4b1580ca 0x2c4c57a88c7162a 0x2bd41b38af295eb))))) (q (q (q (q (w 0x231c1e7842c95eb 0x2c66101822f040e 0x86458dc4090855 0x2c6658c88c9163b) (w 0x97c133869515d9 0x1f5c43e82a90de2 0x201c40487790efa 0x2c7e443881c95db)) (q (w 0x2c8e24d8b2190a6 0x8ac03e8b258c0a 0x2ca603e88a4964f 0x1c3f188850ed1) (w 0x2cb631a88e09657 0x125434a86970892 0xbc435e4b2f8e42 0xb4a598c6350c72))) (q (q (w 0x221c3eb4b3387ea 0x2cca59bc87b166b 0x22343924b3387ce 0x295c3924b398eee) (w 0x2cb259dc60714af 0x2cb6224844f0d2a 0x2c62543ca870ad9 0xe2c1ae88d115da)) (q (w 0x2be419b82850712 0xe2629186430c82 0x16f42d581a1118d 0x23243bc88530c0e) (w 0x2c9c24d85db103a 0x8ac14788cf00fa 0x2b9423b8389114a 0x1d1c4698af511b6)))) (q (q (q (w 0x1c3c3a188e90a46 0x1214261855d0e2a 0x190c46e844311ce 0xe2e0d085aa8713) (w 0x23a41c4865915f1 0x2cb437843898e86 0x233c32c8337092a 0x207443e8aed851e)) (q (w 0x214c42a87790efa 0x234c321864108ee 0x18d257cc8e90a46 0x113c4708b198d66) (w 0x1acc31b4b2d8892 0x231c05a80f6967b 0x8ac1118069114a 0x2cfe21582ad040e))) (q (q (w 0x18140be82070405 0xffc204873f1192 0x21ec3ed86ef167e 0x1de43bf880710a6) (w 0xcdc24a881d1042 0x2cb414788cf0cb2 0x190414284770712 0x2bd446d8ae50c86)) (q (w 0x148c3a388d311ba 0x23221c4c74311d2 0x81c11786050bb6 0xfe414a82d2967f) (w 0x231c59f81d107d2 0x15cc2b681170b7a 0x1ddc3bc883710a6 0x194c24a881b103a))))))) (q (q (q (q (q (q (w 0x1374596863511c2 0x15542a784d909b6 0x9642fa84770712 0x239c57286430c82) (w 0x12142488af511b6 0x1d0c474852311ba 0xfa41fc82d28713 0x16f446381d1167f)) (q (w 0x20dc2b9856d022e 0x194c24a881b0eee 0x3bc596863511c2 0x153c26c84db09ba) (w 0x148c24888e70bea 0xf427240ef91d2 0x130c169801b0d6e 0x7340d0819f0212))) (q (q (w 0x2aba5a0cb3f03a2 0x2b4261801b0e2a 0x181a5a1cb41016a 0x234c2de822315f2) (w 0x2d0a57cc8e90a46 0x2be44638b45845e 0xc4c06c80db01de 0x96423b84430712)) (q (w 0x2b94321864100ca 0x121457a88db11ce 0x3be3a1874711ba 0xb4c00d803b05f1) (w 0x7440e687170212 0x136c26e80f10e76 0x36c59f8b430a9e 0x3c612c831301b2)))) (q (q (q (w 0x233c1c4c2670c51 0x23443bb834b10ba 0xec0a6881b05f2 0x194c169801b092a) (w 0x73447087170212 0x2cb431a873b03a2 0x153c26c84db09ba 0x23a424884770aaa)) (q (w 0x15564738b3f0886 0x4523b9c7750ee5 0x20dc2b6477586be 0xf44579485d8eee) (w 0x2cb61b0870e95f3 0x130c169855d0e32 0x238431a86a90d56 0x15b44738449089e))) (q (q (w 0x1c9444887791072 0x9642218b4395f2 0x121457286430c82 0x2bd446d85bb11ba) (w 0x3bc476875111a6 0xe6c3ae4b47852a 0x3be0778b470bea 0x19545a3c2670551)) (q (w 0x2c4e58988d89693 0xa545a140ef81de 0x16ec46e847f11b2 0x1d443a188d311da) (w 0x190c32082590886 0x140457a88db15ca 0x19645974b4381de 0x11dc476828f119e))))) (q (q (q (q (w 0x1ddc44686430c82 0x214c3bc881d10a2 0x2d0c47485230bfe 0x2cbe57280ef0ba2) (w 0x2cbc3a38aed11a5 0x1de43be881d10fa 0x148c2ff885310aa 0x2b94321864108ee)) (q (w 0x3bc2e88af511b6 0x2bb65898b4311d2 0x2d411785551681 0x2c9c26185f3114a) (w 0x233c38786590e2a 0x148c147829506fe 0x110c23f858311b2 0x239c032825908ee))) (q (q (w 0x2d0c47485010ba2 0x1d1c46985bd118e 0x3bc57685bb11da 0x17d4320864315ca) (w 0x3be46e8af511b6 0x15c22aac7150e1d 0xb4a576c5bd0262 0x1c5438b84c30d6e)) (q (w 0x2bd659f873d0e72 0x3bc589c6410e25 0x1de441c856c81df 0x195c3144b279122) (w 0x113c4d24b2f84ce 0x2c143924b43935a 0x2d2e5498426960b 0x148c3034b4d86de)))) (q (q (q (w 0x2d4652b8600969f 0x10b45a9cb030e45 0x21644104b5587a2 0x126c5acc7db16af) (w 0x196429182ad16b7 0x1e043da4b5d866e 0x25ca5afc18b0f6b 0x14a43024b61851e)) (q (w 0x1df442f862696c7 0x195c5ad82aa96cb 0x2d9e227856c96b7 0x22425b4c12711ed) (w 0x1124390856f152e 0x2dae31b86390d2a 0x2db644a883d0ae1 0x2dbe3b58769000d))) (q (q (w 0x15bc1558b07106d 0xdc25b8c44f0cae 0xc2421d4b738fde 0x29340c54b758622) (w 0x2dde03f8b5c949b 0x2de64bc89ad144e 0x206a5bdc6570931 0x2dfe24c8b7d90ba)) (q (w 0x7fa5c0c07f0cae 0x11fc4c84b83833e 0x2e1e03c8188970b 0x1bf401f84d908dd) (w 0x15745874b898c6e 0x1aa416984c3161f 0x18d25c5c68d0d56 0xdfc5c58b899712)))))) (q (q (q (q (q (w 0x2e362b28259052a 0xe54173803f04f9 0x2e3437c86370c6a 0x1c7420f875d04b2) (w 0x1fc5bd4b8d8bea 0x25a44c6899516f7 0x206c448872507a2 0x20dc41c87770ef2)) (q (w 0x113c4ca48398ada 0xf4456b4b8f931a 0x20e25c9c12d1723 0x16ec5c98477171e) (w 0x19042218b8d072a 0x11fc57286430c8a 0xa3c58980ef090a 0x134626887209073))) (q (q (w 0x1f725c6c03f08e5 0x1d444ce47dd8f02 0x2e564ca89870d2e 0x15c25cbc6590931) (w 0x126a5ccc777106e 0x1fc5cdc5230cb2 0x2db65b68720973b 0x15c25cfc19f0399)) (q (w 0x67c1694ba1825a 0x1e063c087f69747 0x1252595cb2b0585 0x194c29187771036) (w 0x1d44390899d111a 0x26344c38b95171e 0x99c5b84b958b76 0xe6c4b589a500fe)))) (q (q (q (w 0x11dc5ca812d051e 0x2c4c0778ae5050a 0xe6c4d64b718b76 0x20e423f8b71172b) (w 0xa9c18f8b8896e3 0xa541bf807f1716 0xe6c3ae89a512d6 0xac45b987770faa)) (q (w 0x9640968b6b04be 0x2dae2b2871d050a 0x2dc45b5839b130d 0x191432085f50886) (w 0x2c4c0778ae50c86 0x20e42dd848508fe 0x2c843034839872a 0x2dc60968b7296d7))) (q (q (w 0x1fc4c38b5d1339 0x2e96224863896bb 0x20dc5b8856f04be 0x2e4c4b44ba7825a) (w 0x148c24a4ba992d6 0x1f8e3f182c29757 0x12645d6c657144d 0x12d25d7c07f1736)) (q (w 0xf941694bb19052 0x2c0c3954bb387e6 0x21f643f887c976b 0x181c3788bb790aa) (w 0x2eee59084949773 0x148c22786530c0e 0x194c24a4bbd92f2 0x1a40c54bbf889e))))) (q (q (q (q (w 0x1fbc44787ac9783 0x2f16528881a9787 0x2f1e1bb82ed04fd 0x278c5a4c3371691) (w 0x2f264b889eb131a 0x113c5df8baf1301 0x1f5c40e8bc916f2 0x8a430288530ef2)) (q (w 0x208c3ee82aa9797 0x2f3e5d78657179b 0x2d0c4b589ad00fe 0x13942878bcb134a) (w 0x159423b8443171a 0x2f345cd4b4384be 0x25ac4da807f0cb2 0x1ddc5b94b8d934a))) (q (q (w 0x2f460c587ad179b 0x2d7603f8b5d025a 0x4b43028bcd10a1 0x2d744c089690a46) (w 0x23f411780fe96bb 0x10b403c83cf1166 0x1ddc3d688050316 0x263419b812d16e6)) (q (w 0x13645ae897113d6 0x2d0c13c86350146 0xb9c17785d10be6 0xe541c382d30b12) (w 0x19412c85f5052a 0x2e3411486430c82 0x2b9423f825f0562 0x130c0778477050a)))) (q (q (q (w 0x1c5438b8443090a 0xdfc321870f0d26 0x2d0e58987470e86 0x1cea5aecbbd12e1) (w 0x6c01f8635178e 0x110c5a187050abe 0x190c320806504b2 0xe5413f4b438562)) (q (w 0x1c3c2ae84c30d66 0x2d0c346872d05e2 0x96422182b106fe 0x9fe58984850c86) (w 0x2dca158c0330145 0x113c5e74a7f94fe 0xdc25a1c07f16f2 0x1d0c3894bbd825a))) (q (q (w 0x1cbe397870e978f 0x2efc24b8ba51359 0x207a5d2c9a50a46 0x2f4e3d88bcf90fe) (w 0x2da25d2c18b174a 0xedc1024b69825a 0xede38b870f0776 0x6125eacbd30315)) (q (w 0x18125ebcbbf17a6 0x2b40e84bd99642 0x1ddc41b856e97b7 0x181c31c88510892) (w 0x23d42de812716ba 0x2d76291822916ee 0x244a5eec8070855 0xb4c2ed83bf033e)))))))) (q (q (q (q (q (q (q (w 0x130c59e86b71796 0x11dc382855d0e76 0x25fc59f84430db2 0x1cb431b8bca97bf) (w 0x2f7c2c4870f0ba2 0xe541c1838706fe 0x964221829515ea 0x2d7429186d9090a)) (q (w 0x25fc320864308fe 0x11dc1428ae516ee 0xe42a780fe95eb 0x18e459e846f006a) (w 0x99c18f88af16f2 0x2e341568207044e 0x17d4221812d174a 0x1f6c32c86d90aca))) (q (q (w 0x1fc5cd88210efe 0x261a3bfc47712d6 0xa1457a877f072a 0x11fc57286430c82) (w 0xa3c13f80ef090a 0x1fc5ea8b9a8eff 0x1dfc3a387129043 0x292c303477f8c82)) (q (w 0x1ad431b4af58316 0x2e365e687d496bb 0x278c5e48ba584ce 0xe544c68b5d025a) (w 0x9641db829505a6 0x26944f486d9050a 0x1adc5d143b792e2 0xf041e7873b11fa)))) (q (q (q (w 0xe544c6812d158e 0x25c411489e904b2 0x130c59e829513c6 0x8141db87050aba) (w 0x9fc24286430886 0xa3c1cd89a513d2 0x1dfc23f864101de 0x36411780f0876f)) (q (w 0x223c5d340f18626 0x2b1c21689e3100a 0x3c447e85bd079e 0xedc1ca898d025a) (w 0x190c03285f50886 0x8a44f486d9090a 0x3bc1cd89a5066e 0x1dfc4b8864115ca))) (q (q (w 0x2d02078c28f08fe 0x22cc05b88fd045e 0x143c29482d3079e 0x2f2c38b812d158e) (w 0x2cf4387898d13c6 0x130c1bf8295072a 0x3c42e885830bda 0x11dc221817d0706)) (q (w 0x190c032828504b2 0x27a436c827f090a 0x3bc1cd89a50452 0x1dfc4b8864115ca) (w 0x15ca078c28f08fe 0x4b431c83b78892 0x1f5c1ca898d1792 0x201c3bb8779106e))))) (q (q (q (q (w 0x2474204842b100a 0x2694114833701e2 0x1b643bf89710736 0x2b943218641050a) (w 0xa3c13f80ef08fe 0x19045e389ea81e3 0x99c5a1477f88fe 0x130c59e883796f2)) (q (w 0xe5451c8981133a 0x157438987470e86 0x20da4f4c4770886 0x2674387872d0c6e) (w 0x1d0c1ca837f1302 0x27a414287130e8e 0x190c320828508ee 0x23e241bc48515ca))) (q (q (w 0x1dfa4f4c229043e 0x9fc14780f1106e 0x2a143d640f181de 0x1d8c3b0800684ff) (w 0x1dfe1338bd08ec3 0x2e2c31b4837825a 0x2dec5b98a2b04be 0x2d0e09684770886)) (q (w 0x113c5158b8b0c69 0x1df440f8b430892 0x62c3d687b10eee 0xe541bf89a1025a) (w 0x261403f82590886 0x1904114828f052a 0x27bc2428ae50c86 0x26e240fca4508fe)))) (q (q (q (w 0x207e40f8b438736 0xa3c4c28b771685 0x20e407889ef103e 0x2b94142847708fe) (w 0x16f42b840f181de 0x20e643f87d8903f 0x18e45154bc98f62 0x28425e5c25f04ce)) (q (w 0x9fc2b84bd181e2 0x2f861298bbc97bf 0x2e4c5f1c39b1351 0x2f9607780f10b76) (w 0x2f945f3c3951321 0x26b25e8c0f117a2 0x2f9612f82670c72 0x2f443a380f11351))) (q (q (w 0x2dcc1338a0497d3 0x24025b9c12d174e 0x143c49088b7168a 0x78c03c8ae10ba2) (w 0x10b421586010c0e 0x201442881850316 0x2b3c5b987770f5a 0xa544ba833716ee)) (q (w 0x96423b8443051e 0x190c3208065050a 0x282c096822915ca 0x15ca0f1c743141a) (w 0x1f7c3b1881108ae 0x100c20383cd0586 0x20d45a4842b085a 0xcdc09687d31006)))))) (q (q (q (q (q (w 0x684261476380ea 0x8bc5a081cd0a7e 0x221c3d747d3967e 0x6145a0c80715c3) (w 0x57c5b9c42b168b 0x2b43e989210812 0x1f4e50581010036 0x1ebc0c281df02c9)) (q (w 0x13dc30288530ef2 0x12d42eb86c30a2e 0x1d9c3b587a11052 0x1f4c52d87650ed2) (w 0x22dc3b187831062 0x4b4221806d00f2 0x8a44e089491412 0x11dc5bb89df066e))) (q (q (w 0x13de1b083be83bf 0x1cb426182d30342 0x248431b8b3d16ba 0xffc204825f140a) (w 0x1f6421582a71692 0x1ec43bc877d100e 0x2b3c0ef818b0f5e 0x25d459f8b77066e)) (q (w 0x2834480828f052a 0x16f42dc85ad1416 0x11dc221812d03c6 0x1904032828504b2) (w 0x8a43a18ae50c86 0x2f440788be917ce 0x97c15340f181de 0x99c3bb8b7083bf)))) (q (q (q (w 0x1904078871283c7 0x148c5ec8b9a81e3 0x1d9e1338b5a8ec7 0x2ddc4ee847f13e1) (w 0xa1423b828f12e6 0x269c3a189fd15ca 0x3bc0788b130e8e 0x2b3c55389de8ed3)) (q (w 0x282c506897516ee 0x96423b84431352 0x190c3208065050a 0x155c2c4476b95ca) (w 0xa3c1c3876b0f07 0x25d45bb89de8f43 0x1e823d7c9a9141a 0x1f4e3a187470ba2))) (q (q (w 0x20a603f8bd5175d 0x148c3298bbb0c09 0x2de44f488291302 0x130c2bc844908ce) (w 0x1a4c38a8117162a 0x160c159870f0af6 0x110c3d087af0a02 0x2b94321828508ee)) (q (w 0x1f4c3a1874701e2 0xa3c0778b130ed2 0x11fc3b547a186fe 0x1d0c3a3828f0f42) (w 0x1da60778b130ed2 0x6223b5c46d0c71 0x1fc0c447a19682 0x1f4e12f8af08f5f))))) (q (q (q (q (w 0x269a414c1290315 0x277423b8b770736 0x143c3b389f49063 0x11dc22186fd1712) (w 0x195c155476793ba 0xdfc5c54a5b84ce 0x1ddc3ea8a5b13ea 0x96434a8723111a)) (q (w 0x269c1e8807f050a 0xa9a553c2950ea2 0x1de43eb8a5b0fa6 0x1d9c18f842d100e) (w 0x269c11483d1154e 0x1fc41889fd0ea2 0x191432082850886 0x263c0778ae50c86))) (q (q (w 0x1da45008b13072a 0x27c423f89dd090a 0x1d9e0788b6101e2 0x72a3e9ca6511f1) (w 0x2acc2464831833a 0x2a9e03282590886 0xdba559c0b301f5 0x2c52578c7770fde)) (q (w 0xdba553caa708fe 0x622560c7b31582 0xd4c07d4b1597a6 0x62c59c87ac967b) (w 0x27a409285c307ba 0x269455387d300fe 0x2f8c23f84850aae 0x110c1cd89b312d6)))) (q (q (q (w 0x3bc572806504b2 0x1da45a1828f0ece 0x2d6e23685808fa7 0x28aa5b0c7691421) (w 0xdd452d8bcb08ce 0x1ddc3be87ef0fb2 0x2c5c3d687b10986 0xf3c092870f0316)) (q (w 0x2a9c03f890f06fe 0x11fc242855713de 0x110c520898516c2 0x1904032828504b2) (w 0x1d9c3b48ae50c86 0x3bc3e98229051e 0x62c5e48a5a8efb 0x23d4233807f120a))) (q (q (w 0x45c5a885c30af2 0x2c5c553857b0986 0x162438785d10d26 0x155c159838706fe) (w 0x964221847f090a 0x2b943218065050a 0x8a4147876701e2 0x1f4c3be83d101de)) (q (w 0x110c53289008fb3 0x1f64382806504b2 0x45c2bd4a658ece 0x97c31c8a04962f) (w 0x1fbc3eb836d14b6 0x201440387770ef2 0x248403f8409084e 0x19041428acf12ea))))))) (q (q (q (q (q (q (w 0xa3c1e882290c86 0x62c03f89de8eef 0x5741014779824a 0x240403f822f0312) (w 0x1de43bb89df116e 0x14142808ae5066a 0x3bc114847d090a 0x1c8c446888f0f5a)) (q (w 0x190418f86fd0d2a 0x17d43b4841f0eba 0x1df41e8864509f2 0x109c21683ff12ea) (w 0x3bc242822907a2 0x1fc52d47778efa 0x25d44ef8a050ef3 0x1f5c39186950c6a))) (q (q (w 0x201c4478887111a 0x19041428777100a 0x3bc23e84850c86 0xdb23bbc77d07a2) (w 0x2b3c03f84990542 0x225c40787f712ea 0x1d7437e86950e56 0x201440d842d063e)) (q (w 0x17d4322864108ee 0x121427c876915ca 0xf440778229083e 0x2ce43bb84490efa) (w 0x1c3a150c77d07a2 0x296a3ebc55b06c6 0x281403f8b7b16b2 0x6c2368acf12ea)))) (q (q (q (w 0xa842e18a650fae 0xa143be87770892 0x194221847704b2 0x12143b38ae50c86) (w 0x67408a42a181de 0xa844c847778282 0x2642150c485072a 0x12141ca82a10fa6)) (q (w 0x216a150cb13051e 0x180408b877d96be 0x162403f85d10af6 0x155c1cf838712d2) (w 0x170c0328443091a 0x266c55388f7043e 0x123415987d91342 0x1da40778ae50886))) (q (q (w 0x1d9c15080f1072a 0x1fd41b740f180ca 0xe543218ade8567 0x190407880ef08fe) (w 0x11fc55389010ece 0x282c3b380f10542 0x153a077c0f108fe 0x8fc07a80fd016a)) (q (w 0xa86547860681e3 0x153a077c3a101dd 0x190e07e80f509ba 0x1d9e1ee813115ad) (w 0x1c823b4cb4b06d9 0xeec38747d38d2e 0xf6c39143bb877a 0x2a0442547d98d36))))) (q (q (q (q (w 0xecc1fe47ef896a 0x36618980d887fb 0x1842425c3350859 0x137c31b4a658bd2) (w 0x11242c04a818c72 0x2a9e27c8610951f 0x15f256fc033095d 0x8742164ae58aae)) (q (w 0x17243b34b1387ae 0x5cc0d382048ecf 0x1fdc1b841a78832 0x62a3fbc897101e) (w 0x1fc32c82ad1792 0x2d8603f82ac9697 0x22643774b718cb2 0xb14163841c9133))) (q (q (w 0x198430d864a96ef 0x2e262f3858696f3 0x2e2e2ae85e30b0d 0x2e6e0bb855f0b15) (w 0x275a5d3c44f0ae5 0x1e44594baf82ee 0xfb41694bbb80fe 0x2c1c4464bcb87c2)) (q (w 0x4fc0a689d6911b 0x2f4628186d4960f 0x7425eacbc50931 0x186c3244bd985de) (w 0x221e443887a97cf 0x4c41b9c3dd06e5 0x2fae29d861897d3 0x185a5f6c5e90c2d)))) (q (q (q (w 0x184a5f7c5350bce 0x31c5954bf18bc6 0x7a40cb8195018a 0x1c8a062c20b03ca) (w 0x11dc32740c78d2e 0x7a63f98be8832b 0x2072105c87f10bd 0x1274378881d910e)) (q (w 0xc7242fc07d0a4e 0x67c1df488781a2 0x2fa622486289657 0x1cda5f9c09f0959) (w 0x1643254bf58d4e 0x2fe6327868497ef 0x12725fdc0350c71 0x136c30c4bfd8a4e))) (q (q (w 0x1dce3b9800697ff 0x1272600c2eb0c75 0x3441014c0380fa 0x301e06680fc980b) (w 0x12b2604c81d0935 0xce44574c0b8906 0xcdc19a88c0981b 0x2036407880c9183)) (q (w 0x742607c5270de1 0x34c2864c11806e 0x151c33484ac9827 0x15c02e80f4982b) (w 0x1aa422e8634982f 0xfbc1f182d29833 0x307630d86469837 0x30523e2c80f0f89)))))) (q (q (q (q (q (w 0x1c0c31d4c158906 0x1ce2610c735183f 0xbbc1404c23957a 0x142c52e4c25806e) (w 0x30601c80c094bb 0x309206cc05d01b1 0x1a4c38d4c2584ae 0x1b5e34786d68e37)) (q (w 0x123a369c68f0da5 0x111c30e448f8886 0x1236221848c8c3b 0x11d22b1c4450ac5) (w 0x110423744758882 0x11c6220847088df 0xa6a239c44108e5 0x1a3c36a429b84b2))) (q (q (w 0x1aee34686ba8dab 0x1ae235ec68d0d79 0x1a3435f46b98d1a 0xa0612b82808d7f) (w 0xa0a13ec25704f9 0x1a3c5e8428384ae 0x1a9634486a497a3 0x1a82351c6890d45)) (q (w 0x95414446a18d12 0x116621e84588513 0x11e222bc43d08ad 0x1a2c3644479887e) (w 0x9be129826e8d93 0x29825cec5971739 0xce442f4a618982 0x1dbe3b7800690bf)))) (q (q (q (w 0x1a3b2c765000d 0x1dec01640078eda 0x1db63ef82c2805b 0xb0a3bdc7e10585) (w 0x1fe41d742c38fca 0x1f7e41284b4875f 0x12d23f0c8270969 0x20b425a47e59056)) (q (w 0x12d641784b48ff3 0x1f0a2cfc8410b3d 0x226c2cf47c39136 0xebe44783ae8b3f) (w 0xb23cbc87f0f2d 0x21643cc402d90fe 0x1ece42c87b28f33 0x1e6a3e0c80f0f81))) (q (q (w 0x22243b6479b901e 0x1f7e44487de8edb 0x1dea3b2c88b0ec9 0x222c3f0477b9116) (w 0x1f1e44287c68fc3 0x204a3e6c8850f99 0x2214432480f910a 0x1e43880069027)) (q (w 0x1f92161c8710585 0x21343c347e590e2 0x1e2e426878a8f0f 0x205a3c9c84d0f25) (w 0x21344234817909a 0x1dbe426876e904b 0x1ee23fcc84d0ff1 0x20043e847b99002))))) (q (q (q (q (w 0x1e36400878c8fa3 0x6a25ec4bd0035 0x110400d4445888a 0x200649e801a8883) (w 0x6a413c9cf0035 0x111c00d44438886 0x12e625c801a888f 0x6a260c4c10035)) (q (w 0x272400d482b92de 0x20be4de801a905b 0x6a420c9bf0035 0x276c00d48479346) (w 0x21664e9801a909b 0x6a432c9c30035 0x235c00d4871939a 0x22164e2801a90ff))) (q (q (w 0x6a444c98b0035 0x23ec00d488b9162 0x6600c84c28037 0x130a447c93f0985) (w 0x54261400f801e 0x130e4ad888e802b 0x200230ec25d0c39 0x2564413425184a2)) (q (w 0x111e12e84469003 0x20b2413c9331055 0x250c417482b92a6 0x20be4a38840905b) (w 0x2132420c93b108d 0x257c42c484792ce 0x21664a58864909b 0x21fa432c95710e1)))) (q (q (q (w 0x253c4424871919a 0x221649b888890ff 0x6a444c8a91115 0x12ec530401b91e6) (w 0x217e32c885e9117 0x18aa447c26706e1 0x22c60a489b84ce 0xf3c1e8890e9153)) (q (w 0x235e42b8b009163 0x3c00a801913ad 0x2bc440248fb947a 0x4c41e7842d127b) (w 0x256e3c0836c927f 0x99c34b87f10e45 0x1aec17a87388fe3 0x160426f870512df))) (q (q (w 0x303a4c5ca670af6 0x23da4d1c33b0d2e 0x1cd24dec3d107ae 0x14d4307496f92de) (w 0x270e59b86f0937f 0xce403c8529055e 0x27265b287f2938b 0x1ce24e6c59313fd)) (q (w 0x235c40249cf8e0e 0x165c5a749d3885a 0x162a530c22913b7 0x2e744f64b3782ba) (w 0x10b25a7c47708fe 0x30940e84b658782 0x30565288626981f 0x1272613c1270add))))))))) (q (q (q (q (q (q (q (q (w 0x49c2bb4c298a46 0x30b613f856e9857 0x16f40938c2f8316 0x2dae5b5849c9863) (w 0x2af2619cbdf0315 0x30d639e873905d6 0x30de1a7834505a5 0x30e628b851f0969)) (q (w 0x1aec61dc7070e75 0x309405980b506fa 0x1c142c54c3d83a2 0x3106091818a987f) (w 0x18122eac5d50c01 0x10b2621c6ef0e7e 0x94c1544c45866e 0x1c541df4c4784aa))) (q (q (w 0x23ec169819d06be 0x33406980d113ae 0x3f405680b50166 0x312651e896301fe) (w 0x1c542f6855d0715 0x14cc29f88fa9897 0x1a403f8c4913da 0x31363da88829893)) (q (w 0x313e2af81750229 0xd7e09f819d06be 0x258c51e8c371185 0x216c4418c4298a3) (w 0x59400387a49887 0x474629c04d0f4b 0x62c0c482ad0256 0x31563ee8c470f6a)))) (q (q (q (w 0x164c2de81270ae1 0x1fe443686a498af 0x16e42eb84b48d4b 0x316661c86070c0a) (w 0x15b262dc6551451 0x174c3004c5d8b5a 0x1bc2630c5ad18bf 0x16b42ea4c639592)) (q (w 0x4740af81848bab 0x18045cc885098cb 0x31a636086ee98cf 0x31ae08b825f06f9) (w 0x1c5c39c4c6d86ba 0x28cc14a8c2298df 0x1fa416a8a3d12c6 0x258442d8c6118b2))) (q (q (w 0x3162611c9d51476 0x2a1440f4c5998c2 0x45c3fd885107be 0xdf43f4876d18b2) (w 0x10b4154825f04c6 0xa14611880d0fba 0x101c496817d071a 0xd9c1ff84090806)) (q (w 0x28ec4b085930e3a 0xd74507822913aa 0xdf414c8b068553 0x189c5a7825f0c9e) (w 0x1c0c37486c11466 0xd7439e87390d2a 0x2c1e23f8a32903f 0x21f462b881f1219))))) (q (q (q (q (w 0x20245428a51163e 0xaa42158805100e 0x8a436c85f50ebe 0x1ff2154ca0f136e) (w 0xaba161c3df0586 0x2cd4570818b18d6 0xe3c1548a288ffb 0x302154cc5b13fe)) (q (w 0x7442bf8c3d05ee 0xdf2060c1510e76 0x207e0a881d1184a 0x30640f87070181) (w 0x317a003c0070f3d 0x48c629479f8b62 0x62c0c482ad0232 0x15ea40fc7dd0f6a))) (q (q (w 0x30f62ab8c2382a2 0x81c10f80c11219 0x314e40e849c8183 0x16642c485ef11f5) (w 0x1fa44968c3902fa 0xea41e984070812 0xe3c4db842d0856 0x275451d8961101a)) (q (w 0x111c0a9857a8753 0x2d3c5cd858b02fe 0x2d3e2ab8a3d0c3a 0x2e6c2c5817f13ad) (w 0x1c5453988fb08f6 0xea44118b4f0e1e 0x27b46118a9f121a 0x1b642ab80c10a46)))) (q (q (q (w 0x23ea1d4c35d053a 0x1624611c5ef0bda 0x2c6c4db4c5982fa 0x181442d880d071e) (w 0x2a7c62c4b1b8bb6 0x220c6314c598aae 0x31644f6807f103e 0x2c6c496838f0ebe)) (q (w 0x17d41d48c3d121a 0x3044ea896118b6 0x283c14e86d90aae 0x29c44eb40c18552) (w 0x2c1c5cd858b02fe 0x165c538c9ed0753 0xaa450785570182 0x5400c88408183))) (q (q (w 0x188c37842a9801e 0x1fc291849d055e 0x5fc53989d69637 0x2d3c5cd858b0e1e) (w 0x27fc2ab8b0706ba 0x316c58d89ed18ae 0xde45374a739452 0x2e6c2c5817f13ae)) (q (w 0x27fc4f68557160e 0x21f453985930b2e 0x20245428b35163e 0x24342168805100e) (w 0xfdc4f48a0f136e 0x30606083c107d6 0x29ce03f844f0939 0x2c6e056809101fd)))))) (q (q (q (q (q (w 0x3fa5a7c089180d 0x2b4048800f0a66 0x315e05980f4980f 0x62228fc51f0c0d) (w 0x245a62fc06d02c2 0xe3c4db491782fa 0x2a8a638c33718c7 0x31c40604aa382f6)) (q (w 0x31ce34b86248183 0x28fa63ac5bb0c0d 0x2b1263bc6890e46 0x17bc2c64ac582f6) (w 0x2c6c5a789d698f3 0x31f661e890c98f7 0x291a631c22918c5 0x1cfc2154c7f8fa6))) (q (q (w 0x18041c789b71903 0x203443e8a8d0dd2 0x31fc44b8893112a 0x291c34b859318c6) (w 0x165c2918bb898ff 0x5d40bd89d69907 0x2ebe0bf8bae990b 0x155c6318c8314e1)) (q (w 0x283c62d8c7f13fe 0x3045238a290d2e 0x31f44ff4a7198e2 0x29c4638c5bb0b86) (w 0x3060608a0f148e 0xdf2538c1170315 0x1341554c7f86ba 0x1f743da806d0312)))) (q (q (q (w 0x1f7c43486a29907 0x321e34482dd0996 0xcfe19f876d0fd5 0x20ca3f5c02b0c55) (w 0x14ae29588338fbe 0x221a644c47f0b0d 0x10f45bd48878836 0x1a243904c8b887e)) (q (w 0x323e16c872a991b 0x1c92648c45510b9 0x1c09b4c93878e 0x1d4095818a800f) (w 0x32560cd81e6826f 0x1d923f5c2690fd5 0x325e62f818902be 0x211408e81190b9d))) (q (q (w 0x4665d887e516de 0x191a64cc9cf06f9 0xeac0f34c9b88fe 0x2dbc3f18401084e) (w 0x32763d283ab98be 0x1c8a64fc07f0935 0x109a16cc69f05b2 0x40c0034ca18806)) (q (w 0x328e01f8440800f 0x3252652c07f0315 0x45c1be43018602 0x320c635818a992b) (w 0x15c2635c7b500da 0x176c3004c83823a 0x6400a882a994f 0xb746474ca9801e))))) (q (q (q (q (w 0x323e2248ae485bb 0x32ae1348075055d 0x1a656c5571529 0xab40c4818b009a) (w 0x2f241574caf988e 0x323a659c18b1963 0x31b41574cb5822e 0x8c40d74c6d8316)) (q (w 0x303e6078c7e996f 0xe32651c2571945 0x17442c64cb982fa 0x1ed43ee8c6c9977) (w 0xaa64d982a898db 0x57465ec4771975 0x3306202842a997f 0xc143f187a302c9))) (q (q (w 0x311c406842b1926 0x1f74156804d191a 0x1ed40c4818b0206 0x1b2c242850c8f47) (w 0x32362f780d30a72 0x1c82661c0190885 0x21b435044cb8996 0x21d4364486d8ff2)) (q (w 0x331e5258188998b 0x1c3b9879f0969 0xf1c6504cc98206 0xc8419587e69943) (w 0xf5420387be9997 0xa543244ccd8856 0x5442c4ccf8d9a 0x282e5058019001e)))) (q (q (q (w 0x33463028b210939 0x29a4669c6c90e81 0x31c45074cd59006 0x33661178c7a99af) (w 0x33764968cdb86be 0x7fc1a983491745 0x230c2a5822f18f6 0x1e8c1af817d00f2)) (q (w 0x283c51e8963125a 0xffc1ea885114aa 0x10b41eb890d0856 0x2e8a66fc85b101a) (w 0x8bc63d81ff06a6 0x1efa5d1ca3d12c6 0x20346488ce19942 0x1c82671c85b10a2))) (q (q (w 0x14ac34e84c7164e 0x1e0c4ff8ce30c0e 0x2c9e4ea8a3b12c2 0x216c226880d19c1) (w 0x174c2eb860716d6 0x324c5818ca0889b 0x1fc28d844c99c3 0xc841958b270f7e)) (q (w 0x275451d8961066a 0x174c2eb85d119c2 0x10ac58582ac889b 0x1efc203828719c7) (w 0x4ac3928b6f07aa 0x31546198897023a 0x33845d8852b00f2 0xf542038b26850f))))))) (q (q (q (q (q (q (w 0x3244402842d0856 0x181c4ff82870a42 0x25844f68cdf0f06 0x174452189d51476) (w 0x5f422685d30bae 0xa1e50785db125a 0x1ed43ee881f195d 0x2dac42d8453089e)) (q (w 0x1c9240fc07f0c0e 0x201c52a87fd0782 0x33342164b27900a 0x207c28d8b2718ab) (w 0x5f4226828700fe 0x175c2e985db125a 0x275451d896106ce 0xa1e670835d141e))) (q (q (w 0x13c42a58c9f13d9 0x1b0436486ff09d6 0x230c3f4874110ea 0xc7c19a83210842) (w 0xf545218a3b12c2 0x275c0a681c68843 0x2d407b80cd03ee 0x337c2a5822f1846)) (q (w 0x1fc03c89ed1186 0x24b43d1835f00d2 0x1a54210842b0812 0x29a458f890d0e42) (w 0xf5c1ea880d14aa 0x214442788530782 0xa1c3008b5110b6 0x17d466b875b19c2)))) (q (q (q (w 0x1c740608a43141e 0x2ce20fbc9b71452 0x315463f88050782 0x12a466580330062) (w 0x131429e845f0ff2 0x1b2c14c88fb13ae 0x157c2ae86470c96 0x24b40be858f0e12)) (q (w 0x33842eb85d30bb6 0x275451d89610ba2 0xa1e638847f136e 0xcd4380854b1185) (w 0x8bc0e84421863e 0x1e40a688c3015a 0xa1414c82a713ae 0x24b40be835f071a))) (q (q (w 0x108421583ff0812 0xf5c34a8621121a 0x1c943ad87210782 0x214440687dd14aa) (w 0xd74143860110b6 0x19444db871d0bea 0x195c4f68c711466 0x290c50781f71452)) (q (w 0x2ebc2c441f78182 0x12040bf858a850f 0xea62ab83a88843 0x164c2cb89ff13da) (w 0x7de50781f7089b 0xf14278c80d084d 0x126c3df88230806 0x163c48684770b82))))) (q (q (q (q (w 0x28ec4b08557187a 0x45c607462193aa 0xfdc1178a850ae6 0x113c539890d1036) (w 0x230c31089ff0b7a 0xa7419a83210656 0x1fc5148657136e 0x2d94636462193da)) (q (w 0x155c2c747a3901a 0x126c539847713fe 0x17e431087a31046 0x27b403f8a290cae) (w 0x174c2eb89b70ba2 0x181a310c5db125a 0x32d424c48759646 0x201c5708b1f0316))) (q (q (w 0x30f448683c5084e 0x21d428d87bf0806 0x25842ab858f08ee 0x28a432b89d51476) (w 0x2c8e195832100fe 0x113c2c6847716fd 0x1f9a593c9ed13fe 0x10b4201840707a6)) (q (w 0x1346644b658856 0x2cd40c4818b055a 0x24345b2880715c2 0x1fe424c8c3d08a6) (w 0x11dc28d882310b6 0x2c8c2c7881f0f46 0x188459385650aae 0x174c2ed892d02fa)))) (q (q (q (w 0x25841b385d10bae 0x291c4db89d51476 0x1fc514865703ee 0x109a310ca0f13da) (w 0x100c2e783c519aa 0x1f7c3df886f1086 0x16c463e481f8fc2 0x1324288881f0b63)) (q (w 0x1ed45388ae4903f 0x1814668885b0892 0x25842b2881f14e3 0x28a432b89d51476) (w 0x27b403f83210656 0x4dc08c481f936e 0x2c8e3da8c6b0316 0x321c59188630c49))) (q (q (w 0x243466883f70a22 0x16e42de85ad089e 0x28ec4b0881f13fe 0x28a432b8a4713aa) (w 0x207e1ae89ed00fe 0x32ac156804d0231 0x2b8459a81890316 0x210c2e78b65100e)) (q (w 0x1fc32b87df0ff2 0x28ec4b085650b62 0x18aa2d8ca2913aa 0x100c1ef826305ca) (w 0x1ff4403842b085a 0x24343ef83f70ff6 0x27fc2de85ad089e 0x181426485110b62)))))) (q (q (q (q (q (w 0x207c3d1885b10c6 0x291c4ea8a3b06ce 0x27b403f8a290cae 0x3221efc9b706ba) (w 0x1d9464e878f09e6 0x2dac43a8453009e 0x40c3e2880d0cae 0x216c3da81890316)) (q (w 0x334a279c07f0c02 0x1f843df886f0806 0x73c0c9859e8b63 0x1fee1fb837d184a) (w 0x31ac59982951465 0xffc204838d0f4a 0x275451e896112c6 0x40c0ae835d0cae))) (q (q (w 0x1fc3da81890316 0x109c0d9859e8207 0x62c40681230206 0x2432081c07f0f6a) (w 0x146c2d881030ff6 0xcac08b84f30a22 0x29a40c583350642 0x216c42787b50f46)) (q (w 0xd7431083df0c02 0x275451d8961053a 0x291c4db80c1141e 0x1fc514865703ee) (w 0x201c213410393da 0x1064169412395c2 0x31ec1a983491746 0x28f44b1854b045e)))) (q (q (q (w 0xb8c00280aa8367 0x10b407480e7080e 0x1640387950856 0x4641be804d03bd) (w 0x6240c58137022e 0x140efcae1166a 0x6cc4618079066a 0x24343c483f706be)) (q (w 0x17e42dc85bd0fbe 0xd744ea8a3b12c2 0x5f42e985d70ba2 0x176c4968c5913fe) (w 0xd7c0d94005948e 0x13340dc41b382fa 0x181c3d2852b020a 0x1ed43e08851030a))) (q (q (w 0x49c2b8883f150a 0x1e446181b3121a 0x28ec4b0807500da 0x12445218a0f13aa) (w 0xcd407343df925a 0x243402581b31186 0x4dc64181270f4a 0x1e6c54281890316)) (q (w 0x181c42d88510f6a 0x24b450789d512c2 0x1154618890c89e7 0x28ec461852b0366) (w 0x11562488a4313aa 0x3943d9804b0311 0xb0c15782e30fb6 0x2dbc201840704be))))) (q (q (q (q (w 0x4ac215842d06fa 0x201c3ca8117023a 0xcd41b387fd1866 0x117c05d84e48c43) (w 0x275c3cdc6ad0f2b 0x192c365829911f6 0x11fc2c787090c8e 0x312c31086511466)) (q (w 0x258448683f706be 0x5f41ae89d51476 0x18865238c5913fe 0x2d943d1cb410315) (w 0x2ec43fc8621024e 0x143c22a83350a42 0x27fc00283df09e6 0x174c2ed892d18b2))) (q (q (w 0x28ec4b085d10bae 0x165218a0f13aa 0x31941d584f50e81 0x1f143da880d0812) (w 0xc844278a6910b6 0x258418f8cdd0656 0xf7e48689d51476 0xd2422acabd0e75)) (q (w 0x308c62486ad09e7 0x6cc625822f05aa 0x100c203892d0586 0x10ac21683ff0812) (w 0xd9c42d880d07be 0x28f451d896112c6 0x152c03a83a913fe 0x24341fb80791186)))) (q (q (q (w 0x1f141d54621948e 0x31943a088a3101a 0x1024195832100ea 0x1ff653487408ff7) (w 0x337420487fb0f56 0x275451d8961063e 0x1d023fdc0791186 0x13ca40fc42b154a)) (q (w 0x308c62486ad06a6 0x24b40d98c4b045e 0x28f44b183ff0812 0x6ce1fb80791186) (w 0x13ac27687fb103d 0x230c2a586210c0a 0x16f448681b300f2 0x13ce52383a913fe))) (q (q (w 0x10ac190832b0b61 0x216c427880d14d2 0x6cc279852b0c0a 0x16b42dc85bd121a) (w 0x290c4ea8a3b12c2 0xea44ff8491148e 0xeac49644f380f2 0xcac07f80c9045e)) (q (w 0x230c51d831f0642 0x25844ea8b6f0f22 0x1e440d9842a8f23 0xfdc1be8621184a) (w 0x45c08e8127121a 0x20343da87c518ce 0x152c279860110b6 0x1d403680791186)))))))) (q (q (q (q (q (q (q (w 0x141ae8a4700d2 0x26dc0fb829d1486 0x40c1d489ff0182 0x4da0d9ca29141e) (w 0x230c42d83df0f6a 0x31941d543df866a 0x20343da87c5026e 0x24b420487411146)) (q (w 0x181427584ed19b6 0xcac461854b07be 0x258418f83350642 0xf7e48689d51476) (w 0xb0c1428263054d 0x100c203815d071a 0x10ac216818907fe 0xb0e40687b50fba))) (q (q (w 0x1152276c7170e75 0xd4c1a48c350df2 0x230c204892d19b6 0x143c2758519103e) (w 0xf7c161885b0c0a 0xd9c2de890d07ee 0x28f451d896112c6 0xea44ff835d148e)) (q (w 0x49c1ef82c288ab 0x180442d87b50316 0x28ec4b0836708aa 0xf7e1d489ff06ba) (w 0xcac29580cb0b61 0x39222ac3350642 0x10b408c82e30096 0x20240c4818b026e)))) (q (q (q (w 0x1f6c41c87990f66 0x1fa41428263054e 0xffc2018407071a 0x5f449640e5896a) (w 0x201c215840901ca 0x216c302852b03be 0x24341fb84550586 0xd9c2d685b90b7a)) (q (w 0x291c4ea8a3b12c2 0x1e3c06440e586ba 0x24b462f8c970756 0xcac461854b19b6) (w 0xb0c18f83350642 0x4dc6418127121a 0x1ed43e28a850316 0x180442d8851101a))) (q (q (w 0x27fc0d983df01ca 0xd9c1ae80050752 0x28a44ea8a3b12c2 0x283c0608a4303ee) (w 0x160818491136e 0x3066428c230b19 0x16507844d0009 0x3963d88bcf0939)) (q (w 0x12081c4850c9d 0x8e421d4005871e 0x155c644411986ae 0x16f40938c668367) (w 0x19a423f84ac83bf 0x14c429e88fa83ef 0xb8e05680fa8587 0x15ea002cc630009))))) (q (q (q (q (w 0x1c5c39b43a98286 0xf7e34e87208757 0x2012002c3950009 0x1e8c215444d90ba) (w 0x319409b8b6e88ab 0x112424c44f398be 0x62413f856c8c43 0x1a7600a8ca284ff)) (q (w 0x109a37cc00f08e1 0x174c3fc478f96a6 0x174c5d847918bae 0x2b3c32647fb8bae) (w 0xfdc64c486f8d96 0x2af63fe884e954b 0x2cda567c5570af1 0xfdc55f4b2388ee))) (q (q (w 0x19645d64b278e86 0x2d965e48188966f 0x18025bfc44919a1 0x2adc3d64ba38b76) (w 0xd1c1694bad8316 0x292c3024bc986a2 0x192a612c18b181f 0x162a618c58f0e12)) (q (w 0x2df424e4c338916 0x31262dd885c96fb 0x6e0a881530035 0x54623d84811985) (w 0x213262ac34901f5 0x317e51c8019002a 0x10b2631c1430885 0xf5434d8bb5976a)))) (q (q (q (w 0x31b6581842c98d7 0x161a638c47f0b19 0x12b263dc47b0bde 0x216c3034c7d8112) (w 0x6e0a1801a98ff 0x110c12d85550985 0x2b845ee4c87888e 0x2242a584ac97bb)) (q (w 0x1876348861c9913 0x325e25680350949 0x207a64cc4750949 0x129a64ec4090bb6) (w 0x32be048845f0a7e 0x330e240817f0b19 0x742664c55f0889 0x34407d4ccd816a))) (q (q (w 0x33407a4cd38692 0x335e204881e99ab 0x11e266dc4fd0da9 0x13bc3024cdd9032) (w 0x330266fc511092a 0xf0464a4ce5864e 0x339e2cb89ec992b 0xf7a674c4df08e1)) (q (w 0xcc421643df94aa 0x33b62ec860499d7 0x123a677c3d10e45 0x1232678c63f0a06) (w 0x33ce03185010b0a 0xa0267ac3b90e35 0x14943024cf788c2 0x14bc30b4cf9844e)))))) (q (q (q (q (q (w 0x33f623f8b9a99f7 0x1cd267fc7490e69 0x314c4d14d018d4e 0x20f42ba4c538a4e) (w 0x341602c848e9a07 0x18f25fbc05717ed 0x1aa43804d078d52 0x342e0b885889a13)) (q (w 0x19418a86450535 0x343629486f08c8b 0x2ee2687c08b0889 0x123a5dcc33b0a52) (w 0x162c688c5890a02 0x2edc3034d138abe 0x118c67b4d158dde 0x1d84408845699ef))) (q (q (w 0x191c077864888af 0x345e30d86369023 0x3466330861b0c69 0x162a5d1c5931745) (w 0x33dc2c04d1b8aae 0x347614c8b7899ef 0x2042613c44f184d 0x129268fc6610c36)) (q (w 0x11842bc4d2188fe 0x349603d8bfc9a47 0x309a693c5470e01 0x5fc68d4c278b2a) (w 0x7bc0f981c89a53 0xf5416e842c83df 0x183c21c861083e7 0x1c3a16ec5e70a5e)))) (q (q (q (w 0xf443f844398c36 0x34b63a986129a57 0x34be2bc803d0af5 0x15ba698cc2d0309) (w 0x183a699c1270b7a 0x118c2c04d358a8e 0x153430a4d37829e 0x11f43234d398e92)) (q (w 0x2a9e2f38aa69a77 0x184269ec0bb14c5 0xdba69fc5e70a5e 0xbc413e4d418262) (w 0x35161f8873c9a87 0x15f26a3c3f10e71 0x11fc2554d4988c2 0x326664b8c989a97))) (q (q (w 0x349e69385470d5a 0xe226a6c78106dd 0xbc0c84389887a 0x185a017c14503a2) (w 0x1e0443146178a6e 0x1624280858a9a9f 0x35462a287008a03 0x34ca6a9c66d0e25)) (q (w 0x225c3924d338b26 0x355e19a842a9aab 0x1c4a6acc6670e25 0x18c2c44d5b8cc2) (w 0x16445d54d5d8b0e 0x35726afc43d087e 0x5ec2c74d618aae 0x35963a787129ac7))))) (q (q (q (q (w 0x18e26b3c6a70c6d 0x1842c54d6988de 0x35b611986129ad7 0x35be21e812d0ae5) (w 0x1c4a5e2cbc5165d 0x18c653385810c62 0x299e35386ad08e1 0x80a6b8c07b0311)) (q (w 0x2a7a061c3ff0186 0x121c2c74d738aae 0x35de0a3857a9aeb 0x143c2ff4d798aae) (w 0x35f610a86009af7 0x35726bfc6950e75 0x2ffc39e4d818e0a 0x360e2f48aa297ff))) (q (q (w 0x109a6c2c53b0c21 0x156c2bd4d878426 0xeae35383aa9b13 0x2b326c5c2f70d79) (w 0x1c1439a4d8d8bc6 0x136426d8d8f8af2 0x364e04984a69b23 0x19c46cac47f0c99)) (q (w 0x366611986109b2f 0x366e19d85270ddd 0x201a6cec2f50d79 0xcdc3774d9f963e) (w 0x368e2af8a949b43 0x3fa065c0cb0e81 0x369e2a28da5816a 0x109a341c29d0d05)))) (q (q (q (w 0x123c2c34da98446 0x36b62308ace9b57 0x18d26d7c55d0b11 0x350e38486391a86) (w 0x2752556caad0719 0x143c30a4db18742 0x36d625d85f29b67 0x9f26dbc7cd0511)) (q (w 0x69408a4db985de 0xfdc1be41a58ac2 0x325c26f84749b77 0x644174475894a) (w 0x27ee4fd8015001e 0x16342c4848b1991 0x36f605a81c89993 0x29626dfc30f0da9))) (q (q (w 0xfc13e4dc18b76 0x371631a82ed1b87 0x1cd43818dc78c6e 0x37263a186a71562) (w 0x304a6e5c3f711f1 0x8a457d4c138a66 0xb4c59f84ec95f7 0x484099877289db)) (q (w 0x5400c88709b9b 0x1dd2438c8e7001e 0x3632473c55b0286 0x14ec00a4d8d8aba) (w 0xec41694dcf8a5e 0x1ce439a82f51ba3 0x28e40078c5e9ba7 0x2b461ee8ad098bf))))))) (q (q (q (q (q (w 0x2aa6eac1710b19 0xf5c5a840ab89ae 0x48c0c244d78b86 0x21d629188748247) (w 0x115603c833508a9 0x25826ebc66712a9 0x113c3144dd9872a 0x109a6eec2531bb7)) (q (w 0xa545f34ddf841a 0x378603c818a97cf 0x35226f1c27716b9 0x186c64d4d498aae) (w 0x379e26f846e9bcb 0x62a6f4c5250c0d 0xf045644deb8436 0x138c17b86ba9bdb))) (q (q (w 0x147e2dc851e9bdf 0x37764a08ddd12a1 0x232e5f083a11195 0x2a3a5f0cdd9126a) (w 0x13ec30c4a8f822e 0x37ce26485ce9be3 0x1944339867b1bb9 0x232c3f9820b0e26)) (q (w 0x3552465cdd9126a 0x25343c083d10b76 0x1d0c3a78be112ca 0x232e6ec89351196) (w 0x944694848b12a9 0x23c455c8d2f0282 0x1d3c4b2894d1622 0x25142ab82530e86)))) (q (q (q (w 0x376449a89491196 0x232c6eb87129197 0x23c61cd89389197 0x155c58b48cb9196) (w 0x94c1b889491273 0x23c24a6cdd9126a 0x232c4ae8c47066e 0x25364a687f31072)) (q (w 0x32b423f838716f1 0x19644a8894112aa 0x25744a4894d0caa 0xe7c498494d9196) (w 0x9424a6c94d1263 0x34745cd84ab08ca 0x1a44a0895508fe 0xa9c4a886510cb2))) (q (q (w 0x95419b8b49188e 0x25246ec893504a6 0x1fcc41c88cb12ba 0x94e2dd8ad684a3) (w 0x24c212ac69719dd 0x2512128c8f104a2 0x946128894d17c2 0x11ba465c1691b45)) (q (w 0x150438048f1807e 0xfc455f49318d5a 0x9461288960926b 0x362a46acdb111a9) (w 0x35bc46a44e389c6 0x24d63a589349283 0x36f24a2cc8b11a9 0x194c4d14949848a))))) (q (q (q (q (w 0xf7e2e283de929b 0x33e24a8c0111a25 0x85c67249558b2e 0x258632b8a7292bb) (w 0x3272352c6890d49 0x89422a49658432 0x268e1998c6a88ab 0x77a539c65318a5)) (q (w 0x1d2469341df843e 0x55c005815a9623 0x56e2ad83a882af 0x32421d4c59512c1) (w 0x19cc6e449618b8a 0x132e2e284ca97c3 0x230a0efc59303bd 0x12d2623c9830136))) (q (q (w 0x1a72629c5ad0b72 0x2ca446c469d8032 0x37bc0e84b299776 0xdc2635c73d1777) (w 0x94422b4c8b84da 0x2aee38a8aba88af 0x18a2648c4df0e79 0x32a264ec3711a9e)) (q (w 0xfd439e4ca9944a 0x30544284ce58d5e 0x318a67cc69713b6 0x8b40d64c6382a6) (w 0x184a0d6c203040a 0x1c7c2b842059be2 0x349e2a086149a27 0x33aa6a7c3d50e49)))) (q (q (q (w 0xbcc6e84ceb844a 0x2aa40e481cb062e 0x1642c642f383fe 0x22643a0431780aa) (w 0x2aa623f8b8a9133 0x10926aac23b03f9 0x3a6b7c897101a 0x18026c5c5430a6e)) (q (w 0x3126d1c6050992 0x9443b040c584a2 0x1d9612887648ec3 0x2dba3b9c2510ee5) (w 0x9443b74b6f84a2 0x1f9e12887e68edf 0x1f8a3f4c2510fd1 0x9443b647e384a2))) (q (q (w 0x1dee128877a8edb 0x16c23d2c2510f49 0x9443df45b184a2 0x332e1288cca8f7f) (w 0x13ca19fc251067d 0x94400344f384a2 0x9461288dcc800f 0x2f1a6d8c5110f7d)) (q (w 0x25ec4c18dbd8cce 0x361e2048d869b93 0x34bc2108107104d 0x25c42ab8ab9195a) (w 0x18142c9859712e6 0x1b8e2ed87410dc6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227352682521),(3,207993875794555024665588318212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,959366236432547868),(22,128450877253388956818538501),(23,6936696433977102352517),(85,9887945740058838016004),(96,9150553446643297149060),(97,8191075032088661450767),(98,389300641935207681905832873525591345864708),(99,1711436585461653564),(101,33249039131139350811099168),(108,113260906021007),(114,84930876147055783683063816),(119,1121523314164293729),(120,39881383643390443131807643919503704200),(129,8781690634858913194150),(140,77380144655278989489987729),(145,217897094246462164817825415188),(155,84628054382809525573066757),(168,579421832775745762476176982148),(171,954862087519273109),(173,14295670931),(181,84122774044702),(202,1071983720075149383),(210,8080475631340185878675),(211,999901932284960910),(214,4503234731298638596562915014361230),(217,1040453574143418569),(239,436900846605934617),(240,1044947826982305928),(241,15385039467768931754009),(244,15643401971191922327581),(247,8227964015537009361036),(249,114859759342597481028755488),(251,8892371093253386739848),(258,140752589545632),(261,3481957),(296,15089819494550180372486),(297,4612122914324513988628),(298,14020088508101866037301),(311,10773348923201055662084),(318,810742502202318980),(319,227807566732794247322431307784),(320,1026915284316102788),(321,1026919682362613892),(323,1117014767808692356),(324,161631296610310),(333,1035923583082487942),(336,11843246595068828188704),(340,981897982156210240),(344,7379454324941129851014),(345,235299515310100),(353,1117025213370474697),(359,138555311251631),(364,1711436584655921197),(366,1013428127551529153),(369,62870636594536924620898437),(377,38884421972781735581290032291088875668),(384,3189390417520020448685580660267959151621275666),(395,122060220211335),(415,277330607695589446404865884176),(431,968373436358566035),(437,160950945671151468505186172948),(441,11363757328497979400212),(452,13134550210372281212969),(453,9224371956382669463709),(468,99135643833552435346219033),(469,9445872508951535780027),(471,1878035133500973082),(475,1531332181107580948),(477,124258908332187),(495,1878069770868924493),(510,9298023808193998979227),(528,118211594494087),(532,1967626490880917485956264448360480),(540,1126026915805282482),(544,887298196832829572),(545,896305396087570564),(546,950348591616016516),(547,124804368744580),(550,1445706063827083332),(554,26598766387497142648471569),(555,247610980104290664207699984388),(556,11953940565911115702276),(567,954875284611965060),(568,1026932878649892996),(569,1026937276696404100),(570,71637415128354257066598598),(572,179225630400518),(582,963883583378350214),(583,1035941177416278150),(602,15053020595190753755202),(604,923326993851793540),(606,932334193106534532),(608,986377388634980484),(609,119860593524899),(613,1711436583582441549),(616,1711436584052170821),(619,37782510954694209209368605),(625,138554573168781),(630,76473266007766068068892829),(632,1950094376940568608),(633,8052809885671217246535492279984153),(635,1126004373065261210),(640,118211594543254),(655,106389641527145573804253216),(661,2271892346101135253292025345753104),(682,1139534965237235890),(689,981902380739747986),(699,240188176162224716727684694036),(719,1860038329325281306),(728,519970067997303138912428745599190470869036),(746,106389051204313617334009887),(779,9445746397715132317841),(782,15436906723),(784,99139185693987378546917384),(792,9445872513349582495892),(801,4868332964281059952614886513688712),(802,131404995559591),(833,9150634525732254580777),(846,8634058124478226407589),(848,13429734148748914294828),(849,13429788193594314162220),(850,307042076661112988414421516332),(860,1135039063399366828),(861,1080994217999302828),(862,1135039063399170220),(863,1135037413527748780),(868,1648379043718479918),(873,131957436235982),(874,131957436039342),(875,131407076245678),(881,34897276836886882006844362702857540071146314260505),(892,70730573144651400432124101),(909,138555311210682),(919,9482765988851342614706),(944,1751936540138848260),(945,2292152473993263838381386768842760),(946,1769950938648330244),(947,68725181423645),(948,2398355985748044578848),(949,8560320698775009263749),(950,1751958533056086060),(951,1823994134176776196),(952,3318039),(953,1842008532686258180),(954,7748447747163028619411),(955,64383048328718116948459667),(956,89464237222577360865640473),(957,1769972931565568044),(958,13023797650400015974408),(959,250090486259217874363265220616),(960,3547445),(961,122060220833942),(963,3318025),(965,3318029),(966,3350797),(967,4612172442925433061408),(968,14942340134597927993410),(969,3318031),(970,8707800064226833440901),(971,3481873),(972,3514641),(973,76473450358130259229122693),(975,12986944727089064181789),(976,11843206029682604687368),(977,11843206029682604670984),(978,2435105338364073656324),(979,3514653),(980,3350807),(983,84628054328766330044620822),(985,3514649),(986,3547417),(988,3350811),(989,3416349),(991,262470492037476332793191841836),(992,3547421),(993,3383583),(994,3547423),(995,3252517),(998,3252519),(1000,3350823),(1001,1711436585461653596),(1003,137454121820307),(1004,1711436585461260333),(1006,3547433),(1007,14352044320389790793794),(1008,14499618272979467206722),(1009,1783483730447679532),(1010,14794766178158820032578),(1011,1819512527466643500),(1012,1842030525603495980),(1013,107598382910851807147368453),(1015,12950091770787864870978),(1016,4612194980714644938793),(1019,209460522156052),(1020,14942340130748496445506),(1021,14610298741271156064322),(1022,227056533880894),(1024,80273342496875),(1030,3547457),(1031,3252549),(1032,9187550532977523703905),(1033,3252585),(1035,3318087),(1038,3023177),(1039,4058707070319363227680),(1040,2292152472179321693110489315483668),(1042,3318109),(1043,756685010740740136),(1044,84628054238689389224984581),(1045,1026900988382969956),(1046,900800198816596040),(1047,954843394345042004),(1048,6936696435076882399379),(1049,12433582936723997425730),(1051,250090487439863543224477097992),(1052,3481897),(1054,3514709),(1056,864771401797632064),(1059,1134987379439861884),(1061,11806208974137992675345),(1062,1080944183911415920),(1067,3416373),(1068,117657543164036),(1070,1878051628054650948),(1071,34156139297190099395354641),(1074,126453636186244),(1078,2271899778577775274351287710793772),(1079,8892375605649039736904),(1080,981897982155882520),(1082,2292169806060655839924442538180616),(1086,3481969),(1087,1008886589873487968),(1090,810728206269186100),(1091,8781442908838572581009),(1092,657604719426961424),(1093,9445872508950864896200),(1094,3121449),(1095,1387164214124421140),(1100,34156213156235533949059120),(1101,107598382910851808959569961),(1108,8892371098750474723463),(1112,1134992872366907445),(1120,1080943079768596521),(1125,1040449724912705683),(1130,548888),(1131,1878056573977665577),(1139,959366236768223379),(1144,954875284611965093),(1149,136354073264332),(1163,968379483134885918),(1165,711649014467035166),(1176,77380587593332632860598448),(1178,1139543210634780829),(1180,14430150677),(1182,176475643224084),(1183,3136239255646682480669),(1184,1531272257522393141),(1186,12101519024299241398313),(1188,8301958157414907936913),(1190,111225787599526599590420497),(1192,1035946125218201747),(1194,12986944728737324933137),(1197,238048294379556),(1198,1441187618040832017),(1200,15385147562958430838861),(1202,495449289687171103),(1207,9445872513900076630220),(1221,9445872508401713062036),(1233,4612194975767178092576),(1246,810733703222796349),(1247,1153054010859307215),(1249,10957874945921974403120),(1250,279807093712985176152765308945),(1252,1391671665465532452),(1254,1117009262330716185),(1255,140754468438195),(1257,30527775292244086824968224),(1259,136349240836228),(1261,106389641527147772021833753),(1268,864776896871931929),(1277,981901280825409620),(1285,119861130412236),(1316,139105000063037),(1317,2892057),(1318,240188780772721961039665725448),(1319,6383316631413488566420),(1320,3416421),(1321,1387155418501259289),(1322,3416445),(1323,194072191664188),(1324,37782916796577930048897056),(1325,89464237222577360865640456),(1326,131401304367238),(1327,1071984270166614182),(1328,106389641527147772022104089),(1329,65892360838755939798630540),(1330,1013428127618302111),(1331,9335137999112780685444),(1332,3383679),(1333,56826191963905616159858828),(1334,1013428127551529110),(1335,959382182840926341),(1336,292678228357005639524017062347008188293128),(1337,2535581005433961199962053710848008),(1338,1387141674135953433),(1339,8744567407048492089396),(1340,1157564209166024768),(1341,8633945526239057166495),(1342,227799103071321209012989624332),(1343,176475173322772),(1344,1044961022799618212),(1345,3449141),(1346,3416405),(1347,1589821251902939204),(1348,1044962122311188649),(1349,8560329705974398525606),(1350,3514721),(1351,14294753301),(1352,11843246596168339816480),(1353,2629941),(1354,1040449725517078678),(1355,3449173),(1356,3247009800328159985684),(1357,1013428127752511638),(1358,12581116358017210253344),(1359,117112082899145),(1360,240188780625111997797261246496),(1361,999917328266420359),(1362,9445872475961824616596),(1363,1013428127551512736),(1364,1040455223679312073),(1365,1153054010859135136),(1366,96720633357740580454924320),(1367,1126021967331434643),(1368,1153060609002873020),(1369,62870636653085369849487502),(1370,7933005284632488460420),(1371,1878049428829929492),(1372,14430150804),(1373,1153060607526084765),(1374,194071185047614),(1375,1153060609002676412),(1376,154485410668564),(1377,2793781),(1378,968389382095757447),(1379,279804976653788186213557207060),(1380,140754468438125),(1381,1013428126947205270),(1382,1139532766213980314),(1383,14430150852),(1384,1711436584387518493),(1385,3121461),(1386,209460992057364),(1387,563000534983155732),(1388,563000534513197076),(1389,169882935853116),(1390,4612100382582011887636),(1391,8560226109437798293637),(1392,3449113),(1393,117111143047301),(1394,118211795779732),(1395,7822320299543811006504),(1396,7416311777694326096017),(1397,16711860248),(1398,12544222867670566346781),(1399,7822320306140880773172),(1400,229252201357332),(1401,16710533144),(1402,240188176162202172338382995464),(1403,136903425425432),(1404,1121465031054565400),(1405,711652310518341665),(1406,7822320290747717984280),(1407,563000534983155748),(1408,1387164214594281513),(1409,3121473),(1410,4612100385331395133472),(1411,136353871896775),(1412,2531625),(1413,2629929),(1414,8560320698775009566884),(1415,1017933926738911410),(1416,5132046386948918436923737523142832),(1417,11806479192864883712025),(1418,12138353934861957513224),(1419,14295908373),(1420,9335097462319832735940),(1421,62871559003799854209179781),(1422,1441205211434975263),(1423,3449161),(1424,2892105),(1425,118211593429015),(1426,2109610787560398836092710112460808),(1427,9335174030109158318237),(1428,900803498021822473),(1429,75564874335441879278280861),(1430,137454121795771),(1431,13134536684180303421481),(1432,623994323983129723818510745796),(1433,9335106447525834768546),(1434,3449129),(1435,1080989261941514281),(1436,229256563753020),(1437,37782510945687010961489952),(1438,72845455256526777146785932),(1439,9335106447525364908189),(1440,2629913),(1441,138555176222784),(1442,11843206029682604687380),(1443,89464348029142593159110694),(1444,89464680070542517336350758),(1445,2292130184724220264900957787332628),(1446,2398355985748044546068),(1447,62871559003799854343397511),(1448,37782510954696409776357408),(1449,176480005750844),(1450,4612172442924828983328),(1451,3514697),(1452,2695465),(1453,125908376780933),(1454,9335097462319832473764),(1455,15975276702193544232968),(1456,89464347903039054343880729),(1457,106389641527148872540094481),(1458,10957762314144546209800),(1459,12544240884268300673097),(1460,810733700538114069),(1461,2109610786955935926285395390889992),(1462,4612172457770585071636),(1463,1787965337157812228),(1464,89464679944432381115809817),(1465,217897094246408121622296969236),(1466,9445602263833211363488),(1467,105565935476894),(1468,1121523316177813670),(1469,812119194395110487953636663321),(1470,257519336712220040576608272392),(1471,3995892212767469942516154976436232),(1472,2048751177535551529604886554812441),(1473,67102393593621030745907350),(1474,1040442028197314612),(1475,84628054184646193696653329),(1476,1013428127752904902),(1477,123709756727494),(1478,163281033789460),(1479,8412616116498780954676),(1480,563000535318700052),(1481,4612100396326712680473),(1482,136904499298368),(1483,812122821172569331841160781832),(1484,1878051628054650900),(1485,14430027923),(1486,99136086609449551411879961),(1487,6936818032816711508108),(1488,12544200349672429494297),(1489,106390084249006641368006681),(1490,1337624618223345684),(1491,12544240882069075992596),(1492,475423382946137693177195593753),(1493,812122821762973238486863757380),(1494,26599504284276740992434184),(1495,136353871487108),(1496,14610298737421724516418),(1497,8633927506343123763357),(1498,37782916774043986845630496),(1499,3023201),(1500,2292179711696774792755624393572369),(1501,72544293960492768682025108),(1502,1387155418031357977),(1503,812122821652252239999162458182),(1504,10330793722806957973524),(1505,2531609),(1506,12138412504199987634217),(1507,139104932995304),(1508,8892384591956164354210),(1509,8633945525139679756445),(1510,229251731456020),(1511,3481929),(1512,131957435981998),(1513,2695449),(1514,107900466719729889510457352),(1515,153824413136773489157576177274299103756308),(1516,6936754985170774499476),(1517,6936696433976766767237),(1518,1265547233580154912),(1519,1265562078732263444),(1520,9335174030110768922792),(1521,16711860288),(1522,574472489769213077312093102117),(1523,1071984270167023791),(1524,1603389776219381796),(1525,1153045213423935648),(1526,9445746393866908729503),(1527,9445818456958974943392),(1528,1153045214363574432),(1529,4706034071859358359526735292186756),(1530,9445872513900143747260),(1531,1044962122310688903),(1532,5030631864864154715403134682071206),(1533,8560320698771720708229),(1534,812122821762932697843544236040),(1535,9445872500153832145056),(1536,8449626707038779580580),(1537,812120101089506725772176728081),(1538,67102393539577835217404049),(1539,4746623650774252489188737853563013),(1540,111527244178577625526616072),(1541,8560329696077853819015),(1542,7084198304777511510057),(1543,10367507070271575687200),(1544,6936718953624775065733),(1545,71939277553794800009076881),(1546,1878060425221546020),(1547,6494006103054195196039),(1548,8892375604550803497161),(1549,9335106449725394895010),(1550,1071984270167023814),(1551,1130533264211607716),(1552,9445872506202756776100),(1553,1117015317564457119),(1554,240188780625111979652970348552),(1555,102762421323924269040902169),(1556,812122821762973238486863740936),(1557,1967621539120944879433193013616665),(1558,10367484548974702526484),(1559,227807566732794247322431291400),(1560,70126220933327874010955926),(1561,1040449725516660871),(1562,77380587561783242991714466),(1563,8633945523490613641361),(1564,123314603042287727034376258),(1565,139104060145843),(1566,118211795656861),(1567,138003139313814),(1568,84628054144112147782762501),(1569,8762280754662050493778749854973984),(1570,11806425149670160670752),(1571,1117003217700716560),(1572,15385147560759407583300),(1573,1139531116677685405),(1574,3023129),(1575,7932901679850289528979),(1576,1116998822943662096),(1577,123314344747336099095494722),(1578,72845455265533976401526924),(1579,53199119357155448965939336),(1580,1117010919383703711),(1581,1117018059497611305),(1582,12544222869320035377220),(1583,1080983771162443888),(1584,12986944727089064615968),(1585,7859209291242790887558),(1586,84628054382804577703632915),(1587,29319919527920164816551956),(1588,13577880060690558484528),(1589,633901773527669405504108732564),(1590,1715907196182986784),(1591,140754468438203),(1592,1040453574143320214),(1593,13134644792564009181252),(1594,106390084249003342833516576),(1595,208924121587772),(1596,968387732626989206),(1597,968389382498754719),(1598,8560226109437932347527),(1599,15938423779432348647456),(1600,11806416158963915948064),(1601,12544200349672429264915),(1602,1117010915759415428),(1603,626461136084909589234153734276),(1604,8892375589155761168519),(1605,1387164214124249093),(1606,8892371093253319286929),(1607,118211795386437),(1608,1153060606586691772),(1609,1711436584052072507),(1610,815249400095285269),(1611,1044949476249747589),(1612,70126110207823587592184006),(1613,8781695141208057897161),(1614,3837377668280903565332),(1615,812120101089506725772310945817),(1616,1441220604597854240),(1617,108312969494662),(1618,84628054328766330044620820),(1619,12986944727638819995679),(1620,1026940575633997924),(1621,89464348029139843910148101),(1622,1040449725718405270),(1623,923348437818286213),(1624,10367538570177045364744),(1625,2109588490735310581555671108583432),(1626,118211794739221),(1627,65893578449967793822720146),(1628,968378385436033183),(1629,118210788769887),(1630,118207567093831),(1631,118203875909655),(1632,11806208967541325561887),(1633,122060220735623),(1634,1837530228068040750),(1635,13023797650400015990792),(1636,8523395679379461947524),(1637,14905446628855839596585),(1638,7564011834922329342097),(1639,1085495069049110703),(1640,2109610787560398836092709978243080),(1641,72845455265533977341075596),(1642,53198639737299335484866695),(1643,4058707070318423572511),(1644,614081131044552415654418989201),(1645,131957436063918),(1646,224305607139334),(1647,7140220300586809573380627290947616),(1648,563000535318749216),(1649,257511175503540295367743766536),(1650,1153060609002479789),(1651,1117002665260949529),(1652,1067478469435760772),(1653,11806208974138261053457),(1654,106389051190798420002734111),(1655,1711436585125814325),(1656,1076488417469587590),(1657,122608969900183),(1658,138555311210687),(1659,7859218293494646087828),(1660,20771479603946580280266979521916567577),(1661,9445746397715132653728),(1662,127008023060627),(1663,1139548160853377249),(1664,1153060609606951141),(1665,1932094823381630996),(1666,1035941177416278153),(1667,8892375604549394137252),(1668,77380144830940816776732848),(1669,122060220809369),(1670,111225344855152483302244369),(1671,63778253305456582278062212),(1672,69521167673658758919274630),(1673,102763306844202650837688340),(1674,2292184663456931934276724996833312),(1675,1062977070912282788),(1676,1121526065091354820),(1677,118211795796118),(1678,1121523316177813639),(1679,1121527164602982497),(1680,8560329699926614810820),(1681,125908377288905),(1682,812122821762932697843544301585),(1683,9445818456959444689056),(1684,118211795796103),(1685,4612194980714980483113),(1686,1121520017173127328),(1687,14295908485),(1688,227807566732794247322431307796),(1689,12544222866020157857817),(1690,1153054010859307209),(1691,117111478526085),(1692,9335137992517187010705),(1693,8781695141208057831625),(1694,539803820480350808250998997125),(1695,1013428127551529120),(1696,1387155418501259293),(1697,70126147096801536703266948),(1698,1153060608667033757),(1699,1153060609606557853),(1700,1031442526463664276),(1701,8560329699926145007752),(1702,238048294379540),(1703,1711436584052072493),(1704,77380144848956864352092305),(1705,140754200355017),(1706,68010268423848631332905102),(1707,11806208975237504303121),(1708,140754200436967),(1709,140754200355045),(1710,122060220809351),(1711,99136086640987943949901891),(1712,122060220833927),(1713,8191322758108935348359),(1714,136905372795105),(1715,9335137996365948010660),(1716,574473397570472581674774593668),(1717,968389381894496391),(1718,1153045214564442269),(1719,1715907196317302832),(1720,84628054328761381772509201),(1721,118211795853513),(1722,8191322758109539254407),(1723,117112082505881),(1724,118211795460249),(1725,12987449133546267705432),(1726,106389051217826615440695321),(1727,139104999669869),(1728,138003609215111),(1729,1013428127148531847),(1730,1013431975708008608),(1731,1441187618913247257),(1732,14295400595),(1733,8634089656273022886021),(1734,1139534415481462938),(1735,1153060608667197636),(1736,1153060607123661005),(1737,7674750867053080682629),(1738,8781695141207319584934),(1739,8781690628810659405990),(1740,1013431975908991133),(1741,111225344864159680946511889),(1742,1135039063399170237),(1743,2695489),(1744,111225344864159681416273961),(1745,12986944728738331992096),(1746,62871706577752443885592712),(1747,72845344589573134576918664),(1748,11806353092076257116189),(1749,69521425950599287018160262),(1750,125908511531209),(1751,122060489285782),(1752,17614238560735380151456110419145769004),(1753,1153045214564450385),(1754,1008928925903593630),(1755,218256145440774),(1756,810740302977540228),(1757,9334867750697129189524),(1758,139104932995303),(1759,131957436039345),(1760,37782916796577929780437024),(1761,887308094182588581),(1762,584377824689863841435209760933),(1763,71335183677961894706446504),(1764,139104395526184),(1765,9334917296341484306460),(1767,8634089656273023344775),(1769,77380587633866126736605346),(1770,122060220711065),(1773,13134550210373489336356),(1775,11806208975238779363357),(1776,84628054184646193696636945),(1777,9335097462319832539309),(1778,8781695141208259223753),(1779,1067469673342738564),(1780,106389051208817216156074001),(1781,84628054130599149541924872),(1782,140754467790909),(1783,131957302001805),(1785,105181121517887267174752284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687881,get4 s2687881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x362c00c8015104d 0x18645ff82050e2a 0x25dc3a282450e72 0x260419d88ab0dc6) (w 0x25d44bd89831b92 0x23d4109840912fe 0xf041e883cf130a 0x214444e8d870856)) (q (w 0x1b8e1098409100a 0x25d26e4c3d10e49 0x37362c989731272 0x34bc0a08421104d) (w 0x25c41e788f50af6 0x164c4b985570b2e 0x215c6e6836f12ea 0x1b0c51846e38dc6))) (q (q (w 0x4e40a289d69b9b 0x375e3f288449ba3 0x7940f3804b0ee5 0x376609781b5023e) (w 0x12e0f2804b03cd 0x37cc09082510336 0x1f7c3dc88431bb2 0x18146d184eb096a)) (q (w 0x200c3e1868b0c02 0x37920cdc80b151a 0x1dbc3f347b98cc6 0x14ac19887be8fbf) (w 0x32606481e68663 0x27d4133839f12e5 0x210e55c89f71a3e 0x99c6ecc39f12e9)))) (q (q (q (w 0x210c5038d1f140a 0x1b0410c8769022e 0x210e2ed84090e82 0x283c6eecab913fd) (w 0x8645a681171086 0x4b45a648438812 0x37c61d088e09bcb 0xe844714df39a3e)) (q (w 0x1b743128df31beb 0xaf415f85b10dc2 0x16ec2b584eb0336 0x175430086051b46) (w 0x20144058a51151a 0x1a2c3608427169a 0x210c6f288d50e82 0xaf620482190bb6))) (q (q (w 0x1b764c182670ed1 0x28a4384864f051e 0x5c423f87b9152a 0xe7436e46e1941e) (w 0x37de6f288eb1be7 0x186c14786650c91 0x66c15f85b09bf3 0x368c2dd84eb0a46)) (q (w 0x2a342ea86010c0a 0x2d343b482611016 0x28a46fc8983084e 0x23ac37089ed1bee) (w 0x379446a82bd1466 0x1a2c36082191086 0x66e2ed84090e82 0x16445a6893913fd))))) (q (q (q (q (w 0x28a215ec7b913da 0x283c51982bd1be6 0x23ac6cb8ce6857f 0x28a436e828f057e) (w 0xaf65078a33057a 0x1d04360819b073e 0xafe20482190bb6 0x165c4fb8d4913c9)) (q (w 0x28841d088e30b26 0x1b764bd8a0704ce 0x11fc370c3870c99 0x99c4ba4843995a) (w 0x19b44214939940a 0x1b8e37188ce9087 0x99c470859713c5 0x347c42183a10dc6))) (q (q (w 0x27d42c889e28dc7 0x2a52573cae704ce 0x20443268709070e 0x1b8c573866d08fe) (w 0x1b7468f89391a3e 0xafc5a68769022e 0x1d04360819b057a 0x66e10c85db0812)) (q (w 0x10240cd84f11145 0x6bc0e7419b8432 0xaf6005803b006e 0xafe17882e70df9) (w 0x20c278c7610f09 0x1f9c3db83008dbb 0x1bba180c76f16de 0x5443f46e38a46)))) (q (q (q (w 0x1e1650c8019001e 0x10ea3dbc7730969 0x5dc2c44ae78486 0x7b40e84d498abe) (w 0x1c1c39a41ed839e 0x25cc2ca89709b2f 0x37de2ca89fe9be7 0x186247fc12511fd)) (q (w 0xbd40e84df98496 0x2f543124dfb85ee 0x37f60b8878297ab 0x37fe664848f0b19) (w 0x380616282cd07f5 0x380e148848b0c95 0x3502364c3030d91 0x136c3084e0590ae))) (q (q (w 0x35061e78d409c0f 0x652225c44b0f6d 0xa143274195850a 0x382613382ae8f6f) (w 0x62a6b1c48b1ac5 0x4b40c34e0b8422 0x1a6e34d87be9c1b 0x18d2707c24d0c31)) (q (w 0xb246e1c6371b86 0x110a164c6910d1a 0x110a708c03d0212 0x8fc0c881450272) (w 0x38562ab8d2e9c27 0x385e20482130855 0x38661e183cd0fd1 0x338a70dca930849)))))) (q (q (q (q (q (w 0x20270ec22900fe 0x8a4215408189e2 0x387e2d9872089e3 0x642710c07f055d) (w 0x3da682c58b1a0a 0x1946b54e23815a 0x38961b4842c9ad7 0x28ba713c5bb1725)) (q (w 0x1a3c3488e299022 0x38a67148a189c57 0x1c4c348868f0ea6 0x1a3c3a28e289c5b) (w 0xb22347c7130d22 0xe7c4bf42c9873e 0xe544cd83d10fe2 0x1a3c5208e2d1366))) (q (q (w 0x38ac50c874f1472 0xe54164468f8e26 0xdd2164c68f144a 0x4b4578468f84be) (w 0x28e43338a2e8d23 0x1e8c2164a198592 0x1a3434987349473 0x10b458582ae8d1b)) (q (w 0x1df63be89da8d27 0x1a3616487110d19 0x266a714cd6f018d 0x19845128d2b072a) (w 0x25fc3468a410592 0x28641cd89b3073e 0x1a364068c428593 0x28ba4bfc05f091d)))) (q (q (q (w 0x97c31d42c98592 0x1e01580069337 0x15b2015c2d90fbd 0x21a23efc44f0b66) (w 0x1dbc66549b38eda 0x98c19582ae9433 0x14b6419852c944b 0x156c1b181730eed)) (q (w 0x127426786068eef 0x1d943f648338a36 0x28be19e807700de 0x1bba520cc830f49) (w 0x38b62748e2b8d86 0x1842717c07f0939 0xcdc2124e318a92 0x38d61e587229c67))) (q (q (w 0x16e43034e378f7e 0x101c20187e69c73 0x38f63a68d449c77 0x1bfa5adc14f16b5) (w 0x14643df4e3f8a9a 0x390e3c08d409c83 0x28f2722c13316dd 0x1d2455242c98592)) (q (w 0x1f9442285cc947b 0x211634f87228fcb 0xa22552c3eb1b95 0x372e15582af05fa) (w 0x28da723c079055d 0x67c0fd4e498dce 0xf3413583749c97 0x30d45ba838c84d7))))) (q (q (q (q (w 0x2dd6164874d0876 0x1292422c3d51089 0x1c02726c6690a8e 0x1f8a727c6a70cea) (w 0xa643254db79b6e 0x394e3e58dca9ca3 0xdd2191c3230fc5 0x2dd272ac261079a)) (q (w 0x1b143a049cf939e 0x395e066806696eb 0x396619783250fc5 0x396e2e285b31761) (w 0xdb2191c32d0645 0x10143f1432d8796 0x1f4414444018802 0xf043478c208fa3))) (q (q (w 0x36e2347c6a71562 0x1c0c31a4db9806e 0x397e32f86349cbb 0x397a730c6b504f9) (w 0x29dc4ce8e5f8c36 0xb4a53bc995132e 0xb2453d42d38592 0x2cfe1648b3e94f7)) (q (w 0x2cc25d9c2c91765 0xb245e54b318592 0x306e1648c1a9797 0x3a599c2c91665) (w 0xb2461a400f8592 0x30de1648c36986b 0x6200ac2c90029 0xb2460340198592)))) (q (q (q (w 0x1be616486f8980f 0x5425e4c2c91791 0xb246e941518592 0x373e1648dce9ba7) (w 0x362a276c2c909d9 0xb241794d8b8592 0xb26164869c85e7 0x1bc234ec00f1109)) (q (w 0xc146db4e63866e 0xd2436688869ccb 0x644234887852a 0x14bc6e7800f1ccf) (w 0x544324dcf8a76 0x1252734c00f0032 0x1a72735c4ef09d2 0x209a34ec019002a))) (q (q (w 0x1cd2736c00f0032 0xf443954e6f89b6 0x3c00a8e668e57 0xf0c1e687e69ccf) (w 0x23a4096899c9ce3 0x231c09888d09ce7 0x4b44704e7596d2 0xb4a73cc9951cef)) (q (w 0x7440e580b3033e 0x10143df4e7b967e 0x106c20c82d29cfb 0xbce0ce82f28833) (w 0x39b273fc5431ccd 0x103c1694e6d802a 0x3a0e08388849d03 0x3a020b3c16705e5))))))) (q (q (q (q (q (q (w 0x114422542f38826 0x47409587728897 0x59e00b816688a3 0x2e0e20c8b8305a5) (w 0x9ba740c6c50dd1 0x2f2421d42df85be 0x5e40b989d69d0b 0x3a265e886489d0f)) (q (w 0x3a2e486812711d5 0x265a746cbb70ddd 0x1ec5394e8f8cde 0x1d1439c4a73889e) (w 0x3a4e36686489d23 0x3a5629b854311f5 0x37a274bc1a305a5 0x153430c4de98456))) (q (q (w 0x3a6e2f588fa9d33 0x2a7274ec6cf0dfd 0xb4a54ecb670a46 0x88c54e4e9f8d6a) (w 0x20344414a9d8b7a 0x18dc01e8de69d43 0x1a6434d4de78c72 0x1a6e750842a8d33)) (q (w 0x3a8e47b83f1130d 0x3a9637884eb0dd1 0xcec5eecbdd0311 0x3940c44ea780f6) (w 0x3aa62378b3081cb 0x3a9a755cbcf0935 0x117431e4ea7844a 0xca47404ead8d52)))) (q (q (q (w 0x35366a6883e9d03 0x23ea757c19d13ad 0x8ac5dc4eb18a76 0x3ace36187be9773) (w 0x3ad62e285b30f7d 0x181a4d9c9b30d41 0x100275bc2270a52 0xcec51c4eb996de)) (q (w 0x230c75dc22500f6 0x3afe20d838c9d7b 0x1c02760c5410c31 0x1e8c2134ec38a7a) (w 0x3b1e5af883e9d8b 0x3432764c1a10391 0xf040e84ecb8676 0xd8474982d29d9b))) (q (q (w 0x3b3e20c838d0e16 0x1acc22e8e5d0e69 0x3b4612f8bbc9cbb 0x3b4e3738bb70c09) (w 0x300a5bec44916f9 0x19cc5104ed58a4a 0x89c5c34ed78cce 0x3b661138de0970f)) (q (w 0x2d8e1138b631496 0x372c15787cd1cb1 0x32c665881869db7 0x223a225c43d0895) (w 0x3b7e41f8edd8f02 0x1ce2770c6790e25 0x2cac1694ee38e2a 0x3b9606a82d29657))))) (q (q (q (q (w 0x18e2773c6c50f7d 0x290a730c6351cc2 0x1c02774ca290ca6 0x2f2422e82c90a62) (w 0x1c0c31b86350e2a 0xb263538bf50756 0x2f9a775c63d1451 0x3a243254eed861e)) (q (w 0xe3414a8b2a9ddf 0xb2633a82c89657 0x3a12727c5471c9d 0x544164ef194f6) (w 0xdd2779c019001e 0xeac5e44bc39786 0x2c6622e8b188757 0xb4a595c4191655))) (q (q (w 0x1b1c40f4ef58d5e 0x68405e88fa9def 0x34ea77cc1cb03a2 0xb9c31b4d3b8d96) (w 0x1c5439d4efb9b86 0x1c5c66782d29dfb 0x32444784eff8e06 0x2fd438186350c6e)) (q (w 0x2fd633986a70e86 0x345a780c4190405 0x14cc07b4d178cbe 0x3c1643c86e89e07) (w 0x3fc07b830d06b5 0x1e41128cb29e0f 0x3ace3628eb29e13 0x235c785c8050849)))) (q (q (q (w 0x3a7e38b8e9e9e1b 0x38ea787c6b30e69 0x1b044b24f118ff2 0x8a403f8c249e27) (w 0x3c5e11488209e2b 0x18624b7c4db12dd 0x3a7c39e4f198482 0x1cd274fcb3f0e72)) (q (w 0x1a54731496f92de 0x3c7614a8ebe9e37 0x28e278fc46f1cc1 0x2d7251cc07f043a) (w 0xca47384f2184f2 0x2d665ac8c289e47 0x117429f80b509c9 0x8ac5504f258d66))) (q (q (w 0x3ca610e8ac69e4f 0xdd25edc14517b5 0x16940d74e1b9c36 0x44c2d385629e57) (w 0x169e49e84248227 0xd845968113077d 0xefe33a8eac8227 0x393a498c7491261)) (q (w 0x19a469d4e4f8e92 0x10f621e84569a77 0x29da040c8d50101 0x165453944578e3a) (w 0x1a66344869894e7 0x33e253bce4f1621 0xf747024b118ca6 0x59e09c816699f3)))))) (q (q (q (q (q (w 0x28c2702c7451aa5 0x1c5c77a4e4f8cb2 0x2cfc756c7390e7a 0x89403d818a9deb) (w 0x3cbe383838c9e5b 0x2e0a74dc5e51d35 0x2ab2602c419180a 0x14bc0074aad850a)) (q (w 0x8740c24f318a76 0x3cd60d081fe9e67 0x3cde1118229118d 0x2f7603c822517b9) (w 0x23ca79cc0690951 0xaba479c8cd024e 0x2340c84b5996b2 0x3c0e0698f02811b))) (q (q (w 0x1fa279dc6c5103d 0x11ba79ec3330652 0x345a79fc49f09b2 0xb4a6e2c61b1b8a) (w 0x1ce2637cb3318de 0x195c4ca4f418e06 0x215c4474f4392d2 0x38ec79d87e69e8b)) (q (w 0x3c8c1e183cd1e77 0x19547a28f049e8f 0x3d263a287129e0b 0xa227a5c2131259) (w 0x2d241578047808e 0x1dec3e580469e9b 0x11e1e183cd060a 0x3984178803b19ed)))) (q (q (q (w 0x2c362308b0d0c6a 0x1efa67bc5111e21 0x11dc3104f118642 0x3a3674686048c43) (w 0x1eb26c4c1411b11 0x292c0c24f4f9e8a 0x3d4e3c587e69ea3 0x3d5603f85231849)) (q (w 0x2b8e2368ae30ed5 0x30d27abcf451451 0x306a7acc43b068a 0xa541694f5b81a2) (w 0x109c791842a9ebb 0x7427afce3b1e47 0x80a7b0c0ad029e 0x3d962f58f6381a6))) (q (q (w 0x2d327b3c4fb01f9 0xc2c1694f6987fe 0x149c75587b08617 0x38ea755cf2d00f6) (w 0x110c5444f6b8666 0x3dac2164a89888e 0xf643f34f6b884e 0xaec73843c98792)) (q (w 0x1dbc15dcf5f1ed6 0x3dae2048b4c9ebf 0x20c27b6c1411109 0x5044eb48318282) (w 0x3a267448b789edf 0xf341ba82d70859 0x3dc6368864e85af 0xaba69cc2451a71))))) (q (q (q (q (w 0x642204f73866a 0x11b423384c3002a 0x64222857e9eeb 0x130c00a800f0df2) (w 0x96414a8ef48df3 0x3de671d84f09eef 0x2d823b2c7651ca5 0x38941574e53850a)) (q (w 0x27ac32a89e29c4b 0x216c3024b37966e 0x3df632c8e2e9ef7 0x10b421384031995) (w 0x20343ee8e249eff 0x3e0613087e29c4b 0x23543b0879d0269 0x1e761178e7a826b))) (q (q (w 0x2a8629183371541 0x5273dc0cd01ed 0x15e27c1c4d909fa 0x6426184450882) (w 0x222c2a08015001e 0x1d245558619040a 0x33163f48cc49f0b 0x1cf438b86af1de1)) (q (w 0x11c42bc4ef18e72 0x2c2658483749f0f 0x37127c4c3630719 0x3bc26e2c6a70cbe) (w 0x1ed45c34ef18462 0x230c03d89ec970f 0x3e360058ce89f17 0x3e3e35782e90dfd)))) (q (q (q (w 0x5422281550afd 0x3dd42618019001e 0xbf419f4f918d66 0x2f0e5e1818a9f27) (w 0x3e5e1e78f95824a 0x55258acb150935 0x92c7c24f998032 0x1be40078f989f0b)) (q (w 0x1864102888b0a82 0x3e141f884311556 0x306c5e48e9c9557 0x306c75643e387c6) (w 0x14c629884ac9d3b 0x183a756cd2f1f0d 0x41c0aa4f858a5e 0x3e661c7899e9f0f))) (q (q (w 0x32dc0e74f579eae 0x8741338f96996f 0x3e763828eac9f37 0x2aac39e87390d5a) (w 0x10c621886189557 0x32427cfc73912de 0x3ab42bc8d910862 0x10c65558f9f0e0a)) (q (w 0x1ce467487050af1 0xde40a98aab8e7a 0x230459482ae9f3f 0x25bc6c88f9c9183) (w 0x3dd47c88d8e9653 0x5426184449b1f 0x36245ad87051e1e 0x2d6e7ba8d8f0af2)))))))) (q (q (q (q (q (q (q (w 0x31ba6c7ce4f13c9 0x17c1014c6f99ca 0x146c28884b499cb 0x3bc61f88ef09c9f) (w 0x3e4628d85c10c0d 0x3dca7cec3210855 0x101c7ce4f7380fa 0xfbc1f58dc29f3b)) (q (w 0x1a9c6808ab10e06 0x3e8e1a482d29f43 0x173a552caa51d45 0x1d46204dd79bae) (w 0x20a603a88289883 0x18ec31e861b0d09 0xabc224869504be 0xce403e8c030de2))) (q (q (w 0x1a2c72446858922 0x9422c4c038d12 0x1dca724c49b092a 0x18d2751c1290236) (w 0x153c7d2c4db09b2 0x3ea612486109f4f 0xe327d5c03704f9 0xf3c6ef4fad82f2)) (q (w 0x38c61228e309bbf 0x13da723c3391c8d 0x14c15844f7881e 0x1cea158c0ff01f6) (w 0xa647d64faf89be 0xb441668c6e9f5b 0x1cce3998dc685a3 0x371e3a1874b136d)))) (q (q (q (w 0xaba443c8870f39 0xcdc6148e630c46 0x21f45e788390a46 0x88c1e789d28c47) (w 0x3e7e7cf898a9f63 0x20e44058aad16e1 0x2ab619b87b10f66 0x18527d9c1711529)) (q (w 0x148c6014fb5848a 0x16ec5b64c03946e 0x195c2278c9c96db 0x644004c9d84ce) (w 0x62a7dbc015001e 0x161a7dcc7b51c4a 0xe8451d4fbb8aae 0x4b455c89f89f7b))) (q (q (w 0x3d6c08c4fbf822e 0x183a7adc4150406 0x3f0e29a8fc18e92 0x28ea7e2c15d030d) (w 0x3c127e3c6130e8a 0x26c44cc83371f7e 0xe6c1ca897d1446 0x28ec3a2839f1dc2)) (q (w 0x3f26472868b0d12 0x5743da85950311 0x3eec2c6888313f2 0x1fc19b84f90dd2) (w 0x26c4328897d0c1e 0x1d141cd8713073e 0x3f1c103868b0d12 0x28dc7e489e71476))))) (q (q (q (q (w 0x28247de88e51f86 0x352464b88009f87 0x30727e3ccc308f6 0x19b45164c1d8d96) (w 0x26627e3c52f1f8e 0x22fa7e4cb93072a 0x28dc30882451d4e 0x3a9e2ca860f0e9e)) (q (w 0x191c53986611445 0x14d427e88bf146e 0x17244848ea70a6e 0x5f449484091f92) (w 0x16344fc870902ba 0x28b42428fbb0b0e 0x26c451f8fc713ce 0x23947e18a3b0736))) (q (q (w 0x2002753ca091f7a 0x155c6b08fc39a5e 0x2dec1cf897c9f8f 0x3f2658f8595089e) (w 0x279c7e5c47f1459 0x224423b8fc99f92 0x34b27e6c6890e42 0xf444cc4d2d848e)) (q (w 0x3f244484fcf872a 0x34b44d88fcf18ee 0x11dc7e685c91212 0x84c3c74c77947e) (w 0x28fc3448fcf0812 0x3f261cd89b09a5b 0x5f44948d2d9a5a 0x28b263bcc770b1a)))) (q (q (q (w 0x2564400817f1992 0x1c443074fcd9a92 0x97c31d863909b6 0xe544cc812d06ea) (w 0x33bc1e888970f02 0xe541cd89991362 0x36bc3848fb708d6 0x34b4494817d1536)) (q (w 0x27e463b8a231f9a 0x28fc3448d491f8e 0x28247de88e51476 0x39bc7db4c779d4e) (w 0x16246d787051cdf 0x1c142ae8e6e9f9b 0x165403f8b149cdf 0x161c23b84a313ce))) (q (q (w 0x27e47e6815d1cde 0x3f1c28782070ca2 0x183c309871312fa 0x28ec3a2839f1a92) (w 0x3ef44728ea718ee 0x2f845114c779412 0x227451b8f451cdf 0x207c7df8741066e)) (q (w 0x25f44cc82130812 0xe6c1cf83951362 0x23946968a3b0d16 0x17442f489291476) (w 0x31de5048fbd18ee 0x20060bb817f1001 0x28ea696c33712c9 0x34a47e14ea7872a)))))) (q (q (q (q (q (w 0x28da7dfc5571736 0x3d547e1ca3f17c2 0x327451186891b82 0x26642cb897d025a) (w 0x3f261148fc89f8f 0x3f0a7e3ca3b1f8e 0x8a4713818b155a 0x163c386839b1362)) (q (w 0x17442ed892902fa 0x4b464e8a231f8e 0x25f403f8fbf13f2 0xe7c2cb8a3b1332) (w 0x1a245b64fbf9476 0x32747374b6d825a 0x4b44f3839f12fa 0x25f2737c99913f2))) (q (q (w 0x39bc51b839f1042 0x27e40968b6d147e 0x176c494817d0f06 0x279c2cb89990ba2) (w 0x1d8c51b482188ee 0x165c4be8be100fe 0x28b23b1c477073e 0x15e40a084410916)) (q (w 0x24242ab8ab91a5e 0x29646e085c313f2 0x1a243b18a3f14b3 0x29623b1c59712b2) (w 0x300a4acc9590d12 0x148c3298605176e 0x28fc5168dbd146e 0x20843b18a2312b2)))) (q (q (q (w 0x3efc7e489e70b2e 0x24a23b1ca3b13ce 0x17442ed858d02fa 0x164c09681849043) (w 0x32b4697880092b3 0x141c7db48018aae 0x312c79287b90b1a 0x22fc4948a2302fa)) (q (w 0xcdc5b189651e0a 0x16f46de8909146e 0x4b47138c67147e 0x26c440089f90b26) (w 0x25f44108a2d0736 0x1d8c7e48fcb073e 0x285c75389991476 0x28247de88e518ee))) (q (q (w 0x191a400c6890d16 0x16dc09a48218cda 0x23545b78bb11cb6 0x16de0cb83ae826b) (w 0x22fe50f874f1489 0xe32472c6590dc5 0x8ac302490982e2 0x162c2f7848e9253)) (q (w 0x1954374497d8b12 0x6fc0d449e78d2e 0x1ce40f5810f0766 0x2f1a0d4cd8d1b5e) (w 0x1bb20dfc5510dee 0x3b844b741eb9d42 0x12ec25f81bf0a8e 0x6a20dfc7150e6a))))) (q (q (q (q (w 0x19220d4c6130e2a 0x15340df43b3870e 0x1aec6ad8a06837f 0x1ce439a82f5037e) (w 0x1c5425d81a9141e 0x5843b941a98c1e 0x15ca0dfc4b502be 0x3d4c05446bb971e)) (q (w 0x25be11d86128def 0x6a2032c0650719 0x27e63a681a98bc6 0x282635783ef0e79) (w 0x27e61cd89f9141d 0x283a511cac10315 0x11ec2c34a378736 0x38540aa857a94b3))) (q (q (w 0x8142614ac18aae 0x2b041f882471922 0x5c4a58947159e 0x2e6c2204b6d8e9a) (w 0x10c46b9842102a2 0x1d342ab8acf1c2a 0x2ede1cd8a0f13f2 0x1fc52d82fd055d)) (q (w 0x2edc4ff4be184ce 0x27e41c78b6d0736 0x30841f78faa96db 0x117435984e50e7a) (w 0x3e121f7c74d0a76 0xe6c4ff4bb78bce 0xa1c2f38b5a9807 0xe6c50785571c2a)))) (q (q (q (w 0x2db4601874d13f2 0x37dc4f64b5b871e 0x140c37f4b6d8aca 0x18dc1778dc29807) (w 0x27264e4888e9843 0x1054108839b1259 0x73408481ae98ef 0x3bd45dd82f71b1b)) (q (w 0x1d3471e82471d3e 0x1ad47ab42f79836 0x306c179874d0e7a 0x179c52c4e3d8826) (w 0x62c71e87ac94b3 0x31dc1cd82f71d16 0x103c20a8b5b13f2 0xbde03c841305e6))) (q (q (w 0x18e423b86c117f1 0x149c2248c9f0dd6 0xab44f6828517fa 0x290c47d833905ba) (w 0x3d0455886950d66 0x2ef41e0825f0e7a 0x28a442b807906de 0x20e43a6812d1e8a)) (q (w 0x273a16ec87d179e 0x86c0ae890d07e2 0x1ec40c58187040e 0x1e44fc874d05ba) (w 0xe3c4cf812d05ee 0x2d6c1cb8a370736 0x13fc06c8f2e85bb 0xfc430a82030e72))))))) (q (q (q (q (q (q (w 0x574496890d0bd2 0x61c10382110436 0x4b416e87ad0316 0x2d6c3a6838f133e) (w 0xe6c46182f700f2 0x4b464e40d9946e 0x9343a686188437 0x258c06c89f91d2a)) (q (w 0x10bc1c640d98736 0x574356873d1b2e 0x391c0c182851486 0x3d143d687d50556) (w 0x4b41f78a2904ce 0x230c03c820706ce 0x2edc47d8beb049a 0x2d6c5b6874d13f2))) (q (q (w 0xe6c1cb898301b2 0x3661cd8f99146e 0x11d453b84350e79 0x27b4161847f0c32) (w 0x316c32b8a431466 0xb76328874d1452 0x27b472e8bb711f5 0xb747d08a430cb2)) (q (w 0xb7632889830e9a 0x352417bcc970889 0x14bc23d8a591986 0xb7406c43ef8bce) (w 0x2d6c2b289f911d6 0x36651b839b072e 0xb765428f450d75 0x186c32782591eb9)))) (q (q (q (w 0x104e2f38cfa881f 0x39a422081511c99 0x5400c800f18be 0x3661cc80d8885f) (w 0x123a21ac7090b0d 0x161a23ac4f9002a 0x2b3a375c443088a 0x5400c84c30882)) (q (w 0x273e2a18d8b13f6 0x1cd24fcc5e70c2d 0x16842f94a37987e 0x15ba2d0c58d0b16) (w 0x1ed4095818b004a 0x2d6e4288a8510b6 0x2fae0bf81770881 0x8a419583d50d25))) (q (q (w 0xd74743838c8d27 0x2ff63af873c97f3 0x317e30d86610c8d 0x15ea63bcf750af1) (w 0xca42954cfb8e1a 0x5dc08a452b864e 0x161a71ec55f06c6 0x149c3424e4d8e1a)) (q (w 0x10a619b84288d0b 0x2b1a72ec3cf0335 0x198431c4e6f879e 0x3a9e1e8819a9d43) (w 0x10927a9c5251649 0x8944254f5787a2 0x266e4cd83749ebb 0x26344b48f431c5d))))) (q (q (q (q (w 0x192a7a1c98f171e 0x11fc7c2c25904ba 0x1d3c6ac4f999296 0x3eae1d089629f43) (w 0x3a227dbc337104d 0x3eac4664e898cc2 0x345e3538d16919b 0x18ea2f0c7ef0bc1)) (q (w 0x157426147ef8d66 0x39160908e449f57 0x2b427dec51b0f7d 0x13e42474ad195a6) (w 0x97412b8a809f7f 0x1a6e34d86e29503 0xcdc5ce8d9f0855 0x1e4471d46e38452))) (q (q (w 0x12147d58c869b3f 0x4c00680170c9e 0x1a6a643c25d04b2 0x344324fab9f6e) (w 0x209a7dbc013002e 0x193c33784770dc6 0x4c00680170c92 0x3f0e466825d04b2)) (q (w 0x5c328866f1f55 0x23341148013001a 0x3eac5e88f849f57 0x1b647db8fc30d82) (w 0x24427d5c9630596 0x96412d84091972 0x3442c891187fe 0x3eae7d58013002e)))) (q (q (q (w 0x3400b839b13ad 0x24ee7d5893b0026 0x9644ab866d1ddd 0x1b644eb82cb04ba) (w 0x250c009800d002e 0x36ec49b493b9276 0x96c08b812d11e6 0x322a479c18104ae)) (q (w 0xcdc6594dbb90ae 0x1d743894fab8452 0x96436c8eee9f6f 0x2f527e1c2cb04ba) (w 0x6c4a3844f0b2a 0x96c1e083d706fa 0x3400b884104ae 0x38a4466807f0026))) (q (q (w 0x1a5c69589371222 0x5c1cd8841066e 0x186200dc013001a 0x20342a1842b040e) (w 0x2dec75588231112 0x2334227859511e6 0x3400b8841066e 0x96e49d894f0026)) (q (w 0x222664881c50c31 0x2b3c7cf8b2902aa 0x244412d882f1572 0x6c4b38745190e) (w 0x604420847719e2 0x20b4328839b119a 0x3f0c33788270cda 0x24ec4a78e891056)))))) (q (q (q (q (q (w 0x1b6412c825d0596 0x6e009800d002e 0x1b5466d85e70c1d 0x97432787450596) (w 0xe5449b425b84b2 0x3400b88411a56 0x96c4b3839b0026 0x3f0c33788270036)) (q (w 0x96436c8e891056 0x24ec4a782cb04ba 0x252c009800d002e 0x18640e28aaa8037) (w 0x9664c58b2902aa 0x3400b801b10c9 0x12dc36a401b8026 0xcec112842c84b7))) (q (q (w 0x20be1128de08597 0x23ce0be84150719 0x34009801b13ad 0x5f46024013802e) (w 0x246c2f485868037 0x4c22284430426 0x24ee0b68aca9223 0x21c44a3c1710b15)) (q (w 0x12f422184c11222 0x244600984450972 0x4c22284430b15 0x8a410c887102d6) (w 0x12f426089110f0a 0x2cfa0b5c0130972 0x24466cb873d1e3a 0x193c4168b371ca5)))) (q (q (q (w 0x1b0459a882118be 0x10ac40f880710ca 0x110c22386d9066e 0x19bc544494b8026) (w 0x17444a5882710ca 0x110c48d84090b0e 0x5ae0b58013088a 0x110c0b5817d0b15)) (q (w 0x5ae4eb8013088a 0x21c42228443128d 0x130425e84b902d6 0x4ac3b7416b8026) (w 0xc5436a491b823a 0x38324a3c64b0c8e 0xe6c154494b80fe 0x12e426084bd02d6))) (q (q (w 0x282c0b5c9d70026 0x4c25c84bd0982 0x18ec1768bd89513 0xb9c60042ed9bf6) (w 0x2b2e2f18d5c9557 0x121438785a90031 0x1c0c54b298c36 0x10645fc40078312)) (q (w 0x15347074bd592c6 0x1c0c7d74bd98eaa 0x300642b8d4097f3 0x3112643c0891cf5) (w 0xf5c10e87271606 0x19b423e8c988e4f 0x326628186fc9923 0x262a425c22b1095))))) (q (q (q (q (w 0x2d9415746318c62 0x146c2df86069317 0x33c62428c1c96cb 0x3d26a0c21d1f2d) (w 0x36ba27fc0ff09fe 0xa844254de18bda 0xcdc7ab42a18a4a 0xfc01d857c9c1b)) (q (w 0x141c2c34e0f8aae 0x141c2c64e298c8e 0x32f42ff4e538a06 0x1340c44cbd892a) (w 0x12145c44f5780de 0x3e40f880fe9713 0xdce092837283e3 0x7420b3c22d02cd))) (q (q (w 0x10b21fec1c907fa 0x10c27cbc3d70442 0xad405144318e9a 0x4406d80f9071a) (w 0x380412782e916ee 0x1c5c0e283fb1582 0x1cd439e8d970c32 0x12dc70a8ce90af6)) (q (w 0x2b3c75684e109b2 0x155c21885890bd2 0xe401e81d0856b 0x1cec381863b08de) (w 0x10c62f18dae87f7 0x1d3629a874f0c1d 0x13ca560c61b1d41 0x165c3d74ea18b26)))) (q (q (q (w 0x3e7e2f68f748f5f 0x1b403f84d30879 0x62c0de856f1906 0x1ecc3d3883d1882) (w 0x19ec5e34127824e 0x310610b8d56887b 0x1fe43df8ccb1981 0x181c2ea851b0a22)) (q (w 0x202c42d8c9303e6 0x1eb43d987b514aa 0x353c3504cc18b76 0x14445d887df0e42) (w 0x21ac2dd851b0a46 0x10aa6a7ca55150a 0x216c40681f30802 0x324c6658d4f0c0e))) (q (q (w 0x393a200c5bb14aa 0x100442886070baa 0x1ebc0b0876f0ee6 0x33047508c65026e) (w 0x1f9a200c5bb0452 0x31d2660cf9d0f22 0x11ec0074c758b26 0x44417b415182a2)) (q (w 0x394c71484fd00c2 0x347c30d8b79128e 0x13f464842f788fe 0x20864108947096e) (w 0x32463028a4b0f5d 0x1a726a7c4670b01 0x16326abc5430a6e 0x814307818d09f2))))))))) (q (q (q (q (q (q (q (q (w 0x356c4cb418d8bce 0x34f625d8d3c9c9f 0x36a750c1450321 0x3a3c4b44faf8636) (w 0x3f0e2048b049d1f 0x3f0a7e3c667132d 0x217c4564fc987ae 0x3f363618eb49f97)) (q (w 0x1b8274cc2491d31 0x25a2370c9650d82 0x1b8419b8fcf873e 0x11fc41087090b16) (w 0x267430f89970cda 0x26342b28991087a 0xbdc4cb4fd19342 0x24dc7e889950cf2))) (q (q (w 0x26844c68991087a 0x20827e8c39b130e 0x2a5417b8fd38e12 0x5f44cb866d08fe) (w 0x15944c8843d126e 0x3f4448a89a1131a 0x354e6a9899685ef 0x268417b89930e8a)) (q (w 0x5442c542f7931a 0x155c6b987830bda 0x24dc4c88fd182fa 0x3f564c682f7131e) (w 0x26444c986e11959 0x2684702866d170a 0x265c17b898f131a 0x267419b8fd5122a)))) (q (q (q (w 0x25a44c689a1087a 0xbde1cf839b130e 0x392370c54519a5 0x5d43754b8582ba) (w 0x115a375ccc902f6 0x16f46998c270892 0x1fc2cb89a11d8e 0x87c1cf896905ee)) (q (w 0x23dc0c08e750db2 0x115c3be899c88af 0x165c0c08e750b7a 0xe7c4b482f700fe) (w 0x2c5222bc8f7043e 0x1e0c2c3815d08ee 0x2c8c5924d338aae 0x148c69985d11922))) (q (q (w 0x1fc2cb899d0cb2 0xe7c4b4855705ee 0x240aa4b239322 0x2c8c6de89969d8f) (w 0x115c4c788f7043e 0x3e1c2bd44579342 0x115c0b888d09fab 0x122c4cb4fd79322)) (q (w 0x2ae4697813d110a 0x23442ab8fd70b16 0x26527ebc99108ae 0x34543608d1f153a) (w 0x267432c8523066e 0x2bbc2de89971b7a 0x261c1118fd7131e 0x23dc22b88d10746))))) (q (q (q (q (w 0x25a417b84911342 0x2d9c4ca4457873e 0x3f5e6bc88d0953b 0x2a74591c98f1646) (w 0x21443608a851a3e 0x115c4c886071a2a 0x148c1cf89690cb2 0x32f254ec2f7133a)) (q (w 0x2e3c2918659150e 0x2a145b34a878922 0x2654543881b16cf 0x25a44c886c11a3e) (w 0xba543c2f7073e 0x186c33086eb0e66 0x17fc5c785d11ab6 0x220458f8a8d197a))) (q (q (w 0x263c5438da110f6 0x234448a8d7902da 0x2a7410382290432 0x264424889a1126e) (w 0xbdc291865908ae 0xe7c4b4899d066e 0x15ac7ab8006805f 0x8a4717818b16c2)) (q (w 0x19644c488d100fe 0x1ed44b483370a46 0x21ec58f88830fba 0x115c0d88da10742) (w 0x25a417b85230cb2 0x1c423c4007873e 0x148c32c8bbf1852 0x2a1e1148af28e67)))) (q (q (q (w 0x203442a8c810c09 0x1cca54ec823179e 0x16e45c787e1102a 0x12444cc89890b5a) (w 0x2a1c54e8b23132a 0x1c36086c31a3e 0x148c22b8991005e 0x25a44ce833705ee)) (q (w 0x3f5c5774007873e 0x3bd2017c4910b2e 0x1a399c9370d9a 0x264422b802f1b7a) (w 0x2042003c9a105ee 0x2a9433387331e82 0x261c3a384570362 0x31aa399c9a1000e))) (q (q (w 0x1aec45681170486 0x2a144ce849110be 0x34bc6748d448d77 0x1f863a385570af2) (w 0x2e3c40d8ac90d75 0x12443f0898f1e86 0x115c0d88aa5005e 0x261c3a383a311a2)) (q (w 0x25a44c889a1000e 0x1ccc4ce8523073e 0x261c3a38d5b05ee 0x1e4cb89a1000e) (w 0x18c412c81411f0d 0xbe3a28e15056a 0x84c30985e91229 0x4ac6594259840e)))))) (q (q (q (q (q (w 0xb743d6426984d2 0x9147e542b58316 0x267439e8c6b0d2a 0x22b4122861885bb) (w 0x2c7c7a18d250a1e 0xb741e0842d100e 0x267415a81171cea 0x263c5c78595132a)) (q (w 0x23444b4807f0922 0x261c19b88d104b2 0x194433789690736 0x356c389899d005e) (w 0x1d144cb89911b7a 0x124400389930742 0x355a003c9a105ee 0x91430986190bc6))) (q (q (w 0xad62e4872684b3 0x29cc456825911ee 0x2d4c58942598d2e 0x2a2216ec8f7137a) (w 0x2fac0a0858b0916 0xb742bc8ab91a5e 0x1a0412c898f0aae 0x234449b829d066e)) (q (w 0x261c36c84910742 0x3f3c00389950d2e 0x265a12cce4f0e26 0x9644ce82f79ab2) (w 0x398a1d1c39b04b3 0x296434e4457903a 0x251a35dc557153e 0x11fc336861b07de)))) (q (q (q (w 0x182464b88848e4f 0x2a542c3817f02ee 0x1c9c41087090e26 0x19b4554847f0d76) (w 0x18264c686d9126e 0x34a235dc17d0f05 0x11fc4cb47278916 0x16ec52b85fe8e67)) (q (w 0x34cc63a898e8e8f 0x32443da85d110b6 0x19642cb807f0f5e 0x19cc38947e1800e) (w 0x26345c78b7a902b 0x217e4ca847708fe 0x1f8252bc39b133d 0x16a438d47e18a46))) (q (q (w 0xeaa539c3bb0e1e 0x17fa1a3c3471836 0xd9408a43ab8a32 0x16242d1870e86cb) (w 0x15ec543c1070216 0x397a54ec61b0aae 0x2a967ba8a9f8d52 0x3a0a577cf510c0d)) (q (w 0x10c4565857b1a5e 0x2c8e2ab8b8918ee 0x3eba5a9c17d0b1d 0x1bc5b74bbf8a16) (w 0x8c40ff4c7780ee 0x5f448a4c8182fa 0x1cec3798738997b 0x33a63848c9b0e0a))))) (q (q (q (q (w 0x34ce2ed84090e81 0x355e2f685ef0d39 0x24dc0a885310d39 0xd1e3a583468a63) (w 0x3a0e2ed82150c09 0x186c33183150c95 0x1b4e36986d508fe 0x343a7a1c08b094d)) (q (w 0x394c6094d0f8126 0x36d625b8db49827 0x267a573c35715cd 0x197c6784f51800e) (w 0x3ebe0428e7a99e3 0x125424e804908f1 0x6e117801a88f3 0x3f2e2eb85110bfd))) (q (q (w 0x38fe1ab87551c7d 0x3f5e4c685570841 0x26327ecc3a1133d 0x96652b82591aa6) (w 0x354c4c687e11d1d 0x23441148713133a 0x57452b89871fb2 0x9644c982f70f06)) (q (w 0x181431188548fc3 0x26542cb852300fe 0x19bc6ad898d12d2 0xbdc4ce89970cda) (w 0x264c11487e10ba2 0x2344389865104b2 0x96652b89871fb2 0x1e4c4a680430191)))) (q (q (q (w 0x1f0c43e816b0326 0x1b0c36281cd1e76 0xf1c40188090282 0xb7440f83c107aa) (w 0x25a419b878f1c2e 0x265434b86091332 0x84c20480071646 0x295c4c38fd911a2)) (q (w 0x34bc2bc84e1073e 0x183434e857b122a 0x2e242e885e30bd2 0x96452b875d0aae) (w 0x326003899d0e3a 0x2ae423881070971 0x1e0c2bc85571a5e 0x2c8c24880c91ac2))) (q (q (w 0x26742ab89370c12 0x1c7412c8a570eba 0x3db2064c997000e 0x41c2214193829e) (w 0xb767dd8d610f06 0x1ed40c5807f1f9d 0x261c114860110b6 0x11c217bc59714ae)) (q (w 0x12440bd8b791b6a 0x3f5c619848b1ad6 0x18362ab85791a5e 0x170c65682f71319) (w 0x18340c988f71f0e 0x3f6446885571a5e 0x9643a78993000e 0x174408b80c9132e))))))) (q (q (q (q (q (q (w 0x48c2048cbc85ef 0x5744c689bd0b2e 0x35843c181b30326 0x8a4003811705ee) (w 0x234412c874f1326 0x265c52b89871fb2 0x3262ab857b0192 0x3b1a091c5db1af9)) (q (w 0x38442d541938022 0x3244cf42598af2 0xbde1138d708193 0x2e7a2d5c0cd01f5) (w 0x18361a28c371796 0x2ae2337c46d15c9 0x1e4e2ab8d2f05ba 0x33b23f0c2450c21))) (q (q (w 0x2a14576494d8a22 0xc6436a4b2390a2 0x118c5f58cac9713 0x2c0a28d3c88c7) (w 0x13842374b9f8482 0x2a145d340398072 0xec4174830a997b 0xc2e29f8c8685d3)) (q (w 0x8bc61b84111c95 0xab436087b68823 0x24023dbc3371b42 0x321e4c888dd024a) (w 0x139226bc22309ad 0x3ae2676c4690162 0x2dba69ec15f02c2 0x39426a9c15f02c2)))) (q (q (q (w 0xe545234d718906 0xe0c5c486489afb 0xe1c3ba4e4b8226 0x3ae618c838c9d1f) (w 0x392a763c29517ce 0xec400c848d1832 0x186c325838d0a06 0x156c382801106ba)) (q (w 0x4462b081110abe 0xec635e8d3b0031 0x18e431b84df08de 0x186c08983e706ee) (w 0x156c38282c70016 0x1922089c5610abe 0x186c08983830222 0x6460c848c8223))) (q (q (w 0xe342818bd102ee 0x1c64008864b0c92 0xd74088870f0772 0xec2089c2cd0c36) (w 0x379c31c863709be 0x44c747814306f6 0x1c3c1dd87170e32 0xd7430d82c70222)) (q (w 0x260c15a8a428223 0x27fc48689b711d6 0x4fc0a18d7d0227 0xdf41c783950276) (w 0x18dc34a82f50d56 0xa5416982771bc6 0x5c1ae861b051e 0x1aac5c4413b8222))))) (q (q (q (q (w 0xe34169837b0c6e 0x5c1ae81071d8e 0x192432585030222 0xdf209dc61b0276) (w 0xdde13b863705ea 0x3b1c1ca8177141d 0x44409d837705a6 0x4461ae861b002e)) (q (w 0x95c0098d1712bd 0x11021c1c9670277 0x18e401e8de71ae2 0xd7430d827706ee) (w 0xe5450743778222 0x18e43b584408763 0xeee544884c8773 0x140e13d839513ad))) (q (q (w 0xee630d81110772 0xee61dc839512c5 0x1af22adc48b1ca1 0x18dc00783e70d96) (w 0xf4651846b06fa 0x18e260cc61b0882 0xb4c5878c190a06 0x191c7c2829506ee)) (q (w 0xee4088835d0c96 0x140e30d83b10ab6 0xa5474987310d79 0x2c3c2ae82d30e1e) (w 0x379c235837d001e 0x110c13d86390c6e 0xee4088835d06ee 0x121423f861b0ab6)))) (q (q (q (w 0x35a2088c3b10a06 0x44400682571502 0x156c1dc850308fe 0x257a006c61b0762) (w 0xdec71e41118026 0x197c3308a4286ef 0x15742aa437b801a 0x3c23587ee8763)) (q (w 0x29ac48643b984f6 0x81c10e892d0782 0x20342158e17084a 0x2db403f84991046) (w 0x23ac4c189ed066e 0x140e2248039136e 0xcdc70b8b0b1c41 0x23ac4c189ed125a))) (q (q (w 0x9dc20c8555936e 0xffc281863b04be 0xe3c1c9838d0d66 0xee40b581770032) (w 0x19441ae861b0762 0x44433286610cc6 0x3432084770cbe 0xee61bd84850916)) (q (w 0x26dc4178c950595 0x1f74157825f071e 0x126c411880d0f6a 0x2db47c583390a4e) (w 0xd74475898313da 0x1060a680408a07 0x198c32885031185 0x3423b86650cc2)))))) (q (q (q (q (q (w 0x1c3c0d1871a8a07 0x5dc2af813f0eea 0x2872398c35d0c36 0x260c4f689b70dc6) (w 0x10640d7894911d6 0xc720d7c4bb07fe 0x32e453180ed01e6 0xfcc5d983e5035e)) (q (w 0x11ac0a6804106fa 0x2d4398844304f6 0x198c1ae838f0a06 0x197c08886650cc2) (w 0x34320863f08ee 0x291a020c4bb0916 0x3ce34a80ed8226 0x110c13d846b0c76))) (q (q (w 0x186c1c6838f02ee 0x444332866106ba 0x122c00686410cbe 0x44e1bd83b90082) (w 0x197c332866101e5 0xdec1dc8041001a 0x9ec235863a8083 0x157c67a870e81e7)) (q (w 0x186c02080f302d6 0xee425d848b06ba 0x1061c7811306f6 0x1622079c3371471) (w 0x1e846224113870a 0x26dc5b6807f035f 0x81c475898313da 0x2db4079431d8392)))) (q (q (q (w 0x27b44db890d1d16 0xc74079c8eb1306 0xf04089838d02ba 0x1c3c1be85a90b46) (w 0x18ec2ae8039007a 0xd7430d827b001e 0x190433286610cc6 0xe3c1bd8485001a)) (q (w 0xddc31d41138082 0x5ac237855f1652 0x198c1ae861b0226 0x1041bd848b001a) (w 0xc7609f80ec8227 0xc74221814d01d9 0x1a543198d9d06fa 0xd74020838f0226))) (q (q (w 0x197c08886650cc2 0x27fc1dc848b001a 0x10600686610726 0x34076c661141d) (w 0x62a020c0410227 0x119c2bf431d955a 0x110c0bb88e71652 0x122c2ab8c630cde)) (q (w 0x4441ae80410226 0x2e6c020c00d0cbe 0x5ae0b5884c8227 0x193c1c685071711) (w 0xdde0bf82990b1e 0x5aa1bdc1530cdd 0x155c1bb837b0226 0x3432f835d0c36))))) (q (q (q (q (w 0xfd41be41138082 0xa5475c416b84ee 0x4441ae82d3081e 0xdde020800d0cbe) (w 0x343308113141d 0x1c6c25f86d48227 0xe165c4864e86f7 0xee62af8a731c79)) (q (w 0xfd63278b890719 0xf961f283f306ed 0xee61ae861b0771 0x103e09f814d0775) (w 0x3b600683b901d9 0xeec14c8bd50aa9 0x194412f827b04ee 0xe4c32f8a430cc6))) (q (q (w 0xe3c00686610cca 0xf041f280f284ef 0xd74076827706fa 0x290c08989ff0cc6) (w 0x198433283930cbe 0x1e82076c38f001a 0x25ba1dcce170426 0x230c50e80ad03de)) (q (w 0x3a1c0d782250452 0x3cc3ac83b9125a 0xcdc1ae837d0782 0x27fc5b6865f1486) (w 0x1fc1c789b70226 0x19944c1839311d6 0x34331866113da 0x3d2a079c0ed02ba)))) (q (q (q (w 0x97c13d898b1d0e 0x1944076815d01e6 0x2db432f8a43066e 0xe3c4db811313fe) (w 0x260c1c988eb00fe 0x198c33089ed0cca 0xe431d40ed801a 0x16c37480f70d2a)) (q (w 0x103c360824500aa 0x97c486864f143a 0x230c142850f0a46 0x2d843db8e211626) (w 0x2f3c43e880b0d0a 0x61c3d887b31072 0x290c19b861b02ba 0x260c03f89ff16da))) (q (q (w 0x109202dc11713da 0x1b041ff86e91a26 0x2d84142864f071a 0x2a1441c887d1016) (w 0xd743d687b10f66 0x3ce08b8a43066e 0x12dc07d846f1555 0x2f5436a8cdb0166)) (q (w 0x103c14c80cd0c9e 0x24b44868f1d029a 0x81c109821d1186 0x16c079818b1e5a) (w 0x2db403f80ed022e 0x26dc523839311d6 0x186c4ff898313da 0x197c331865106ba)))))))) (q (q (q (q (q (q (q (w 0x10400686650cc2 0xfea02dc38f0226 0x2f5436a86b5096e 0xfdc1038213125a) (w 0x3b61ae838d0632 0x193a079c07f0639 0x103c13b829901da 0x24b4486835f029a)) (q (w 0x45c0798213043a 0x260c020835d0c36 0x197c52189ed0cca 0x16c507838f136e) (w 0x27fc1c988eb16da 0x3433181130cc2 0x1c3c2af82768083 0xddc1f3871706fa))) (q (q (w 0xd7430d804102d6 0x34330805b141e 0x5f41dc892c8083 0x2db403f804102ba) (w 0xe4c19b88eb141e 0x260c4f68a43136e 0x198432f866313fe 0xe3c089800d0cca)) (q (w 0x1067ba8634801b 0x15f202dc70d0af1 0x27c01888110e12 0x1294255854b0dea) (w 0xcd47cb409f8cd2 0x116c29e84ae81db 0x44e0928dea81e7 0x95c35386750c6d)))) (q (q (q (w 0x4e009895f04ba 0x36c20b5c54d1f69 0x368c30086050b5e 0x6be2188d8a830f) (w 0x1aea0f7c60d01fd 0x8fc5ed425d8bd2 0x9ee11d8f6484ef 0x2b2a18ec65f1839)) (q (w 0x1d1431843778aba 0xf9e2ac838a87cb 0x3a72164c74b0591 0x1d2c77843fb8e96) (w 0x109629b89ce881f 0x252a281c4851c51 0x105464045558b2a 0xbde2cb82f68afb))) (q (q (w 0x3012318c68b1989 0x1d2c1f14633845e 0x18fe30d8e8887c7 0x1832217c4c3085d) (w 0x165c78b44c38486 0x19d619a8f088c1b 0x14aa342c33517b9 0x140468242c18582)) (q (w 0x1a2e2cb8f148a57 0x324235dc5971ea9 0x8ac15046e38b2e 0x1d603a82688543) (w 0x188a134c2c10661 0x4b455b42c18cae 0x23b409689a08663 0xf442b58b388c47))))) (q (q (q (q (w 0x1dd622e8a9e8e63 0x3ce20d2c3630349 0x14d428647a18892 0x1fbe00783ba8f6f) (w 0x186410285431951 0x1b4466d84a4909b 0x239e336881108fa 0x13924a4c51b1c71)) (q (w 0x29d24a5c0bd0d62 0x119431c495f87ba 0x198c545496f8cc6 0x2d4185498b8c36) (w 0x14dc2a18ef28617 0x2f2c05981cc9343 0x1cf24e7c41714f6 0x19cc6b24a6b8e92))) (q (q (w 0x2a2e2f486129503 0x39a254fc54d18a9 0x2fc42124aad8a86 0x28ca212c2450c32) (w 0x281c5f88ab78e8a 0x14dc5564acb848a 0x2ab455b8618955b 0x1f8a556c2451596)) (q (w 0x6746aa4ab798ee 0x14dc2f386109597 0x39a46c888888a6f 0x2b3c3c98ab90bce) (w 0x281c3a281a912ae 0x25ec13389969113 0x2944313839f072a 0x288419d8e17100a)))) (q (q (q (w 0x1a5435686b31462 0x183c23a85868c4f 0x2c2e73485e7176e 0x3a4439e87050c4e) (w 0x7144d7892711c6 0x22f412382330482 0x1c4c32881a9155a 0x169a594c745140e)) (q (w 0x265c19d8b398812 0xfc41fb8a31135e 0x2ffc2a089270782 0x8143098e690bd2) (w 0x22f408b8b290c32 0x281c3a281a9155a 0x7240878950840b 0x43e2f4860b14c6))) (q (q (w 0x1c140878d811b55 0x136c26e853b0e6a 0x43e25b87450352 0x8cc0968f6b124d) (w 0x3c6430c88e3040e 0xfc44d783c10e8a 0x22244fb83f7132e 0xcec0ae83b889bb)) (q (w 0x1634493807b0b2a 0x238c6b689e51462 0x179c5db874d09f2 0x13740878e69031a) (w 0x2ab445e83f1135e 0x27dc50387450352 0x238a087c2051112 0x9044d789270c4e)))))) (q (q (q (q (q (w 0x2c2c5ff82470466 0x43c748873d0e0a 0x1d140d487130ca2 0x28cc5038aad117a) (w 0x6360bf838c821f 0x3cd2102cb3f0e75 0x179430944dd845a 0x1cd633d8d648c4f)) (q (w 0x2e9a444cbeb0b15 0xe7c4c24aad825a 0x2ca632b8e089617 0x3a8222bc4570751) (w 0xe5400340938126 0x2c2c4f7821b176f 0x2f5651583a111da 0x2f6e5228fa11469))) (q (q (w 0x2eda5d2cba51651 0x385c4038b351652 0x9744978bdb066e 0x2f545008b431422) (w 0x2c2c4f7807f1456 0x28e25eac3a111da 0x22c648788b1024a 0x119c2f385e31ccd)) (q (w 0x155c4b385790f26 0x2eda233cbd51422 0x39ea458c5951162 0x17a418b84871cfe) (w 0x211c6c58d98862f 0x352400d80b3062e 0x5f42f484310b1a 0x89410988c5125e)))) (q (q (q (w 0xe844768967040e 0x1c3465c43179686 0x24bc1ff817d1536 0x1ecc4058e170856) (w 0xc5c5a5818b050a 0x1fc45883950c46 0x16545858b43066e 0x23b44f784671402)) (q (w 0x12344a343178742 0xc5e18b8a1088cf 0xc5c52288bf1029 0x129218bc5f517aa) (w 0x373c3848c971112 0x11fc55483ef128e 0x1b6418b89670cda 0x121e5088a3517b6))) (q (q (w 0x376a311c33519c5 0x121c52348158416 0x32f43d64889943e 0x14b24b3c18b1163) (w 0x31a522c5b30b8a 0x33725a1c20b1126 0x1fc5264bb788a2 0x33844c34a4d8b2e)) (q (w 0x1a7c5da4bd594ae 0x263a34fc32b07aa 0x35bc3914bb58192 0x26425edc3c70806) (w 0x31f25eec98f0192 0xe844684bff8906 0x21ec58f83a9180b 0x3d4434b86550de2))))) (q (q (q (q (w 0xbec74b88849833 0x1fa402180ad0166 0xf545b781cb03a2 0x396c25a83c1078e) (w 0x1c8c08b87eb023a 0x295465e885d0fbe 0x266449b8a8514a2 0x3d4434b86551312)) (q (w 0x3ad42b647df8b2a 0x21845a1883d078e 0x28944f383070c4a 0x19543ea887916c2) (w 0x165403f83370d2e 0x2da412287de8c4b 0x23442ca8625197a 0x149c4c988ad0742))) (q (q (w 0x3064291851d0a26 0x26244cc898d171e 0x189619b8f510c3e 0x19545288c731ea1) (w 0x1fae3368d208fbf 0x18943ef84491322 0x18244c847df8a1e 0x2f74312849110c3)) (q (w 0x10d2512c997133e 0x2e8c408847f0ba2 0x28944c982291322 0x214443c89e70d82) (w 0xcdc7a888d10fbe 0x267c5ee86250cda 0x1f7e4cf83a1132e 0x264a4f3c22918e9)))) (q (q (q (w 0xe8446889e710c2 0x1f7c3788881151a 0x267c5ee86250922 0x3d4434b8655066e) (w 0x295c4c34625932e 0x16ec5da46258c4a 0xe8e3a783a28fbf 0x267433c86251329)) (q (w 0x2206234858090c3 0x97c5bc86211581 0x2cd41568e21050a 0xac2310c07f163e) (w 0x18dc77d8c21048a 0x1bbc34a88ad0a1e 0x265419b86e91b36 0xac64b486590c4a))) (q (q (w 0x23dc73a89bd1471 0x234452b8987000e 0x28961a98fa2937b 0x26325a1c2330c31) (w 0xe8e39a89910746 0x1a7413c846b1581 0x2f9c21884851706 0x5f411986eb18be)) (q (w 0xac448a86c10bd2 0x186c403887b1c2e 0x26f44cb86610c42 0x24dc4b483370cb2) (w 0xe8c4ce8a57130e 0x3244c7898d0b2a 0xe7c1d088d11322 0x26543128fce8563))))))) (q (q (q (q (q (w 0xac61d1899d0562 0x26742488609132d 0xac615889910746 0x26342cb8fd911a1) (w 0x264c3ef80068747 0x2ec0f646098562 0x45c48d8043110a 0x13cc48a8d5718ce)) (q (w 0x1ed47ce87e30fce 0xf041e3885b101a 0x37045a8860105ca 0x23dc1d088d10452) (w 0x264c4c4899909ae 0x182452b89870562 0x2e6c2e8839f12d2 0x2ee00380c9131e))) (q (q (w 0x30120f6c6251339 0x3244c780bb0b26 0x393a05dc2b11326 0x265435086d90eba) (w 0x1c52b82b10e3a 0x187c42f89968d3b 0x24546ab84c50d3a 0x1f8c3b684f310d2)) (q (w 0x1ed458f83c71f3a 0x214c5a882e5101a 0x2e8c2c98dc110b6 0x26244cc88d10452) (w 0x295c4c382b11326 0x17441cf89690c12 0x1c064898f0176 0x120404c8e128177)))) (q (q (q (w 0x2ee1d080ba8133 0x117c4ca853103d9 0x15745f58465006a 0x24dc39985870b1a) (w 0x7b605d839f12d2 0x1c7452b82b11f6d 0x2b7c1df469d800e 0x2b044cb46a18a7a)) (q (w 0x1e41dc89148edb 0x22b40ae817d066a 0x12bc298854b1b5e 0x2214350876d0066) (w 0x2ec4b48d491986 0x1a745da859303da 0x264c1cf8a57130e 0xee61d088d10562))) (q (q (w 0x36bc42d815d170d 0x152c0a889e7115a 0x12bc255850f0a7a 0x7b405d8969126e) (w 0x1c34e8bb50b26 0x264c1cf8a57130e 0x7b61d088d10562 0x202c42d8cc11745)) (q (w 0x1eb43d987b507be 0x164c4c489990312 0x2ed430482290d3e 0x264c52b8987000e) (w 0x1ccc2c643df8562 0x7b403483df02ba 0x1c5ea83b9132a 0xe7c05d89690c12))))) (q (q (q (w 0x264c1d088d10452 0x7b652b89870562 0x25a40f6867b10c1 0x19844cb41ed873e) (w 0xe7c4b48625132a 0x11dc5c043b9933a 0x3f1c1dc43df8b1a 0x2e3c0be83de8773)) (q (w 0x100448a8609132a 0x266405d80c9131e 0xe8c4c48a57130e 0x2bcc00382b11326) (w 0xe7c4b481ed131a 0x324c0f98cc087bf 0x214444a8ba31292 0x20fc542883d101a))) (q (q (w 0x3244c782290c12 0xe8c4c489871332 0x2bcc00382b11326 0xe7c4b481ed131a) (w 0x3bc4cb41f394ae 0x18e413c8419071a 0x7cc2b684491a86 0x16242c6870d0e12)) (q (w 0x100448a83df02fa 0xee457980c9131e 0x2ec0f6898d0746 0x24dc304839f12d2) (w 0xac44c989891332 0x264452b8987000e 0xf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227352682521),(3,16711581748),(6,15504023733),(7,119860593524869),(9,139103590490275),(10,119860593524871),(12,119860593524883),(13,67103315863271821324558481),(21,517249969057446105599272303691146228449284),(22,128450877253388956818538501),(23,42041886280969409677222251162068484248),(28,116561655931021),(32,71335183677961896652873934),(35,32038932580277570557501449),(37,86441664369572614550798343),(45,14295793843),(50,896320791397974151),(58,2109620689267213565115740473991173),(64,21761550277852453192908804),(70,5903647236803349586053),(73,7416311779893550694533),(76,532374972757682964120619630737),(79,2865984719296317465459196090040519308830883937),(85,9887945740058838016004),(96,9150553446643297149060),(97,8191075032088661450767),(98,389300641935207681905832873525591345864708),(99,1711436585461653564),(101,33249039131139350811099168),(108,16980385985),(114,2109588500407897874208609993408520),(118,11806479192864413949969),(119,1121523314164293729),(120,39881383643390443131807643919503704200),(121,8892375595753301155976),(129,8781690634858913194150),(135,139103657795741),(136,1966243),(137,84628054238687739957616648),(140,77380144655278989489987729),(145,12986944727638819987481),(147,71281879742734045584267271806346567705),(154,20771337599837721755763337266649415684),(155,84628054382809525573066757),(157,139103724937379),(168,8043748802220925706402),(171,954862087519273109),(173,14295670931),(179,999886538988003475),(181,9445818456959444295825),(195,3925101313739088712783034078501311690052042784),(198,968378385436033159),(201,810733705035423879),(202,1071983720074371111),(205,436884902009806879),(210,986374640124461203),(211,999901932284960910),(212,1153060607929049303),(214,4503234731298638596562915014361230),(215,8302003221998215504005),(217,1040453574143418569),(223,2150158270771006118226982751887364),(239,436900846605934617),(240,1044947826982305928),(241,15385039467768931754009),(244,15643401971191922327581),(245,11843318662559812943920),(247,4219219091382110973621870108180616),(248,67405289081771194986889352),(251,8892371093253386739848),(258,9335178530957926088861),(261,3481957),(269,3726625148993387438105),(296,15089819494550180372486),(297,4612122914324513988628),(298,14020088508101866037301),(300,5071152112486908197570549644435590),(301,131957436031150),(302,123709488275615),(308,152464114477142015958780081212701322723377),(309,11363649248705133256724),(311,10773348923201055662084),(315,846763051877277829),(317,8301967182756440096913),(318,810742502202318980),(319,227807566732794247322431307784),(320,1026915284316102788),(321,1026919682362613892),(323,1117014767808692356),(324,161631296610310),(333,1035923583082487942),(336,240188176162170665285282242577),(340,981897982156210240),(345,235299515310100),(346,309519165960628743625435750425),(349,122113314206249757130006560),(350,65893393982529255817584773),(351,8892402627796626940069),(352,8620303886529794436096299058405384),(353,1117025213370474697),(356,76473450452703651844030626),(357,11806425149670160539665),(359,138555311251631),(360,1153060609002528949),(361,102266259734690),(363,96725429056282854917668884),(364,1711436584655921197),(366,8191322759755786788996),(367,10773348932546904498180),(369,62870636594536924620898437),(372,105016045478050),(374,69219341984059482428383380),(377,106115691282594),(379,10330613570575056158737),(384,1753254225954763819422961832527388271059811970501207703556),(389,61964864567030738534408327),(395,1135044010396156028),(398,1085494519158923462),(401,14610298719827592028177),(406,1387177408666705956),(408,15384980920974782668825),(415,277330607695589446404865884176),(419,9335137994714264248482),(431,968373436358566035),(434,7748474768760792842387),(437,160950945671151468505186172948),(441,11363757328497979400217),(443,123709756727431),(445,9298289548613519884462),(449,127008962273404),(450,72544072590566583067730086),(452,13134550210372281212969),(453,9224371956382669463709),(468,99135643833552435346219033),(469,106389051217826615441088529),(471,1878035133500973082),(472,1139534965237276850),(473,1071984270166999191),(475,1531332181107580948),(477,131951194325124),(479,1085493418036633764),(484,14905446626656480772125),(497,626470506366834265832541364386),(498,9335174029560744943764),(499,9224371956382870790301),(503,8560302678328783478946),(506,594281042661921448489972449430),(509,1139543209829318818),(510,623979814880775734392358338700),(519,9335137974920974426269),(520,477898356109135971996419629198),(521,9445746393866841956512),(524,105014904504479),(528,118211594494087),(530,9445746393863486054484),(532,18777313066952817622252230990908170272),(535,68010121102126211715899504),(536,123709756727446),(538,124809469681862),(540,1126026915805282482),(542,139104932995273),(544,887298196832829572),(545,896305396087570564),(546,950348591616016516),(547,124804368744580),(549,262470492295739760873408970758),(550,1445706063827083332),(552,15089819494548301324294),(554,26598766387497142648471569),(555,18777536198221187769783248232628166681),(556,11953940565911115702276),(561,8523364153085176357026),(563,594281345077933873674881400966),(567,954875284611965060),(568,1026932878649892996),(569,1026937276696404100),(570,8486484173537817460935),(572,812187197062827180696059584580),(579,138555177050236),(582,963883583378350214),(583,1035941177416278150),(602,15053020595190753755202),(604,923326993851793540),(606,932334193106534532),(608,986377388634980484),(609,58337201673478512206553228),(613,1711436583582441549),(616,1711436584052170821),(619,4612122919274195460125),(622,67103463518287554891948182),(625,138554573168781),(630,9335115446478148223133),(632,11806353092076257017881),(633,8052809885671217246535492279984153),(635,1126006022332702874),(639,7637744768020833730696),(640,118211594543254),(641,8560329705974398599375),(655,106389641527145573804253216),(661,569517405582612531626422485140),(662,2271892347914856037619194541916176),(667,1013428127551193233),(682,84627943648308485461057558),(685,1044962122311327879),(689,981902380739747986),(699,240188176162224716727684694036),(702,8191322748760469250202),(719,1860038329325281306),(720,8265109732204750291094),(723,2398355985748044677140),(725,62870636594538024132509831),(728,519970067997303138912428745599190470869036),(731,15384863813639971528733),(746,106389051204313617334009887),(752,262472306053458110236139733022),(774,279803768023161519357078741012),(779,9445746397715132317841),(782,15436906723),(784,69955674170170020067836158170661986329),(785,257511175503508768520681955336),(787,1153045214363123871),(792,4132570614954423861292),(793,67101729398243836627697809),(799,9187559539626887987366),(801,4868332964281059952614886513688712),(802,131404995559591),(823,1031442526463230085),(826,257518126937652015980712460305),(833,9150634525732254580777),(834,26598766387497142648487953),(837,240188780329932567419241570324),(838,6510933288656715076720604962226208),(839,762648444787387580319506276372),(840,1878047777884643353),(841,2535558721303479567159450793091080),(844,309519165997544756919495245870),(845,2292184663456931848695686485114912),(849,13429788193594314162220),(850,307042076661112988414421516332),(860,1135039063399366828),(861,279803768797938268057018507284),(862,1135039063399170220),(863,1135037413527748780),(868,1648379043718479921),(873,8855513641600037798089),(874,131957436039342),(875,131407076245678),(878,178283314408939000453610389508),(880,72845344585069535083765900),(881,240188780329932554224498057238),(885,8523395679379462021252),(891,262466260059102798556430442500),(892,68916815457829984342179988),(909,138555311210682),(915,127008023158919),(917,14020088505352482988085),(919,9482765988851342614706),(920,126035128763687424691183637),(922,136905372737737),(931,37782510954694210551939132),(934,1121528813467713743),(944,1751936540138848260),(945,7933000770583809237017),(946,6003850754157854623380473691291652),(947,68725181423645),(948,2398355985748044578848),(949,8560320698775009263749),(951,1823994134176776196),(952,3318039),(953,1842008532686258180),(954,1085494519158907081),(955,117108659953811),(956,89464237222577360865640473),(957,1769972931565568044),(958,2292152473388800928553180386721800),(959,250090486259217874363265220616),(960,3547445),(961,122060220833942),(962,1008926177124515936),(963,3318025),(965,3318029),(966,3350797),(967,4612172442925433061408),(968,14942340134597927993410),(969,122060220833954),(970,8707800064226833440901),(971,3481873),(972,3514641),(973,76473450358130259229122693),(974,76470978287233507569860753),(975,12986944727089064181789),(976,8560226109437931724809),(977,11843206029682604670984),(978,2435105338364073656324),(979,3514653),(980,3350807),(983,84628386370159656816549910),(985,3514649),(986,3547417),(987,72846562295392469364818062),(988,1071983720276877513),(989,3416349),(991,262470492037476332793191841836),(992,3547421),(993,3383583),(994,3547423),(995,3252517),(998,3252519),(1000,224853215207430),(1001,1711436585461653596),(1003,137454121820307),(1004,1711436585461260333),(1006,3547433),(1008,1013431975908974737),(1009,1783483730447679532),(1010,2515281263158786803703400460992540),(1011,1819512527466643500),(1012,1842030525603495980),(1013,9187518998432739565764),(1015,8855419053362740609158),(1016,4612194980714644938793),(1019,209460522156052),(1020,14942340130748496445506),(1021,14610298741271156064322),(1022,227056533880894),(1024,107),(1030,3547457),(1031,3252549),(1032,9187550532977523703905),(1033,3252585),(1034,15680200892545407459364),(1035,3318087),(1038,3023177),(1039,4058707070319363227680),(1040,5050914272654343878450337178788038),(1042,3318109),(1043,756685010740740136),(1044,84628054238694337497210885),(1045,1026900988382969956),(1046,900800198816596040),(1047,84628054292737532555853841),(1048,7859159740101816459411),(1049,7140220300586809573379527779024904),(1051,250090487439863543224477097992),(1052,3481897),(1054,3514709),(1056,864771401797632064),(1057,9187550532426694041801),(1058,1711436584656052269),(1059,1134987379439861884),(1061,11806353092076122742801),(1062,77379665184063652401127524),(1067,3416373),(1068,117657543164036),(1070,1878051628054650948),(1074,126453636186244),(1078,2271899778577775274351287710793772),(1079,8892375605649039736904),(1080,981897982155882520),(1082,2292169806060655839924442538180616),(1086,3481969),(1087,1008886589873487968),(1088,117111746887813),(1091,626470506182159633121891483793),(1092,16912449632),(1093,9445872508950864896200),(1094,3121449),(1095,1387164214124421140),(1100,34156213156235533949059120),(1101,107598382910851808959569961),(1108,8892371098750474723463),(1112,10367525081371348901908),(1119,9482761497890326970464),(1120,6004187514351650867525729707696164),(1125,1040449724912705683),(1126,1335320),(1130,548888),(1131,1878056573977665577),(1138,111225344864155832655675433),(1139,616566683636709944032788775009),(1144,954875284611965093),(1145,968380034703474847),(1149,136354073264332),(1151,7822122094977765023765),(1156,968378385436033177),(1160,633901773380108949419596161174),(1163,968379483134885918),(1165,14942245541958624911366),(1172,106389051217824415880847377),(1176,9335137996365679403184),(1178,1139543210634780829),(1180,1026938374059368485),(1181,1013428126947205273),(1182,176475643224084),(1183,3136239255646682480669),(1184,1531272257522393141),(1186,12101519024299241398313),(1187,8855482117502896029894),(1188,106389051190801168647921696),(1189,8892267504963593543837),(1190,106389051190797869844267039),(1192,1035946125218201747),(1194,12986944728737324933137),(1196,84628386424209449414762518),(1197,238048294379556),(1198,1441187618040832017),(1199,1387177408263856153),(1200,15385147562958430838861),(1202,495449289687171103),(1203,250090487439953610268752379912),(1207,8523427210626784854149),(1214,69521167673658756234920070),(1215,1035941177416278159),(1221,1040457422434017446),(1229,762642399272778219490095046676),(1232,8302016732800453058632),(1233,4612194975767178092576),(1241,277331515939669825596911108140),(1247,1153054010859307215),(1249,10957874945921974403120),(1250,279807093712985176152765308945),(1252,32644834507255021478117396),(1254,1117009262330716185),(1255,477902587349509127898139934865),(1257,30527775292244086824968224),(1259,136349240836228),(1261,106389641527147772021833753),(1268,864776896871931929),(1276,9445746393866841620625),(1277,981901280825409620),(1284,1153060609002578093),(1285,119861130412236),(1292,2150098845719447346883892655210500),(1297,26598581879519061104295944),(1298,1085469776657268881),(1303,152458630924802334858062705820768063848457),(1307,9445872506201817268374),(1308,1785032804014341057049386668990484),(1310,76473450434678256271859860),(1312,56494056020445599575089881925162156036),(1314,20771459326487225480858085001590751248),(1316,139105000063037),(1317,2892057),(1318,240188780772654411993527296020),(1319,6383316631413488566420),(1320,3416421),(1321,1387155418501259289),(1322,3416445),(1324,1013428127752904905),(1325,89464237222577360865640456),(1326,131401304367238),(1327,1071984270166614182),(1328,106389641527147772022104089),(1329,65892360838755939798630540),(1330,1013428127618302111),(1331,9335137999112780685444),(1332,3383679),(1333,1139543212715417788),(1334,1013428127551529110),(1335,959382182840926341),(1336,292678228357005639524017062347008188293128),(1337,1135031365005623451),(1338,1387141674135953433),(1339,626470506219336877185846263984),(1340,1157564209166024768),(1341,869299742987010207),(1342,227799103071321209012989624332),(1343,176475173322772),(1344,136905372770529),(1345,3449141),(1346,3416405),(1347,8338914727846705537171),(1348,80273342496881),(1349,1153045214094688415),(1350,3514721),(1351,14294753301),(1352,11843246596168339816480),(1353,2629941),(1354,1040449725517078678),(1355,3449173),(1356,3247009800328159985684),(1357,1013428127752511638),(1358,8523427206779434082451),(1359,72846082454832482526281868),(1360,2292152473993263838378639264915488),(1361,999917328266420359),(1362,72846304058987637320040653),(1363,1013428127551512736),(1364,1040455223679312073),(1365,1031448572636569773),(1366,102762421305909870531616793),(1367,1126021967331434643),(1368,1153060609002873020),(1369,62870636653085369849487502),(1370,7933005284632488460420),(1371,2150116177182228783602249391816713),(1372,14430150804),(1373,1153060607526084765),(1374,194071185047614),(1375,1153060609002676412),(1376,1121523316177797284),(1377,2793781),(1378,968389382095757447),(1379,279804976653788186213557207060),(1380,140754468438125),(1381,557140118928181498678174949518),(1382,1139532766213980314),(1383,14430150852),(1384,1391681010844213277),(1385,3121461),(1386,209460992057364),(1387,563000534983155732),(1388,563000534513197076),(1389,169882935853116),(1390,4612100382582011887636),(1392,3449113),(1393,1044961022799683717),(1394,118211795779732),(1395,77380144655278989489971345),(1396,7416311777694326096017),(1397,16711860248),(1398,12544222867670566346781),(1399,240188176162202172338383011860),(1400,229252201357332),(1401,16710533144),(1402,240188176162202172338382995464),(1403,136903425425432),(1404,1121465031054565400),(1405,711652310518341665),(1406,7822320290747717984280),(1407,563000534983155748),(1408,1387164214594281513),(1409,3121473),(1410,4612100385331395133472),(1411,136353871896775),(1412,1337602078234935316),(1413,138555176222760),(1414,626467786025566783977328902312),(1415,1017933926738911410),(1416,2535581005434293326926520235851801),(1417,11806479192864883712025),(1418,2109588500407897883215809248149512),(1419,14295908373),(1420,9335097462319832735945),(1421,62871559003799854209179781),(1422,1441205211434975263),(1423,3449161),(1424,2892105),(1425,13023838213587014688797),(1426,2109610787560398836092710112460808),(1427,9335174030109158318237),(1428,89464237222577361335427080),(1429,5071174386037148789159835049631894),(1430,137454121795771),(1431,13134536684180303421481),(1432,76171182117838041390874820),(1433,1139514621721690274),(1434,3449129),(1435,1080989268317118505),(1436,2398346974700163555348),(1437,37782510945687010961489952),(1438,72845455256526777146785932),(1439,1139514621251829917),(1440,2629913),(1441,1153045213624918173),(1442,11843206029682604687380),(1443,89464348029142593159110694),(1444,89464680070542517336350758),(1445,2292130184724220264900957787332628),(1446,2398355985748044546068),(1447,62871559003799854343397511),(1448,37782510954696409776357408),(1449,999917328870719647),(1450,4612172442924828983328),(1451,3514697),(1452,18777455051247683161416566340153802760),(1453,106691098178264085825789957),(1454,9335097462319832473764),(1455,15975276702193544232968),(1457,279803768798005822050959261713),(1458,106390084249003342296588320),(1459,15385039471619571621961),(1460,810733700538114069),(1461,2109610786955935926285395390889992),(1462,1117002664724045849),(1464,89464679944432381115809817),(1465,217897094246408121622296969236),(1466,1720437186371239983),(1467,105565935476894),(1468,1121523316177813670),(1469,812119194395110487953636663321),(1470,487779810944347081733176893448),(1471,3995892212767469942516154976436232),(1473,549697972062271710891632468118),(1474,3062901368278893432487007674900488),(1476,131957436039359),(1477,123709756727494),(1478,163281033789460),(1480,563000535318700052),(1481,4612100396326712680473),(1482,136904499298368),(1483,812122821172569331841160781832),(1484,1878051628054650900),(1485,14430027923),(1486,99136086609449551411879961),(1487,8301958157964865118341),(1488,12544200349672429494297),(1489,106390084249006641368006681),(1490,30528070408621319537197064),(1491,12544240882069075992596),(1492,475423382946137693177195593753),(1493,812122821762973238486863757380),(1494,26599504284276740992434184),(1495,136353871487108),(1496,14610298737421724516418),(1497,851279847053607069),(1499,25692551678678227757473798),(1500,279807093712985204193801805841),(1501,72544293960492768682025108),(1502,1387155418031357977),(1503,131402243891334),(1504,10330793722806957973524),(1505,217895582757038166813528195080),(1506,12138412504199987634217),(1507,139104932995304),(1508,1085473625552068770),(1509,869298643609600157),(1510,229251731456020),(1511,3481929),(1512,131957435981998),(1513,2695449),(1515,153824413136773489157576177274299103756308),(1516,132506252222609),(1517,563009331411771440),(1519,1265562078732263444),(1520,732891939054826197901163962393),(1521,16711860288),(1522,574472489769213077312093102117),(1523,1071984270167023791),(1524,1603389776219381796),(1525,968382232652865668),(1526,9445746393866908729503),(1527,9445818456958974943392),(1528,1153045214363574432),(1529,4706034071859358359526735292186756),(1530,76473745654667421163258044),(1531,1044962122310688903),(1532,1139535514053419196),(1533,8560320698771720708229),(1534,76473708756679523212722364),(1535,8560329696077853892743),(1536,1878047778220187677),(1537,77380144848943670346965168),(1539,539803519761609985081052635269),(1540,111527244178577625526616072),(1541,8560329696077853819015),(1542,7084198304777511510057),(1543,10367507070271575687200),(1544,6936718953624775065733),(1545,549710364843370507276530139281),(1546,1878060425221546020),(1547,6494006103054195196039),(1549,1139516821281816738),(1551,1130533264211607716),(1552,71335183677961894102368397),(1553,1117015317564457119),(1554,240188780625111979652970348552),(1555,102762421323924269040902169),(1556,812122821762973238486863740936),(1557,1967621539120944879433193013616665),(1558,10367484548974702526484),(1559,227807566732794247322431291400),(1560,70126220933327874010955926),(1561,1040449725516660871),(1562,9445872479810987868322),(1563,869296994543485073),(1564,123314603042287727034376258),(1565,139104060145843),(1566,118211795656861),(1567,138003139313814),(1568,11806208975237504294929),(1569,8762280754662050493778749854973984),(1570,11806425149670160670752),(1571,1117003217700716560),(1572,15385147560759407583300),(1573,1139531116677685405),(1574,3023129),(1575,7932901679850289528979),(1576,1116998822943662096),(1577,123314344747336099095494722),(1579,53199119357155448965939336),(1580,1117010919383703711),(1581,1117018059497611305),(1582,12544222869320035377220),(1584,12986944727089064615968),(1586,84628054382804577703632915),(1587,29319919527920164816551956),(1588,13577880060690558484528),(1589,633901773527669405504108732564),(1590,1715907196182986784),(1591,9445872508948314439842),(1592,1040453574143320214),(1595,14647043593583743614985),(1596,968387732626989206),(1597,968389382498754719),(1599,15938423779432348647456),(1601,12544200349672429264915),(1602,1117010915759415428),(1603,963869286774013973),(1604,8892375589155761168519),(1605,1387164214124249093),(1606,8892371093253319286929),(1607,118211795386437),(1611,1044949476249747589),(1612,72846488539933675336818864),(1613,8781695141208057897161),(1614,3726625148993387438100),(1615,812120101089506725772310945817),(1616,1441220604597854240),(1617,108312969494662),(1618,84628054328766330044620820),(1619,12986944727638819995679),(1620,1026940575633997924),(1621,89464348029139843910148101),(1622,1040449725718405270),(1623,923348437818286213),(1624,2109588490735310581551822616559624),(1625,2109588490735310581555671108583432),(1626,118211794739221),(1627,4422043195277604745055464609431692),(1628,968378385436033183),(1629,118210788769887),(1630,15385039469420346941460),(1631,118203875909655),(1632,435579043897374346502137561992874783219744),(1633,122060220735623),(1635,13023797650400015990792),(1636,8523395679379461947524),(1637,14905446628855839596585),(1638,7564011834922329342097),(1639,1085495069049110703),(1640,2109610787560398836092709978243080),(1641,72845455265533977341075596),(1642,53198639737299335484866695),(1643,4058707070318423572511),(1644,614081131044552415654418989201),(1645,131957436063918),(1647,7140220300586809573380627290947616),(1649,257511175503540295367743766536),(1650,67102725648525156399890567),(1651,1117002665260949529),(1652,626470506219363900433549041852),(1653,11806208974138261053457),(1654,8707822583874506072197),(1655,1711436585125814325),(1656,1085494519158989007),(1657,122608969900183),(1658,138555311210687),(1659,17614238560735380151456110419615670316),(1660,1878069769794920477),(1661,14295654548),(1662,127008023060627),(1663,1139548160853377249),(1664,1153060609606951141),(1665,1932094823381630996),(1667,8892375604549394137252),(1668,77380144830940816776732848),(1669,122060220809369),(1670,111225344855152483302244369),(1671,7785431311701242953865),(1672,69521167673658758919274630),(1674,2292184663456931934276724996833312),(1675,1139543212379906212),(1676,1121526065091354820),(1677,118211795796118),(1678,1121523316177813639),(1679,1121527164602982497),(1681,125908377288905),(1682,812122821762932697843544301585),(1683,9445818456959444689056),(1684,118211795796103),(1685,4612194980714980483113),(1686,4169459609948045778975),(1687,14295908485),(1688,227807566732794247322431307796),(1689,1720435537305149471),(1690,1153054010859307209),(1691,117111478526085),(1692,9335137992517186986129),(1693,1085494518957596873),(1694,2150098845719631791801134525636612),(1695,1013428127551529120),(1696,26598766346961997491544072),(1698,1153060608667033757),(1699,1153060609606557853),(1700,14899929235),(1701,8560329699926145007752),(1702,187470759501844),(1703,125908377247892),(1704,77380144848956864352092305),(1705,14647012049144898576388),(1708,140754200436967),(1709,140754200355045),(1710,122060220809351),(1711,99136086640987943949901891),(1712,122060220833927),(1713,8523395679382683246727),(1714,136905372795105),(1715,9335137996365948010660),(1717,118211594215559),(1718,1153045214564442269),(1720,1044962122311213191),(1721,118211795853513),(1722,8191322758109539254407),(1723,117112082505881),(1724,118211795460249),(1725,12987449133546267705432),(1727,139104999669869),(1729,1013428127148531847),(1730,1013431975708008608),(1731,1441187618913247257),(1732,14295474323),(1734,539798683504857145659517739148),(1735,1080990367828746281),(1737,7674750867053080682629),(1738,8781695141207319584934),(1739,140754468831411),(1740,1013431975908991133),(1741,111225344864159680946511889),(1743,262472608284849956900842233900),(1744,111225344864159681416273961),(1745,12986944728738331992096),(1746,62871706577752443885592712),(1747,72845344589573134576918664),(1748,11806353092076257116189),(1750,125908511531209),(1751,122060489285782),(1753,1153045214564450385),(1754,123160269267102),(1755,3910970977696532979718),(1756,98967322140813),(1757,1878056573507633157),(1758,139104932995303),(1759,131957436039345),(1761,71335183677961894102401192),(1762,76473450461726243993059496),(1763,141304224686144),(1764,1711436584052072501),(1765,89471357805394803795492870),(1766,131956831281231),(1768,1116979029519540358),(1769,9445872513896787853474),(1770,122060220711065),(1771,2515281262251981731506388558430236),(1772,16711860264),(1774,136353871462484),(1775,11806208975238309601309),(1776,120410952949910),(1778,25692072022796618007052313),(1779,70126147164364328548991125),(1780,106389051208817216156344337),(1782,140754467790909),(1783,131957302001805),(1784,136904499298328),(1785,7822320299543273734169),(1786,16711991320),(1787,1117009261793714201),(1788,1153045213625196697),(1789,1067448230181314708),(1790,122060220833945),(1791,549710364806472495737670254724),(1792,864795044384989340),(1793,8560329705974398263431),(1794,1139547610426384585),(1795,1067476821644779680),(1797,84628054139606348796665864),(1798,96718677764131257546350633),(1799,118211795525765),(1800,7342691439533838475398),(1802,14430150789),(1803,1441187618107940889),(1804,15089914069593136472110),(1805,19647332235247981995261972),(1806,2109610781212689651809977171755033),(1807,1711436585126027349),(1808,89464347903039054343864345),(1809,62870046285209169761992837),(1810,8782540869556344792471200375939080),(1811,4612122914324849532953),(1813,13577312602188096856112),(1814,13577312602189103489072),(1815,812120101089506725772176728089),(1816,1013431975439212689),(1817,11806425149670295044137),(1818,1711436585125765173),(1819,517249969098023311461261407400700556984364),(1821,1819512527936544812),(1822,118207835963539),(1823,8892402629996791210129),(1824,17614238560735380151424580822902341649),(1825,1950105372258115613),(1826,14647097636781151133702),(1827,89464680084040120937947153),(1828,54504919585414888494128214616442478662),(1830,122060220711091),(1833,131406069620886),(1834,11363487112520941248532),(1835,59847953106111429574983815),(1836,14610330271413866733609),(1837,119688268305299409180672066),(1838,436884901539864605),(1839,1085497268072390852),(1840,626467786025566774630070681732),(1841,111225344855152482161532969),(1842,3910993502291739598854),(1844,126458468614348),(1845,99135754559057272326660164),(1846,981897982156013608),(1847,279804976653756654418491842580),(1848,14905446628856040955950),(1849,8855247886883912065045),(1850,810733705034899477),(1851,8412399899736201928725),(1852,8412526029114077519893),(1853,62870046294216368882516103),(1854,17614096554156082120668585983861948447),(1856,13577312604388730609711),(1857,12986944725439259861017),(1858,633898145016045481903791554720),(1859,136350113390724),(1861,1116978479696093205),(1862,2292184663456931943283924251574304),(1866,1117016417277452433),(1868,1153054010858741905),(1869,1117016417612955807),(1871,9445872502350774812829),(1873,15089733919008555704326),(1874,13577312604388730724400),(1875,563003284097769503),(1876,5111761501465225093730987721425028),(1877,2292169803339871688447531572953105),(1878,1026937827123364040),(1879,9150301219222755262596),(1880,9150598490336890831049),(1881,279808000481105357465559973932),(1882,2535563671855448907461402672087084),(1883,106389641527147773028409361),(1885,279801047940044865693445947409),(1886,5030394142592329814526847285927956),(1887,801736952080752790),(1888,1153054010859167904),(1889,77380144848956864352297136),(1890,217897094246462164817825398792),(1891,8560329707621182726294),(1892,8080394567646874599564),(1893,111225344855152483302383633),(1894,720662261975318589),(1895,596757225156261413453569450134),(1896,1387199400644091929),(1897,2292184664666116030829683314130976),(1898,812120101421584147895967621137),(1899,136905372803172),(1900,84628386437713650757304337),(1901,6003873049170144345216839091027974),(1902,1950114167545733140),(1903,1535783001827647508),(1904,140754200338633),(1905,140754468692156),(1906,6862963503626974257287),(1907,2292187139941215097370564656316460),(1908,1117024664284897353),(1909,9150648037628500541540),(1910,1044962122512343215),(1911,8855482117502895767718),(1913,981897982156275784),(1914,9445872508947844579485),(1915,28412671639275495575904288),(1916,614080526102013752174391304340),(1917,71335183677961894102442152),(1918,139104060399804),(1919,76473819441645366543745186),(1920,67101729398244386517729422),(1921,62569327476838052316414088),(1922,279807698323486957053413761044),(1923,4868293345967529398097962876371080),(1925,1873533183275270192),(1926,30527775301255134706008105),(1927,1153060609606852813),(1928,17614096554156082120668583234478899241),(1929,1076413641617965087),(1933,111229919670200760267186217),(1934,1040429382202810518),(1935,42041541452770861791971978035911262340),(1936,9335097462319832473733),(1937,1000352269977598010409617891360),(1938,9335083938325132976273),(1939,240188780625111997797261246481),(1940,2292162368747832821461460438949908),(1941,1004404982089474194),(1942,84628054328779523714351121),(1943,138001461330070),(1944,1013429776953188485),(1945,84628054292730935486103572),(1947,702645111263600673),(1950,15089945617330784911409),(1951,954878033323925636),(1952,140754468757692),(1953,7674750867053080682631),(1954,1878056573507805204),(1955,1000289707808124493122297569312),(1956,139104932921569),(1958,402943173855406043667550127828037798273060),(1959,1265567024185417748),(1961,2109610787560398804565860903165960),(1963,84628054328765230532993031),(1964,633901771793504325789705044113),(1965,42540427911501233245253872567243161745),(1966,11806208974137992618001),(1967,53171412006145085557749886066492489732),(1968,7859159740101682143365),(1969,67103020796430335752716433),(1971,67405252188283597323616392),(1972,7046949003121733664788),(1973,2398346974699089813524),(1975,9150544413602230616196),(1976,8523413689382341042342),(1977,89464347903048400192700433),(1978,1031444175731146949),(1979,9445872508951669825693),(1980,1000352269719303060980098236441),(1981,15938423780531860275232),(1982,812122821172600858687819816985),(1983,122113314174702019414401056),(1984,119687567112829833253822501),(1985,1076480171736342663),(1987,6641530511650326749316),(1988,104464745939091),(1989,1117002668414541833),(1990,1067478469435760787),(1991,77380587593335930254500013),(1992,106389051190796770332639261),(1993,277330607695589446404731625488),(1994,217895582757038166813796671496),(1996,127558852616355),(1997,250090486701993780275893706760),(1998,1441187618040913952),(1999,69219231389185426411004063),(2000,136905372786913),(2002,1044961022799651021),(2003,594281345004146902877802709192),(2004,1013431975908941969),(2005,18777455051247682866147057372718333960),(2006,1040435979473903751),(2007,62870046294220767264604295),(2008,30528955906382802373124125),(2009,1040449725517078681),(2012,71946574860354445309009380895604547592),(2013,122060220833990),(2014,17614238560735380225243086713983975468),(2015,1035942826683719814),(2016,1139543211977195728),(2017,4612100385331260686367),(2018,10330856773201271357448),(2020,4612100385329381629981),(2021,12986944727638820380745),(2022,20771479621279251839931340023090495532),(2024,968391031363223711),(2025,5050914272654343878442640530284742),(2026,64383048337723666600222852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf541958c6d1089 0x3263ae8d5a8177 0x1b046d0862110f5 0x196419b85231a3e) (w 0x7ce0598b3c83db 0x9e624285e71ba9 0x62c0c4816108a1 0x319425a8bb118ee)) (q (w 0xac62ea8949129a 0xac2046c1450119 0x1d2c74242b1842a 0xd5c2a58b4e8747) (w 0xf5621a8c9a8773 0x25fa003c007133d 0xfac00343df8a0a 0x100626784d087d7))) (q (q (w 0x8bc10081c319a5 0x11fc1ea443581a2 0x17942f58ca887ab 0x17bc2f68ca889a3) (w 0x2d429eca050a63 0x20ac38c8aae8c13 0x3440668ca905a6 0x2d4059895301a6)) (q (w 0x20aa312c609015a 0x804101819d02f2 0x1824056822f0c4a 0x5e64a980b30832) (w 0x26b2100c25f05f1 0x2812304ce27082a 0x26b47138a131536 0x32a456689cf1456)))) (q (q (q (w 0x34c0ce822f12a6 0x5044fa810d03f2 0x4fc003813911c2 0x1a762a186108c4b) (w 0x732304c609000d 0x284c3048a2b167e 0x27d447086250d3a 0x254c0a08139027e)) (q (w 0x3440ce8179045e 0x313c50241f983f2 0x7e60ce81f906c6 0x289c2c982290851) (w 0x28c2a4854b1426 0x10a628788e112f2 0x1342304c2291849 0x16543048a130a86))) (q (q (w 0x143c214809b13c6 0x26b407a80fb00d2 0x7344e783c105d2 0x50409c89f511c2) (w 0x7f42e881c9022e 0x5e4117895303f2 0x461ff819d0022 0x4204dc4171795)) (q (w 0x17a4502401182e6 0x23847138a1303f3 0x7240a0813913ea 0x2ecc59f80071456) (w 0x5cc0ff81fb01a2 0x6740bc822f12a6 0x41c0e441fd8022 0x26b45e580d103f6))))) (q (q (q (q (w 0x5e4117895303fa 0x6740e68011033a 0x39e2008c179045e 0x10442b880f5010a) (w 0xf4442889ad150a 0x17c43a385ff02f6 0x17d42dd85910a46 0x1744066817912a6)) (q (w 0x278c25d84b706ce 0x1ae2083c22f0616 0x3ebc27281591bf6 0x11cc0838a130a86) (w 0x20ac0bc822f0616 0x1c741b385650022 0x14f2083c53d0db2 0x5e41178faf0a8a))) (q (q (w 0x3ea0fec0111056 0x2a141ab88511af6 0x389c2c98571135a 0x16ec0fe88e11cf2) (w 0x20ac0668179045e 0x7f61b385d10022 0x252c0ac835707f9 0xc2c7d780fb08e6)) (q (w 0x7f450984d10a9a 0x5e41178107144e 0x1594008882b019a 0x642083c71d06ce) (w 0x5ec08b8e79010a 0x26b20feca05045e 0x56411481d107e2 0xc2410242e991c2)))) (q (q (q (w 0x2882184c067187e 0x21407883090916 0x5e44a982e901e3 0x5ec2f78367019a) (w 0x8bc298830b0db2 0x17a450980111056 0x3344a980f08613 0xc2c36c817b0bde)) (q (w 0x3c62f4822f0a62 0x5640e883c106dd 0x181442d878101e2 0x17440bc84db0612) (w 0x278c29185910aca 0x284c11785310616 0x28ac0fe8a050bd2 0x444158367020e))) (q (q (w 0xba40348c2481e3 0x3c47d78e7b11c2 0x17440bc852303fa 0x278c2c883670aca) (w 0x20ac11785310616 0x28142f48a130022 0x1392078c1071456 0x289c0fec5450d5a)) (q (w 0x14c4185847301e2 0x8bc0838a2b140a 0x1594008882b02f2 0x6dc01380aa8023) (w 0x2a94154402785ca 0x3c661983ba8157 0x15ec70a813d0775 0x5bc61941078aae)))))) (q (q (q (q (q (w 0xb965918606836f 0xba60a781410775 0x94a184c14f14dd 0x8440c14253825a) (w 0x10a62ed8c668423 0xe2a239cad106e5 0x5d43c1438b8bca 0x134469b83ba89a3)) (q (w 0x3d0c1dd44d19546 0xeea298c8cb08fe 0x14f604981910116 0x17960ff850903f5) (w 0xeea1c7c38f000d 0x325a2f8c17f02ee 0x23fa304c66908fe 0x2fca312c00716d2))) (q (q (w 0x1292322c2990c8a 0x5fc0bb8beb0886 0x2e6c21881508d3b 0x178c69a469f82ee) (w 0x1ae63348f988d43 0xef42bf8f8d196d 0x73e0e787050b52 0xef63bd87ff0819)) (q (w 0x49e62281271015 0x10b2206c0630405 0x144434541eb83d6 0x8a47ce8cc10f7e) (w 0x1cce1e18a528e33 0x39544a48c610e32 0x1ed442b880b10b6 0x4b40c587ad0f66)))) (q (q (q (w 0x3dfa38cc07f0452 0x11023b6cf9d1ce2 0x186c6b88a1119fa 0x28421c1c3830cc2) (w 0x28046c48ca30ab6 0x165c6a08719121e 0x97c51f89d900fe 0x18dc01f838313de)) (q (w 0x20446ad86f30c6a 0x3400386610c36 0xe84476839f130a 0x1f7e1e88afe8707) (w 0x1ddc651855b11b9 0x16ec2e188db118e 0x1c75388c90fbe 0x186c31b825f001a))) (q (q (w 0x15ec08b8bc28fbf 0x277c2ac859700fe 0x27c44ba84610082 0x106114863704be) (w 0x16242acc5a30e35 0x328c1b1855f0872 0x389c020855b17d6 0x95c01f82c70fbe)) (q (w 0x1bcc31a86371b86 0xf441cf83a11ab6 0x3400386cb0706 0x106330861b1022) (w 0x25d40f6c59703d9 0x198430d8ae284af 0xe0e30d87d70776 0x10420f85f50191))))) (q (q (q (q (w 0x3261d088ec8083 0x240235ec6bd1b85 0x3d449083cf045e 0x3bb418d896503d6) (w 0x2f44473850f0aa6 0x3400384af0956 0x2c6440886c10bea 0x346434a861b0082)) (q (w 0x1bb20f5c6611a96 0xcdc294882f189a 0xcdc11481ea8fbf 0xcc6a5897511ba) (w 0x1984232896f1b72 0x24020f5c00d0c36 0x3ec034822f1a82 0x135435247ff81f2))) (q (q (w 0x14a43ef85d30aee 0xb9c3ff88b716c6 0xb545ae825f1b72 0x141c28581a705a6) (w 0x3c7436a8cdb09ce 0x164c4b2892102e6 0x270419b8229025a 0x187c4ba88dd13e2)) (q (w 0x4ec38e86c10c36 0x33f41b1800d000e 0x7ac73083bb0892 0x35c40208811001a) (w 0x4ee1cf861b0cc2 0x251c0b9c3871ca5 0x186c408864b034f 0x34b448e41eb8cc2)))) (q (q (q (w 0x165c57e42e792e2 0xcdc69989128fbf 0x2154534887d0dda 0x148c3ef8605109e) (w 0x37842e88afb05ce 0x3c1d883811b5e 0x370c34a86b31e3e 0x7ac2428bd1058a)) (q (w 0x198430d88110d82 0x7ae006839f0082 0x25d446e81ed13bd 0x4ee09d839f03d6) (w 0xe7c4f587191301 0x164c006800713a2 0x262c0b986d283d7 0x283447489fd03d6))) (q (q (w 0x186c40888010276 0x277a09dc3a10cc2 0x2c320b9c39f04ae 0x2b8c1dd41eb873e) (w 0xb146e1872d0fae 0x156c2ab85030daa 0x1984006839f0e26 0x5cc50641ed8c36)) (q (w 0xe840f581ed11ba 0x186c408800d0276 0x1046de80410cc2 0xe7c6e28bf48083) (w 0x157c21c413b801a 0x186c2ad8ca306c6 0x1c6c4d481738cc2 0xfc23782c70976))))))) (q (q (q (q (q (q (w 0x1bcc31a86371b86 0x186c33088111ab6 0x4ee1cd813b001a 0x2f8c2ad8a9d1945) (w 0x356c37986350c6e 0xe7c365813b0156 0x104330861b1022 0xe1c2c540ab8736)) (q (w 0x262c23f855d0277 0x2ac3ba82a91352 0x186c408839b0d96 0x2df2055c0410cc2) (w 0x269c4dc8b310b76 0x7ae4da89a50a46 0x19640f58f211e3d 0x7ae4da89a512d6))) (q (q (w 0x1964373881d1739 0x1a544d284770a46 0x1b446e186d3128e 0x26d4360861b058a) (w 0x2f9476d41ed92d6 0x2e747be804f0892 0x1ed43ee8b1f0aaa 0x1fc373888310f6)) (q (w 0x95e2c989b10a46 0x262c1c38e530da9 0x1a541d3825685cf 0x19640038dc305a6) (w 0x96c0f5425792d6 0xb9c4d2807f04ae 0x164c1cf896b03da 0x2044360800d134e)))) (q (q (q (w 0x234c4da81110c36 0x198405589a90742 0x7b436a41eb8082 0x7ac2ab839f0a06) (w 0x344d483a111a6 0x104330861b1022 0x2423340418156 0x2cc4178827d096e)) (q (w 0x198430d8d191582 0x1061cd80408157 0x33bc32c86211121 0x303465941eb866e) (w 0x23e41fe8207048a 0x1c4d3812d0ece 0x1fc003865903d6 0xdd4569872283d7))) (q (q (w 0x27f473983d103db 0x7b212bc007136a 0x27740f6c3d1025a 0x2234710425b934a) (w 0x269c1e883370e46 0x96c0f586590b2a 0x23020f5c007062e 0x225c10387dd1e0e)) (q (w 0xcdc32c872316aa 0x7ac46988d915f2 0x2cc426d803b1b72 0x352c18b82570c36) (w 0xbc413e8e0f0066 0x346434a8ac104be 0x3433083a1000e 0x25ac0f6897283d7))))) (q (q (q (q (w 0x1d7418b81eb119e 0x1c1cd83a11ab6 0x352c707825f0d2a 0x3464178827d0066) (w 0x7ae3308ac1001a 0x22e20f6c7450351 0x196407c82579d56 0x27847d3812d0b2a)) (q (w 0x286c4d588df13e6 0x2f9c18d81ed12ee 0x157459682d31dda 0x186c359800f0e2a) (w 0x1c1cd83a10222 0xcc6a58e0f1b72 0x3468c82f104fa 0x121423b86611582))) (q (q (w 0x69c32341eb83d6 0x198430d81eb0c96 0x2f4416286bc834f 0x2de4242800f0762) (w 0x198430d8381070e 0x11ac1d985f1001a 0x69c330861b0be2 0xec4218875c83d7)) (q (w 0xb9e235800e84b7 0x165432c81f104ad 0x27cc4f085f3025a 0x29e44bb8a1b11be) (w 0x370c163871b0e8a 0x157c26f870f1df6 0x11bc0518f3f1992 0x3dd401c82e70776)))) (q (q (q (w 0x4446ad837f04b6 0x1c1cd83a10ab6 0x326c0f581a7001a 0x191c24284770c92) (w 0x30fa12bc61b0cc2 0x370c0b982c517a2 0x34330861b0c6e 0x248c1098cd684b7)) (q (w 0x1e146d78de10ba2 0x286c4d588df066e 0xb145e8431792ee 0xc5c3a286bd128e) (w 0x356c729825b09be 0x69c0f582570d82 0x34330861b0742 0x24020d3c0410736))) (q (q (w 0x25d44f888dd056a 0x3ec12289a9141a 0x158c0058ea90c8a 0x12fc28583830e1e) (w 0x336c1bd8d1d06fe 0xbac5e8863f0daa 0x138c35e82c5058e 0xe8430d8745090e)) (q (w 0x1a546ad800d0cc2 0xcdc49f41eb89be 0x28344ba89f11202 0x3ec10382451352) (w 0x142c1c18ea90c8a 0x336c1bd8d1d096e 0xb1c5e8863f0daa 0x370c610803f058a)))))) (q (q (q (q (q (w 0x1d140f58efb0c6e 0xe846ad861b1406 0x34003839b0cc2 0x136c25780aa83d7) (w 0xcc330861b1662 0x3468c82f104fa 0x1d1450140ab9582 0x1c6c1c189f084af)) (q (w 0x1af43ea82c70d22 0x277c25b84bf16e2 0x34003861b091a 0xcdc33083a111ba) (w 0x386a12dca0d12ea 0x1a54204863704be 0x81c1198b551242 0x168c08a861102ae))) (q (q (w 0x4b42b084390b52 0x127c4f88a0b0886 0x118422e846508fa 0x23741e8833704b6) (w 0x186c4d48a0d12ea 0x1c33083a10222 0x280c24380ab001a 0xa1414c838706fe)) (q (w 0x2ac0f586490c8e 0x198430d8d5b04ae 0x121c50f40ab8736 0x1040d380aa82af) (w 0x2fac2ac8cc88157 0x18d431b803f02e6 0x186c33082c70d56 0xd84587878482e7)))) (q (q (q (w 0x5cc6e182d30d52 0x1984667800d19e2 0x3e844a78dbd0c36 0x1040558fa11406) (w 0x2af43004041873e 0x5ce5a284f08157 0x2a220d3c65310e9 0x30a20f5cf611062)) (q (w 0x114c0948dbb1036 0xaea12bc65300ee 0x32f4402425b8f22 0x148c2bb85b904b6) (w 0x2142175c229089e 0x148c1758605197a 0x270c72342eb8452 0x99c60a43178672))) (q (q (w 0x34dc6c48a8886f7 0xe062a1861886ff 0x8ac76a8e251045 0x1fdc3e9438380fa) (w 0xec632a8456874f 0x234a1d9c17b1865 0x233a21cc3a10736 0x1c21c8d2b0742)) (q (w 0x31a22bc39f072a 0x2254391445d95aa 0x115c6f84461907a 0x11845d344578082) (w 0x952230c6970b2a 0x9561e8812d15aa 0x25d412e8d871225 0x34ac1e88897101a))))) (q (q (q (q (w 0x2ffa233c3d1018e 0x119c4b9446b8a92 0x281212acd2b04aa 0x119e1bf84831a52) (w 0x281223ec25d1409 0x2b840c1815d1866 0x24941098c45100e 0x15ec544811708fa)) (q (w 0x278c03f8d891a5e 0x2812233c3d108ce 0x2a22233c4670aae 0x11fc5ff8c971736) (w 0x249223ec66d0a92 0x17c466480111672 0x6bc30840118222 0x31120d7c5e902fa))) (q (q (w 0x6bc49282130f46 0x278c03f85950022 0xf441228a0508fa 0x119c4fa812d066e) (w 0x11fc7e98a948023 0x278c50281af8cda 0x60c0c5815d0b2a 0x1e4165880715c2)) (q (w 0x22ea246c9f5044a 0x4b41e8848d0022 0x9544bc846713ea 0x269212acb950023) (w 0x11f44d444678736 0x391c233839b115e 0x99c10d8f450faa 0x25aa233c12d0caa)))) (q (q (q (w 0x44233847d8736 0x115c020839f04aa 0x2694336846a88cf 0x2a240218edb00fe) (w 0x1f5472388af1ec2 0x1fc41e083cb06f6 0x95413386550d2e 0x119c4d38d891362)) (q (w 0x1041cf84570022 0x3d14547889a86f7 0x22bc72387d514a2 0x444d3837b048a) (w 0x99c32a84670d2e 0x1041cf845704aa 0x104008847d0736 0x1a008c457073e))) (q (q (w 0x460088255872a 0x23d409283dd08b9 0x24f4589437b92f2 0x34ac47c445d866e) (w 0x49422e4467920a 0x1fc44d6445d87ba 0xe6c23383dd08ba 0x115c1cf804106f6)) (q (w 0x461ca80070022 0x230412289a10c31 0x277c7a281ed0faa 0x99c3a289a511fa) (w 0x269c19b8ba486f7 0xdee1bd807f0436 0x1db418b878b004d 0x89429382cb01d2)))))))) (q (q (q (q (q (q (q (w 0x20e445a87991012 0x1fc59484250fb6 0x269c4ee89f1066e 0x99c1bd812d0c4a) (w 0xe84003874501b2 0x22ea013ce05166e 0x62c4178207109a 0xdee2f48d6c81d3)) (q (w 0x1ecc4058e17124a 0x1fc2ca81ed01d2 0x278c502812d066e 0x9c4fa8905135a) (w 0x1c3a28e0501b2 0x18642a18e6c804f 0x3cb4455824513f2 0x7b422783310f5a))) (q (q (w 0x25d46f98971025a 0x25e447a897312d6 0x1d1470280d9004e 0x150c4384027800e) (w 0x3a612289f90c32 0x294446b8ded0c55 0x113c07488c10faa 0x231c0f68b3704ce)) (q (w 0x238446988d915ee 0x200401388dd119e 0xe841cf8041000e 0x121c3a28e0501b2) (w 0x277a013c3950022 0x281446e89f10436 0x3ca44d240e992ea 0x165451c44258436)))) (q (q (q (w 0x10944d689e3066e 0x27d479489a6884b 0x8ec5454425884a 0x20144558d871226) (w 0x37cc4b886911d76 0x1894212897312d6 0x2322212c0070362 0x2b1c103820d1516)) (q (w 0x23844698af71cea 0x1c0d88425119e 0x269c10d89a4884b 0x10e44b58457935a) (w 0x1c0748425079e 0xe7c0208027072a 0x1d1470280d90742 0xba013c011090e))) (q (q (w 0xbe1ca8e050742 0x3d1419b87d51c41 0x281446e893913be 0x1c017897517c6) (w 0xf941ca8651022e 0xe8470280271e92 0xe7c0208011090e 0x86c01789fc8023)) (q (w 0x381447489eb141a 0x9e0038a270742 0x27ac10d83a111d1 0xbe4c08a27000e) (w 0x14ec54a8c970d39 0xfbc410842f0e12 0x19b4506847f1552 0xbe08889fd005e))))) (q (q (q (q (w 0x4445068463159d 0xfbe2ab8a0c87cb 0x3ec07f80cd0145 0x11c411d84d909c2) (w 0x361c2bc8d2f1256 0xc7c460880507a2 0x99c47487d51c42 0x260459b89eb144e)) (q (w 0xe841f7839b136a 0x9c243802f07ca 0xf4446b80071302 0x9c243839b136a) (w 0xe544c08a27000e 0x461cf80410022 0x3c2013c8150fe5 0x3c6697802f8be2))) (q (q (w 0x102406543e59b12 0x1934495850f0d82 0xe1c0be8c970ba2 0x1c242c5802f0b0e) (w 0x19b423f8b9b1042 0x86c2c989eb141a 0x8a40038a2713fa 0xe6c4da83a111d2)) (q (w 0x5047cd890a87df 0x27ac2bd859700fe 0x38542f8802f152a 0x10964da8a270aae) (w 0x283222ec7091ae1 0xe6c47483ef084a 0x26041ca80070742 0x441cf80411436)))) (q (q (q (w 0x28446958a0487df 0xf043828d7e884b 0x220c622857f0de2 0x389408b88090892) (w 0x1fc7d582c116b2 0x3a450285230b2e 0x8a421289df1272 0xe7c5f18007066e)) (q (w 0x2cdc1ca83a107de 0x25d41d088dd0082 0x11742bd40e9873e 0xe8464389f106fe) (w 0x1c09681170cda 0x3d144024425872a 0x20e47328b4888bb 0x117421583710fe6))) (q (q (w 0xf341e18801066e 0x3eac0368229158e 0x3b7442d445d8caa 0x1cec34a8f0488cf) (w 0x35c432687030d82 0x27c41bf82990906 0xf3c480845d0b26 0x34ac5638a110782)) (q (w 0x8a42128939140a 0xfbc1cf8041066e 0x3a43368395000e 0xe8446e8be31bb2) (w 0x2d2402382ae81d3 0x20143ea8c450856 0x11e19b865504ce 0x4841bfcab915ed)))))) (q (q (q (q (q (w 0x4cc1bf4425822e 0x389463f437f822e 0x352c3f580690a1e 0x113c2b588d90cda) (w 0x11245728af70ad2 0x11fc410445d822e 0x1c45ac446b8cda 0x195423588d915fa)) (q (w 0xcdc1338ab911c2 0x1174314447d91c2 0x3a4400804714a2 0x19541ca800704ce) (w 0x10e419b804111c2 0xe7c1d088cf07de 0x113c23588d888bb 0x23842248ae515ee))) (q (q (w 0xc1c4728080890f 0x21e45a482af0512 0x18a44318a510fba 0x121c23e876f0f9e) (w 0xcdc32a826711aa 0x23841bf8425022e 0xe7c46783ef0082 0xe841ca800701d2)) (q (w 0x20621c845d0456 0x2043858f1d0f39 0x238469588ed0222 0x1c46783ef0082) (w 0x8ac4528f37022e 0xe8422e8afb02fa 0xe7c1ca80e90872 0xa2664e88d88103)))) (q (q (q (w 0xdfe4708af708d6 0x109679b8e6f118d 0x23221f2c55707c9 0xe1c0be864d1e26) (w 0x1c24336847f152a 0xf9457b837f0512 0x10e419b8081084a 0xe7c02088cf11c2)) (q (w 0xe5400383a107de 0x3d14023408181d2 0x20041ca80070513 0xdfe040822907de) (w 0x271c235871913c5 0x2492212c9f50b26 0x5740be8b730812 0x1c6438489e3152a))) (q (q (w 0x271c4fa8593084a 0x1c020833706fe 0xfbc0748801072a 0x3a0a1bfc0810452) (w 0x244c3da850f10b6 0x17c40be8959192e 0x19b423f8a9502ba 0x25b411482eb12e2)) (q (w 0x25c2212c7090b26 0x164c212846b05d6 0xdfc4b6897912e6 0x1c1f7839f0082) (w 0x2040748801072a 0x143c607895885d7 0x245c2e88c97042a 0x2a542c3802f02ba))))) (q (q (q (q (w 0x11fc5cd846b0e12 0x86c2c989a50cda 0x1044b589ad134e 0xe54003839b073e) (w 0x154a1bfc08101d2 0x5f404884fb1b6a 0x1fac5cd8587088e 0x11fc2108a951a96)) (q (w 0x13c2212c7090cda 0x38941608c431012 0x8a4291859700fe 0x1092160c655066e) (w 0xb044ee846b17d2 0x4b44fa865504ce 0x25cc4fa804714a2 0xe7c02082eb025a))) (q (q (w 0x20041ca80070022 0xdfc11483ef01d2 0x11dc30642eb8102 0x5f47e8858b13c6) (w 0xf3c5638e5d124a 0xdfe1148557000e 0x1041bf82891209 0xe5400383ef0222)) (q (w 0x8a407482eb1002 0xb0447e42898102 0x494572890508c6 0x4440208289022e) (w 0x3a41ca800707de 0x209a144c2eb0102 0x2d3469783ff1f12 0x5f42c58c3301de)))) (q (q (q (w 0xf3c0928e5d1226 0x1c1cf828911ea 0xf944f48557072a 0xe6c04080e905d6) (w 0x174435d89a48513 0x17c2160c783195a 0x23e409282c11a5e 0xfbc1cf828912d6)) (q (w 0x27a42ab8395000e 0xe6c07482eb07ca 0x2a4458e40818102 0x1a074c2190bb6) (w 0x397447e4289800a 0xf0c2018f0c8583 0xf3c0928f2885d7 0xcdc4e9800686ff))) (q (q (w 0x86c0d789e0888f 0x248c1f2817d13e6 0x284c10e82131206 0x26ac00388df12ee) (w 0xe841ca8a030736 0x10945288be8835f 0x19b423f8821008e 0xf944f9821b13c2)) (q (w 0x6bc22383cf1206 0x1c4d582671406 0xe841ca839b11be 0x284c50b89770caa) (w 0xe7c00883ef0102 0x325c43f40118082 0x3d7445c8c890a96 0xf441ba8857100a))))))) (q (q (q (q (q (q (w 0x10f423f81571736 0x199c10d812d13c2 0xe8446f408184ce 0xc405140818102) (w 0x2de05b854503e2 0x1e0c61987850af6 0x5f46f08c8d1d9e 0x22e4491831f050a)) (q (w 0x3d746c38e210556 0x1fc46b88050faa 0x99c4a784910cae 0xe8446f8557053a) (w 0x1b6438988bf07a2 0x284c04089f3178e 0x6be00886670082 0x118c42186f50fd5))) (q (q (w 0x27cc38981af13c2 0x253c00886670102 0xdd2040c0411426 0x6be0968f5d1526) (w 0x26aa040c0811405 0x25da040c0810736 0x20612a8081073e 0x2cba0f8c45711a5)) (q (w 0x7a613381e90416 0xfbe20482131699 0x2060408fa10021 0x2932212cd590021) (w 0x20cc3c844478bb6 0x1a4c3b68f9d030e 0x4ea22bc07f0452 0x20da077c08101de)))) (q (q (q (w 0x1fd4447413b8452 0x216c196845688bb 0x1ed442b8bcf1016 0x195c3d687b10f66) (w 0x296c7ab876488d7 0x193223ec07f0cae 0x15ea243c6cb090a 0x123669788410282)) (q (w 0x23e44f483dd1f29 0x12343938be2893f 0x127c0c0849103e2 0x1c02089ad04ce) (w 0x26e42cb807f072a 0x4421287510e86 0x155c5f1448d8102 0x1d441ca800703e2))) (q (q (w 0x6042488011084a 0x25aa0f8c48d0082 0x10943a881f1073e 0x117c3f541f18022) (w 0xaa437a8841091b 0x1574408855b1a76 0x1d4404086670e12 0x11fc5cd8011084a)) (q (w 0x1bd4077864c8553 0xaa42108841192e 0x1d44333847f1736 0x26944d48011084a) (w 0x44212875103e2 0x7c41d088d283e3 0x7c600884250ea2 0xdb2154ce270511))))) (q (q (q (q (w 0xf44013c267004e 0x127e1ca8657000e 0x127c46783951751 0x7c400884250ea2) (w 0x238224fc0810b76 0x127c271c9790552 0x2040f883a1073e 0xaa44b8449f8082)) (q (w 0xe841cf849f11b2 0xaa60f880810082 0x22cc41686f519d9 0xe347ae836314be) (w 0x2d3442b83ff100a 0x15ec358811706ea 0x5f47678de11de6 0x3a9c1e88267123a))) (q (q (w 0x1c9c003897110de 0x155c1ca839f01de 0x277c4a189dd0452 0x199c02088d913c6) (w 0x7c421280810022 0x251423e449f8552 0x99c3d687d51036 0x2a3440484568a07)) (q (w 0x11f43ed883916ae 0x2944196838908d6 0x46c094850310ae 0x8a432b82671786) (w 0xe261e8807f0b2e 0x1a2c5a685af19ed 0xb54262811716a2 0x3b3c654857b0ba2)))) (q (q (q (w 0x3bc6f085010b12 0x27d4492855702fa 0xf441c489c712a6 0x10400280071d4e) (w 0xaa440080110cce 0x2042cb81f10452 0x1ddc0a7844288af 0x15ec2e884d711ea)) (q (w 0x244c0be87830b16 0xe5439380071d4e 0x115c49989730aae 0xaa40f880810b2e) (w 0x22941a980b68887 0x212c3c188710af6 0x20140be8de11d9e 0x121c75388d71192))) (q (q (w 0x155c57c80ef15e6 0x23844678af70e4e 0x199c0208443119a 0xaa40f880110102) (w 0xe2414440b7893e 0x2dc50288dd12ea 0x20040f880810082 0x2de1cf83a1093e)) (q (w 0x34bc2bd8141108d 0x243c50085570e4e 0x1fc0038f9b0436 0x165c0208a2b000a) (w 0x27bc50883a111da 0x20400884250e86 0x10943a180b71616 0x2baa002c1f10022)))))) (q (q (q (q (q (w 0x2de50889f11c4e 0x233c44b826712b5 0x16ec71384e30e4a 0xe84040804107a2) (w 0x152c46240ef83e2 0x4ec034807903ee 0x28ac06489850b26 0x1d0c040804101de)) (q (w 0x141cf8011084a 0x3260f88395000e 0x27ec37a848d0889 0x1c242f788110ab6) (w 0x5f454a8de10b1a 0x3245008ea7123e 0x2dc23f86b91736 0x10943a180810cce))) (q (q (w 0x1c00281f10022 0x118c04f40b7872a 0x20423f87270d72 0x441cf83a1084a) (w 0x22dc19a8f0c813f 0x3eb41ff84831912 0x34dc42c8d710e16 0x248423989010eee)) (q (w 0x25d449c8ea707a2 0x1045088a0515d6 0x7c421287430102 0x199c1cf8395000e) (w 0x1405b809f0022 0x4634e8a94800b 0x1182020c4cb0f7d 0x1afa040c12d07a2)))) (q (q (q (w 0x214222409f85ea 0x3a05bc191011a 0xcec793400f9102 0x19347c184ac8193) (w 0x53c54440ef8956 0x38da09dcab91b12 0xf3475941f18fb2 0x33240b783ba8553)) (q (w 0xe240b48cc88713 0xe560b68c788713 0x302a11ac2351f5d 0x3cc464b442597ee) (w 0x15403080ee8887 0x5600a87ee80c3 0x52077c5d11f75 0x9141c040158032))) (q (q (w 0x2fc44fc80148033 0x1f821c0c2450032 0x1b0c06544458a86 0x164c2cb89dc88af) (w 0x11ae361869888c3 0x1a6a239c80d09e1 0x32a17ec2fd060e 0x120e288847d8d8e)) (q (w 0x2d32246c07f0efd 0x14ec00a449f8786 0x3b645258eb6895b 0xc5e28783168997) (w 0x28c226bc00513c9 0x7e449244e3800a 0x140e00288e283f3 0x15262af81750b11))))) (q (q (q (q (w 0x17241ee8adb12bd 0x156600289ae8aa7 0x28522b0c0051441 0x17bc6094563800a) (w 0x9642bd456982a2 0x144bd42598e2a 0x168e7ba8ace8aef 0x16a612183571b49)) (q (w 0x188605a8c1703d5 0x36521cac47b0729 0x15dc4c1447b8cd2 0x189655484428aef) (w 0x2acc07a80591f7d 0x1be207ac3df0166 0x2b9433784691d92 0x1a314c22f015a))) (q (q (w 0x179c3a6462b987a 0x19162a08fc08c7f 0x2202329c0b70a55 0x1d2c50441498292) (w 0x87409282d68cc3 0x2d46698b3e8ccf 0x100428e849c8cdb 0xfce1f980068803)) (q (w 0x1a0a5c14b000d 0xd9c0aa437d86fa 0x5661b3815882ab 0x1a0a6c14d000d) (w 0x50c003413f827e 0xde61bc80068287 0x1a0a9c153000d 0xe4c00343918722)))) (q (q (q (w 0xd761ae80068727 0x9f21d2c3670749 0xd9c141427d86ce 0xfde1fb80068507) (w 0x1a28ecbb3000d 0xd7c00346939666 0x1a66593800686bf 0x1a0adc15b000d)) (q (w 0xd9c700469b9576 0x1ae651e80068d3b 0x1a35ec3671ce9 0x31bc00342d185a2) (w 0x1bce1b387628d7f 0xff237ac3671f0d 0xd9c7ea43fd86ce 0x64e1b381928df3))) (q (q (w 0x15ca003c00d000d 0x144fb400d804a 0x126a1b3c9ff004b 0xdd20cac2ad032a) (w 0x1ec08942ad84c2 0x1c3e0028a068227 0x311238cc80d04b5 0x14bc256471b927a)) (q (w 0x14be123890c895b 0x104c5f88eb10c31 0x27b45b68ca48827 0x11fc6c985308e47) (w 0x39c061842a8a63 0xfae1f589b68187 0x12e23a6cd371edd 0x1a7a3a8cd370282))))))))) (q (q (q (q (q (q (q (q (w 0x23aa00bc0171ae6 0x219234fc92d07de 0x5c2ab84211c2a 0x10bc36c8014802f) (w 0x29646b980171552 0x8cc69340178aae 0x38545338ace885f 0x3dd23b1c01714d6)) (q (w 0x155c56785010862 0xfd638483f48f0b 0x77a003c0071465 0x83c65341df8bb6) (w 0x230c6288c56841f 0x1754788478b858e 0x206c428842b19be 0x175610c8591100a))) (q (q (w 0x22e045816f0321 0x5160a281390971 0x283a0c3c791030d 0x1cc462447998e1e) (w 0x1e62398c5bb1722 0xf7457847a38aae 0x1e8e3d18d228f9f 0x283a031c06300c9)) (q (w 0xc941e440659b5a 0x1f7e35286f08793 0x18c23f0c75f1d3d 0x1243b947eb860e) (w 0x1fbe29289288093 0x1fde1f882431ec1 0x8a43ffc5230195 0x20560968f2c9023)))) (q (q (q (w 0x74240ec40716e9 0x365a410c0ad029a 0x2ff459f8f1d0ebe 0xedc31a4827800a) (w 0xc4432743b7825a 0x2e2c1bb848e8623 0x20ae3a48d3486ef 0x128e25184e502a1)) (q (w 0xdde00284bf06ed 0x5de2af81770b1d 0x1cf225fc1331915 0xaca416c74907ee) (w 0x150c7d448379a06 0x23ec0028e688a87 0x210e2f188fa9083 0x15da422cb6d11d5))) (q (q (w 0x211e32886571c06 0x1cec0cf8def0399 0x53c314484b8e2e 0x21360b68a0e8c53) (w 0xa4e0bf82931d7d 0x213e334854b057d 0x15dc311c07d0c45 0x12242cc285051e)) (q (w 0x8624e84950042 0x3432024c04f0f49 0x127619c8ed9189a 0x220a3bec07f0ef9) (w 0xcdc6d08e8d0e32 0x1c402884988e33 0x20de098883690bf 0x346a1d5c5d70755))))) (q (q (q (q (w 0x158c50e486180b2 0x137c26d84a690c7 0x5a40b789d690d3 0x21be2a08df882df) (w 0x5a6002816912a1 0x21c61338b091651 0x155c6b9825902a1 0xcac3f442598902)) (q (w 0x3864213842d0806 0x33475744819f3a 0xbe243ac20303fe 0x1ffc521435186a2) (w 0x21fe24280148fff 0x2bec491821311bd 0x221602b8e7a9103 0x2236496821311d5))) (q (q (w 0xe4c281c50311d5 0x243410e88ea914b 0x22b612a83931157 0x22be5fe835305f1) (w 0x1842416c6af1059 0x17a462588c31d2a 0x22941128255040e 0x22d612a8a0f115a)) (q (w 0x21d431983f31041 0x208444289d687e7 0x3a6c05a8cd30a3a 0x15341ae838d07e6) (w 0x7cc0fa81cc87e7 0x106c20c851d0166 0x3a1c1f941f58a9a 0x3a6a1f9c1f51042)))) (q (q (q (w 0x10d40688a9f016a 0x72a21ac54d0a3a 0x10d41f9819d027e 0x95410388c303ea) (w 0x258c4528225115a 0x6400a41cb84aa 0x17ac30b41f58c4e 0x1d64456820703ea)) (q (w 0x95420f88b50396 0x229411282551186 0x9544528229143a 0x72e1c98255111a) (w 0x1cea0fac749157d 0x12ec53143f3983e 0x185e0028956886b 0x2192220c9d70882))) (q (q (w 0x258a313c963000a 0x3d3c76c46178c2e 0x12f426088409043 0x15da25cc6270972) (w 0x151c25644bd8cfa 0x11862308afc895b 0x232009c0130591 0x8e41dc408d847e)) (q (w 0xc2e117830a8593 0x2a92007c14f001d 0x15142d443b9896e 0x130632b8be0896f) (w 0x26ca088c1110711 0x5c53b43898d12 0x4360868a868b53 0x21b221fc43f176d)))))) (q (q (q (q (q (w 0x8bc0f546278d12 0x19f62ca881483d7 0x7ba235c6c508d5 0x16ec52241ef8472) (w 0x2de11f80b68d13 0x95a064c5290191 0xc1417e42578b2e 0x1886117862085fb)) (q (w 0x5ca250c4a10945 0x19645ac41738452 0x36095800c8947 0xac240ac3dd106d) (w 0x73c0e842b18b26 0xe0e19a8382839f 0x15da1a5c34b0aed 0x9c42bb434d869a))) (q (q (w 0x19de33b857684e3 0x15da332c6650aed 0x19c42bb466b8cd6 0xe7e1cf85768ce3) (w 0x15da1cbc3970aed 0xd0c2bb435586aa 0xd061a085768687 0x15da04bc0970aed)) (q (w 0x23c2bb409d813a 0x21e0438576811f 0x15da1cec39d0aed 0xa2c2bb43918722) (w 0xa4614885768517 0x15da147c28f0aed 0x9d42bb427384e6 0x25604a857684eb)))) (q (q (q (w 0x15da15bc2b70aed 0xae42bb428d851a 0xa6e14e829a8573 0x9f2140c29d0501) (w 0xa74141427d853a 0xd6614e83588507 0x1a1a1adc29d06b5 0xa743404577853a)) (q (w 0x19fe14e867e8d03 0x28a050c29d0141 0xa741d240a3853a 0xcc62ca8330853b) (w 0x9f21d2c4ad0949 0xbc631c863505e2 0x2862252c28f0c95 0x134015463980e2))) (q (q (w 0x1de42608b29065a 0x3e4a015c07f04ce 0x13615782ab05b2 0xaae147866b0571) (w 0x2bc1a5808f01fd 0xabe48d8570815f 0x1e041e08a5307ed 0x13342698c2a85b3)) (q (w 0x164c1e085b9037a 0x6f400f87a4899b 0xf043e081bb020a 0x62c022890d0b7a) (w 0x60416c8e8b030a 0x26da343c5930f6a 0xbec06f8c1b0846 0x28ec1e087e70152))))) (q (q (q (q (w 0xfaa06fc01f12c6 0xb6c170842306ea 0x7740cb84cd01be 0x1d843b787890d0e) (w 0x6f40dd801f020a 0x62c0c280450b7a 0x1f0416c890d1d16 0x60440687b50f02)) (q (w 0x1e9206fc5930782 0x2e643d6818b008a 0x29f20eec105025a 0x2bb200fc023003e) (w 0x7740dd87bd152e 0x2e643d6818b003e 0x1c546a3401f825a 0x18142eb8c528047))) (q (q (w 0x110417841dd8c0e 0x141c6b88b1b02ee 0x1ee433186d309fa 0x27220bbc47f0c36) (w 0x5b42c642d984ce 0xb8676f857085b7 0xbc61a6834305a5 0x235a1a1c3370945)) (q (w 0x294459743759d9a 0xc1c6db43eb889e 0xd0c5a488e500e2 0x21e43ea8267066e) (w 0x39f2220c3cd0786 0x195c22785d5129a 0x221c496821910a2 0x2d1a251ca3b12c6)))) (q (q (q (w 0x133632b8a5b0c72 0x110622084a31485 0x243408b844f0b5a 0x99c7b988c30262) (w 0x28cc1e88a470cae 0x28ec1e183cd0faa 0x113c22044a3993a 0x230c098890d022e)) (q (w 0x291c32b82671ee6 0xf343ea8a3307a2 0x110664e8a3b0786 0x148c10586a31135) (w 0x12cc2b684791076 0x195c22784a30882 0x21ac1e683d11036 0x327412888191c8a))) (q (q (w 0x12c428d84788417 0x113c12888190416 0x217c64e881b0cae 0x113c51d83c3099a) (w 0x327409981210cae 0x9a099c81b0faa 0x60446a81330cae 0x2072099c3eb004f)) (q (w 0x2c7c5d887e31cd6 0x21dc43d8e4514d2 0x148c1a18e6300e2 0xfcc34a86a71486) (w 0x74401c80b304fa 0xe0c461823f04ee 0x317451d818111aa 0x16e4600890d150a))))))) (q (q (q (q (q (q (w 0x3c6a105c11713fe 0x28745218bfd0a46 0x371c5584277883e 0x291c1e8869e8687) (w 0x11062f3884287d7 0x155c2bd84210e99 0x5840af83008947 0x273425f8c6112b2)) (q (w 0x2a3458e84a313fe 0x20343da87c50f02 0x275451d88a31142 0x66c1e683c30812) (w 0x15fa180ce5d121a 0x11a62ab8469029e 0x33414d44bf93fe 0x15b626185aa899b))) (q (q (w 0x14e07f805301f5 0x15fe3bb856d0971 0xbbc01bc03704f9 0x1504354863b09ca) (w 0x16ae01880a285df 0xa6416981a30971 0x50425c45d5852a 0x109464b84b88c73)) (q (w 0x198c30d86d309fa 0x1602212c47f0f72 0x13f62ab84210c72 0xd921b8c11b06e1) (w 0x113c0f441a38346 0xd966888d1a83d3 0x199430d82750ed5 0x18e669786f48b03)))) (q (q (q (w 0x1092077c47701dd 0x365c14946879196 0x137c0c985f31dea 0x15e42bd850108e2) (w 0x155c004817f1ac2 0x1d0c4458bc70ce6 0x36240a784b889bf 0x155c1b246a39572)) (q (w 0x15602a886086cb 0x6740cf8ee50971 0xdba3b0c1ff0406 0x203c22c476b8796) (w 0x1e260438cd488b3 0x163a27cc4f91805 0x12f476147e789f6 0x359c49888f09033))) (q (q (w 0xed438182f10c6a 0x1a9c30b8ab11a02 0x179c4df43b58cee 0x3e3c1ac86fe903b) (w 0x1a0c17843598dae 0x9f2341c6fb0dfe 0xd3438046fb807e 0x2fc17786770d56)) (q (w 0x15e4272814b0e12 0x3a647ba8d4f0d52 0x3b0412085410292 0x150435886fe817f) (w 0xd8c0aa8cfa8293 0xbbe76088408297 0x133211ec23d1515 0x2fc417744cd81a2))))) (q (q (q (q (w 0x21bc42042ef97de 0x92e1258bef17e2 0x9cc059834b05f1 0x1ad4139863689cb) (w 0x210e3b78f22906f 0x8242fcf3d0969 0x3da010c1210ad6 0x34f207bc0ad011e)) (q (w 0x2102199c33300ee 0x25743f1486181a6 0x31940b08d530dba 0xb5c3998941001a) (w 0x12b453246dd825a 0x139635a84e490cb 0x387c75280410de1 0xbe426d854e8083))) (q (q (w 0x13fe05980ff09fe 0x52198c44f0661 0xd2c07f454f83c2 0x395a435c22f0166) (w 0x122c148808702f6 0x12be33f84ae8523 0x2440448d490971 0x16162c28cae8113)) (q (w 0x10d233fc3130535 0x21b61b1836f022e 0x3272437c23f1999 0xdf21bac375022e) (w 0x14c243ac14d1822 0x17433f48778892 0x19fe08b83fc80bb 0x3c2a225c0710895)))) (q (q (q (w 0x35d2442c73107a2 0x1ec517417b82f6 0x21c04783ba910f 0x12e405a8788811f) (w 0x8bc1ddc6291082 0xf7c206848e9117 0x11240a08ae4881b 0x11dc2458bab0972)) (q (w 0x123e2ab85f10b1e 0x19ba452c4e71081 0xdc401548ad829e 0x3d607a8b52916b) (w 0x1bd245bcf7515c9 0x18404a857b0ea2 0x155c23f8cad0956 0x3422030c61708b6))) (q (q (w 0xb7c1b840958cee 0x1fec55687c718ee 0x218407e42df801a 0x2b9a255c22f1b4e) (w 0x12aa33bc74b07e2 0x14e4420474b86aa 0x1d461aa8da70956 0x6a3e3c81708f1)) (q (w 0x1ad462580150bde 0x35ac4be46b58d66 0x1ad630b86b490c3 0x1e7405a85ab01fd) (w 0x3c7432088411f4e 0x30fc7978c330a02 0x1cec21b87050e0e 0xfc430d86b51eb2)))))) (q (q (q (q (q (w 0x190630b84151896 0x210245cc6171221 0x7ec2f781c30dc2 0xfe420d80d10036) (w 0x312c117817d167e 0x17bc78041c38c2e 0x5f429c80d303e6 0x314a0f9c617045e)) (q (w 0x1b862eb85fb0902 0x146c2fe84810969 0xdc1f944818ba6 0x744381803905da) (w 0x39341c640378e76 0x106c101831307be 0x112c24d42ed82e2 0x8d40a24313892a))) (q (q (w 0x2d42a2823590de 0x2cfc0a281d087e7 0x397c667855b0072 0x185c356861b0cbe) (w 0x5144788e5e828b 0x21020a2cd170d4e 0x70c6258179046a 0x185c0a2892503e6)) (q (w 0x70c1f9884082f3 0x8d630b8c4b03e6 0xe8c420819f0bc9 0x8c41f88c4b126a) (w 0xc9447243a38c2e 0xe7447543f38d8a 0x2a34158441b873e 0x201c4058ae10563)))) (q (q (q (w 0x175c36188108897 0x17963618ed2892b 0x230a22bc5d708ad 0x28a479688b90d6a) (w 0x201c1988ae11466 0x12543fc82bb100a 0x1d7c4ea85911002 0x8a409685f5083e)) (q (w 0x17447bd45fd82fa 0x1c3439c858901be 0x28cc1478cb91e5e 0x8a40be85fd07fe) (w 0x106c4ea892d0ebe 0x16b42fa841f073e 0x17f629185910b72 0x214c42f8b1f1abd))) (q (q (w 0x86430284570786 0x176c204819b01d2 0x16e42d685230bfa 0x290a22bc5911002) (w 0x115e22b85fd89c6 0x1e0454286dd12b1 0x216c428880d0f6a 0x4b42c98605184a)) (q (w 0x145c42f46dd8452 0x2d3415480cb103e 0x22e451942a9893e 0x202443e86f10d2a) (w 0x175c2fc825b10be 0x1d7c496817d0552 0x107c24f839f13aa 0x20042dc85ad0bea))))) (q (q (q (q (w 0x2046114812d0b26 0x179245dc39f13d9 0xaec39e87f90d2a 0x181442d880d01be) (w 0x17964ea82290b26 0x308c1358f251451 0xb54402801b10ae 0x1fe43df88c30576)) (q (w 0x275440085170a52 0x217c346426b8c2e 0x9ac2f285d704b6 0xe7c4ea875f125a) (w 0x204420184071176 0x16e42d685f5083e 0x4b42c984571002 0xe7c4ea44578452))) (q (q (w 0x115c2ed84090552 0x16b42c9812d0452 0x115e20d88010b72 0x115e22b839f1485) (w 0xf3455f88a50f7d 0x1e0416b45298782 0x8bc3a8468d901a 0x3b8c294481180d2)) (q (w 0x3bd417d83c10786 0x175c24145298c2e 0x25c62587508907 0x8ac10c88c3125a) (w 0x204446148bb840e 0x772408cf2d0316 0xb5c3df87e90a22 0x1ed442b880b10b6)))) (q (q (q (w 0x312c40887ad0f66 0x28ec2018409125a 0x1fa6096859113aa 0x11ca45fc6911009) (w 0x181403d885b067a 0x1e4428887ed184a 0xf3473887bf0ef6 0x1b643f4849f1bca)) (q (w 0x4b42c889d51476 0x2f3c16f849a80f7 0x1ec423b8857150a 0x5f4408858d0f5a) (w 0x17442ed85f9125a 0x16444ea8a3b0b72 0x3b4417c42df825a 0x1eb41a680bd10ae))) (q (q (w 0x4b40be88111d9e 0x19ac147848711f6 0x1ed415842f98c2e 0x1b243a088a31142) (w 0x24b4158c44b0856 0x121c47d86ad05f2 0xb7c519866b051e 0x379417d8b3f0db2)) (q (w 0x21cc2c8807b080e 0xe7c51d89d50ff2 0x185c2d685b908ae 0x24b42ed82b085bf) (w 0x1fe443982df1896 0x101c4ea8a3b0db2 0x16e422b839f00f6 0x1ec20384830b5a)))))))) (q (q (q (q (q (q (w 0x115c1cf89ed0b22 0x13b2158c5ad0b72 0x185c51486a709ca 0xac6158841a85bf) (w 0xbe611488bb11d5 0x11ce62384ab1185 0x20142168ceb063e 0x314c3df8e1915e2)) (q (w 0x275451d85b90b5a 0x3b3a241c2c3025a 0xa3c62388c310d6 0x216c3028a330a32) (w 0x126e30b85d7097a 0xa3614681010971 0x11465c877102ca 0x62c4ac8c3b1c76))) (q (q (w 0x126c3da80df0d1a 0x139c47d86ad0f2a 0x5f462582c30906 0x100c2048407125a) (w 0x164c4ea8a3b07fe 0xbe4158841b025a 0x2d32255c457073e 0x32a364cc531c32)) (q (w 0xcf437e85190d82 0x1ab4406842b063e 0x312c16188fb0936 0x12f417c86d902fa) (w 0x259224dc5d709ce 0x1b742758519067a 0x1dec3f6849b125a 0x1b242eb8b4d079a)))) (q (q (q (w 0x12444ea8a3b0db2 0x4b4255849f0b26 0xe7c17c82b10836 0xc9c239433d88ae) (w 0x2ad2193c2c3063e 0x112425481510f36 0x1140b281010ae6 0x2a14570818b00d2)) (q (w 0x13c40b98805100e 0x74c62582c3064e 0x4b42c984bd05f2 0x1b0423d41738c2e) (w 0x9a45198965051e 0x5cc49685db0dba 0x16e42d68c530f52 0x12444ea8a3b0db2))) (q (q (w 0x106c09682f9093e 0x24b4625832682e7 0x230c16f83018602 0x32c3a0881f0a32) (w 0x2cfc0b985d70d8e 0x164c255833d05f6 0xe7c17c82b10836 0x106a158c61708ae)) (q (w 0xbe42dc85ad00f6 0x13b4381883680f7 0x2cfc51486a70e76 0x8045e642df8c2e) (w 0xd3435787ad017a 0x312c767881111f6 0x4b4147848702fa 0x124c5af40bd8c2e))))) (q (q (q (q (w 0xc0c69980cb1146 0x24b42ed844b1c2e 0x28ec20d812d017a 0x101c2c882f913aa) (w 0x1ec17d8a33167e 0x1ee30b82b10ca2 0xb0c623874b1185 0x1e941468cb8817b)) (q (w 0x1ed406f89591876 0x309442d806b00e6 0x1e5405e85190c0a 0x139c2eb88fb0d5a) (w 0x24b462582c30906 0x27541ff84030812 0x106c096859305f2 0x219a06fc07b13da))) (q (q (w 0x37c32e8b4d1c32 0xac417c86d91476 0x37e03d841b025a 0x1b1c3a08301103d) (w 0x101c0b982df0bae 0x27b420d80df05f6 0xac432882f900f6 0x5f47978f0e80f7)) (q (w 0x37e4968c4b11f6 0x1d7c2c887ff0bb6 0x37a0b9c5f5083e 0x1b045c481730812) (w 0xa2c3258649090a 0x17d420f875f1d3e 0x28cc774861b0ca2 0x185c03d82b113da)))) (q (q (q (w 0x5ce30b87e081bf 0x230c47580970c85 0x8a4242830f0636 0x192c32482070456) (w 0x186c0b9828b01be 0x107c4f68ee91466 0x1ec15886510bea 0x2cfc56486ec812f)) (q (w 0x202417d86c510fa 0x17e412d86c910be 0x16b4154849f0bae 0xe3206fc6170b72) (w 0x11fc14784a50e16 0x1024496817d1466 0x164c09680df07fe 0x17d420f875f0836))) (q (q (w 0x275451d82b10ca2 0x80604b807b1486 0x26462583950a9d 0x230c475892d109a) (w 0x8ac1148219188e 0x194403d80970402 0x1ee1cf86170562 0x1fe470c893d0575)) (q (w 0x25e2dc85ad18a6 0x12147c58b850b1d 0x312c61188fb191a 0xb54767409993da) (w 0x109c4968e3b02fa 0x80630b8a3b0336 0xf3470c8e3b08f9 0x19ac100c28f0402)))))) (q (q (q (q (w 0x181442d880d1466 0x175c2888849104a 0x275451d8dd70b9e 0xd540f9888a84b7) (w 0x1494538428d8eee 0x339c4f688c31f16 0x1b3420e8f2e8563 0x292437e8baf0e2e)) (q (w 0x23ec3568545097e 0x28cc335828f090e 0xd54146892d0336 0x8a42cc85d30562) (w 0x27fc6bc88eb083e 0xb7e181863085ab 0x3a406583cd0786 0x24b42ed84090336))) (q (q (w 0x146c519809905f3 0x96c25884c5099e 0x1c744f68ce705aa 0x23ac11485570362) (w 0x1ec4ff86d91af2 0x20341008a3284b7 0x2124412860510b6 0x375c2e785d70a22)) (q (w 0xbe2100c9d51476 0xa3c24388fb1896 0x12c4262851b1466 0x194467389ed0db2) (w 0x23ac11484a304b6 0xb5603d89ff1af2 0x292477f8b771e5d 0x185c20f81d30336)))) (q (q (w 0x211c381820485f3 0x1ddc76784b9058a 0x2ebc51482f9125a 0x23ec35684bf0772) (w 0x1664519828f090e 0x96c32882d50402 0x1c7425189ed19ce 0x35e447582290362)) (q (w 0x80630b807b13fe 0x12c0f2815f0edd 0x1f1c73842059e46 0x214c362819b163e) (w 0x308c6d187ff125a 0x290c2918a3b0ba2 0x25b898a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(3,16644874292),(6,12544182333620625678341),(7,981901830580838533),(8,574474001627545014367587418244),(9,9335137994714801250492),(10,131956026753228),(11,123709488275657),(12,1153045213423575185),(13,67103315863271821324558481),(15,1081711380662994249595642880470312823399063575),(16,556756452740083390003455057011968919904277),(17,1153060607526183069),(18,16711843924),(19,566271067727769698161454721922625295523881),(21,284377895766299539827196684444626906325016880376594436),(22,128450877253388956818538501),(23,8855477605106101403780),(27,344404972195062126309302970515140974649385),(28,116561655931021),(32,34714767393885434938667962935482419152891448508460),(35,1030000268751005144916731174944),(36,2619734912536380850180),(37,86441664369572614550798343),(38,34713964567058121642165622660210844466789243551752),(41,7674638256168252833927),(42,118211795296391),(45,14295793843),(46,126455045546025),(48,38552297654187848600544746572335194152),(49,109414159106183),(50,136354811519177),(58,2109620689267213565115740473991173),(61,5131981991394682837882854911156264),(64,309519165702374330993159348249),(67,79723788034088),(68,999917328266305673),(69,7933005263191407755399),(70,707149264204210309),(71,1080944184649654312),(73,7416311779893550694533),(74,77380144817418472820965416),(75,1260136399559330608863904284806384042421518356),(76,12706374328357893688790846996320238684071963508026254305787929),(77,7121303503895436451997),(78,110511187370024),(79,1135037413527748797),(80,7379346223155702169641),(81,7379382251952721133609),(85,33249039131141550371225632),(87,7674624745369370665000),(91,522459663867091640850098307217),(93,4612140917726900461600),(94,614091105309866124841918464016),(95,5192893614853068371495517838483609),(96,9150553446643297149060),(97,3568489495869432145972232978303389259463270408),(98,389300641935207681905832873525591345864708),(99,1711436585461653564),(100,34155733495850321685479441),(101,33249039131139350811099168),(108,16980385985),(111,1569464765265008439508404003810358421632053138608877731860),(114,2109588500407897874208609993408520),(116,3579064711051689197599),(118,11806479192864413949969),(119,118211794952263),(120,8855477605106303254674),(121,8892375595753301155976),(122,313096668005384477856171734203377827160209),(123,62870046285209169761968168),(129,8781690634858913194150),(131,1080982122364346502),(134,1017933926738600083),(135,139103657795741),(136,8855477608954727702660),(137,84628054328772926913060881),(140,77380144655278989489987729),(145,12986944727638819987481),(147,153824247064411083608796539857914082598937),(153,41209171328094958399375156162991661097),(154,20771337599837721755763337266649415684),(155,84628054382809525573066757),(157,968391028410204273),(159,86321663205428),(161,117107988783156),(162,42041723999409961619228518870584369305),(164,77380144857960215316136109),(165,7859119205505676902453),(166,86321663090740),(168,8043748802220925706402),(169,117107988668468),(170,5756068780064155664437),(171,138555176222816),(172,7822104116319625445429),(173,14295392308),(179,999886538988003475),(180,1121514518138265747),(181,9445818456959444295825),(183,1117010915356762244),(185,626472622134687128961229897885),(187,326709458347683388578811371376813810294825),(188,23112682194547959671904060808312000513054734057502),(189,8191322758109539328135),(195,36998185296252219205728696454960531839544530927648),(198,968378385436033159),(201,702645114753835061),(202,3657725146430675257152622262294872050343682056),(205,436884902009806879),(209,7748474770410060284051),(210,986374640124461203),(211,2292162378420420127642793143435272),(212,1153060607929049303),(214,4503234731298638596562915014361230),(215,210469453936931386624741416977),(217,1040453574143418569),(219,1040449725516685447),(223,2150158270771006118226982751887364),(225,76473450389646657709121681),(229,4362502177),(231,41709335863392841551842233948937814156),(238,8276094660117651725185482112909344),(239,436895895179730969),(240,1044947826982305928),(241,15385039467768931754009),(244,37782658488106155097006109),(245,64382236586409380491083889),(246,1139547610023682263),(247,515041392990975838759756595336),(248,517249969199440316075822910370519823327278),(249,8892299031258013606033),(250,1139543211977056444),(251,8892371093253386739848),(252,1026944425064693790),(254,9335137981520325779596),(256,42041866001031754585920155459510509608),(258,239478553862198823068477049721445096407767843881558020),(261,772622043814023630775567355035313286244143508442467402745590041156323268201054229),(263,12986944727638819987485),(264,84625951183758698876117000),(269,3726625148993387438105),(282,76473450389630164900454545),(286,1153045214094958751),(293,9445818456958974828697),(296,15089819494550180372486),(297,4612122914324513988633),(298,2039860),(299,34155881083305463101202437),(300,76472749413385053704609954),(301,1520415186232233510823953897781403280418619294863476564000),(302,123709488275615),(308,152464114477142015958780081212701322723377),(309,104090618338505875067525950369945651309337743014987248624581476372),(311,10773348923201055662084),(312,95118829854760),(313,125905692565544),(314,125905155432488),(315,61149619869826657325905956459248099369),(316,1040455223410811033),(317,8301967182756440096913),(318,774709854475821097),(319,227807566732794247322431307784),(320,1026915284114505769),(321,1026911433608568873),(323,1117014767808692356),(324,1026874044844417049),(325,127005338427432),(326,4888600521324803016040209173323816),(327,15503515688),(328,8523364123394603802664),(329,968371788164882567),(333,1035923583015108649),(334,1116998270905131049),(336,240188176162170665285282242577),(340,10323037385190202602749386857013567353347239051284),(341,8892371071809956675624),(342,11363464594522804396052),(343,1002834193910422539211580317702),(344,41210429114820085508842617015699243033),(345,235299515310100),(346,309519165960628743625435750425),(347,11074084904),(348,8560081975006121230376),(349,122113314206249757130006560),(350,65893393982529255817584773),(351,8892402627796626940069),(352,60452046801771206751461407),(353,1117025213370474697),(356,8892235973166648926343),(357,11806425149670160539665),(359,138555311251631),(360,1153060609002528820),(361,102266259734690),(363,96725429056282854917668884),(364,3984965149811403989012),(365,999917328065093785),(366,8191322759755786788996),(367,4132570614954423885868),(368,30528771542542449228718100),(369,62870636594536924620898437),(370,240188176162224716726678061085),(371,1031444175261311109),(372,1080981019094589574),(373,3726535069304258691113),(374,569519521387264306211380781209),(375,1153054010859249824),(376,1085469776657268776),(377,106115691282594),(379,10330613570575056158737),(382,279805884528803071295477833760),(388,959382182841000069),(389,7564070381167729320071),(392,8781690634857772212399),(393,3657466509564386253091740805359641346506563602),(395,517493092560658185006933549073),(398,1085494519158923462),(401,14610298719827592028177),(406,1387177408666705956),(408,15385039467770274029593),(409,153825243599987664419887988331581316194313),(415,277330607695589446404865884176),(416,97318524297256),(417,1139543212245352512),(419,9335137994714264248482),(421,97318390079528),(422,132503030833192),(424,72846488364282292471103628),(426,132503030603816),(428,2854839791215024343043939154267191047443578921),(429,8855301943827497320489),(430,1466420),(431,968361341596360756),(434,8486470664937689759878),(435,1736788),(437,160950945671151468505186172948),(440,1387137824704372755),(441,11363757328497979400217),(442,8458160992990821851599101795672105),(443,1121520016971981000),(444,12684795956),(445,1153045214094680221),(446,846774597487591476),(447,34155880939179279103795225),(448,9445813953359347163281),(449,17281931556834972879265467171791347729),(450,72544072590566583067730086),(452,33853944789819433645621292),(453,9224385467181551575197),(455,1581108),(456,426024),(457,1253428),(458,968387732828315801),(459,1581096),(462,1253416),(463,2039848),(465,626470505592003451394198839446),(466,8560302679977648242884),(467,37783101282031963524595732),(468,99135643833552435346219033),(469,12986944727638820380689),(471,1878035133500973082),(472,2292179710789637652135441617723417),(473,1040449725516734599),(474,633901773564567417595610333224),(475,6896603643066257807927968933519385),(476,8892371100950639321293),(477,2431073904870263988886923507941674731149860904),(478,32038895686787773401235486),(479,1085493418036633764),(484,1000289707807975867736719171613),(490,8781695141207789461705),(495,126457260597391),(497,626470506366834265832541364386),(498,1080990918592077981),(499,9224371956382870790301),(501,76171476932434506314850324),(503,2398346974699022655508),(505,13577312598339336134697),(506,594281042108519126278685900950),(507,139100905775156),(509,1139543209829318818),(510,623979814585573784367605579829),(512,7708127775836507266100854308544520),(518,569519521055222926080761659551),(519,9335137974920974426269),(520,477898356109135971996419629198),(521,9445849982156366487712),(524,105014904504479),(528,118211594494087),(530,8855477612803018793106),(532,29319845722927818644643860),(535,77380144799411770892738717),(536,123709756727446),(538,61963351925008394980835468),(540,16710631448),(542,139104932995273),(543,3136297812335899353094),(544,1117016417613045964),(545,8560302679977648242821),(546,1013431975707648145),(547,240188175608624209742031691796),(550,1445706063827083332),(552,15089819494548301324294),(554,26598766387497142648471569),(556,14647165200672710238212),(558,1927596169408880660),(560,954873082366664793),(561,8523364153085176357026),(563,1589826197356093460),(564,968391031631618181),(565,37783101327077308130410554),(567,954875284611965060),(568,1026932878649892996),(570,8486484173537817460935),(572,812187197062827180696059584580),(576,435579043897374348013737594402126755700777),(582,250090486997141685455447859220),(583,29963459969165130971028169709561320038563431776329),(586,279803768576604378364669050905),(590,2292179711696774774715384676384785),(592,584378126515440842473337012364),(593,1117010919383703709),(598,123709689569481),(599,5030631862446118527668895565807657),(602,15053020595190753755202),(603,8892253987565024190600),(604,9798992004),(606,132506789158952),(607,9150553447190301286484),(608,89464237222577361268318233),(609,58337201673478512206553228),(613,279803768724218845756121055249),(614,8486254462465070981161),(616,72543740499637508886487197),(619,16711745608),(622,67103463518287554891948182),(623,344407132433973907136753674320857550348341),(625,16712073328),(626,76473007546182902513541160),(630,9335115446478148223133),(633,8052809885671217246535492279984153),(635,1126006022332702874),(636,9445818463005751959728),(638,7933059328929810325636),(639,326708294684930341953505692676495208751240),(640,118211594543254),(641,1245208),(654,851275997957562420),(655,106389641527145573804253216),(660,348491185450857144243219338516818674819125),(661,569517405582612531626422485140),(662,2271892347914856037619194541916176),(663,1117016415599337500),(664,72544072541028086879649945),(667,1013428127551193233),(670,594271973283083419918869364882),(673,1013431975707615377),(676,122060220391571),(681,562996686222499865),(682,84627943648308485461057558),(684,16711680064),(685,1044962122311327879),(688,16711975012),(689,16711942240),(692,4422097670382395207890436906729617),(694,4219219091382110973621870108180615),(699,9150666052578913615913),(702,8191322748760469250202),(703,35394914606864767227037484850072354948),(704,1040457422299242536),(706,67405547466815706261233797),(719,1860038329325281306),(720,8265109732204750291094),(721,1031444175865422030),(723,2398355985748044677140),(724,626470506219336878835113705648),(725,7379382258549992243241),(728,519970067997303138912428745599190470869036),(731,15384863813639971528733),(746,69821812514896399675121796),(752,262472306053458110236139733022),(754,1569464773577299001829077506734622916031128257946762780697),(760,131955824976004),(766,1966192),(772,8892371093253386739845),(774,279803768023161519357078741012),(779,163),(782,15436906723),(784,4320660857819920334203549620772977),(785,257513593465923039463133675537),(786,70126220946838673094656133),(787,277331515718263861816842534956),(788,532378599793567362925697572997),(789,118211795460148),(793,67101729398243836627697809),(796,64383048229635076452950069),(799,1121528813467656399),(800,1551065097780458375228106518691159508428909644807392075817),(802,1139543211977195725),(809,313095504626533167666277228008017442783377),(816,139104395731117),(818,128108608659496),(819,96725429056282854917644313),(821,132506789404712),(822,42041723942457465297727444645611544721),(823,1031442526463230085),(824,128108608430120),(826,257518126937652015980712460305),(827,9335137974922853458065),(830,84627943648315083336130577),(831,623979814585573784367067996181),(832,8855486620552901754921),(833,348490354683560364252417915683244256739490),(834,26598766387497142648487953),(835,8855477612803018793113),(836,2535578531065224425210870703341584),(837,240188780329932567419241570324),(838,15975173130948329078804),(839,762648444787387580319506276372),(840,1878047777884643353),(841,1139514621251829812),(844,9335174030109158121524),(845,1153060607525888052),(846,864795044049289269),(847,74959230671817182565277716),(848,9445818456959243444425),(849,118211795460230),(850,307042076661112988414421516332),(858,626470204172367430310606119057),(860,76473450434668909953187892),(861,279803768797938268057018507284),(862,702645110458195989),(863,9445872508947844579380),(873,8855513641600037798089),(874,131957436039342),(875,131407076245678),(880,53171270007003705034274081559728791593),(881,240188780329932554224498057238),(885,8523395679379462021252),(889,7933000730450963374105),(890,5756068781163868618805),(891,262466260059102798556430442500),(892,64383048229635076452810805),(893,887303695665373225),(903,2040022),(908,10323081998932426550121054192829180245422276681760),(909,34154552751087973879250964),(913,693321382779709518946624544788),(915,127008023158919),(917,14020088505352482988085),(919,9482765988851342614706),(920,126035128817741066922369077),(921,11363577191111498047513),(922,136905372737737),(931,37782510954694210551939132),(934,9150544437792023421062),(936,596752991296396552040602468392),(944,4503165401215386987793049950797956),(945,9335137992516717682876),(946,6003850754157854623380473691291652),(947,68725181423645),(948,2398355985748044578848),(949,1387177408666705940),(950,122113314174702018944639008),(951,1823994134176776196),(952,3318039),(953,1842008532686258180),(954,1085494519158907081),(955,117108659953811),(956,89464237222577360865640473),(957,1769972931565568044),(958,2292152473388800928558128658849812),(959,250090486259217874363265220616),(960,3547445),(961,122060220833942),(962,1031448024156119190),(963,3318025),(964,53198639737299335484858408),(965,614076596539639133972722679824),(966,3350797),(967,4612172442925433061408),(968,14942340134597927993410),(969,122060220833954),(970,8707800064226833440901),(971,3481873),(972,214),(974,76470978287233507569860753),(975,12986944727089064181789),(976,8560226109437931724809),(977,15369674953),(978,2435105338364073656324),(979,3514653),(983,84628386370159656816549910),(985,3514649),(986,3547417),(987,72846562295392469364818062),(988,1071983720276877513),(989,3416349),(991,262470492037476332793191841836),(992,3547421),(993,3383583),(994,3547423),(998,3252519),(999,1878069767647240212),(1000,224853215207430),(1001,1711436585461653596),(1003,137454121820307),(1004,1711436585461260333),(1006,3547433),(1007,4103505915361082502196378114310708401317216300),(1008,5132063720527356960450395323515037),(1009,1783483730447679532),(1010,2515281263158786803703400460992540),(1011,7933045822529713258646),(1013,4132570614954423844903),(1015,106389051217824415411085329),(1016,4612194980714644938793),(1019,9335011874131072393349),(1021,14610298741271156064322),(1022,227056533880894),(1024,107),(1030,3547457),(1031,3252549),(1033,3252585),(1034,4612100396326914007069),(1035,3318087),(1036,77380144848942020676681768),(1038,1153054010859249871),(1039,4058707070319363227680),(1040,250093207633638140581907693585),(1042,3318109),(1043,42041703729380363155273005430348161174),(1044,84628054238694337497210885),(1045,1139543211977195721),(1046,9335137992513898651700),(1047,84628054292737532555853841),(1048,7859159740101816459411),(1049,7140220300586809573379527779024904),(1052,3481897),(1054,3514709),(1056,14631420108),(1057,435580207154340540889419202633322809311236),(1058,1117002668951937109),(1061,626470203840141374006016336029),(1063,72846562322402519974977681),(1067,3416373),(1068,571978774640066163614113071121),(1070,1878051628054650948),(1072,69521167673658756771864726),(1073,1835104),(1074,8302016736099055173791),(1076,1067465825119158408),(1077,62870525909568882736169000),(1078,6247489767446155594001766844694581),(1079,7564011833272793464977),(1080,250085953045702788528489005064),(1082,6936777500419930759220),(1083,72544072541028086879297605),(1086,3481969),(1087,8855477606755704864967),(1088,1008893188150665249),(1090,309514329519480522161764343856),(1091,18610672720312785016853357644136726537),(1092,16912449632),(1094,1116979579207557153),(1095,1387164214124421140),(1100,34156213156235533949059120),(1101,107598382910851808959569961),(1106,14631403599),(1108,8892371098750474723463),(1109,1116978479695929377),(1110,1031442526463303813),(1111,42041865988655075567842442339031326860),(1112,10367525081371348901908),(1114,284377895766299539827196684444626906325022927824805892),(1115,8449590688689537269908),(1116,77380587570814080538353814),(1119,1445702213657075737),(1125,1040449724912705683),(1131,1878056573977665577),(1145,968380034703474847),(1149,136354073264332),(1156,968378385436033177),(1176,9335137996365679403184),(1178,1139543210634780829),(1181,1013428126947205273),(1183,3136239255646682480669),(1187,8855482117502896029894),(1190,106389051190797869844267039),(1194,12986944728737324933137),(1196,84628386424209449414762518),(1199,1387177408263856153),(1200,15385147562958430838861),(1202,495449289687171103),(1203,250090487439953610268752379912),(1214,69521167673658756234920070),(1221,1040457422434017446),(1229,762642399272778219490095046676),(1233,4612194975767178092576),(1250,279807093712985176152765308945),(1254,1117009262330716185),(1257,30527775292244086824968224),(1259,136349240836228),(1261,106389641527147772021833753),(1297,26598581879519061104295944),(1298,1085469776657268881),(1307,9445872506201817268374),(1312,56494056020445599575089881925162156036),(1318,240188780772654411993527296020),(1319,6383316631413488566420),(1320,3416421),(1322,3416445),(1326,131401304367238),(1328,106389641527147772022104089),(1329,65892360838755939798630540),(1330,1013428127618302111),(1332,3383679),(1334,1013428127551529110),(1337,1135031365005623451),(1338,1387141674135953433),(1341,869299742987010207),(1343,176475173322772),(1344,136905372770529),(1345,3449141),(1346,3416405),(1349,1153045214094688415),(1350,3514721),(1354,1040449725517078678),(1356,3247009800328159985684),(1357,1013428127752511638),(1360,2292152473993263838378639264915488),(1363,1013428127551512736),(1364,1040455223679312073),(1365,1031448572636569773),(1370,7933005284632488460420),(1371,2150116177182228783602249391816713),(1372,14430150804),(1375,1153060609002676412),(1377,2793781),(1378,968389382095757447),(1379,279804976653788186213557207060),(1381,557140118928181498678174949518),(1383,14430150852),(1385,3121461),(1387,563000534983155732),(1388,563000534513197076),(1390,4612100382582011887636),(1392,3449113),(1394,118211795779732),(1396,7416311777694326096017),(1399,240188176162202172338383011860),(1400,229252201357332),(1401,16710533144),(1402,240188176162202172338382995464),(1408,1387164214594281513),(1409,3121473),(1410,4612100385331395133472),(1411,136353871896775),(1416,2535581005434293326926520235851801),(1417,11806479192864883712025),(1418,2109588500407897883215809248149512),(1419,14295908373),(1420,9335097462319832735945),(1421,62871559003799854209179781),(1422,1441205211434975263),(1423,3449161),(1424,2892105),(1425,13023838213587014688797),(1426,2109610787560398836092710112460808),(1428,89464237222577361335427080),(1429,5071174386037148789159835049631894),(1434,3449129),(1436,2398346974700163555348),(1437,37782510945687010961489952),(1439,1139514621251829917),(1440,2629913),(1441,1153045213624918173),(1444,89464680070542517336350758),(1445,2292130184724220264900957787332628),(1446,2398355985748044546068),(1448,37782510954696409776357408),(1449,999917328870719647),(1450,4612172442924828983328),(1451,3514697),(1453,106691098178264085825789957),(1457,279803768798005822050959261713),(1458,106390084249003342296588320),(1459,15385039471619571621961),(1461,2109610786955935926285395390889992),(1462,1117002664724045849),(1464,89464679944432381115809817),(1469,812119194395110487953636663321),(1470,487779810944347081733176893448),(1471,3995892212767469942516154976436232),(1473,549697972062271710891632468118),(1477,123709756727494),(1478,163281033789460),(1480,563000535318700052),(1481,4612100396326712680473),(1483,812122821172569331841160781832),(1484,1878051628054650900),(1485,14430027923),(1486,99136086609449551411879961),(1487,8301958157964865118341),(1488,12544200349672429494297),(1489,106390084249006641368006681),(1491,12544240882069075992596),(1494,26599504284276740992434184),(1495,136353871487108),(1496,14610298737421724516418),(1500,279807093712985204193801805841),(1501,72544293960492768682025108),(1502,1387155418031357977),(1503,131402243891334),(1504,10330793722806957973524),(1505,217895582757038166813528195080),(1506,12138412504199987634217),(1507,139104932995304),(1508,1085473625552068770),(1509,869298643609600157),(1510,229251731456020),(1511,3481929),(1513,2695449),(1515,153824413136773489157576177274299103756308),(1516,132506252222609),(1517,563009331411771440),(1519,1265562078732263444),(1525,968382232652865668),(1526,9445746393866908729503),(1528,1153045214363574432),(1530,76473745654667421163258044),(1531,1044962122310688903),(1532,1139535514053419196),(1533,8560320698771720708229),(1534,76473708756679523212722364),(1539,539803519761609985081052635269),(1540,111527244178577625526616072),(1547,6494006103054195196039),(1553,1117015317564457119),(1554,240188780625111979652970348552),(1555,102762421323924269040902169),(1556,812122821762973238486863740936),(1558,10367484548974702526484),(1559,227807566732794247322431291400),(1560,70126220933327874010955926),(1562,9445872479810987868322),(1563,869296994543485073),(1564,123314603042287727034376258),(1565,139104060145843),(1568,11806208975237504294929),(1570,11806425149670160670752),(1571,1117003217700716560),(1573,1139531116677685405),(1576,1116998822943662096),(1577,123314344747336099095494722),(1580,1117010919383703711),(1581,1117018059497611305),(1584,12986944727089064615968),(1586,84628054382804577703632915),(1588,13577880060690558484528),(1589,633901773527669405504108732564),(1592,1040453574143320214),(1597,968389382498754719),(1601,12544200349672429264915),(1602,1117010915759415428),(1606,8892371093253319286929),(1607,118211795386437),(1612,72846488539933675336818864),(1613,8781695141208057897161),(1614,3726625148993387438100),(1615,812120101089506725772310945817),(1616,1441220604597854240),(1617,108312969494662),(1621,89464348029139843910148101),(1622,1040449725718405270),(1623,923348437818286213),(1624,2109588490735310581551822616559624),(1625,2109588490735310581555671108583432),(1626,118211794739221),(1628,968378385436033183),(1629,118210788769887),(1631,118203875909655),(1633,122060220735623),(1635,13023797650400015990792),(1636,8523395679379461947524),(1637,14905446628855839596585),(1638,7564011834922329342097),(1639,1085495069049110703),(1640,2109610787560398836092709978243080),(1641,72845455265533977341075596),(1644,614081131044552415654418989201),(1649,257511175503540295367743766536),(1650,67102725648525156399890567),(1651,1117002665260949529),(1652,626470506219363900433549041852),(1656,1085494519158989007),(1657,122608969900183),(1658,138555311210687),(1660,1878069769794920477),(1663,1139548160853377249),(1664,1153060609606951141),(1667,8892375604549394137252),(1669,122060220809369),(1671,7785431311701242953865),(1674,2292184663456931934276724996833312),(1675,1139543212379906212),(1677,118211795796118),(1682,812122821762932697843544301585),(1685,4612194980714980483113),(1687,14295908485),(1688,227807566732794247322431307796),(1689,1720435537305149471),(1691,117111478526085),(1692,9335137992517186986129),(1693,1085494518957596873),(1695,1013428127551529120),(1698,1153060608667033757),(1699,1153060609606557853),(1700,14899929235),(1702,187470759501844),(1704,77380144848956864352092305),(1705,14647012049144898576388),(1710,122060220809351),(1713,8523395679382683246727),(1714,136905372795105),(1715,9335137996365948010660),(1721,118211795853513),(1723,117112082505881),(1724,118211795460249),(1729,1013428127148531847),(1730,1013431975708008608),(1731,1441187618913247257),(1732,14295474323),(1734,539798683504857145659517739148),(1735,1080990367828746281),(1740,1013431975908991133),(1741,111225344864159680946511889),(1743,262472608284849956900842233900),(1746,62871706577752443885592712),(1747,72845344589573134576918664),(1748,11806353092076257116189),(1750,125908511531209),(1753,1153045214564450385),(1754,123160269267102),(1755,3910970977696532979718),(1759,131957436039345),(1763,141304224686144),(1764,1711436584052072501),(1765,89471357805394803795492870),(1766,131956831281231),(1768,1116979029519540358),(1769,9445872513896787853474),(1771,2515281262251981731506388558430236),(1774,136353871462484),(1775,11806208975238309601309),(1776,120410952949910),(1778,25692072022796618007052313),(1779,70126147164364328548991125),(1780,106389051208817216156344337),(1783,131957302001805),(1786,16711991320),(1787,1117009261793714201),(1790,122060220833945),(1791,549710364806472495737670254724),(1795,1067476821644779680),(1797,84628054139606348796665864),(1798,96718677764131257546350633),(1800,7342691439533838475398),(1802,14430150789),(1803,1441187618107940889),(1804,15089914069593136472110),(1806,2109610781212689651809977171755033),(1808,89464347903039054343864345),(1809,62870046285209169761992837),(1810,8782540869556344792471200375939080),(1811,4612122914324849532953),(1813,13577312602188096856112),(1814,13577312602189103489072),(1815,812120101089506725772176728089),(1816,1013431975439212689),(1817,11806425149670295044137),(1818,1711436585125765173),(1822,118207835963539),(1823,8892402629996791210129),(1824,17614238560735380151424580822902341649),(1825,1950105372258115613),(1826,14647097636781151133702),(1827,89464680084040120937947153),(1828,54504919585414888494128214616442478662),(1830,122060220711091),(1834,11363487112520941248532),(1835,59847953106111429574983815),(1836,14610330271413866733609),(1837,119688268305299409180672066),(1838,436884901539864605),(1839,1085497268072390852),(1851,8412399899736201928725),(1856,13577312604388730609711),(1857,12986944725439259861017),(1861,1116978479696093205),(1862,2292184663456931943283924251574304),(1866,1117016417277452433),(1871,9445872502350774812829),(1873,15089733919008555704326),(1874,13577312604388730724400),(1875,563003284097769503),(1877,2292169803339871688447531572953105),(1878,1026937827123364040),(1882,2535563671855448907461402672087084),(1883,106389641527147773028409361),(1885,279801047940044865693445947409),(1886,5030394142592329814526847285927956),(1890,217897094246462164817825398792),(1891,8560329707621182726294),(1893,111225344855152483302383633),(1895,596757225156261413453569450134),(1897,2292184664666116030829683314130976),(1899,136905372803172),(1900,84628386437713650757304337),(1904,140754200338633),(1907,2292187139941215097370564656316460),(1908,1117024664284897353),(1909,9150648037628500541540),(1910,1044962122512343215),(1911,8855482117502895767718),(1914,9445872508947844579485),(1915,28412671639275495575904288),(1916,614080526102013752174391304340),(1918,139104060399804),(1921,62569327476838052316414088),(1926,30527775301255134706008105),(1934,1040429382202810518),(1938,9335083938325132976273),(1941,1004404982089474194),(1943,138001461330070),(1945,84628054292730935486103572),(1951,954878033323925636),(1952,140754468757692),(1954,1878056573507805204),(1955,1000289707808124493122297569312),(1956,139104932921569),(1958,402943173855406043667550127828037798273060),(1959,1265567024185417748),(1961,2109610787560398804565860903165960),(1963,84628054328765230532993031),(1965,42540427911501233245253872567243161745),(1966,11806208974137992618001),(1967,53171412006145085557749886066492489732),(1968,7859159740101682143365),(1969,67103020796430335752716433),(1971,67405252188283597323616392),(1972,7046949003121733664788),(1973,2398346974699089813524),(1976,8523413689382341042342),(1978,1031444175731146949),(1979,9445872508951669825693),(1980,1000352269719303060980098236441),(1984,119687567112829833253822501),(1989,1117002668414541833),(1992,106389051190796770332639261),(1997,250090486701993780275893706760),(1998,1441187618040913952),(1999,69219231389185426411004063),(2002,1044961022799651021),(2005,18777455051247682866147057372718333960),(2006,1040435979473903751),(2008,30528955906382802373124125),(2009,1040449725517078681),(2012,71946574860354445309009380895604547592),(2014,17614238560735380225243086713983975468),(2015,1035942826683719814),(2017,4612100385331260686367),(2018,10330856773201271357448),(2020,4612100385329381629981),(2021,12986944727638820380745),(2022,20771479621279251839931340023090495532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c40b8b1f08f1 0x176c0cd8e831e8e 0x2d4a16ac5230452 0x24b462582f990fe) (w 0x1314267825b05aa 0x28ec0d884951bae 0x27b4114855713aa 0x23ac5218a3319ce)) (q (w 0x96e38e89ff1af2 0x12e42eb82910561 0x1c7426284bf1bae 0x23ac4ea8a3b0362) (w 0xbe216ac9ff1af2 0x312c3bb82d51846 0x28cc12d8409125a 0x35e447582290aae))) (q (q (w 0x96e100807b13fe 0x123c03385090be5 0x5fc2458291010e 0x112457282e9029e) (w 0xaec40b8479051e 0x214c519880d163e 0x174c30282b110b6 0x148c12d84b30b32)) (q (w 0x28ec2fa89ed19ce 0x27fc6bc88eb0452 0x19e1008a4300f6 0x192c24582e90af5) (w 0x28cc30d81730516 0x27b403386511dd2 0x27fc2ab82010946 0xe7c03d85f5083e)))) (q (q (q (w 0xa3c7b48cb880cf 0x308c12c80c080f7 0x12e40db8a32810f 0x25f2060c557027a) (w 0x155c11183cf00f6 0x21a03dce5d125a 0x64c085807b1ae6 0x321408b839d02aa)) (q (w 0x39744968d2f0af6 0x1ee30b8557121a 0x155c09e81b70971 0x16f403d89fe810f) (w 0x241a03dc067121a 0x19c1b380050b7a 0x14483410b80f6 0x210430e810c827b))) (q (q (w 0x14046b98dad021b 0x1bd40c9815506ca 0x34bc1d081738aae 0x1408585571572) (w 0x23aa033c06700f6 0x42e2ab807b9aee 0x3e2c612811715c9 0x1c0428784d90a8a)) (q (w 0x339c2e88c230d62 0xaac01a8ae4836f 0x358c25c814f04e2 0x5f4767834d036e) (w 0x42c114828f0eee 0x24b42ab8a330cd6 0x12e201ac6171d4e 0x6de69b84210eee))))) (q (q (q (q (w 0x3a9c3ad892d006a 0x170c48685f5083e 0x291c2dd89ff0aae 0x11a447d420180ce) (w 0x230c14884b884b3 0x174461180c908d2 0x121412c84b88193 0x3245a98d6307ce)) (q (w 0x5f43bb85571e5e 0x199431b40c9851e 0x1a5c514861b04e6 0xffc20c878f0d2a) (w 0x24b451986170192 0x42c1148ce71d4e 0x32652189ff07a2 0x24b46428cad1465))) (q (q (w 0x32412dcd370336 0xf444ff890d0402 0x19c52385bb0b86 0x326753892680cf) (w 0x23ea033c39f00cd 0x28a2100ccf10772 0x3d5c25c87790cde 0x45c08d87a50086)) (q (w 0x2b8441487af0316 0x9c603f89d5166a 0x1db47ce832b030d 0x201c4298ca1085a) (w 0x3a9c496877704e2 0x28ec1e8822919ce 0x155c03d89ed13aa 0xf444ff890d04b6)))) (q (q (q (w 0x1fc2cb8a2280f7 0x2ae408b89e50452 0x1ec1b3800507a2 0x19c2dd85c30b7e) (w 0x31ec2f68840830f 0x2b3c22d8ea7124e 0x185c00285570f26 0x16fc03d818706ce)) (q (w 0x61e03385bb0b86 0x51e483814711c5 0x2ae212dc5ef1f3d 0x61c1b38005028e) (w 0x16ec2e185bf00f6 0x389442d407b80ce 0x209466580e8830f 0xaae6eb85cf0a22))) (q (q (w 0x32c074865905bd 0x12c4267851b19a2 0x3d0432340cb8812 0x387216ac75f0aee) (w 0xbe620489650fd6 0x1f743e2804b1b95 0x34cc17dc7cb1146 0xbe419082df0ef6)) (q (w 0x195c13382d50db2 0x8a451d85f51452 0x27b403f841f1466 0xf0c1e683c10812) (w 0xa5474f42d58336 0x80430d875f0c9e 0x28cc2fa841f05aa 0x17cc28384850c2e)))))) (q (q (q (q (q (w 0xaac25985990b3a 0x66c1e683c30196 0x275451d85f503a6 0x28cc48685650452) (w 0x339c03d8a470ba2 0xb5603389ed00fe 0x151408b8cd30f39 0xac45e1822f016a)) (q (w 0x804514865704ce 0x339c1148aa11486 0x185c62589ed00fe 0x28a41008a428603) (w 0x346a187c6570cb2 0x7342bc83b31c22 0xac411780b5199a 0x321418083c1061e))) (q (q (w 0x24b46258c23097e 0x159411489ed05aa 0x1744519890d0aae 0x185c033807b148e) (w 0x3a216ac90d0946 0xbea074c3370a46 0x28a43bd8d3304ce 0xbe4100832105be)) (q (w 0x167418780e91486 0x32c15584b30b32 0x66c20483cd0786 0x275451d807b0bb6) (w 0x1fc67385650452 0x28cc16a81b313da 0x3ee441140cb80ce 0x148c57284491c5e)))) (q (q (q (w 0x8a452182e9066e 0x18a437542ab80fe 0xaac11482b1191a 0x155c6b18c4b061e) (w 0x185c0d989ed19ce 0x131426780988563 0x174c2fc85d71bae 0x358c18782ab0562)) (q (w 0x339c065892d1896 0x28cc16a81b313da 0x8a44ea8a3b00ce 0x1ec52385570aca) (w 0xa0c4574099921a 0x290a065cb3f09da 0x1ecc68b880b188a 0x3e6c0c5825f1452))) (q (q (w 0x27b4673807f1786 0xa0e09283cf0452 0xa0c55c86391959 0x28cc0d885570302) (w 0x1ec52380670132 0x197c35383b68133 0xf0413b42838c36 0xa0c5218659188a)) (q (w 0x28a4542887d1016 0x86c3d687b10f66 0x8a42fa89ed0e46 0x9ac4964283825a) (w 0x17942018409080e 0x17d420f875f0552 0x1ec52389d51476 0x16e42d689cd0452))))) (q (q (q (q (w 0x27fc2de890d025a 0x27341418a430132 0x1ec523809913fe 0x1c62135c0671466) (w 0x107c3af80df0e7e 0x16e44ea8a3b0bea 0x17e452185bd121a 0x2734096822904d6)) (q (w 0x1ec523809913fe 0xc543f040df80ce 0x37c62d87b91316 0x24342fa841f1486) (w 0x273451982830b7a 0x1ec523809913fe 0x1dfa06fc61700ce 0x8a41338a990f42))) (q (q (w 0x3bf447d426b825a 0x9ac514831d0d4e 0xf0422a88c30a96 0x74c0cd84091b6a) (w 0x19a423f812d0bea 0x12a42328a288557 0x152c0448baf04d6 0x115467488c30b1e)) (q (w 0x4b40cd84090782 0x9ae141866908fe 0x2d43ca8cd30195 0x8bc64688fb0d5a) (w 0x187c13386751186 0x185c62582c3083e 0x1dd418e88408197 0x11fc62580cb1452)))) (q (q (q (w 0x9ae155826a8197 0x4b42fa80cb125a 0x67425c40cb8506 0x2d41858795039a) (w 0x312c11788fb0d5a 0x101c72042ab8a96 0x115417583cd184a 0x8a419a81af00f2)) (q (w 0x2102158c267025a 0x3234155822f0cda 0xb5630b8c4b0586 0x196c28c88131761) (w 0x230c03c82b1184a 0x28ec135892d05aa 0x1244096822913aa 0x28cc06582830db2))) (q (q (w 0xb5441788c28197 0x176c403892d15c2 0x28ec06f80cb0dc2 0x4b42dc85ad13aa) (w 0x28cc14185bd121a 0x291c04c89ff139a 0x30204cc06700f6 0x27fc2ab857b1a5e)) (q (w 0x4ca060c09911d6 0x2142065c9ed0b22 0xf341e183690416 0x159455086050782) (w 0x27b429186590b22 0x3042b580cb1452 0x291c033809911d6 0x1acc41340df80f6))))))) (q (q (q (q (q (q (w 0xc42105c61702da 0x59c0d684850da2 0x3441058c2311f6 0x312c0b6879d059a) (w 0x38920b3c6170c36 0x84128882300e2 0x86406f85d918a6 0x32c5148167125a)) (q (w 0x45c2b583831186 0x275451d85f5083e 0x264475807b148e 0x164419b85bd121a) (w 0x148c03386590182 0x9da010ca4313da 0x18141e0885510fa 0x148c32c85f51542))) (q (q (w 0x39543ef40719486 0x2014404885710fa 0x101470c40cb866e 0x314c0658c450856) (w 0x28ec10c80710bb2 0xcdc2dc85ad13aa 0x327452185230cb2 0x32a06fca470b22)) (q (w 0x275451d86e10bae 0x6b652185b90b5a 0x21472b82970fc1 0x230c0b38dd10916) (w 0x5b40d680710456 0x327451480df125a 0x164432c85230042 0x19c2fa841f13da)))) (q (q (q (w 0x264475807b148e 0x290c06085bd121a 0x21e476540218c2e 0x226c11f8a511186) (w 0x195430f86951776 0x274c1e08bfd1486 0x290c19b85f5083e 0x109451440718432)) (q (w 0x8b40b6853c810b 0x45c2b58071125a 0x3042de890d00ce 0x26447588cb010a) (w 0x1c603d8a470042 0x28ec7a28219008d 0x290c51988cb010a 0x2104687886881bf))) (q (q (w 0xe543af8a95146e 0x37c4968c4b02da 0x84465847f00e2 0x291c03385f5083e) (w 0x243404c88eb00f6 0x185c51980c10b7a 0x1c609989ec8043 0x230c360833512c9)) (q (w 0xf044378fa5057e 0xfc0cd846f04fa 0x345c32f86a71cbe 0x291c0388a290c36) (w 0x230a038c1170aca 0x37e32b8383046a 0xdc01f83f904f9 0x28a468b86a71cbe))))) (q (q (q (q (w 0x1c4496822d01be 0x45c2b28a4713da 0xf046748fb280e3 0x12e206fc6690336) (w 0x8b40b6808b0126 0x1c446580df125a 0x19c08b85670ad6 0x264475807b148e)) (q (w 0x1c606085bd121a 0x230c699823f02f1 0xafc37087ef0d82 0x2014428889d1f4a) (w 0xfc5e6846f04fa 0x197c3538e5f04be 0x3274514861b1a2e 0x28ec03389ed0b22))) (q (q (w 0x23ac03d8a4713aa 0x16f448685650132 0x7da01fc0710182 0x5b41618a951a1e) (w 0x232c06f892d1896 0x1ec5238021007e 0x16f4486809911d6 0x8630b8a330182)) (q (w 0x249a01fc23f15d1 0x274c5108e5d04b6 0x1a2c0a383cf0446 0x2b3c55c85d1022e) (w 0x148c19b80050f26 0x3a451840718c2e 0x5b4329408b800a 0x22f411f808b124e)))) (q (q (q (w 0x15ac471838302d2 0x16446c78117025a 0x142de890713ca 0x1f44629408b8c2e) (w 0x1a2c27782fd00a2 0xcdc114860d1696 0x22c6fa85910a46 0x27946c7807106ce)) (q (w 0x28c44e58a2d00ce 0x4ea028c021000a 0x241a038c5570842 0x36b451080711f62) (w 0x1c60028a31066e 0x22e002812d1be9 0xf341e18dcd1dcd 0x272c516819b12ca))) (q (q (w 0x2a340ee40999462 0xdc43b9845d1872 0x1d47d5885700da 0xcdc1338655008e) (w 0x229203ac5930452 0x101c45e80971e4a 0x241c2dc82a916c6 0x28842c982290b7a)) (q (w 0x28b44e585ad00ea 0x5443848b18812f 0x25c2e8858d0b12 0x5f403a8a210cf2) (w 0x312c2d689cb145a 0x185c00285bd120e 0x22c04c89271bea 0x1c41b385ad0b72)))))) (q (q (q (q (q (w 0x19c518833700a2 0x84002807b146a 0xe8426f836480a3 0x19cc2388db502fa) (w 0x1e4c5678d2f0e26 0x1421e87430aae 0xe0c45e40758c2e 0x2f1c2958651016e)) (q (w 0x238c0b4822d02da 0x164408b812d0ad6 0x66c493843d13ca 0x16b42de89070a52) (w 0x28b43a185b91396 0x18d2045c617000a 0x34043818d670df6 0x32745108ed70d4e))) (q (q (w 0x241c77a82c50116 0x279403a83670b7a 0x28d40288743087a 0x1403d80670bea) (w 0x2102010c6170042 0x185c6258f250ad2 0x10f426f86a280a3 0x43c50a40678c2e)) (q (w 0x238203ac021000a 0xdda03dc1f907de 0x2ce2045c74f0d42 0xf4403d409787a2) (w 0x238c1f7892680f7 0x45c2b185e907a2 0x55c00287931572 0xd9a04cc3670c2e)))) (q (q (q (w 0x8403a80991af2 0x2de1fc84e48133 0x23c25c803b09fd 0x1e740e68789033a) (w 0xd2c1fc82c5045e 0x3d7201dc6170166 0x6a060c82f1682 0x8bc2ae85ed01ea)) (q (w 0x842b140df8c2e 0x1ee73b807a81eb 0x4ce46481af114d 0x99c09984090ed1) (w 0x186410383d100f6 0x150400c860f1686 0x18fc3a7808b1082 0x1c447d2407b9502))) (q (q (w 0x163438484ad08ea 0x140be8a9b0862 0x22e2f486110c26 0x2882099cd2b1461) (w 0x8cc09980050116 0x4b41f7408b800a 0x1447189270267 0x55c03d808b07a2)) (q (w 0x3d404c802100ea 0x10246f240758742 0x1d603a839e80f7 0x14046d6845b0219) (w 0x64c37a815506ca 0x155c5678ab91a5e 0x52204cc367000a 0x1c5c16986d7144a))))) (q (q (q (q (w 0x7d467f869d06b2 0x18fc42086ad0a82 0x185c0f68745000a 0x18c1498dd281eb) (w 0x12b4382870d1f7e 0x5f430785890b1a 0x7b43a280050bd2 0x3d4271410d8c2e)) (q (w 0xf3c2d3413b883e 0x1449389070812 0x43435e813b066e 0x4f2086c56302ae) (w 0x2641cf810d0b92 0x1d61d080750042 0x1d8c3a481c505dd 0x362401780999572))) (q (q (w 0x28744ff85571c2a 0x1d4519802100ea 0x102458b8b4c821b 0xf4412e892d111a) (w 0x1d450e89ff0aae 0x1d40868a470042 0xcd445f8422821b 0x2afc00c83c11186)) (q (w 0x24b444688fb0812 0x23ac1bd81a9103a 0x1a443d6413b8e92 0xcc43d6867c827b) (w 0x25440c8a2913da 0x641f488c305e2 0x23ec55f86ad0a82 0x185c3a481a9103a)))) (q (q (q (w 0x369c4468bc08033 0x9141aa85e90882 0x4b433e88c31a72 0x4ec00c409591d6) (w 0xa1465c413b91d6 0x11dc5a583ff1c9a 0x1964755822508aa 0x3a544f688451186)) (q (w 0x8cc6258611095a 0x51e19b88eb0bd2 0x11fc5cd888f0109 0x215c57087231466) (w 0x223470b8805100e 0x4b4042c147125a 0x4ec521833711d6 0x1d40108a1d021a))) (q (q (w 0x52620f829c828f 0x1e5c405817d0185 0x19f4061c7b10f66 0x230c7c582250676) (w 0x143c2568e9513da 0x17a41198c4b0c22 0x251c6798ec682cf 0x199430d8c3b1dde)) (q (w 0x8120b4c28f0d66 0x20fc136880d0f8a 0x28a42278ba71532 0x20942e6859d02d2) (w 0x2d3426283c11e8e 0x28742e885e70882 0x4b44ea8a3b0042 0x27b42048a430e3a)))))))) (q (q (q (q (q (q (q (w 0x2fec15c416980ea 0x3bbc25c8eed04ea 0xa3c332861b0ab6 0x11dc0ae8bd682f3) (w 0x21042878b8b0862 0x6b612284450c22 0x6be33e8bd31a49 0x230c12285370359)) (q (w 0x28a4774844f035e 0x28cc0b48d4902f2 0x4b40d889ed108a 0x59c496888d028e) (w 0x23ac086813b1486 0x5a603a8021143a 0x311c46182451b49 0x207c256831f0676))) (q (q (w 0x5e62e885e30882 0x1f9426484d50dd9 0x20242cd85df10fa 0x230c19d8e17103e) (w 0x28ec50e81791c62 0x6b620481b113aa 0x11041458b3f17f1 0xf5432683a51936)) (q (w 0x28cc23f8aa90ce2 0x22340b481ad0d82 0x1c744758167125a 0x2874086813b1486) (w 0x185c0a380750042 0x321456584b8828f 0x1d451940f781ee 0x8cc2f480f682d3)))) (q (q (q (w 0x23c43582d281ef 0x2d40e6819d033e 0x3440698b3f1082 0x8cc1488e9501ee) (w 0x30a047c6171896 0x89419d867d0a4e 0x8cc04788c31f16 0x23e4f68a430bd2)) (q (w 0x522061c54714c9 0x4f433e40f780ea 0x4f64f683d11186 0x125c3a084e90d11) (w 0xf44348881b113a 0x11242278eea835b 0xbd437e86c1035a 0x67465c81cd07fe))) (q (q (w 0x1a425c847706c6 0x2bc0598c31056e 0x5f400d828f10d6 0x27b42f489d51476) (w 0x19ac1aa854d01ba 0x211409e81690522 0x8450e82330186 0x4340a38a470db2)) (q (w 0x185c07b807511d6 0xf44475812d0d3e 0x1d40a38a47021a 0x37c3328de6815f) (w 0x2cc13987030392 0x15741c581a10696 0x28a44618e950036 0x27b442280811d76))))) (q (q (q (q (w 0x17a411984130c2a 0x4b42b28021143a 0x291c1e888eb021a 0x2bc3ac8a4301ee) (w 0x185c20f8075028e 0x24b4446807a8103 0x51c52383d10102 0x1ee03a88eb021a)) (q (w 0x10b40c283330315 0x20640287ad084e 0x1cec59f8f1d05d9 0x342c382870d0eb2) (w 0x1504703861702da 0x2a9c21884ad1082 0x24ec0b686130c22 0x2be120841f0bd2))) (q (q (w 0x186430985410881 0xb141fe40df8e92 0x14c07d818f01b6 0x25a06dc0b51b4e) (w 0x107c18f83530cfe 0x24b420f80b501b6 0x2fdc05040db948e 0x28a43dc865f0c36)) (q (w 0x215c0c88b011466 0x207c40281170d82 0x85c6208335169a 0x10240b780db1186) (w 0x179c2208b9f0a82 0xf44057892d0ba2 0x36e12080df148e 0x23ec07bc55d1a15)))) (q (q (q (w 0x36c30885350a82 0x1ec06dc39d0482 0x43603a8021143a 0x1a44f68477172d) (w 0x10d40c8803f1736 0x45c2b3856b163e 0x90471985a7100e 0x2e7c0b7892d0812)) (q (w 0x27fc22080b5015e 0x1ec0108a1d1af2 0x1d40868a43066e 0xb341ad8052807f) (w 0x4247958dd1058e 0xfc1e081cd03a2 0x1ec0578241083e 0x2d42f18e95021a))) (q (q (w 0x1d40108a1d0882 0x3e0201fc07b073a 0x169c1b683af1c8a 0x1c1439d410990ae) (w 0x28a408086b3005e 0x36dc3b88b4902c6 0xf041e683c31e8e 0x16740f2804b0212)) (q (w 0x1c746bc87e513fe 0x6040d889d51476 0x20142208b9f098a 0x2cd43e186c30d8a) (w 0xcec40f8a33100e 0x230c6208803042e 0x2bc4968409007e 0x17440868a4300f6)))))) (q (q (q (q (q (w 0x42603a8021143a 0x186c32780590141 0x28a44f688590322 0x34ac20986db022e) (w 0x291c3ac8b55012e 0x207c3608a330212 0x10242e88241083e 0x85c2208b9f02de)) (q (w 0x287403d80af125a 0xfc461833b0042 0xe7403a810d1486 0x3dc74a403f80f6) (w 0x9e4638855080b3 0x28cc0888b9f02e2 0x184408680af00b2 0x287403d8241007e))) (q (q (w 0x24b201fc02100ea 0xf3c2f4805987de 0x1ee48688eb024a 0x28742e4825d13fd) (w 0x1d401f890d0042 0x6a440e8840812f 0xfaa050c7490c8a 0x4940508a47012e)) (q (w 0xfc03d890d11d6 0x25e03a8021143a 0x3af207bc6390af5 0x219474a89ed16da) (w 0x2c1c4f641098c22 0xb2c4038ae10cfa 0x10c4084823b1186 0x9744ff817d0b1a)))) (q (q (q (w 0x24344758125079e 0xf3c02c810980f6 0xfc48688eb024a 0x25c5218021143a) (w 0x3dac496405980ea 0x1c5c36b8682812f 0x385405f8cff010e 0x1d244ff80171572)) (q (w 0x37c30585e30bce 0x185c05084410d5a 0x99c68b8a28817f 0xcd41ac836b04be) (w 0xe7409888c3083e 0x7d4204869d017e 0x924305892d0d5a 0x179c2f48441040e))) (q (q (w 0x107c05080df0e92 0x2d3205fc90d079e 0x24b4204820d079e 0x4c46ee40df8bd2) (w 0x37f44ff410d822e 0x4f6486810d01be 0x32c43e86c31b35 0x311456386591012)) (q (w 0x3a544f688c3073a 0x8dc30888650a1e 0x10c41e7809713aa 0x10c474a40979486) (w 0x81c11086111186 0x16d42e38171012e 0x2fc08680df027a 0x16401f890d0e3a))))) (q (q (q (q (w 0x25e0108075143a 0x12c3a084f50269 0x200c3e18a6903ce 0x377c08f812f036a) (w 0x24b41068409169a 0x8450e85d10bd2 0x1640c083cf1476 0x243404b8a470b96)) (q (w 0x1646fe8075007e 0x25c52385c913fe 0x8603a803f121a 0xfe002839b135d) (w 0x2954015404b8042 0x4a408d87dd0f02 0x3094371885b10a2 0x1aea015c52512aa))) (q (q (w 0x31aa02cc5db042a 0x1d639e8def1b1a 0x3dc204bc3db0559 0x23ec5198485052a) (w 0x35140118e9f0d66 0x185c4db83f11e82 0x28cc7bb81028197 0xfec49a88fb0d9e)) (q (w 0x185c1f88f410046 0x305c47980748207 0x230c62882e90486 0x290c6f789c5039e) (w 0x28a413386570206 0x1c1c38b89ed0196 0x35146a384a30d2a 0x26dc50e83f10046)))) (q (q (q (w 0x1f9c1f140238042 0x11b47ba8beb09f2 0xd1c680868f0e2a 0x155c01083430d4e) (w 0x2d4c49640758c2e 0x1aec02c84770ba2 0x2f3c03a8a43173a 0x62c3d687b110ae)) (q (w 0x1944f68ce700fe 0x1d62ab8021136e 0x32e4f68ce70919 0x15e4697846302e5) (w 0x28a406581039572 0x243410f812500ea 0x155c4758a1d0046 0x20ca011c6170096))) (q (q (w 0x1ec44298dd7179e 0x62c13885d30bae 0x15944ea8a3b0d76 0x1d602c865900fe) (w 0xa4c02b878b09d9 0x7ac61d818d019a 0x1d411388c30d6a 0x24b420a82310eee)) (q (w 0x6c4521871d00b2 0x27b401089b707e2 0x15e30b84a319ce 0x96c45b817b0971) (w 0x3a0c4968c4b0eee 0x11246148bcf10aa 0x15c08b8ae50cde 0x196403f8ce70aae))))))) (q (q (q (q (q (q (w 0x290c25189ed0a46 0x3cbc26d873a80af 0x308c05a86210ada 0x31440f580cd0406) (w 0x212c03a82271186 0x10540be82310eee 0x290c38e8059125a 0x844db83f10362)) (q (w 0x15c2518ce713da 0x2f1461440758c2e 0x1d408b8ae50892 0x1fc32c80571452) (w 0x290c25189ed19ce 0x8c6e388eb143a 0x392202bc04b0042 0x2d4c4078bcf08ee))) (q (q (w 0x24b42e887fb0f62 0x148c02c86bb0316 0x27b4673807f0cb2 0x275451d861f00ca) (w 0xf2202cc5570aca 0x1aec6598bc30f22 0x1d6092821f00fe 0x32e30b85570205)) (q (w 0x32c4f68ce700e9 0x1645148c5b04ce 0x49410f89d51476 0x24342e088eb121a) (w 0x8c6e38a4300ae 0x8e0258a1d0042 0x15e11884170875 0x8403ac397136d)))) (q (q (q (w 0xba433784b88207 0x29ec6118760821b 0x12c0118102823f 0x4be02581028047) (w 0x2e7208fc0b3023d 0x16343d88477179e 0x23ac50e89ed0e46 0x142c369413593fe)) (q (w 0x230a0a3ca330f72 0x10dc25c849d180e 0x3eb459586950d6e 0x1c14386873b0e72) (w 0x316c519847f16a6 0x80c0ce8135028e 0x312c20a817d0afa 0x17ec2ed892d0462))) (q (q (w 0x23ac09689cd0ba2 0x27fc2de890d07e2 0x8c521812f136e 0x185c0258021143a) (w 0x1bc436186a4826b 0x98414f82a31d1a 0x21543c0887d177a 0x4b43028c2510b6)) (q (w 0x308c7b188fa828f 0x90c625841502fa 0x17540448e2282c7 0x141c285872d09ee) (w 0xedc61b834f186a 0x198c0bb86d30da2 0x28cc3dc861b1316 0x24b427987ad150a))))) (q (q (q (q (w 0x143c28b8bb102c6 0x1aec4f68f25028e 0xfc438e89d51476 0x4b45b188c30486) (w 0x22630b861f1486 0x23cc382864110c1 0x58c61d873b1e4a 0x854496817d0d6a)) (q (w 0x230c12183f10112 0x290c4ff812d16c6 0x22650e88eb139a 0x33620a3c4670c09) (w 0x2d462881cd033a 0x90c1f881631096 0x3d3c27941699186 0x145c5d88169125a))) (q (q (w 0x844db81470a1e 0x16e42d689d51476 0x290c5b185bd121a 0x4b45148c9d13da) (w 0x58c29f8168828f 0x27b40a38215125a 0x230c0448a29193a 0x290c097813516c6)) (q (w 0x16b44e68021136e 0x2434475812d0b72 0x287401189ff0b7a 0x208446140898096) (w 0xe5c1798677025f 0x22433083431452 0xfc4475812d139a 0x8c4ff85bd121a)))) (q (q (q (w 0x8402589b7143a 0x26c0ff40238c2e 0x8c40ba819d1062 0x1a5c51440898c2e) (w 0x17c1f9810d03e2 0x2d4c448887b0406 0x224138841502fa 0x24b411884d113da)) (q (w 0x17442fd85d70bb6 0x275451d8021136e 0x170c48685af0b7e 0x291c2dd89ff0aae) (w 0x23ac01181031486 0x7ea04dc04b143a 0x36fc02b80d50382 0x96c3278ae50daa))) (q (q (w 0x186c14c848b0bde 0x155c0868a331ac6 0x170c48687770462 0x26dc20a85bb13fe) (w 0x104202bc17d0042 0x230c21d81eb019a 0x99c3f889c50782 0x15c5148c5b0d2e)) (q (w 0x26dc118841502fa 0x24342dd89ff0042 0x15e30b8a430b86 0x19642918b7f15c9) (w 0x1644f6811700fe 0x1b0c5d8405980ca 0x95c3718ed31aa6 0x17c465689ed0a46)))))) (q (q (q (q (q (w 0xf0446182431ec2 0x99c3f88a33138a 0x1645148c5b0d2e 0x26c02b892d042a) (w 0x275451d8021136e 0x16ec4ff85af0b7e 0x290c52385c3121a 0x23ac01187570206)) (q (w 0x13f202bc04b143a 0x16669b8a3308c6 0x2434475805719ce 0x291c2dd89ff0b86) (w 0x185c0258a1d0046 0x22455a858c80af 0x3d4a04dc6171a6e 0x3564f688c31f16))) (q (q (w 0x3efc06a824305c5 0x356004847707be 0x10546b1817b0819 0x19445684b916a6) (w 0x43604482310aae 0x1f743c0801d1169 0x2c5402f88230972 0x224423b8203193e)) (q (w 0x9c45a9841502fa 0x275451d807f0cae 0x76133892d0aae 0x27b469b8c850135) (w 0x2240868a29003a 0x17ec2ed892d0462 0x26dc2e885f70bf2 0x24342dd89ff0042)))) (q (q (q (w 0x17b46b1401d8b86 0x2d4a02fc5570402 0x2d42b6409b99ca 0x43630b82310a8a) (w 0x2b9202fc05f1465 0x504044813584b6 0x17e456805f0972 0x80c0d0850504b1)) (q (w 0x10540be8b530afa 0x27b2044c2310aae 0x358c51941479a6e 0x24342ab80890972) (w 0x26dc2dd89ff0b86 0x17bc00740898042 0x89c015400f8bda 0x2b144f6402b80f2))) (q (q (w 0x12e408688c30056 0x28ec0448c23001e 0x17c514855713aa 0x243402b8103003a) (w 0x291c2dd89ff0b86 0x844db88eb0046 0x24343bb804b143a 0x291c2dd89ff0b86)) (q (w 0x3e0258a1d0046 0x326202fc48b1465 0x22dc316862f1f7e 0x2b945398bc90402) (w 0xd8c71e81a3034a 0x163c02f84b90282 0x155c03288ad175e 0x10cc37f405f8c2e))))) (q (q (q (q (w 0x35459286cd0a1e 0x2f2c248858f08ee 0xcb402640658c2e 0x1ec442b8a551072) (w 0x1940ae87af0f5a 0x2b453184bb013e 0x230c12183571ec2 0x26dc03f86570056)) (q (w 0x155c4ea8a3b0042 0x99c49682150db2 0x27fc0a7800b1452 0x291c2e1890d0b76) (w 0x24342dd89ff028e 0x1e0a026ca470b86 0x26dc02f804d175e 0x27fc2e1890d0042))) (q (q (w 0x15c081801d0b76 0x291c50e88eb001e 0x156a026c04b0046 0x17e519865f0c36) (w 0x18bc28384fb0df9 0x29cc5e488b70c5a 0x38f40d181a515ca 0x17c25c814106c6)) (q (w 0x185c2ab88ad175e 0xf8479581c880bf 0x2c1218f61015a 0xac0a3400b829e) (w 0x275451d800b1186 0x1f6c546894c8017 0x46c7518765096a 0x28ec021877f0252)))) (q (q (q (w 0x1fc133821513aa 0x14247b340658cae 0x28c0a081a50be6 0x90c1ab80650972) (w 0x28ec248802b1186 0x23ac4968baf13aa 0x6940a8402b943a 0x10843a68ab500cb)) (q (w 0x2ebc01589ed0b16 0x36d402f8a290016 0x844db800f009a 0x170c48685af0b7e) (w 0x742dd89ff0aae 0x8c52380570206 0x185c0258a1d11d6 0x1d3422d80648017))) (q (q (w 0x13f45d7858b0972 0x2c6738d370842 0x155c2e1890d11d6 0x8c52385bb13fe) (w 0x2e30b804b143a 0x27fc2ab8d2f050d 0x364523890d0b92 0x3e0058021136e)) (q (w 0x762f185e70b45 0x31c44b878112bd 0x27fc1ee801d1452 0x26dc06c8a470b92) (w 0x2434475800f0042 0xa1a007ca430016 0x3be2011c557115a 0xae1f680d702b2))))))))) (q (q (q (q (q (q (q (w 0x17842778c091c59 0x215c3b587be8097 0x155465887ad04c2 0x652026c07f025a) (w 0x3f3202bc839179e 0xc145b8405f8d8a 0x226444183bd0fba 0x1f643b5805f0dde)) (q (w 0x12c02b88930fe6 0x230c52e83390a4e 0x16cc09689d51476 0x12e32c807f0b8a) (w 0xfb477c803103dd 0x6c056827b1d2a 0x291c2fa80090096 0x5f420a820301b2))) (q (q (w 0x26dc2be81a1048e 0x2630b892d0042 0x243b0802b0971 0x5f42be8203033a) (w 0x40c521892d082a 0x844db800f048e 0x27fc4758df70016 0x38d402f40098c2e)) (q (w 0x1eb419786df14aa 0x396c6a98555009a 0x17142d986c50d86 0x10cc0e8402b8cb2) (w 0x2e346e5404b8062 0x413287cd009b 0x4b4361802b1cb6 0xdba000c65900fe)))) (q (q (q (w 0x21f4373802b8e3e 0x1eb43d8885700bf 0x17a032c659025a 0x1d04451889f0f02) (w 0x155439181d903ae 0x1964248812d00ca 0x7c4569876a80bf 0xc9419786e50f7e)) (q (w 0x21f401586e880cb 0x4b43d687b110ae 0x994026402b8cb2 0xac2aa81611aa6) (w 0x144c72d87cd00ca 0x24000c00100be 0x28ec03f86591bee 0x4b4521810313aa))) (q (q (w 0x27fc2e285b311d6 0x844db80d9148e 0x1b4c1ea40098016 0x244f68d3f0cc6) (w 0x91c519861b0046 0x2c01089b7001e 0x19646fb80008013 0x4b44ea8a3b00fe)) (q (w 0x28ca000c9ff0b66 0x27b4015c6d30f72 0x7449684c50002 0x242f385e90882) (w 0x291c521810311d6 0x2c01089b701b2 0x15ec0a782868013 0x13610d89ff0aae))))) (q (q (q (q (w 0x38c430883171185 0x1a5c123804d13da 0x844db80d9148e 0x2026c2671486) (w 0x3645238a4307ca 0xb62000c021136e 0x27b400b89ff025a 0x24b42628a330002)) (q (w 0x1a5c02685e90882 0x3c0048a2918b6 0x26dc06c8a4711d6 0x40c521800b0042) (w 0x3dc0c98dfe8003 0x185c2ab8d2f0af6 0x18642e4852e8013 0x291c00b854713fe))) (q (q (w 0xb2007c75501b2 0x5843b280a508a6 0x1f543f9818302be 0x99c46b83730f5a) (w 0x178c00e830f1452 0x81c4618a330012 0xbbc5ec881d125a 0x4941ee89ff047a)) (q (w 0x291c4ea890d0b92 0x40c03f875501b2 0x26dc000800f13da 0x26475800b0042) (w 0xbba007c1a10af9 0x40048755048e 0x60058021136e 0x1401089af0736)))) (q (q (q (w 0x26dc1cc80018002 0x169447d40098042 0x92a005c5010b12 0x10e4004402d8eaa) (w 0x601080010302 0x19c461185ed00c1 0x149457a40098366 0x864f688c31f16)) (q (w 0x155c6da8d37050d 0xeb40828ab6809b 0x10b4577818b05fe 0x4946d486670376) (w 0x30d202fc229079e 0x17bc1dd8341167e 0x8bc625803b0036 0x3724523403b8c2e))) (q (q (w 0x4040af892d0076 0x28ec15d875f0ede 0x216c406822913aa 0x27b4530885114aa) (w 0x44db8a1d1486 0x2bbc0c5804500ee 0x17c48682290042 0x20343da87810f82)) (q (w 0x290c2918a6110b6 0x275450e89b713da 0x12e201dc0011476 0x1ddc5148a330b02) (w 0x584027892d034e 0x3d7c021806f0312 0x8a401d81290236 0x1e043e0805f121a)))))) (q (q (q (q (q (w 0x298442d880d0f6a 0x26dc4f68a430a46 0x451d89d5143a 0xec5d089fe8077) (w 0x27b45308851150a 0x28744db8a430002 0x260048a328077 0x260048e5d1259)) (q (w 0x244ff8d4d1741 0x23ac00083cf024a 0x147c3c886008087 0x1ed4405885b0576) (w 0x214475b404f8f66 0xc6418083150a 0x1143c3877102ca 0x2a140068a408007))) (q (q (w 0x11400182bb100a 0x8a4027818b12b2 0x4b41148429025a 0x2d6c5428a408007) (w 0xc4ff400d90a2 0x1244021890d0946 0x28ec0008a430076 0x23ac1cb89b713aa)) (q (w 0x3e446cf4003943a 0x216c3338da90c02 0x1ecc3da88571016 0xee1e782290f5a) (w 0x6ec3de8a8306dd 0x11403b87a5020a 0x397401d8f330316 0x409283cf0452)))) (q (q (q (w 0x26dc48689d51476 0x27b450e88eb072e 0x116625828c8087 0x62c181815f110d) (w 0x20343da842b030a 0x48c1e680ab10b6 0x8a40cd84090bb6 0x174c2eb8fbc80bf)) (q (w 0x2cec20384030d1a 0x1c94582889716a2 0x24b40228a4707a2 0x28ec000802100be) (w 0x27b436c822913aa 0xbdc024849680c3 0x216c42987b5163e 0x230c7c58de90a4a))) (q (q (w 0x27b44ea81d3008a 0x1f8c6a98188808b 0x1ed470b8303110e 0xf0c055885b101a) (w 0x10242ed8123079a 0x112032c2290336 0x1d6c01a4045991e 0x1944968045148e)) (q (w 0x18408b81290236 0x26dc4ea8a3b0002 0xd64f686d9143a 0x2d4617844903f9) (w 0x7cc3a888fb00d2 0x24b40be8de1045e 0x389c0108a4700be 0x401a89ff025a))))) (q (q (q (q (w 0x28744db822913aa 0xc02189ed0db2 0x24b201ac8eb072e 0x10e4db8e5d18b2) (w 0x10c4ff8d4d0ae1 0x4944db83cf0002 0x10c02c890c8087 0x9a47bc40458c2e)) (q (w 0x31841d584c70f22 0x1ccc2b786010c0e 0x2a14405885b05ae 0x1eb43d987b510ae) (w 0x3de202cc12d0452 0x38c406868d0f22 0x1804303883f0a42 0x1cc3d2800d1906))) (q (q (w 0x1644ac818b00d6 0x40e98c4b017a 0x1b6411489d51476 0x389c523812d0922) (w 0x166214892c801b 0x1144ff812d001a 0x24344db82290002 0x23ac00180350086)) (q (w 0x2432001c397143a 0xe5c4db80090946 0x28740018ce7139a 0x339c3be400391d6) (w 0x494065800993da 0x23ac000890d043e 0x365218003143a 0x339c0048cb516d5)))) (q (q (q (w 0x27b432c852300fe 0x15fc26d8c3a806b 0x58c31080b511e6 0x7ac64280cd0822) (w 0x89c49688c30fee 0xfc401a8207042a 0xc50e88eb0002 0x116472c40358c2e)) (q (w 0x2c7c5888e210802 0xf2c1b487dd14aa 0x4a442d885110a6 0x244ed8b6b1676) (w 0x148c03f8ce71476 0x130a022c9ed0cb2 0x17e30b841101d6 0x6c51481170269))) (q (q (w 0xf041f687f115ae 0x5f420a805f0876 0x854113892d1186 0x291c3ab8045040e) (w 0x290c0018001006a 0x23ac50e800d0aca 0xd600684a30c2e 0x2e6400f87ad12b1)) (q (w 0x2e6200fc21f025a 0x1164ff812d139a 0x20fc05487c10371 0x1e942b8878d020a) (w 0x1e7c303806d1872 0x4dc4ac818b0a3e 0xf6402287ad10a2 0x87c09684cb003e))))))) (q (q (q (q (q (q (w 0x28ec4ea89ff139a 0x2c8c10740458002 0x27344ff8001008a 0x5a2022ca1d1486) (w 0x230c0b1853f1e4a 0x132c004805900bf 0x44e689ff025a 0x1144868a1d1486)) (q (w 0x23ac00189b7006a 0x2e7465f85fe80c3 0x1eb440d88510aaa 0x1964f68b990a46) (w 0x18410a892d00be 0x27344ff812d0996 0x243450e8a430002 0xc4db8035008a))) (q (q (w 0x4b4032405f91d6 0x27fc0018001139a 0x28a2030ca1d11d6 0x1ee414d406585c2) (w 0x34c06686d511e6 0x30dc208834506c2 0x90c0be84150876 0x854214406b8c2e)) (q (w 0x184032806b125a 0x291c3ab82530782 0x4b426588c300be 0x290c00089cd13fe) (w 0xd4022890d143a 0xd64758003136e 0x1fc5308659030d 0xcdc11489ed0012)))) (q (q (q (w 0x24251800c8013 0x28740018a43006a 0x49a006c00111d6 0xd6a022c3cf06fe) (w 0x80c07e80b30632 0x34c299850d1e06 0x8bc47d8c2302a2 0x3c94032405f8c2e)) (q (w 0x164625805e80c3 0x62c0ae806900c2 0x275451d804f12b2 0x389c5238009083e) (w 0x243409684cb1186 0x290c50e8229008a 0x27fc00189cd0002 0x287401a88eb001a))) (q (q (w 0x8e40be8f5a8013 0xec6e3892d136e 0x1f3c42d8a470246 0x62c2e887ad0f6a) (w 0x339c010807f149a 0x275451d800113da 0x287410f80090006 0x32c30b88eb024a)) (q (w 0x854223400d921a 0x8630b840f125a 0x2d943df84c10c4d 0x216c04b876b0e42) (w 0x1ed442b8a551072 0x174c2eb87ad0f62 0xd603f8a4d0316 0x308a02fc4150231))))) (q (q (q (q (w 0x18a425c809b021a 0x1ddc0f9817d082a 0x89c46182310aae 0x1b644ea8a3b006a) (w 0x27b40108a4719ce 0x28740018009001a 0xd2030c00111d6 0x291c030892d042a)) (q (w 0x44f68ce70042 0x287447589d51476 0x3400486d90006 0xd62ab81b68043) (w 0x34dc3a68e3d0971 0x155c210804d0016 0x2c69b8bae8017 0x344db8021006a))) (q (q (w 0x181c28884808017 0x1ecc3da880b10b6 0x136526818b0043 0x44f68ce700fe) (w 0x128c11489d51476 0xc50e88eb0016 0x331c091400b801a 0x2034240400d842a)) (q (w 0x2cec5a888970a22 0x2a030c3d10e4a 0x1c8a005c557162e 0x87c035c12d17be) (w 0x17c0978a2880db 0x74c00f83c10026 0x4036812d13aa 0x1d9c5238dc7136e)))) (q (q (q (w 0xc4758a1d139a 0x4e004800b13fe 0x287400981df1259 0x4e00589ff11d6) (w 0x1b4009841f0085 0x28744e680030002 0x4e475800b13fe 0x26dc6e383f100bd)) (q (w 0x67c1a882d28087 0x16ac05181c70066 0x2d4354805319a6 0x185c1ab84b70a8a) (w 0x7cc6f0884080bf 0x2f7c2aa815d00be 0x10c52382530782 0x854113892d1186))) (q (q (w 0x86c514806b040e 0x24001800113da 0x27fc0968a1d139a 0x4c48688eb0016) (w 0x5f41d14043936e 0x175c313405f882a 0x2e8c3038c61098e 0x295442d856f0e42)) (q (w 0x1ae3d687b5150a 0x12dc07f8b1b023d 0x230c034854b06ae 0x256476c818b02ba) (w 0x1b630b8231025a 0x1b43d68f4500d5 0x4b436c89d50002 0x2e62035c25307b6)))))) (q (q (q (q (q (w 0xbfc3a0406d825a 0x213c15386c1067e 0xa6c034825f04fa 0x34425b83bf050a) (w 0x7ec2e88c2311e6 0x227420a857d06c6 0x4514806d0faa 0xb2436c88eb1476)) (q (w 0x5d40ce82311636 0x152c4db835719b2 0xc0c3a040739186 0x1a4153833f05fe) (w 0x308c47984b7050a 0x22742be83630ba2 0x1cc1338f450faa 0x152c1ab8cd9033a))) (q (q (w 0xf6c03582271186 0x17c52382530796 0x2436c80031476 0x27fc0968a1d139a) (w 0x4c48688eb0016 0x2142021c043136e 0x10c496812300da 0x27fc50e89cd0002)) (q (w 0x2932021c8eb0016 0x28ec4f687230042 0x86114812d13aa 0x70c02fc1f30555) (w 0x2e62035c0c11186 0x230a036c12d0002 0xf043d68ed900be 0x291c000802100d6)))) (q (q (q (w 0x164036812d1c4e 0x4c48680430452 0x2c4ff89cd025a 0x287447580010012) (w 0xc8c07340038006 0x2940c18d5303b6 0x1862004c19700f2 0x2e1268bf11d2a)) (q (w 0x28ca009c01d0045 0x3e2c7054021805e 0x456c40239186 0x28a413383a68087) (w 0x10c486801300b3 0xc06c8a470002 0x10e2ab8b171486 0x17e000812d17bd))) (q (q (w 0x2d4c386805d0719 0x2df4555405d87be 0xc346288b830a4e 0x15f40cf84150406) (w 0x15a035c6170c36 0x15c441d887d18d2 0x1b632c83390a4e 0x3a5425c804b01fd)) (q (w 0x230c00d80b3019a 0x186c035843b00da 0x80c0ce81a100ba 0x19642f484150afa) (w 0x12e30b824713da 0x1d04390859f08d5 0x20d441e8a69112a 0x7640eb81d50ae2))))) (q (q (q (w 0x15540ae804b125a 0x1fc4ea805f0e46 0x1d9c4868a4300ca 0x37dc56b83cb0782) (w 0x4475812d13da 0x364523804313fe 0x10e4db80750006 0x12e536843111f5)) (q (w 0x17e53684311081 0x1a4a032c6170a39 0x185c0a8406b8c2e 0x1ce30b8cc880db) (w 0x2e0a041c61709d9 0x185c31940898c2e 0x27e30b86be8137 0x1baa00dc6170035))) (q (q (w 0x185c16e40a38c2e 0x2b630b8d0e8153 0x1282008c6170021 0x185c55a40b38c2e) (w 0x31e30b84de817b 0x28ca065c0790421 0x4b402c8d49084a 0x290c475801713fe)) (q (w 0xc00080d9148e 0x3342f3802a819b 0x364523800100b2 0x5c4ff812d1486) (w 0x10c03a88eb0006 0x2b936e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429167669),(1,1117015867319844917),(2,2040039),(3,16644874292),(4,209545721437641264549790070326902288176858230453051405),(5,9445849982156366422161),(6,29319845722898131360858120),(7,8191340775255888355485),(8,70126220901799928511668356),(9,9150616508584093720733),(10,131956026753228),(11,123709488275657),(12,344406966280476909900281578801979237662745),(13,8191322737215597158545),(14,1031448024693006549),(15,16118755648478779935771865851600543769),(16,9150666042682100564100),(17,693321382779975257163095547924),(18,16711843924),(19,566271067727769698161454721922625295523881),(21,9150666042678207578165),(22,1085491219684401305),(23,8855477605106101403780),(26,968391031363199133),(27,344404972195062126309302970515140974649385),(28,116561655931021),(29,382494994657700522188651128720237527277593),(31,2039872),(32,34714767393885434938667962935482419152891448508460),(34,18777211640048611644654460030414987289),(35,1030000268751005144916731174944),(36,2619734912536380850180),(37,9150598488687287804054),(38,9683530058697894583960093926963115282459294597128),(39,382496157914750901032777114675473468006432),(40,626466878814580619261129179281),(41,7674638256168252833927),(42,118211795296391),(43,578519572984266187911566877975555760005128),(45,14295793843),(46,4665503919204469264037075410346025),(47,1013428127350202518),(48,170158797699034920987505373682814163427360),(49,109414159106183),(50,103915527053364),(51,5132066196709482478153012404748341),(53,139100905914420),(54,981902929958609095),(56,5050914267515744940633391337218089),(57,1040453574142902404),(58,16643522600),(61,614086269791118155807495561269),(64,4638708826538273854579366919042293930108592148),(65,1139540459775164573),(66,1551071084913214939854892225350544584137068303460340015124),(67,8523364153081954738308),(68,67101803230256677629698198),(69,41377089704248386253029901419254554665),(70,707149264204210309),(71,189339732045078351527272994469790233179020428952535065),(73,7416311779893550694533),(74,209543987488019011464481895888490217178371384211316776),(75,11363757328498583478292),(76,9335137992516717682845),(77,8191129075284660371601),(78,110511187370024),(79,1153060609002422324),(80,1139543211977195735),(81,1040453574142976132),(84,999917329071644804),(85,33249039131141550371225632),(86,950370032562618505),(87,74961702819301519726420033),(89,71335220521904399715983500),(91,9335083920729994043432),(93,4612140917726900461600),(94,968384434159108228),(95,5132063720829440800849273675063349),(96,26598766378489943393730577),(97,8892344071655152418975),(98,389300641935207681905832873525591345864708),(99,42041886283444080461029501259199078453),(100,8486213911373505110069),(101,84626320145663420233056273),(108,16980385985),(109,614091105568183591168855515189),(111,614086269791118105773072424980),(114,2109588500407897874208609993408520),(116,34155733468820477583892511),(118,11806479192864413949969),(119,118211794952263),(120,8855477605106303254674),(121,8892375595753301155976),(122,5132066196709519371629614883840041),(131,1080982122364346502),(132,5030594719708922257809493040046133),(133,1117010919383343128),(135,139103657795741),(136,8855477608954727702660),(137,84628054328772926913060881),(153,3136239259495308714009),(157,42041866001034779040561752997332787253),(158,614086269495704536596297031733),(159,86321663205428),(161,117107988783156),(162,42041723999409961619228518870584369305),(164,1116976274834104361),(165,7859119205505676902453),(166,86321663090740),(169,117107988668468),(170,5756068780064155664437),(171,138555176222816),(173,14295392308),(179,344406965955933580516107795920302276780057),(181,9445818456959444295825),(188,2765598695804617712436211469892192942686535712),(205,436884902009806879),(212,1153060607929049303),(223,2150158270771006118226982751887364),(225,76473450389646657709121681),(229,4362502177),(240,1044947826982305928),(241,15385039467768931754009),(244,37782658488106155097006109),(250,1139543211977056444),(251,8892371093253386739848),(269,3726625148993387438105),(286,1153045214094958751),(298,2039860),(301,8449613206687674048671),(302,123709488275615),(311,10773348923201055662084),(316,1040455223410811033),(318,774709854475821097),(319,227807566732794247322431307784),(320,1026915284114505769),(324,1026874044844417049),(327,15503515688),(333,1035923583015108649),(336,240188176162170665285282242577),(343,1002834193910422539211580317702),(345,235299515310100),(346,309519165960628743625435750425),(349,122113314206249757130006560),(350,65893393982529255817584773),(351,8892402627796626940069),(352,60452046801771206751461407),(353,1117025213370474697),(357,11806425149670160539665),(359,138555311251631),(360,1153060609002528820),(365,999917328065093785),(370,240188176162224716726678061085),(371,1031444175261311109),(372,1080981019094589574),(373,3726535069304258691113),(375,1153054010859249824),(388,959382182841000069),(393,3657466509564386253091740805359641346506563602),(426,132503030603816),(430,1466420),(431,968361341596360756),(434,8486470664937689759878),(441,11363757328497979400217),(442,8458160992990821851599101795672105),(443,1121520016971981000),(444,12684795956),(446,846774597487591476),(447,34155880939179279103795225),(448,9445813953359347163281),(450,72544072590566583067730086),(452,33853944789819433645621292),(455,1581108),(456,426024),(457,1253428),(458,968387732828315801),(462,1253416),(463,2039848),(468,99135643833552435346219033),(472,2292179710789637652135441617723417),(474,633901773564567417595610333224),(506,594281042108519126278685900950),(507,139100905775156),(510,623979814585573784367605579829),(521,9445849982156366487712),(528,118211594494087),(532,29319845722927818644643860),(535,77380144799411770892738717),(536,123709756727446),(538,61963351925008394980835468),(542,139104932995273),(543,3136297812335899353094),(544,1117016417613045964),(545,8560302679977648242821),(550,1445706063827083332),(552,15089819494548301324294),(554,26598766387497142648471569),(560,954873082366664793),(576,435579043897374348013737594402126755700777),(598,123709689569481),(599,5030631862446118527668895565807657),(602,15053020595190753755202),(604,9798992004),(606,132506789158952),(613,279803768724218845756121055249),(614,8486254462465070981161),(619,16711745608),(622,67103463518287554891948182),(625,16712073328),(641,1245208),(662,2271892347914856037619194541916176),(664,72544072541028086879649945),(673,1013431975707615377),(676,122060220391571),(681,562996686222499865),(684,16711680064),(685,1044962122311327879),(688,16711975012),(689,16711942240),(706,67405547466815706261233797),(720,8265109732204750291094),(724,626470506219336878835113705648),(728,519970067997303138912428745599190470869036),(731,15384863813639971528733),(752,262472306053458110236139733022),(766,1966192),(772,8892371093253386739845),(782,15436906723),(785,257513593465923039463133675537),(786,70126220946838673094656133),(787,277331515718263861816842534956),(789,118211795460148),(799,1121528813467656399),(802,1139543211977195725),(824,128108608430120),(832,8855486620552901754921),(834,26598766387497142648487953),(835,8855477612803018793113),(836,2535578531065224425210870703341584),(844,9335174030109158121524),(845,1153060607525888052),(858,626470204172367430310606119057),(860,76473450434668909953187892),(889,7933000730450963374105),(890,5756068781163868618805),(891,262466260059102798556430442500),(892,64383048229635076452810805),(903,2040022),(909,34154552751087973879250964),(913,693321382779709518946624544788),(915,127008023158919),(917,14020088505352482988085),(919,9482765988851342614706),(920,126035128817741066922369077),(922,136905372737737),(931,37782510954694210551939132),(945,9335137992516717682876),(949,1387177408666705940),(951,1823994134176776196),(960,3547445),(961,122060220833942),(962,1031448024156119190),(971,3481873),(972,214),(977,15369674953),(979,3514653),(983,84628386370159656816549910),(985,3514649),(986,3547417),(987,72846562295392469364818062),(989,3416349),(993,3383583),(998,3252519),(1001,1711436585461653596),(1003,137454121820307),(1009,1783483730447679532),(1022,227056533880894),(1024,107),(1030,3547457),(1034,4612100396326914007069),(1039,4058707070319363227680),(1045,1139543211977195721),(1046,9335137992513898651700),(1052,3481897),(1056,14631420108),(1057,435580207154340540889419202633322809311236),(1058,1117002668951937109),(1067,3416373),(1070,1878051628054650948),(1073,1835104),(1076,1067465825119158408),(1078,6247489767446155594001766844694581),(1079,7564011833272793464977),(1080,250085953045702788528489005064),(1082,6936777500419930759220),(1083,72544072541028086879297605),(1086,3481969),(1088,1008893188150665249),(1090,309514329519480522161764343856),(1092,16912449632),(1094,1116979579207557153),(1108,8892371098750474723463),(1109,1116978479695929377),(1112,10367525081371348901908),(1116,77380587570814080538353814),(1125,1040449724912705683),(1149,136354073264332),(1156,968378385436033177),(1176,9335137996365679403184),(1183,3136239255646682480669),(1196,84628386424209449414762518),(1200,15385147562958430838861),(1202,495449289687171103),(1203,250090487439953610268752379912),(1229,762642399272778219490095046676),(1233,4612194975767178092576),(1259,136349240836228),(1307,9445872506201817268374),(1319,6383316631413488566420),(1322,3416445),(1332,3383679),(1334,1013428127551529110),(1338,1387141674135953433),(1343,176475173322772),(1344,136905372770529),(1346,3416405),(1349,1153045214094688415),(1350,3514721),(1354,1040449725517078678),(1364,1040455223679312073),(1372,14430150804),(1375,1153060609002676412),(1377,2793781),(1379,279804976653788186213557207060),(1383,14430150852),(1390,4612100382582011887636),(1392,3449113),(1400,229252201357332),(1401,16710533144),(1402,240188176162202172338382995464),(1409,3121473),(1410,4612100385331395133472),(1411,136353871896775),(1417,11806479192864883712025),(1419,14295908373),(1422,1441205211434975263),(1423,3449161),(1424,2892105),(1425,13023838213587014688797),(1428,89464237222577361335427080),(1434,3449129),(1445,2292130184724220264900957787332628),(1451,3514697),(1459,15385039471619571621961),(1464,89464679944432381115809817),(1469,812119194395110487953636663321),(1477,123709756727494),(1480,563000535318700052),(1481,4612100396326712680473),(1484,1878051628054650900),(1485,14430027923),(1486,99136086609449551411879961),(1487,8301958157964865118341),(1494,26599504284276740992434184),(1495,136353871487108),(1500,279807093712985204193801805841),(1503,131402243891334),(1507,139104932995304),(1511,3481929),(1517,563009331411771440),(1519,1265562078732263444),(1526,9445746393866908729503),(1530,76473745654667421163258044),(1553,1117015317564457119),(1555,102762421323924269040902169),(1558,10367484548974702526484),(1559,227807566732794247322431291400),(1568,11806208975237504294929),(1570,11806425149670160670752),(1573,1139531116677685405),(1581,1117018059497611305),(1586,84628054382804577703632915),(1592,1040453574143320214),(1597,968389382498754719),(1616,1441220604597854240),(1617,108312969494662),(1621,89464348029139843910148101),(1622,1040449725718405270),(1623,923348437818286213),(1628,968378385436033183),(1629,118210788769887),(1633,122060220735623),(1637,14905446628855839596585),(1639,1085495069049110703),(1649,257511175503540295367743766536),(1656,1085494519158989007),(1658,138555311210687),(1660,1878069769794920477),(1667,8892375604549394137252),(1669,122060220809369),(1674,2292184663456931934276724996833312),(1675,1139543212379906212),(1677,118211795796118),(1685,4612194980714980483113),(1687,14295908485),(1688,227807566732794247322431307796),(1693,1085494518957596873),(1695,1013428127551529120),(1700,14899929235),(1704,77380144848956864352092305),(1705,14647012049144898576388),(1710,122060220809351),(1714,136905372795105),(1724,118211795460249),(1729,1013428127148531847),(1730,1013431975708008608),(1731,1441187618913247257),(1732,14295474323),(1740,1013431975908991133),(1750,125908511531209),(1753,1153045214564450385),(1768,1116979029519540358),(1776,120410952949910),(1780,106389051208817216156344337),(1787,1117009261793714201),(1790,122060220833945),(1798,96718677764131257546350633),(1802,14430150789),(1803,1441187618107940889),(1811,4612122914324849532953),(1813,13577312602188096856112),(1817,11806425149670295044137),(1823,8892402629996791210129),(1825,1950105372258115613),(1827,89464680084040120937947153),(1837,119688268305299409180672066),(1838,436884901539864605),(1839,1085497268072390852),(1856,13577312604388730609711),(1861,1116978479696093205),(1874,13577312604388730724400),(1875,563003284097769503),(1878,1026937827123364040),(1882,2535563671855448907461402672087084),(1885,279801047940044865693445947409),(1890,217897094246462164817825398792),(1904,140754200338633),(1915,28412671639275495575904288),(1916,614080526102013752174391304340),(1918,139104060399804),(1926,30527775301255134706008105),(1934,1040429382202810518),(1951,954878033323925636),(1956,139104932921569),(1958,402943173855406043667550127828037798273060),(1963,84628054328765230532993031),(1976,8523413689382341042342),(1998,1441187618040913952),(2009,1040449725517078681),(2017,4612100385331260686367),(2018,10330856773201271357448),(2020,4612100385329381629981),(2021,12986944727638820380745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687881 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x225c3c08a7511d5 0x10e1ee80010e4a 0xc4db80d9148e 0x2efc71f4059921a) (w 0x312029c05301f6 0xe24313840b0bbe 0x1ca40cc80a5014e 0x6ec0de80970ed6)) (q (w 0x1eec42b8a550f86 0x4940c187ad0f56 0x5743c2409787ba 0x28ec000861f012e) (w 0x1b6406c8a4713aa 0x24b4475807500fe 0x2c4618207047a 0x1d541778247121a))) (q (q (w 0x25e00189b70056 0x6ec0de80e10011 0x1fd43cb87b30f4e 0x99c43883730fe6) (w 0x261ee812500fe 0x243400480971451 0x24b410382471186 0x411e82ef0016)) (q (w 0x291c47589d51476 0x26dc015875501b2 0x264f680750006 0x230c496854d17d9) (w 0x1c8c08982070412 0x1d540008b990f5a 0x37dc00189b70056 0x27b400489ff025a)))) (q (q (q (w 0x172005c07511d6 0x10bc10188fb19e2 0x17a420a817d001e 0x86c514802b0eaa) (w 0x23ac4f6800913fe 0x2c486824700ea 0x8a007c003136e 0x37dc00080dd17be)) (q (w 0x27b400489ff025a 0x8e007892d11d6 0x91c35480b500a5 0x5aa029c3570a9a) (w 0x8c46180530882 0xc4db802b0eaa 0x244ff821b1452 0x243403a88eb13da))) (q (q (w 0x104a004c00f0016 0x1d540048059048e 0x2600189b70056 0x2ae470a86f50f09) (w 0xdbc56182ae8017 0x1bc5cc88050576 0x2e643d6818b001f 0x400589ff1bee)) (q (w 0x27b400189d51476 0x23ac09288ab1486 0x2e004890d079e 0x385437c807b0b11) (w 0x2400189ff0aae 0x113c0078c2e8047 0x28ec0008023108a 0x49445589ed13aa))))) (q (q (q (q (w 0x2448683cf11d6 0x2e521800b1452 0x2ae400e8d5d05d1 0x3e00189ff0aae) (w 0x24b405b85e90035 0x2e6475d80811186 0xc4ea8a3b0002 0x6e475812d0012)) (q (w 0x2c475808f1465 0x29fa015c0090006 0x1dbc3e482bb04de 0x62c632806f00ee) (w 0x24b45ef83cd025a 0x28ec000801b0056 0x187c521800913aa 0x3c42288eb025a))) (q (q (w 0xac44689ed0016 0x3e0058009001e 0x155c70a8d890041 0x57c03b88428037) (w 0x34c4617880d02c2 0x24b4446883f0812 0x4b4227802b0ade 0x400d89ff1bee)) (q (w 0x23ac00489d51476 0x28a40058a4313da 0x2e4c4ff400f801e 0x4e00980028037) (w 0xb2c46187590701 0x1a5c3958897101a 0xf4400d80131452 0x290c005800f148e)))) (q (q (q (w 0x2420f80030002 0x74050400b91d6 0x2c0018749076a 0x8612e892c801f) (w 0x22ac00180011f86 0x6c004890d079e 0x23ac000800f148e 0x390c41f400f8012)) (q (w 0x8c47589ed184e 0x4486800f1452 0x1d241da400f8012 0x4c00d40238132) (w 0xc0008023148e 0x3c00588eb0012 0x113c61680948027 0x2644ff8df7025a))) (q (q (w 0x2400188eb0002 0x20346c380208047 0xc0008725112e 0x6c00483d111d6) (w 0x4c5148023148e 0x24000800b001e 0x22005c9ed11d6 0x24b2005c00b0292)) (q (w 0x27fc47581330212 0xf3c001800b002e 0x3e5218009121a 0x6a4498806d0b51) (w 0x17a441540138e92 0x4c1aa824f0037 0x1d242a384bd0c32 0x2c004841f001e)))))) (q (q (q (q (q (w 0x134c37b40218006 0x6ec0de83ad0052 0xca440287a7084e 0x205467c82b30676) (w 0x28ec52189a3127e 0x291a011ca47079e 0x27fc48680210aa6 0x2c4758003002e)) (q (w 0x2c3388a328043 0xae23f86248053 0x330c6a484b91466 0x11fc147864c80a7) (w 0x14c0bc86c11466 0x24b444684090052 0x27fc475800902ce 0x84001800b002e))) (q (q (w 0x1d6420940299486 0xb2c461824500a7 0x291c1e88af1100a 0x2420f8a430052) (w 0x2c00b89ff025a 0xa601088eb0006 0x27fc004801911d5 0x84001800b002e)) (q (w 0x8cc06140198052 0x225c4068d87125a 0x6452383d10e4a 0x2400080210052) (w 0x6647580030016 0xc005807b1055 0x2432007c00f0012 0x3e0078a470086)))) (q (q (q (w 0xf4438d820700a5 0x4b4004841f148e 0xc005801713fe 0x214521801911d6) (w 0x4b40048a43066e 0xc005801713fe 0x66007801911d6 0x5c4ff813b0011)) (q (w 0xc005800f0032 0x24b42f48d988043 0x1c9444b880d1b0e 0x151c0108a4707a2) (w 0x24005800f0032 0xe00088eb0006 0x34bc04340098732 0x244db400b8af6))) (q (q (w 0x662c882e4801f 0x37f2010c39d0005 0x27fc54686030ba2 0xcdc21680191016) (w 0x44f685230042 0xf3c1118a430006 0xa650e800f121a 0x39744968c2305b5)) (q (w 0xc04e867103c2 0x143c43b404388fe 0x174409886030aea 0x2a346568c7113fe) (w 0x20144058171150a 0xa45198043188a 0x28740078223079e 0x290c48680030002))))) (q (q (q (q (w 0xc39381068053 0x1acc173899a8087 0x2b1c4028a2910ae 0x1c244618221085a) (w 0x37c68581110a86 0x21045218337079e 0xc0b8843104f2 0x14e02189ff0262)) (q (w 0x81c1068a8b1259 0x4c402987590046 0x107c000804313fe 0x243400780211466) (w 0x155c00540238052 0x159409e80028017 0x3f2c40284808053 0x2c8c5cc80190c02))) (q (q (w 0x662c881310446 0x400c800b13fd 0x3c4f68a3b13aa 0x845198a1d121a) (w 0x3c014800b8006 0x3c05f80228033 0x341a014c0030016 0x28a4224825f0cbe)) (q (w 0x4c40f4881515ba 0x9e421889ff11f6 0x8c00081710032 0x2c48683cf13da) (w 0x28cc00780210006 0x7da005c029148e 0x378454a82c3015a 0x34ea00cc8cb02da)))) (q (q (q (w 0x5c47d985a10e12 0x28cc00cc01908fe 0xa600180230016 0x232c454860913ad) (w 0x2c01485471466 0x23ea005c0030046 0x28da011cc2309ba 0x23ec09c80bd10d2)) (q (w 0xe5462581910126 0x3bf2014c22d02da 0x12a021ca290d4e 0x9040b685e91b0a) (w 0x14e0c0810a8097 0x345442a86c100ad 0x148c03e822b1bd2 0x28a202bc3370cb2))) (q (q (w 0x214445c83750d6a 0x174461185ff016a 0x148c000808d00e6 0x16440b6822d1486) (w 0x2c519805313fe 0x1c0c39b40598006 0x2ee402b83c10d2a 0x196402c88c30542)) (q (w 0x290c02989ff0b22 0x4001800b1466 0x174404680a280af 0xf4415087471186) (w 0x16443af8057148e 0x40b6805313fe 0x148c519800b0006 0x15e50e841f1486))))))) (q (q (q (q (q (q (w 0x1662c88d7913fd 0x3c02b892d01d2 0x27b400580031486 0x8a02bc021143a) (w 0x514514402382da 0x35e411680571466 0x9a02ec0030016 0x84001800116ce)) (q (w 0x9e50e89ed0b22 0xc6bc89ff00ba 0x17600489b70016 0x143c18982a5092d) (w 0x18f438084770892 0x6843558a4f0b1e 0x23ec04d85990aba 0x1b618f8a3b1846))) (q (q (w 0xc7c03686a91aa1 0x1c041a983fc80db 0x8c3548545016a 0x1d6c036888507fe) (w 0x4840b6822d1f96 0x1cc4428881b19e2 0x45c1e882a11186 0x28744db85911722)) (q (w 0x2c02989ff0002 0x28cc32f8a470006 0x14c4ff80271452 0xc00489b700ba) (w 0x15c01089ed0016 0x2c6bc80028047 0xb9c79f82be80a7 0x191c6678e5f0106)))) (q (q (q (w 0x1b0468b86a70086 0x66c0558a470782 0x8642ed84091d4e 0x33c4514861b0cbe) (w 0x14c4ff80271452 0x2874519800b0002 0x3c011892d00ae 0x2c0018a1d00b2)) (q (w 0x14c4ff402393da 0x2c0578002804f 0x1c945818e0c8087 0xa029c3d10812) (w 0x242202bca3304f2 0xa643868709070a 0x4e46e8802f0916 0x18642af872e805f))) (q (q (w 0xe426c886d086a 0x9f4402863b10ae 0xdc1e083f91c66 0x904514861b0d66) (w 0x102401385651486 0x23ec5cf802f125a 0x8402b81710862 0x28cc011800f0086)) (q (w 0x230a013c0030016 0x20e443788091882 0x9c7868b290782 0x2e7c017819100d2) (w 0x15c0b8843111f6 0x2c12089ed0812 0x10c49680031466 0x290c01083370046))))) (q (q (q (q (w 0x14c5234027801e 0x10c4968021004e 0x8c0008a43001e 0xb406d89b6801f) (w 0x2c0018023001e 0xa40568a94801f 0x3d32011c8cb02da 0x201c3f18b350f9a)) (q (w 0x259458e83cd0d8a 0x291c011892d0336 0x316c1338d2b05d6 0x28ec343875f1452) (w 0x28cc00780030016 0x26dc0108a43066e 0x10d2004ca1d0012 0x23ec5cf84e1005e))) (q (q (w 0x90402588cb1a7e 0x2aa425685310016 0x3c0018a330012 0x3c51980190013) (w 0x110c4eb400b8006 0x19a40058aa91152 0x3c465847f0012 0x7a001c0031466)) (q (w 0x26ec47e83cf1cba 0xe7c001400991b2 0x2e7407785fe8017 0x1ec43da8bcf10b6) (w 0xfa007c5230b2e 0x1fc2cb8af50452 0x66012812d0a46 0x17445ce8b210bfd)))) (q (q (q (w 0x165c68d878308ee 0x165c0078fc50a46 0x642ab8b1700fe 0x2c47180051462) (w 0x3e00180050002 0xa00cc2c11239 0x27da007c00f09ae 0x7e00289af1726)) (q (w 0x15ec70a801d0151 0x249a00ec5570ac6 0x72010c9af00a6 0x3f0a00ec003001e) (w 0x26d449583d10426 0x1d4c0ab825d0042 0x1a0438985631e92 0x2c0078001003a))) (q (q (w 0x144718003000a 0x874022401d8006 0x16541cd89af0047 0x1408789f7120e) (w 0x1451880030002 0x3c005801d0ac6 0xe6c00f40258006 0x3c000802502ae)) (q (w 0x14471801d0006 0xc00289e50006 0xa007c0030742 0x10a4493401d807e) (w 0x241c4ac815d00a2 0x132c011804f117a 0x27dc114812d0b26 0x36b400289cb11c6)))))) (q (q (q (q (q (w 0x17d44008ee10eba 0x78c4fb401f883e 0x2884114804700e2 0x7c400800511c6) (w 0x2c00280011462 0x7e00e8003001e 0x3b8400287451429 0x8404589068047)) (q (w 0x2034589841f000a 0x1d741e88725112e 0x107c770802302ae 0xdfc4834021866e) (w 0x1450a8a21021e 0x2c00e801f0042 0x8e0008003001e 0x8c0ab8d2b1441))) (q (q (w 0x2c00280010042 0x7400f8003001e 0x138c001800511c6 0x2e00183a10006) (w 0x3e510821b13ed 0x7e0028a811429 0x864e580611469 0x19cc5e380050b2e)) (q (w 0x18a011c2291002 0x346c1b2825b00b6 0x2c140be83ff0f06 0x27bc75383d1123a) (w 0x2f1c00282290046 0x2b3a011c39f0ce6 0x248c0be878304b6 0x1c9444b880d1b0e)))) (q (q (q (w 0x2f1c011815707a2 0x132011c6731502 0x8a44e589f7025a 0x14400802580fe) (w 0x9e0118461073e 0x30448e81c31165 0x27bc5fa83c10336 0x27740048e27025a)) (q (w 0x8c1cf8461004e 0x2600288e3003e 0x3447789190075 0x8a403f85970f5e) (w 0xd940ae817d0032 0x1406386f300ce 0x17d4000800b073e 0x82006c01d0006))) (q (q (w 0x1400085970de6 0x344f280030452 0x74001839f000a 0x143798024801b) (w 0x342308001073e 0x144f28003003a 0x26407a400d8006 0x107c005800310c6)) (q (w 0x285412e89268033 0x1c9444b880d1b0e 0x400c815707a2 0xc1cf8003000a) (w 0x3a006c00d003a 0x27941cf8009000a 0xc005800d000a 0x14471801d0002))))) (q (q (q (q (w 0x389c51a40098006 0xa6c1c6400d93ee 0x52c3eb8cf5059e 0x15ec079803102aa) (w 0xd43c18de11082 0x187421e817d18f6 0x19ec21080050f46 0x362425c400f8aae)) (q (w 0x24bc72e890f0612 0x3c06485570842 0x661cf843d000a 0x6421e80050019) (w 0x248c4408fc2801b 0x55c1e88017001e 0x2e4c4f9400f887a 0x340ab800f0e6a))) (q (q (w 0x10f4000801d073e 0x238c001800b0012 0xc1d08003000a 0xe1c26682028003) (w 0x260008a0e8007 0x600480010e1d 0x1262004c5451081 0x12e2005c1890092)) (q (w 0x6fc2f0400d8ab6 0x660be858c801f 0x760be8d8500bd 0x1a00fc17d00bd) (w 0x41c740078002 0x8e00083928043 0x1e0008255000d 0x50a012c00106f9)))) (q (q (q (w 0x41bc40278002 0xb600081528053 0xfda017c00106b9 0x457940358002) (w 0xe60008064806f 0xd7a01dc00100d5 0x434c403f8002 0x116000815a8087)) (q (w 0x952023c0010511 0x434d40498002 0x13600086b88097 0x27a027c00105a1) (w 0x431540518002 0x15e000813e80a7 0x20b202cc0010299 0x40e5405b8002))) (q (q (w 0x186000839080bb 0x188a000c00110e9 0x12243db4063842e 0x1962f586cb01ae) (w 0x38aa02cc0590971 0xcdc70b40678a26 0xe11d800280d3 0x2607c85390011)) (q (w 0x9e013802d0971 0x8c475804700c1 0x162016ca1d000e 0xe7c016405780ae) (w 0x1c023803680b3 0x3b1201bc02d00b2 0x3ad425a83c708a2 0x2852023c5c50b66)))))))) (q (q (q (q (q (q (w 0x160168005006e 0xb602682bd0501 0xde00385611451 0xddc021863f1081) (w 0x8c28140438e6a 0x2e6c384800c8047 0x19a4015847f0022 0x1104415400d8a8e)) (q (w 0x463a48035157e 0x15406783490011 0xec2708027049e 0x2b3c55c82ef1d5a) (w 0x1d240d485570ec6 0x1fc4b34009800e 0x6044f68e8b1156 0x1362ac89b68057))) (q (q (w 0x45405980b10179 0x6ac2c180290026 0x1440278a370692 0x17c0fa86450d5a) (w 0x4e01787490352 0x1102014c03d0049 0x4c5d7882b0b0a 0x151c30c8011049e)) (q (w 0x17d444487490e6a 0x462fa88890036 0x1fc5d681170059 0x27b44468845089e) (w 0x10c02589ff009e 0x60404c803500b6 0xaa009c0070e92 0xdc4f689ff1bee)))) (q (q (q (w 0xdc00980090092 0x4403085f51112 0x260028181083e 0x222400485e90141) (w 0x132004c0050bea 0x2224011800901b2 0x263cc80050bea 0x28ca008c44f185d)) (q (w 0x6e0028013801a 0x3102015c5150751 0x16c2016c44f089a 0xc1c5348b1f0056) (w 0x310440f8803100e 0x102401b833500c6 0x27b445887228057 0x3a021c181108a))) (q (q (w 0x1154015812b0bbe 0x8c00285f50d0a 0x13ac1d4402b8812 0x201c5348b1f0e82) (w 0x11c3f18ca11006 0x2ec03f81611aa6 0x13ac3fe40478812 0x62407287ab0d12)) (q (w 0x3bda025c037089e 0x354c0238e5b0642 0x102403f80370096 0x1a2400780e4808f) (w 0x10c09580470bbe 0x17d42d985c50056 0x60442289d5000a 0x27b4227802300fe))))) (q (q (q (q (w 0x207a007c0370176 0x1f8c6658ce3060e 0x10240b08d530ede 0x474095827f0057) (w 0x20147ce4047985e 0x2ec6a9885d0fc6 0x12e2048b05078e 0x3943d689610a59)) (q (w 0x177c2ee804b0312 0xb41e3812b008e 0x10240078b05185e 0x275400285f50176) (w 0x8c03f8181108a 0x6c01b89ed089e 0x844db888d00c2 0x8c0c0805313fe))) (q (q (w 0x3e49688010012 0x15ec01387271465 0x3f242e489ff0aae 0x3a2c2e480108037) (w 0x24340c089ff1bee 0x6c01089b68023 0x24b4007890d0412 0x3e02480090046)) (q (w 0x7611985e90039 0x74403280b90971 0x3c7401c80891df2 0xbc02181171466) (w 0x17a402e80050466 0xfc12e89ff02fa 0x26dc002801d00c2 0x3400140278042)))) (q (q (q (w 0x1ed407687231186 0x225c65c8061101a 0x1724582872507fe 0x9c4868e8b07ae) (w 0x9744db89ff00ba 0x17a40c08021005e 0x8c0078049000a 0x27b2001c0370012)) (q (w 0xc03086570026 0x19446b28005006e 0x17f43cc80050006 0x11fc22f84ae8007) (w 0x15242c6853b0972 0xc36c801f1b06 0x1c0be80050bd2 0xcc01880248013))) (q (q (w 0x360c00485490972 0x2600285e9005e 0x4743d98b570015 0x113c5a587db0256) (w 0x27b4422807f16e2 0x32e44ff82850012 0x24b41e083ff04ba 0xcdc0348c450856)) (q (w 0x604001806118b6 0x28a402e802f0046 0x26003800513aa 0x108414c8a6d07e9) (w 0xbc00186d902fe 0x391c461400b800a 0x4012824504be 0xc62d800500ae)))))) (q (q (q (q (w 0x32ec0154001800e 0x1e4065815d02be 0x129c6518028801b 0xf1400688c30122) (w 0x44868e8b07a6 0x32ac4ea81810782 0x28a40018c5b066e 0x12e4002801713fe)) (q (w 0xd4000400f800e 0xec1c38f708003 0xf42c380250e12 0x110402f80151946) (w 0x1b640488caf094e 0x2e2c256802f0006 0x145cd800b0972 0x98c2db800c8027))) (q (q (w 0x3a2c00988c31c8e 0x12e40078001121a 0x6042048a330016 0x2754400805d005e) (w 0x2cd419b8cab100a 0x12b45cd801713fe 0x316c5148b071716 0x244038ae100c2)) (q (w 0xc01185f51112 0x62000c007000a 0x2c1c000892d0bd2 0x1140784001800a) (w 0x2e00186d90aae 0x113c7ab843f16f5 0x2c4ff8df70e46 0x1c4f68a291466)))) (q (q (q (w 0x44f68b7100ce 0x21f40308c5b066e 0x202458f8b3515c2 0x8c0018009100e) (w 0x3ad2000c00700ba 0x21f43e98e811d4a 0x1a4402880914aa 0xad4486801d125a)) (q (w 0x2754002801713fe 0x2f6c02e80bb18b6 0x28a434b8061066e 0x102004c0070006) (w 0x295443e89ff1d02 0x2434402880900a6 0x316c4ea801b00d2 0xcdc5ed805d0176))) (q (q (w 0xc514869700c2 0x8cc6d9400b800e 0x17a44ff80110762 0x1fc005892d04ba) (w 0x1a5c030800913da 0x438e87591452 0x1b64002805d1002 0x1c0118003083e)) (w 0x8402687990092 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h59 h63 h64 h91 h92 h108 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z4122,Z774,Z774⟩,Z1556,(R Z2458 u64 64)⟩,⟨⟨Z163,Z3831,Z163,Z163⟩,Z932,Z1800,Z2696⟩,⟨⟨Z406,(R Z3951 u43 43),Z406,Z406⟩,(R u21 Z1132 21),(R u101 Z1995 101),Z2911⟩,⟨⟨Z565,Z4030,Z565,Z565⟩,(R u92 (R u91 Z1370 91) 92),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,(R Z4141 u51 51),Z791,Z791⟩,Z1608,Z2554⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,Z1002,Z1847,Z2776⟩,⟨⟨Z469,(R Z3971 u43 43),Z469,Z469⟩,Z1187,Z2026,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z648,Z4048,Z648,Z648⟩,(R u92 (R u91 Z1430 91) 92),(R u101 Z2313 101),Z3424⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z816,Z4159,Z816,Z816⟩,(R u101 (R u65 Z1692 65) 101),Z2630⟩,⟨⟨(R Z296 u69 69),Z3914,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1052 21),(R u101 Z1898 101),Z2806⟩,⟨⟨Z492,Z3993,Z492,Z492⟩,Z1214,Z2051,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z703,(R Z4083 u43 43),Z703,Z703⟩,Z1500,Z2344,Z3458⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3782,(R u65 Z128 65),(R u65 Z128 65)⟩,Z894,Z1752,Z2675⟩,⟨⟨Z369,Z3932,Z369,Z369⟩,(R u21 Z1082 21),(R u101 Z1938 101),Z2865⟩,⟨⟨Z517,(R Z4011 u60 60),Z517,Z517⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2109 121),Z3317⟩,⟨⟨Z742,Z4105,Z742,Z742⟩,Z1529,(R Z2404 u43 43),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R Z4127 u43 43),Z778,Z778⟩,(R u63 Z1563 63),Z2469⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,(R (R Z962 u27 27) u51 51),Z1810,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3955,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨⟨(R Z590 u28 28),Z4036,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u91 Z1378 91),(R (R Z2219 u108 108) u123 123),Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z796,(R Z4145 u60 60),Z796,Z796⟩,(R Z1630 u64 64),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3899,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1011 u28 28),Z1867,Z2791⟩,⟨⟨Z473,Z3975,Z473,Z473⟩,Z1191,Z2031,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z665 u69 69),(R Z4069 u43 43),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1449 21),(R u101 Z2322 101),Z3430⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R u1 Z92 1),(R u1 Z92 1)⟩,Z821,Z1712,(R Z2642 u123 123)⟩,⟨⟨(R Z323 u5 5),Z3919,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R Z2829 u51 51)⟩,⟨⟨Z500,(R Z3997 u43 43),Z500,Z500⟩,Z1218,Z2055,Z3304⟩,⟨⟨(R Z719 u110 110),Z4088,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1506,Z2348,Z3495⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,Z899,Z1756,Z2679⟩,⟨⟨Z379,Z3936,Z379,Z379⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R Z2881 u64 64)⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,Z1305,Z2132,Z3321⟩,⟨⟨Z749,Z4109,Z749,Z749⟩,Z1536,Z2415,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z782,(R Z4131 u43 43),Z782,Z782⟩,Z1582,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,Z972,Z1818,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3962,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1166 85),Z2016,(R u92 Z3096 92)⟩,⟨⟨(R Z613 u108 108),(R Z4040 u43 43),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u92 (R u91 Z1422 91) 92),Z2234,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,(R Z4150 u51 51),Z806,Z806⟩,(R u92 Z1644 92),Z2579⟩,⟨⟨Z286,Z3905,Z286,Z286⟩,(R u92 Z1017 92),(R u37 Z1873 37),Z2795⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,Z1196,Z2043,Z3193⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,(R u85 Z1475 85),Z2333,Z3436⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,Z830,Z1727,Z2647⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,(R u85 Z1069 85),(R u37 Z1911 37),Z2851⟩,⟨⟨Z504,Z4001,Z504,Z504⟩,Z1223,Z2060,Z3308⟩,⟨⟨(R Z723 u110 110),Z4095,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1513,Z2382,Z3506⟩⟩,⟨⟨⟨Z151,Z3823,Z151,Z151⟩,Z921,Z1761,Z2683⟩,⟨⟨Z389,Z3941,Z389,Z389⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R Z2885 u64 64)⟩,⟨⟨(R u91 Z548 91),Z4022,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2140 u41 41) u58 58),Z3326⟩,⟨⟨Z759,(R Z4114 u43 43),Z759,Z759⟩,Z1542,(R Z2429 u127 127),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4136,Z787,Z787⟩,(R u91 Z1591 91),(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,(R u91 Z982 91),Z1842,Z2767⟩,⟨⟨Z460,Z3967,Z460,Z460⟩,(R u85 Z1170 85),Z2020,(R u121 Z3150 121)⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,(R u92 (R u91 Z1426 91) 92),Z2276,Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z4155,Z811,Z811⟩,(R u92 Z1651 92),(R Z2591 u122 122)⟩,⟨⟨Z290,Z3909,Z290,Z290⟩,Z1038,(R u101 Z1890 101),Z2801⟩,⟨⟨Z486,Z3987,Z486,Z486⟩,Z1201,Z2047,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z693,Z4077,Z693,Z693⟩,(R u85 Z1488 85),Z2340,Z3449⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R u65 Z868 65) 85),Z1737,Z2666⟩,⟨⟨(R Z349 u69 69),Z3928,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z2859⟩,⟨⟨Z509,Z4007,Z509,Z509⟩,Z1229,(R u121 Z2096 121),(R Z3312 u127 127)⟩,⟨⟨Z731,Z4099,Z731,Z731⟩,Z1517,Z2391,Z3512⟩⟩,⟨⟨⟨Z158,Z3827,Z158,Z158⟩,Z928,(R (R Z1791 u43 43) u51 51),Z2687⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,Z1128,(R u101 Z1985 101),Z2900⟩,⟨⟨(R u91 Z555 91),Z4026,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 Z1326 92),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3333⟩,⟨⟨Z770,Z4118,Z770,Z770⟩,Z1546,Z2437,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,(R Z4124 u43 43),Z775,Z775⟩,(R u63 Z1557 63),(R Z2459 u64 64)⟩,⟨⟨Z164,Z3832,Z164,Z164⟩,Z933,Z1801,Z2697⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨(R Z586 u28 28),(R Z4031 u60 60),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 (R u91 Z1372 91) 92),Z2207,Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z793,Z4142,Z793,Z793⟩,(R Z1627 u28 28),Z2560⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,Z1005,Z1850,Z2777⟩,⟨⟨Z470,Z3972,Z470,Z470⟩,Z1188,Z2028,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z650,Z4066,Z650,Z650⟩,(R u92 Z1439 92),(R u101 Z2316 101),Z3425⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,⟨Z817,(R Z4162 u60 60),Z817,Z817⟩,(R u101 (R u65 Z1698 65) 101),Z2636⟩,⟨⟨Z300,(R Z3915 u60 60),Z300,Z300⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u63 Z2814 63)⟩,⟨⟨Z495,Z3994,Z495,Z495⟩,Z1215,Z2052,Z3301⟩,⟨⟨Z705,(R Z4084 u43 43),Z705,Z705⟩,Z1501,Z2345,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3783,(R u65 Z129 65),(R u65 Z129 65)⟩,Z896,Z1753,Z2676⟩,⟨⟨Z372,(R Z3933 u51 51),Z372,Z372⟩,(R u21 Z1084 21),(R u101 Z1941 101),Z2869⟩,⟨⟨(R (R Z536 u27 27) u43 43),(R Z4012 u60 60),(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u121 (R u91 Z1277 91) 121),Z2112,Z3318⟩,⟨⟨Z743,Z4106,Z743,Z743⟩,Z1530,Z2409,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,(R Z4128 u43 43),Z779,Z779⟩,(R u63 Z1573 63),Z2470⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,Z969,Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3957,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨(R Z591 u28 28),Z4037,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u91 Z1381 91),(R (R Z2220 u108 108) u123 123),Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z797,Z4146,Z797,Z797⟩,(R (R Z1631 u28 28) u64 64),(R Z2567 u58 58)⟩,⟨⟨(R Z272 u5 5),Z3900,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1013 u28 28),(R Z1868 u108 108),Z2792⟩,⟨⟨Z474,Z3977,Z474,Z474⟩,Z1193,Z2034,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4070,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1455 21),(R Z2325 u110 110),Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3752,(R u1 Z99 1),(R u1 Z99 1)⟩,Z822,Z1723,(R Z2644 u123 123)⟩,⟨⟨(R Z326 u5 5),Z3920,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1065 85),(R u37 Z1908 37),Z2838⟩,⟨⟨Z501,(R Z3998 u43 43),Z501,Z501⟩,Z1220,Z2056,Z3305⟩,⟨⟨(R Z720 u110 110),(R Z4089 u51 51),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1507,Z2349,Z3500⟩⟩,⟨⟨⟨Z146,Z3813,Z146,Z146⟩,Z901,Z1757,Z2680⟩,⟨⟨Z382,(R Z3937 u60 60),Z382,Z382⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2882⟩,⟨⟨Z543,Z4019,Z543,Z543⟩,(R (R Z1309 u25 25) u28 28),Z2135,Z3322⟩,⟨⟨Z751,Z4110,Z751,Z751⟩,Z1539,Z2417,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z783,Z4133,Z783,Z783⟩,(R u91 Z1584 91),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z182,Z3877,Z182,Z182⟩,(R u91 Z979 91),Z1837,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3963,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1167 85),Z2017,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,(R u92 (R u91 Z1423 91) 92),Z2236,Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z807,(R (R Z4151 u51 51) u60 60),Z807,Z807⟩,(R u92 Z1645 92),Z2580⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,(R u92 Z1020 92),(R u37 Z1879 37),Z2796⟩,⟨⟨Z479,Z3982,Z479,Z479⟩,Z1197,Z2044,Z3199⟩,⟨⟨Z677,Z4074,Z677,Z677⟩,(R u85 Z1481 85),Z2335,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R u1 Z836 1) 21),Z1728,Z2659⟩,⟨⟨Z335,Z3925,Z335,Z335⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),(R Z2853 u127 127)⟩,⟨⟨Z505,Z4002,Z505,Z505⟩,Z1224,Z2061,Z3309⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,Z1514,(R u63 Z2385 63),Z3508⟩⟩,⟨⟨⟨Z152,Z3824,Z152,Z152⟩,Z922,Z1762,Z2684⟩,⟨⟨Z396,Z3942,Z396,Z396⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z2887⟩,⟨⟨(R u91 Z550 91),Z4023,(R u91 Z550 91),(R u91 Z550 91)⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),Z3327⟩,⟨⟨Z763,Z4115,Z763,Z763⟩,Z1543,(R Z2432 u127 127),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3653,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,Z4137,Z788,Z788⟩,(R u91 Z1596 91),(R u121 Z2516 121)⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,Z985,Z1843,Z2768⟩,⟨⟨Z462,Z3968,Z462,Z462⟩,(R u85 Z1171 85),Z2022,(R Z3155 u127 127)⟩,⟨⟨(R Z643 u5 5),Z4045,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 (R u91 Z1427 91) 92),(R u37 Z2278 37),Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z812,(R Z4156 u60 60),Z812,Z812⟩,Z1656,(R Z2592 u122 122)⟩,⟨⟨Z291,Z3910,Z291,Z291⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2802⟩,⟨⟨Z488,Z3988,Z488,Z488⟩,Z1202,Z2048,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z694,Z4079,Z694,Z694⟩,(R u85 Z1490 85),Z2341,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R u65 Z873 65) 85),Z1749,(R (R Z2668 u51 51) u60 60)⟩,⟨⟨(R Z352 u69 69),Z3929,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1079 21),(R u101 Z1934 101),Z2860⟩,⟨⟨Z511,Z4008,Z511,Z511⟩,Z1230,(R u121 Z2100 121),(R Z3313 u127 127)⟩,⟨⟨Z735,Z4100,Z735,Z735⟩,Z1518,(R u63 Z2392 63),Z3514⟩⟩,⟨⟨⟨Z159,Z3828,Z159,Z159⟩,Z929,Z1796,Z2690⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,Z1129,(R u101 Z1986 101),Z2906⟩,⟨⟨Z556,(R Z4027 u51 51),Z556,Z556⟩,(R u92 Z1328 92),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3334⟩,⟨⟨Z771,Z4119,Z771,Z771⟩,Z1547,Z2439,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z776,(R Z4125 u43 43),Z776,Z776⟩,Z1561,(R Z2460 u64 64)⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,Z936,Z1808,Z2698⟩,⟨⟨(R u1 Z417 1),Z3953,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨(R Z588 u28 28),Z4032,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u92 (R u91 Z1373 91) 92),Z2214,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z794,Z4143,Z794,Z794⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z258,Z3895,Z258,Z258⟩,Z1008,(R Z1865 u108 108),Z2778⟩,⟨⟨Z471,Z3973,Z471,Z471⟩,Z1189,Z2029,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z651,Z4067,Z651,Z651⟩,(R u92 Z1446 92),(R u101 Z2317 101),Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z818,Z4163,Z818,Z818⟩,(R u101 (R u65 Z1703 65) 101),Z2639⟩,⟨⟨Z305,Z3916,Z305,Z305⟩,(R u85 Z1060 85),Z1905,(R u63 Z2815 63)⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,Z1216,Z2053,Z3302⟩,⟨⟨Z709,Z4086,Z709,Z709⟩,Z1503,Z2346,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,Z897,Z1754,Z2677⟩,⟨⟨Z374,Z3934,Z374,Z374⟩,(R u21 Z1085 21),(R Z1957 u110 110),Z2875⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z4013,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R u121 Z1280 121),Z2117,Z3319⟩,⟨⟨Z747,(R Z4107 u51 51),Z747,Z747⟩,Z1532,Z2412,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R Z4129 u43 43),Z780,Z780⟩,(R Z1574 u27 27),Z2471⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,(R u91 Z970 91),Z1813,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),(R Z3958 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1158 85),Z2009,(R u121 Z2944 121)⟩,⟨⟨(R u92 Z597 92),Z4038,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R u91 Z1393 91) u123 123),(R (R Z2221 u108 108) u123 123),Z3380⟩⟩,⟨⟨⟨Z61,Z3668,Z61,Z61⟩,⟨Z804,(R Z4148 u51 51),Z804,Z804⟩,(R (R Z1632 u28 28) u64 64),Z2570⟩,⟨⟨Z284,Z3901,Z284,Z284⟩,(R Z1014 u28 28),(R Z1869 u108 108),Z2793⟩,⟨⟨Z475,(R Z3978 u60 60),Z475,Z475⟩,Z1194,Z2035,Z3186⟩,⟨⟨(R Z669 u69 69),Z4071,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1461 21),Z2330,Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,Z823,Z1724,(R Z2645 u123 123)⟩,⟨⟨Z331,Z3921,Z331,Z331⟩,(R u85 Z1066 85),(R u37 Z1909 37),Z2839⟩,⟨⟨Z502,Z3999,Z502,Z502⟩,Z1221,Z2057,Z3306⟩,⟨⟨(R Z721 u110 110),(R Z4090 u51 51),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1511,Z2353,Z3501⟩⟩,⟨⟨⟨Z149,Z3816,Z149,Z149⟩,Z903,Z1758,Z2681⟩,⟨⟨Z384,Z3938,Z384,Z384⟩,(R u85 Z1107 85),(R u37 Z1962 37),(R Z2883 u64 64)⟩,⟨⟨Z545,Z4020,Z545,Z545⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2138 u41 41) u58 58),Z3323⟩,⟨⟨Z754,(R Z4111 u60 60),Z754,Z754⟩,Z1540,Z2421,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z784,(R Z4134 u51 51),Z784,Z784⟩,(R u91 Z1585 91),(R Z2485 u110 110)⟩,⟨⟨Z183,Z3878,Z183,Z183⟩,(R u91 Z980 91),Z1839,Z2753⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,(R u85 Z1168 85),Z2018,(R u121 Z3137 121)⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,(R u92 (R u91 Z1424 91) 92),Z2238,Z3394⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z808,(R Z4152 u51 51),Z808,Z808⟩,Z1646,(R Z2588 u122 122)⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,(R u92 Z1023 92),(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨Z481,Z3983,Z481,Z481⟩,Z1199,Z2045,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z678,Z4075,Z678,Z678⟩,(R u85 Z1482 85),Z2336,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z842 1) 21),Z1729,Z2660⟩,⟨⟨Z343,Z3926,Z343,Z343⟩,Z1076,(R u37 Z1913 37),(R Z2856 u127 127)⟩,⟨⟨Z506,(R Z4003 u51 51),Z506,Z506⟩,Z1227,Z2062,Z3310⟩,⟨⟨Z725,(R Z4097 u60 60),Z725,Z725⟩,Z1515,Z2386,Z3509⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,Z925,Z1763,Z2685⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,(R u85 Z1111 85),(R u37 Z1974 37),Z2893⟩,⟨⟨Z551,(R Z4024 u43 43),Z551,Z551⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2142 u41 41) u58 58),Z3328⟩,⟨⟨Z764,Z4116,Z764,Z764⟩,Z1544,Z2435,Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3654,Z35,Z35⟩,⟨Z789,(R Z4138 u60 60),Z789,Z789⟩,(R Z1603 u127 127),Z2537⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,Z989,Z1844,Z2770⟩,⟨⟨Z463,Z3969,Z463,Z463⟩,Z1180,Z2023,Z3158⟩,⟨⟨Z645,Z4046,Z645,Z645⟩,(R u92 (R u91 Z1428 91) 92),(R u37 Z2285 37),Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z813,(R Z4157 u60 60),Z813,Z813⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122)⟩,⟨⟨Z293,(R Z3911 u51 51),Z293,Z293⟩,(R u21 Z1046 21),(R u101 Z1894 101),Z2803⟩,⟨⟨Z489,Z3990,Z489,Z489⟩,Z1205,Z2049,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z697,Z4080,Z697,Z697⟩,(R u85 Z1493 85),Z2342,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R u65 Z875 65) 85),Z1750,(R (R Z2672 u51 51) u60 60)⟩,⟨⟨Z353,(R Z3930 u43 43),Z353,Z353⟩,(R u21 Z1080 21),(R u101 Z1935 101),Z2862⟩,⟨⟨Z512,Z4009,Z512,Z512⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2102 121),(R Z3314 u127 127)⟩,⟨⟨Z736,Z4103,Z736,Z736⟩,Z1519,(R u63 Z2398 63),Z3515⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,Z930,Z1797,Z2692⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z2908⟩,⟨⟨(R u91 Z557 91),Z4028,(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1339 u122 122),(R (R Z2167 u108 108) u122 122),Z3335⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,Z1548,Z2444,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z777,(R (R Z4126 u43 43) u51 51),Z777,Z777⟩,(R u63 Z1562 63),(R Z2461 u64 64)⟩,⟨⟨Z173,Z3861,Z173,Z173⟩,Z942,Z1809,Z2699⟩,⟨⟨(R u65 Z434 65),(R Z3954 u51 51),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨(R Z589 u28 28),Z4035,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u92 (R u91 Z1375 91) 92),(R (R Z2217 u108 108) u123 123),Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,Z4144,Z795,Z795⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z262,Z3897,Z262,Z262⟩,(R Z1010 u28 28),(R Z1866 u108 108),Z2790⟩,⟨⟨Z472,(R Z3974 u51 51),Z472,Z472⟩,Z1190,Z2030,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z656,Z4068,Z656,Z656⟩,Z1447,(R u101 Z2320 101),Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z819,(R Z4165 u60 60),Z819,Z819⟩,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123)⟩,⟨⟨Z308,Z3918,Z308,Z308⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u63 Z2826 63)⟩,⟨⟨Z498,Z3996,Z498,Z498⟩,Z1217,Z2054,Z3303⟩,⟨⟨Z718,Z4087,Z718,Z718⟩,Z1504,Z2347,Z3491⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,Z898,Z1755,Z2678⟩,⟨⟨Z378,Z3935,Z378,Z378⟩,(R u85 Z1103 85),Z1958,(R Z2880 u64 64)⟩,⟨⟨Z539,Z4014,Z539,Z539⟩,Z1288,Z2130,Z3320⟩,⟨⟨Z748,Z4108,Z748,Z748⟩,Z1533,Z2413,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z781,(R (R Z4130 u43 43) u60 60),Z781,Z781⟩,(R u91 Z1580 91),(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,(R u91 Z971 91),Z1814,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3959,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u92 Z605 92),Z4039,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 (R u91 Z1421 91) 92),(R Z2222 u123 123),Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z805,(R Z4149 u51 51),Z805,Z805⟩,Z1635,Z2573⟩,⟨⟨Z285,Z3903,Z285,Z285⟩,(R Z1015 u28 28),(R Z1870 u108 108),Z2794⟩,⟨⟨Z476,Z3979,Z476,Z476⟩,Z1195,Z2042,Z3188⟩,⟨⟨(R Z670 u69 69),(R Z4072 u51 51),(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1470 u25 25) u61 61),Z2332,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,Z824,Z1726,(R Z2646 u123 123)⟩,⟨⟨Z332,Z3922,Z332,Z332⟩,(R u85 Z1068 85),(R u37 Z1910 37),Z2842⟩,⟨⟨Z503,Z4000,Z503,Z503⟩,Z1222,Z2058,Z3307⟩,⟨⟨(R Z722 u110 110),Z4093,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1512,Z2354,Z3505⟩⟩,⟨⟨⟨Z150,Z3820,Z150,Z150⟩,Z906,Z1760,Z2682⟩,⟨⟨Z388,Z3940,Z388,Z388⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R Z2884 u64 64)⟩,⟨⟨Z547,Z4021,Z547,Z547⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2139 u41 41),Z3325⟩,⟨⟨Z757,Z4112,Z757,Z757⟩,Z1541,Z2426,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z4135,Z785,Z785⟩,Z1587,(R Z2486 u108 108)⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,Z981,Z1840,Z2764⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,(R u85 Z1169 85),Z2019,(R u121 Z3138 121)⟩,⟨⟨Z621,(R Z4043 u51 51),Z621,Z621⟩,(R u92 (R u91 Z1425 91) 92),Z2241,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,Z4154,Z810,Z810⟩,(R u92 Z1650 92),(R Z2589 u122 122)⟩,⟨⟨Z289,(R Z3908 u43 43),Z289,Z289⟩,(R u92 Z1029 92),(R u101 Z1889 101),Z2799⟩,⟨⟨Z484,Z3984,Z484,Z484⟩,Z1200,Z2046,(R Z3206 u122 122)⟩,⟨⟨Z688,(R Z4076 u60 60),Z688,Z688⟩,(R u85 Z1484 85),Z2339,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R u65 Z862 65) 85),Z1735,Z2663⟩,⟨⟨Z344,Z3927,Z344,Z344⟩,(R u21 Z1077 21),(R u37 Z1915 37),(R Z2858 u127 127)⟩,⟨⟨Z508,(R Z4004 u51 51),Z508,Z508⟩,Z1228,(R u121 Z2093 121),(R Z3311 u127 127)⟩,⟨⟨Z730,(R Z4098 u60 60),Z730,Z730⟩,Z1516,(R u63 Z2390 63),Z3510⟩⟩,⟨⟨⟨Z156,Z3826,Z156,Z156⟩,Z927,Z1765,Z2686⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,(R u85 Z1112 85),Z1983,Z2897⟩,⟨⟨(R u91 Z554 91),Z4025,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u92 Z1325 92),(R Z2143 u58 58),Z3331⟩,⟨⟨Z765,(R Z4117 u51 51),Z765,Z765⟩,Z1545,Z2436,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,Z4139,Z790,Z790⟩,Z1606,Z2541⟩,⟨⟨Z188,Z3884,Z188,Z188⟩,Z1001,Z1845,Z2771⟩,⟨⟨Z465,Z3970,Z465,Z465⟩,Z1182,Z2025,Z3178⟩,⟨⟨Z647,(R Z4047 u60 60),Z647,Z647⟩,(R u92 (R u91 Z1429 91) 92),(R (R Z2299 u41 41) u61 61),Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z814,Z4158,Z814,Z814⟩,(R u37 (R u1 Z1672 1) 37),Z2626⟩,⟨⟨(R Z294 u69 69),Z3912,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1895 101),Z2804⟩,⟨⟨Z491,Z3992,Z491,Z491⟩,Z1206,Z2050,(R u63 Z3231 63)⟩,⟨⟨Z700,Z4082,Z700,Z700⟩,Z1496,Z2343,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,(R u65 Z127 65),(R u65 Z127 65)⟩,Z883,Z1751,Z2674⟩,⟨⟨Z365,Z3931,Z365,Z365⟩,(R u21 Z1081 21),(R u101 Z1937 101),Z2863⟩,⟨⟨Z513,Z4010,Z513,Z513⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R Z3315 u127 127)⟩,⟨⟨Z741,(R Z4104 u43 43),Z741,Z741⟩,Z1525,(R u63 Z2402 63),Z3517⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,Z931,Z1799,Z2695⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,(R u21 Z1131 21),(R u101 Z1988 101),Z2909⟩,⟨⟨(R u91 Z558 91),Z4029,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u92 (R u91 Z1369 91) 92),(R (R Z2168 u110 110) u122 122),Z3337⟩,⟨⟨Z773,(R Z4121 u60 60),Z773,Z773⟩,Z1553,(R Z2456 u64 64),Z3608⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
