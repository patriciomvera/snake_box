import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2751764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (lf 2214846489) (lf 860289795624386718) (lf 1892455)) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 14027448463) (lf 62129856897071)) (node (node (lf 117108257235077) (lf 100067638165556) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715618958) (lf 999917328870719638) (lf 208915598770236)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 53332690034719) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (lf 123705863954589) (lf 117111747289221) (lf 66528037642343)) (node (node (lf 97317584773257) (lf 86871619387416) (lf 97317584773257) (lf 97317584773257)) (lf 101716705222823) (lf 132505178595473) (lf 13577312605488510992432)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (lf 97318390276241) (lf 1794139) (lf 17249034463)) (node (lf 51131384569883) (lf 1414164371881811994) (lf 122610245099679) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (lf 55528088969221) (lf 181425459019852) (lf 136905372803241)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 1744981) (lf 2056419)) (node (node (lf 118209782161559) (lf 136353669906516) (lf 118209782161559) (lf 118209782161559)) (lf 169328347742228) (lf 68725718605909) (lf 17249050849)) (node (lf 8117288054694580748428) (lf 8389107765) (lf 123710025179297) (lf 3260715))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 810742502202318980) (lf 15906513101) (lf 139104396091621)) (node (node (lf 46732801155093) (lf 123155906297886) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 972894631594852500) (lf 141303956185273)) (node (node (lf 1261025489527668744) (lf 138553766936676) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036613654) (lf 139103053766813) (lf 3293443)) (node (lf 88521357582479) (lf 1135011022429847708) (lf 1876069) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 6509830175) (lf 1441185969645944864) (lf 131407143526599)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 1035923583082487942) (lf 16040845519) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 7583703087) (lf 136904298930391) (lf 141304224768221)) (node (lf 10404369013426501148690) (lf 136901614297241) (lf 12913153249393756520478) (lf 3277079))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938201) (lf 125358017388676) (lf 62129454227497)) (node (node (lf 7674638256168252850316) (lf 1245208) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6789194545579406164104) (lf 132506252353681) (lf 132507192107241)) (node (node (lf 30238650327059) (lf 1753174) (lf 30238650327059) (lf 30238650327059)) (lf 1080961229026295952) (lf 14832853203) (lf 17248805055)) (node (lf 85837127537679366701088780) (lf 12819325107) (lf 14967038111) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 10773132750418941878276) (lf 14631420108) (lf 1117024664621449384)) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094009381) (lf 186922681532436) (lf 1859763)) (node (node (lf 100615985488007) (lf 126458199326806) (lf 100615985488007) (lf 100615985488007)) (lf 101716973740181) (lf 53332555767837) (lf 141304224751857)) (node (lf 1302559) (lf 68723570810909) (lf 141302345474257) (lf 3178801))) (node (node (node (lf 756688309476966532) (lf 3473785) (lf 756688309476966532) (lf 756688309476966532)) (lf 1368103) (lf 15906611405) (lf 139104396091565)) (node (node (lf 83418980732527781374738436) (lf 136350046027806) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243471) (lf 1540282755446259734) (lf 140754200232120)) (node (node (lf 101715631349911) (lf 136355548954736) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091751) (lf 139103322218701) (lf 3449251)) (node (lf 87421577519247) (lf 4228341791) (lf 1603340847951945764) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (lf 53328528777233) (lf 175926021586976) (lf 1071984270166999206)) (node (node (lf 113811198828687) (lf 116557896908816) (lf 113811198828687) (lf 113811198828687)) (lf 26940786647049) (lf 62128917192783) (lf 16040911023)) (node (node (lf 7822230218758660702340) (lf 136351522422836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3288670225) (lf 123709622493337) (lf 141304224653533)) (node (lf 120407060603027) (lf 136901614182553) (lf 123710025195679) (lf 3473689))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (lf 1008894837821505688) (lf 127007486173319) (lf 136904835916005)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 8560118009301034107016) (lf 1080987069898653840) (lf 132507057856689)) (node (node (lf 87421443301523) (lf 1966192) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 16846151899) (lf 16040845503)) (node (lf 103914654638235) (lf 16845856923) (lf 53332555735073) (lf 3326247))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 7315529805) (lf 62129722662957)) (node (node (lf 46730922074131) (lf 136349911810076) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 121510330785989) (lf 991319)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 68725718556749) (lf 1157563659344281824)) (node (lf 52228882882575) (lf 139100906021021) (lf 9445746397716005191888) (lf 3506485))) (node (node (node (lf 9887797121271134814221) (lf 3219847) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 56628540153895) (lf 6376005711) (lf 130307497500845)) (node (node (lf 117108257235091) (lf 1376296) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 122610110881943) (lf 16980599003)) (node (lf 119309428007061) (lf 100617327796375) (lf 121510330736797) (lf 3383707)) (node (lf 8191075032088930599054) (lf 11732412989545260630046) (lf 130307766132901) (lf 3473729)))) (node (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 6509830169) (lf 55531042021381) (lf 1908841)) (node (node (lf 44533509398537) (lf 131951059927056) (lf 44533509398537) (lf 44533509398537)) (lf 10920940888539839889416) (lf 12396644407632502292496) (lf 1974385)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 1008925627905638552) (lf 1153060609606779068)) (node (lf 981886983818403986) (lf 1116994424494424216) (lf 15101321423) (lf 3293467))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (lf 29140078370853) (lf 126458200121478) (lf 136904835915945)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 1433773) (lf 14698602707) (lf 8892402629997261095088)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 1810525) (lf 140753462083774)) (node (lf 121506840682645) (lf 8389107771) (lf 123710025212121) (lf 3522857))) (node (node (node (lf 84122371432583) (lf 3457393) (lf 84122371432583) (lf 84122371432583)) (lf 125905424130181) (lf 5167947789) (lf 68726792429613)) (node (node (lf 29139004497941) (lf 100066161770526) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 119311307415701) (lf 712759)) (node (node (lf 10330320810210796666888) (lf 138553498501216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846776247694688404) (lf 139103322218715) (lf 3219847)) (node (lf 86441664369572614550798350) (lf 139100905906333) (lf 9445746397715736690848) (lf 3359035))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 127005338443943) (lf 100949364644900102929432590) (lf 1135039063399170220)) (node (node (lf 86321931657349) (lf 125355600674856) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 999917878962176198) (lf 16846119099)) (node (lf 7969714099905612644488) (lf 828762948696850582) (lf 8265136760400524181660) (lf 3244301)) (node (lf 8191210140077751713934) (lf 105015642808479) (lf 1062977070778040484) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (lf 53328528793625) (lf 4228358193) (lf 131407277777095)) (node (node (lf 43433863667727) (lf 83572547584016) (lf 43433863667727) (lf 43433863667727)) (lf 127005338427527) (lf 14966972615) (lf 1648378493358686254)) (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 123709622509781) (lf 208915598639164)) (node (lf 1269787) (lf 136901614297269) (lf 53332690001999) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (lf 88521357598865) (lf 125907840311429) (lf 62129454243881)) (node (node (lf 6493974569610265067656) (lf 92369177608216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716168335497) (lf 132506252353741) (lf 13577312605488510795824)) (node (node (lf 30238247673863) (lf 136351656640566) (lf 30238247673863) (lf 30238247673863)) (lf 132503030833321) (lf 6376104027) (lf 17249034431)) (node (lf 51131384569877) (lf 12819341499) (lf 14967070879) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3539301) (lf 13355835527) (lf 13355835527)) (lf 29140078338053) (lf 1695949) (lf 1080992019110461608)) (node (node (lf 14161207443) (lf 1277980) (lf 14161207443) (lf 14161207443)) (lf 3288703013) (lf 51132995510293) (lf 2056403)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674136010772) (lf 68725718605853) (lf 17249018097)) (node (lf 8117414157133615939724) (lf 4094009373) (lf 141302345490641) (lf 3309867))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 1026915284316102788) (lf 14832738501) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 125354929586206) (lf 29139004465157) (lf 29139004465157)) (lf 4228259887) (lf 990909030104334484) (lf 141303956054201)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091763) (lf 123709890928845) (lf 3326211)) (node (lf 105014166282391) (lf 1135011022027194524) (lf 59930430971941) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 2214830105) (lf 175926021685296) (lf 127008828350631)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (lf 1384489) (lf 16040714383) (lf 16175194319)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (lf 3288703017) (lf 123709622509721) (lf 141304224768189)) (node (lf 87421711769747) (lf 101716973658265) (lf 12913148743045081579550) (lf 3375385))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 1630279) (lf 66527500738601)) (node (node (lf 7674638256168252850312) (lf 116558433779736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560118009301034123428) (lf 1080987069898670284) (lf 132507192074417)) (node (node (lf 30238650327047) (lf 1835104) (lf 30238650327047) (lf 30238650327047)) (lf 1080961228892078224) (lf 16846135515) (lf 16846282975)) (node (lf 85837127663781805736280084) (lf 12819325083) (lf 14966972575) (lf 3227943))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10773348923201055662084) (lf 1679437) (lf 1941613)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 3020201997) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 118208171532423) (lf 131955757547606) (lf 118208171532423) (lf 118208171532423)) (lf 103916265447589) (lf 68725987057741) (lf 141304224751841)) (node (lf 17044242358287) (lf 95509714816837451367415836) (lf 123709890896033) (lf 3391797))) (node (node (node (lf 756688309946753158) (lf 3506553) (lf 756688309946753158) (lf 756688309946753158)) (lf 30239724216359) (lf 14832738445) (lf 132507057627309)) (node (node (lf 83418980840616371454885892) (lf 138549069316126) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449600047) (lf 122610110882003) (lf 136904768684216)) (node (node (lf 101715094462601) (lf 138554572243056) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 123709890863261) (lf 3457285)) (node (lf 105014032031887) (lf 4228309039) (lf 1603338648727093284) (lf 3375425)))) (node (node (node (node (lf 2483200005) (lf 3260753) (lf 2483200005) (lf 2483200005)) (lf 6509830173) (lf 175925887369248) (lf 1044962122311188646)) (node (node (lf 927837190414786694) (lf 117657408552976) (lf 927837190414786694) (lf 927837190414786694)) (lf 57727649128485) (lf 53331750412305) (lf 131407143362735)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703081) (lf 136903762026649) (lf 139104127525053)) (node (lf 837756402579759250) (lf 833265998702641304) (lf 123710025162959) (lf 3490073))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (lf 1008894837821505680) (lf 127008023044231) (lf 128108608659625)) (node (node (lf 1812111379) (lf 126454038577176) (lf 1812111379) (lf 1812111379)) (lf 385069) (lf 14430150867) (lf 141303419347121)) (node (node (lf 100615582834835) (lf 2031736) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 14698569883) (lf 140754267521246)) (node (lf 121506840682651) (lf 9224227824150620029082) (lf 1585320401457348640) (lf 3408169))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 5436448781) (lf 68727060930637)) (node (node (lf 29139004465171) (lf 138548935098396) (lf 29139004465171) (lf 29139004465171)) (lf 15906250925) (lf 117112149942421) (lf 991287)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 68725718556701) (lf 3162371)) (node (lf 52231030431767) (lf 103915996946589) (lf 8302034753247350751392) (lf 3522869))) (node (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 56627600613383) (lf 7449747535) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 11879702671) (lf 119311441649815) (lf 16980598971)) (node (lf 119309428072601) (lf 105015642742935) (lf 139103053717661) (lf 3408135)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 128108474179749) (lf 3506497)))) (node (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (lf 6509830161) (lf 1459212463857246212) (lf 62129454243941)) (node (node (lf 97316511015053) (lf 136349106503696) (lf 97316511015053) (lf 97316511015053)) (lf 10920940892388331929608) (lf 12396716465226540220432) (lf 62129856946281)) (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 97318524493969) (lf 1117012018962530456) (lf 1139548160517701820)) (node (lf 981886983952621714) (lf 1531963) (lf 123710025097375) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (lf 55528357437477) (lf 647245) (lf 136905372803301)) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (lf 1532077) (lf 14430134419) (lf 9445818464107209818288)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 53332555817045) (lf 137454927200446)) (node (lf 121506840682637) (lf 68723570860085) (lf 141302345490653) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 99517413499013) (lf 7315628109) (lf 13429734148748914294828)) (node (node (lf 46731190542357) (lf 1294366) (lf 46731190542357) (lf 46731190542357)) (lf 15906349229) (lf 121510330671253) (lf 2039929)) (node (node (lf 1261025489527685140) (lf 126459138850916) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 123709890977949) (lf 3227907)) (node (lf 86441664369572614550765582) (lf 851282596235411612) (lf 9445746396616225063072) (lf 3391803))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (lf 100616656707719) (lf 14027448519) (lf 1135037413527748780)) (node (node (lf 99516339658901) (lf 131952670539816) (lf 99516339658901) (lf 99516339658901)) (lf 12819226767) (lf 999917878962176150) (lf 2072701)) (node (lf 7969822190145161576596) (lf 855785096552431766) (lf 9298167940976811278492) (lf 3293453)) (node (lf 1318945) (lf 12819292335) (lf 1044961022799544484) (lf 3195205))))) (node (node (node (node (node (lf 141838207991812) (lf 3195211) (lf 141838207991812) (lf 141838207991812)) (lf 2214846481) (lf 4228358177) (lf 131407277777063)) (node (node (lf 9961593105864873607183) (lf 85771570872336) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 127005875298439) (lf 16040714439) (lf 16175194343)) (node (node (lf 99516339626117) (lf 116560312827956) (lf 99516339626117) (lf 99516339626117)) (lf 3288719401) (lf 136903762043093) (lf 1711436585126035516)) (node (lf 32437673631771) (lf 101717107875993) (lf 53332690001951) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 123705863954585) (lf 125908377182341) (lf 66527500754985)) (node (node (lf 7674566190327676371080) (lf 98966247473176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128104447402121) (lf 123709085556881) (lf 13577312605488242360368)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833297) (lf 6376087579) (lf 17248936159)) (node (lf 51131384569869) (lf 12685107355) (lf 14967038159) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (lf 55528894341157) (lf 1794253) (lf 1117020816129425576)) (node (node (lf 12013756563) (lf 116558702215196) (lf 12013756563) (lf 12013756563)) (lf 4094042157) (lf 186923151433796) (lf 2056371)) (node (node (lf 118208171532435) (lf 123159664394326) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674136010772) (lf 53332555767885) (lf 17249018081)) (node (lf 8117414155484147122316) (lf 8389107757) (lf 141302345490593) (lf 3326251))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (lf 1026919682362613892) (lf 15906480325) (lf 132507057823917)) (node (node (lf 46732801187861) (lf 126454441230366) (lf 46732801187861) (lf 46732801187861)) (lf 3288719375) (lf 990910679573102740) (lf 140754200363224)) (node (node (lf 84122774184073) (lf 136354877866086) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957927) (lf 139103322218709) (lf 3350935)) (node (lf 122606352326799) (lf 1564735) (lf 59930162274341) (lf 3211583)))) (node (node (node (node (lf 9798992004) (lf 3359055) (lf 9798992004) (lf 9798992004)) (lf 53328528777241) (lf 175926021685280) (lf 131407143297191)) (node (node (lf 113810124972175) (lf 100065222246416) (lf 113810124972175) (lf 113810124972175)) (lf 22542605918217) (lf 8781650092566125265038) (lf 16175194287)) (node (node (lf 6641530511650192507012) (lf 126455917625396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288702993) (lf 136903762043033) (lf 139105067180253)) (node (lf 102815008792731) (lf 136901614280873) (lf 123710025195735) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 123705863905425) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 7674638256168252833928) (lf 117657945423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118005452542083208) (lf 1080978823360118928) (lf 141303419347177)) (node (node (lf 84023517438318590189256710) (lf 1867876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282405043) (lf 14832853147) (lf 16846282943)) (node (lf 85837127663781805736230924) (lf 16845889723) (lf 8265145767599913156766) (lf 3260711))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 10773348927599370608644) (lf 5436448837) (lf 68727060930661)) (node (node (lf 15944596496403) (lf 126454307012636) (lf 15944596496403) (lf 15944596496403)) (lf 7315365933) (lf 121510599237843) (lf 137454121795762)) (node (node (lf 118209782210711) (lf 136353804124246) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447573) (lf 53332555702301) (lf 141304224686305)) (node (lf 52228882915351) (lf 103916399665309) (lf 141302345441489) (lf 3424565))) (node (node (node (lf 756688309946753156) (lf 3539321) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628003282983) (lf 15906480269) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 91277957943850287122137102) (lf 119311441748119) (lf 1153058409375531192)) (node (node (lf 101715631349909) (lf 138555109113976) (lf 101715631349909) (lf 101715631349909)) (lf 101717107859607) (lf 139103322218653) (lf 3514795)) (node (lf 122608365592719) (lf 4228309023) (lf 13134568226422339960868) (lf 3408193)))) (node (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (lf 2214797329) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 927837191354318991) (lf 123154966773776) (lf 927837191354318991) (lf 927837191354318991)) (lf 10920688686960707141640) (lf 62128917192781) (lf 16040714415)) (node (node (lf 1237015) (lf 1490998) (lf 1237015) (lf 1237015)) (lf 62125695639569) (lf 136904298930329) (lf 1153060609606910172)) (node (lf 981871590655615122) (lf 1116994424628740264) (lf 15101321431) (lf 3522841))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (lf 1008894837821472912) (lf 117661570228358) (lf 136905372803303)) (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 483373) (lf 14698586323) (lf 9445818464107210014928)) (node (node (lf 118207768879251) (lf 2064508) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 16846119067) (lf 140754267521214)) (node (lf 121508719730843) (lf 1548349) (lf 1585320401457250336) (lf 3424553))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 99517145063557) (lf 6241755205) (lf 68727060930605)) (node (node (lf 46732801122323) (lf 92369580261406) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 121510599237829) (lf 843863)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 86441664234464075638292494) (lf 139100905971885) (lf 9445746397716005191840) (lf 3359031))) (node (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 10847144912193109417990) (lf 5436465167) (lf 1135039063399366828)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 118211661586583) (lf 2056411)) (node (lf 119309428007049) (lf 855785096552530086) (lf 139103053652125) (lf 3178761)) (node (lf 8191210140627843104910) (lf 12819325111) (lf 130307497435301) (lf 3522881)))) (node (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (lf 88521357631641) (lf 1459221259950268420) (lf 66527500755045)) (node (node (lf 88520417992841) (lf 138548129792016) (lf 88520417992841) (lf 88520417992841)) (lf 10920940892388331913224) (lf 132506252353743) (lf 62129722695761)) (node (node (lf 17044108140551) (lf 125356540198966) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 1117015867454570648) (lf 1153060608667254972)) (node (lf 1286173) (lf 4228358203) (lf 15101321375) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (lf 29139809902597) (lf 745549) (lf 132506789388457)) (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (lf 1532079) (lf 14698569875) (lf 9445818464106941382832)) (node (node (lf 100615582834823) (lf 126458065109076) (lf 100615582834823) (lf 100615582834823)) (lf 169328817643556) (lf 68725987057755) (lf 17249050873)) (node (lf 103914386137229) (lf 4094074925) (lf 123710025179345) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3506545) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 14027432133) (lf 13429788193594314162220)) (node (node (lf 29138736029701) (lf 116558836432926) (lf 29138736029701) (lf 29138736029701)) (lf 15906218125) (lf 990910679573217476) (lf 25233924200)) (node (node (lf 1261021641035644936) (lf 131956697071716) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 139103053766869) (lf 3252619)) (node (lf 88521357615255) (lf 1135011022429913260) (lf 15504023779) (lf 3178813))) (node (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (lf 127005875314855) (lf 14966989007) (lf 1957999)) (node (node (lf 117108525703317) (lf 136350717116456) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 972895731106496662) (lf 68726792364093)) (node (lf 7969822186296669536392) (lf 855784546461073558) (lf 1826911) (lf 3326221)) (node (lf 2214846493) (lf 12819292319) (lf 1062975421309026468) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 53328528793617) (lf 4094042145) (lf 128108608413863)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 819750800968704134) (lf 13893165199) (lf 132507192058063)) (node (node (lf 117108525670533) (lf 117659824472116) (lf 117108525670533) (lf 117108525670533)) (lf 3288719377) (lf 119311441764505) (lf 1711436585126035516)) (node (lf 10404369013426366930962) (lf 136901614297257) (lf 53332689936415) (lf 3227927))) (node (node (node (lf 13221798021) (lf 3293533) (lf 13221798021) (lf 13221798021)) (lf 88521223381137) (lf 116561924366468) (lf 66528037642341)) (node (node (lf 7674638247921714299016) (lf 100065759117336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 128105521160329) (lf 132505178579089) (lf 13577312604388730732592)) (node (node (lf 47832447000599) (lf 1736788) (lf 47832447000599) (lf 47832447000599)) (lf 1080961229026328744) (lf 14967087323) (lf 17248936127)) (node (lf 85835946946058649289785356) (lf 16845873339) (lf 122609976598687) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (lf 55528894275589) (lf 1794255) (lf 1117024664621465768)) (node (node (lf 14161240211) (lf 117658213859356) (lf 14161240211) (lf 14161240211)) (lf 7315267629) (lf 186923151433748) (lf 1859795)) (node (node (lf 118209782145171) (lf 125358687682646) (lf 118209782145171) (lf 118209782145171)) (lf 101716973740197) (lf 68725987057749) (lf 17248952545)) (node (lf 8117414157133615890572) (lf 8389107741) (lf 141302345474265) (lf 3457327))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (lf 1026919682631049348) (lf 13758931085) (lf 139104396091597)) (node (node (lf 46732801122309) (lf 131951999451166) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 1761367) (lf 140754200363192)) (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957911) (lf 123709890928797) (lf 3416479)) (node (lf 122608365609119) (lf 4228341815) (lf 1603340847951945796) (lf 3277119)))) (node (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (lf 2214830097) (lf 1441185969645944864) (lf 1071984270166999238)) (node (node (lf 113810124955783) (lf 1179664) (lf 113810124955783) (lf 113810124955783)) (lf 26940786663433) (lf 1712209) (lf 16040911055)) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7583703085) (lf 136904298930389) (lf 139105067180221)) (node (lf 120407194837147) (lf 136901614280857) (lf 15101321435) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 725166411895472272) (lf 118211393151111) (lf 132506789404901)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 8560118009301034123400) (lf 1080987069898670224) (lf 132507057856721)) (node (node (lf 84023517546408279781031942) (lf 1884262) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550840499) (lf 14967070931) (lf 16846151871)) (node (lf 88521223397525) (lf 12550824091) (lf 1843297) (lf 3309863))) (node (node (node (lf 22541666164743) (lf 3211631) (lf 22541666164743) (lf 22541666164743)) (lf 99517413531813) (lf 6241787981) (lf 62129722662989)) (node (node (lf 29138736029715) (lf 131951865233436) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 119311307530437) (lf 991335)) (node (node (lf 118209782145159) (lf 138552827412566) (lf 118209782145159) (lf 118209782145159)) (lf 101716973625493) (lf 68725987057693) (lf 141303956250849)) (node (lf 52231030431771) (lf 139100906021045) (lf 123709622460577) (lf 3473717))) (node (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239321546759) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 122610110881991) (lf 2072827)) (node (lf 101715094446217) (lf 105015642841255) (lf 139103053717709) (lf 3547567)) (node (lf 7010483411371519295630) (lf 4228243487) (lf 130307766132933) (lf 3440961)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3342673) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53328528744465) (lf 55531042086981) (lf 1071983720075411622)) (node (node (lf 927837191354310790) (lf 125353990062096) (lf 927837191354310790) (lf 927837191354310790)) (lf 10920940892388331929636) (lf 62128917192721) (lf 1080995317645164718)) (node (node (lf 17044108140563) (lf 116560447045686) (lf 17044108140563) (lf 17044108140563)) (lf 7583703057) (lf 1117015867454570708) (lf 1153060609606910140)) (node (lf 981886983952629915) (lf 1116994424628641944) (lf 123710025162911) (lf 3277083))) (node (node (node (lf 79187223900077411688054791) (lf 3490145) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1351717) (lf 126457663250566) (lf 132506789404841)) (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 163831125229612) (lf 14295916691) (lf 9445818464107210014896)) (node (node (lf 87421443301511) (lf 117661971955796) (lf 87421443301511) (lf 87421443301511)) (lf 837769598330101906) (lf 9224371956933029675162) (lf 140754267390142)) (node (lf 103914654638229) (lf 4094124085) (lf 1585320401323032608) (lf 3457321))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125906229469349) (lf 7315497029) (lf 68726792429645)) (node (node (lf 15944596496389) (lf 98966650126366) (lf 15944596496389) (lf 15944596496389)) (lf 11611185293) (lf 121510599237781) (lf 843831)) (node (node (lf 13745439023113) (lf 136354475212896) (lf 13745439023113) (lf 13745439023113)) (lf 828761849185206420) (lf 123709890978005) (lf 3195139)) (node (lf 86441664369572614550798358) (lf 139100905971869) (lf 9445746397716005126304) (lf 3408183))) (node (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (lf 100617059377319) (lf 7449862223) (lf 1080994217999302828)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 11745419407) (lf 122609976533143) (lf 2056379)) (node (lf 6789122479188201341064) (lf 855785096552530070) (lf 9298167940976811344076) (lf 3326217)) (node (lf 8191210140627843072142) (lf 12819325087) (lf 1062977070778040516) (lf 3547567)))) (node (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (lf 88521357631633) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 114909770817679) (lf 85772107743256) (lf 114909770817679) (lf 114909770817679)) (lf 101716168335525) (lf 123709085573265) (lf 62129722695729)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 1117015867454554264) (lf 17249034479)) (node (lf 51129237069845) (lf 4094124059) (lf 14967070935) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3424613) (lf 10134610055) (lf 10134610055)) (lf 55528894308389) (lf 745551) (lf 136904835899561)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 12483674284) (lf 981902380739747986) (lf 9445818463007429755056)) (node (node (lf 118207768879239) (lf 131955623329876) (lf 118207768879239) (lf 118207768879239)) (lf 169328817643540) (lf 53332555816989) (lf 17249050865)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 141302345490649) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3539313) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 14832771277) (lf 13429788191944442740780)) (node (node (lf 46730922074117) (lf 117658348077086) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488437388) (lf 990910679573217428) (lf 141303956185305)) (node (node (lf 1261025489527685128) (lf 136354743648356) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307581975) (lf 121510733455517) (lf 3260675)) (node (lf 105014166282395) (lf 1135011022429913244) (lf 15436906723) (lf 3277117))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774343) (lf 16040730831) (lf 62129856897103)) (node (node (lf 99516071190661) (lf 138549740404776) (lf 99516071190661) (lf 99516071190661)) (lf 16040452239) (lf 999917878962077846) (lf 208915598770268)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 53332690034775) (lf 3211535)) (node (lf 53328528793629) (lf 12819226783) (lf 1062977070777794724) (lf 3293509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25be0fe83ed0819 0xefc38d857311a1 0x219c4194971876a 0xd6a4bac78f12e7) (w 0x25de082825b07a6 0xd6a4bcc32d06ed 0x6fa4bdc10504aa 0x1bfa4bec2d505ae)) (q (w 0x20f24bfc76910f2 0x119c040483d90ee 0x26062c284e88103 0x13e24c1c0e1067d) (w 0x220441149858b4a 0x1f5644087d4930f 0x21dc43a49898f16 0x7124c6c8311317))) (q (q (w 0x124c7c46708c6 0x24a4c8c04f00a2 0x1b24308499385fe 0x265e3618732932b) (w 0x137c33080250851 0x12d4378871509ba 0x6bc05c81929333 0x71c1d2819a9337)) (q (w 0x3d4006499d8382 0x137426f8025133f 0x1c5436184de9343 0x269637787149347) (w 0x324d3c13b09f5 0x6fa4d4c0ef01fe 0x324d5c18b01e6 0x21524d6c131026e)))) (q (q (q (w 0x36419f49af9316 0x6624d9c3bf1363 0x26024dac3350666 0x21443d649818242) (w 0x26de39e89a48f5b 0x26e64998513124d 0x145449549bb9152 0x26fe4548933137b)) (q (w 0x20124e0c8770fd9 0x1bbc38c49c390e2 0x20be440882e938b 0x1b924e3c3ff057d) (w 0x219c3e649c98e7a 0x24ac28589289397 0x273e1fe837a939b 0xdda4e8c3fd03dd))) (q (q (w 0x21dc40c49d387fa 0x208a4ebc83113ab 0x9f4309482f905e 0x276e41c883693b3) (w 0x277e2da89dd8fe6 0x10244f0c9c10f95 0x2796433881a93c7 0x27124f3c6ef0e2d)) (q (w 0x1bcc1d949e98e82 0x27b63ea87ea93d7 0xafa4f7c21d03dd 0x1e1409649f1849e) (w 0x14e4325871a825b 0x27d639e893493e7 0x1e6a4fbc6610e39 0x20b4404479b8eda))))) (q (q (q (q (w 0x27e615b84410f86 0xd524fdc68d057d 0x3dc00649fd8662 0x2806127835a93ff) (w 0x69c29c83b50e31 0x1d943e241a78352 0x12cc26f47c5856e 0x28161eb87189407)) (q (w 0x1042503c669057d 0x16a44d34a0987ca 0x282e10e8178934f 0x137a3c3c8610f0d) (w 0x15c42244a0d8ae6 0xb3c15f4a0f8abe 0x284e43b87ca9423 0x15d450ac6670e39))) (q (q (w 0x286641c87d0942f 0x28761a08a1b903e 0x14344944a1f8992 0x9f430a4a219266) (w 0x28961eb83549447 0xafa513c27706f5 0x27842094a2987ea 0x28b641c881e9457)) (q (w 0x1b9a517c73d0dcd 0x8744704a31871a 0x192c38e4a338452 0x1fbc4338864946b) (w 0x28de365837890cb 0x174251cc6f10a6d 0x1f0c15b4a3b8ad2 0x28f62b289e88f87)))) (q (q (q (w 0x112251fc56d1409 0x290e2938a4188c6 0x29162ec85db0906 0x64625e81910a6d) (w 0x12f609f81350019 0x24a2512c32d1449 0xea439d4a47885a 0xbd439d4a49866e)) (q (w 0x304524838d050e 0x118c224852b0d9a 0x29261b684df09c2 0x1da443c870313e9) (w 0x14e41df833f0f9a 0x42c46184dd1206 0x2dc0068107004a 0x12cc27d8a490196))) (q (q (w 0x21e2524c6e50dd6 0x293619f8a4b9396 0x153c1e48a4f8e06 0x283c4d04a5181b2) (w 0x2956433887894a7 0xd1452bca4b0e05 0x27fe08589fe94b3 0x13845288a5b9206)) (q (w 0x11242b78463126a 0x12cc52988c30a4e 0xc4c515834494bb 0xb7c15f4a5f847e) (w 0x23c413c82a1053e 0x1c2c49883bf14be 0x294449a87490de6 0x107c2328467125a)))))) (q (q (q (q (q (w 0x240c36685310892 0x9400680f70176 0x297426f84dd0196 0x292452988c3041a) (w 0x249c25986eb0dca 0x18343038049086a 0x19343834a498c16 0x1d0c4a7894b0a9e)) (q (w 0x1f343b488790e7a 0x14ac39d4a5d867e 0x404078800c94c3 0x251c1df8a5c94c7) (w 0x8c07c85fb118e 0x32c1c78907004a 0x29964f0833e94bb 0x231c46f83bf12de))) (q (q (w 0x3405c80ed03de 0x32c0b3816d14ba 0xbdc1c789071232 0xe441c4828705ea) (w 0xc4c3a1894a83df 0x17e44a34a5d8826 0xf0452b833c94cf 0x2ac0b581f694af)) (q (w 0x86c104889311be 0x14ac2bd416b83f6 0x138426f8a530842 0x138452184de94d3) (w 0x24ea531ca631487 0x29a439d4a6b8bf2 0x13dc0a2800d0216 0x27b41b04a6d8966)))) (q (q (q (w 0x12cc53184fa93db 0x29c6361873a94df 0x12f2539c5a9134e 0x29a6259816714d2) (w 0x29d64528383114d 0x29d41c4838f1201 0x22ac1c4891694eb 0x27064e0887494ef)) (q (w 0x292c19e4a79881a 0x1ed443387ee9497 0x29f6232867894f7 0x1b3253fca650825) (w 0x1b644534a818df2 0x2a1605b800c9507 0x213a543c2091141 0x294a544c4411386))) (q (q (w 0x2a2e02484350966 0x1d6a546c6ef0e65 0x143df8a8f90c2 0x17ec16c86789523) (w 0xb641584a938bee 0xafa54ac67905a6 0x219c3da4a9787aa 0x2a5e1e78a969533)) (q (w 0x11040028a8f100d 0x2a6e362873a951f 0x1b3454ec72306ed 0x21d43814a9f866a) (w 0xf1c551c7671543 0x26343814aa58a9e 0x2aa64f88356954f 0x1c02555c4251525))))) (q (q (q (q (w 0x201a556c76710ea 0xcb41ab4aaf90c2 0x2ace4eb84c49563 0x17e255ac32f057d) (w 0xf6415f4ab78cda 0x8fc2f54ab987a2 0x1d8e3b287629577 0x29f23b2c3310191)) (q (w 0xac42fd82d30d66 0x1ace1c682570bf2 0x131253ec6f50d99 0xafa55ec7671032) (w 0xd5c1aa83f305aa 0x3255fc32d12f2 0xccc3664ac181e6 0x27f607989fc9587))) (q (q (w 0x18a4562c23f052d 0x2b2619982be958f 0x131a565c6f10d99 0x16da566c54901ca) (w 0x206c2624acf931a 0x1032568c8790ed2 0x241a569c5b313ba 0x2b5e4808ad58db2)) (q (w 0x16ca56cc3c11305 0x1f4456c49d793ae 0x131c56dc81f0eda 0x16ca56ec0e10a8e) (w 0xf0419f4adf8432 0x207c3b687d115c3 0x2b8e070876d898e 0x2b9648e864d1241)))) (q (q (q (w 0x2b9e37284ef0a31 0x2ba626086070b5e 0xf0453cca790e05 0x2bae2a3890f0432) (w 0xcfc4f0c9e10819 0x38410c83c115db 0x3842634aef9216 0x240c43c87691036)) (q (w 0x19342fc8aee95e3 0x151c57886ff0c96 0x11ec335844895df 0x2402578c6bd0d6e) (w 0x2bbc57549018db2 0xe3414f82a115e2 0xbd43738287057e 0x1ce437a86f707ca))) (q (q (w 0x181c0248ae90e66 0x2ba6454860b0c1a 0x19342fb83c11215 0x2bae37f87030c96) (w 0x1ce2577caa70b65 0x13042d7836915ce 0x1af416986b495cf 0x260441785b28d6b)) (q (w 0x2b9c3734af38406 0x2b9e306860715d2 0x1ce4574c4ef0dc9 0x2bde574873295eb) (w 0x29aa57cc5050dc9 0x21d4380864b0c9a 0x86420687ed0ece 0xa7c57c89050782))))))) (q (q (q (q (q (q (w 0xbd41b48287071a 0x1243738af507ca 0x192c3268a6695f7 0x1d9c43a870114cf) (w 0x241c1e0840d0fda 0xa1c1c6829f0432 0x1ce41f282f506d2 0x2bec37384350906)) (q (w 0x1b645724afb8092 0x21d4380864b0bf2 0xf0420687ed0ece 0x86457ec90115cb) (w 0xda4143838d053e 0x120c39c83e505ea 0x139c34c8049086a 0x183430586e715f6))) (q (q (w 0xea43664afb8c0e 0x16b429782f50802 0x100257fc7330906 0x2bfe17a8aff0dee) (w 0x2bc4487821915c9 0x1b9c1c6829f0542 0x12414386f5057e 0x2c0657882be95cb)) (q (w 0x1ccc581c4830869 0x2bfc1fb8ae5160b 0x1242d783e505ea 0xa841434ae589ce) (w 0x2c0c39c4aff85de 0x139c0248ae5160f 0x2c1c1b486e695cb 0x181c02484e715ca)))) (q (q (q (w 0x2b9c57d860b0c1a 0xa845804ae59152 0x1ccc14386f50dee 0x13bc17a8369127e) (w 0x2c060248af515f2 0xbbc584c6f7057d 0x120c35e86b50e66 0x2c044a5843508f6)) (q (w 0x2bec57286e70dca 0x1834303804915ce 0x27043804ae59152 0x2bee1e0841315cf) (w 0x262c3c64b018432 0x8dc11f8a6a9617 0x1fb43b387cb067a 0xf0457d84130c96))) (q (q (w 0x1e563b7879494d7 0x4540af4afb82c2 0x2c3e06d88be961b 0x131a588c9e510f1) (w 0x1c0c589c87d145a 0x1db62a3876c962b 0x2c5e3ae875b0009 0x22a258cc3c1149d)) (q (w 0x19344a34b1b95ba 0x19342fb8946963b 0x192c37f4b1f8c96 0x2c8e0c681f29643) (w 0x24c258fcb1f1295 0x2a02592c92d0c9a 0x9c1304a818972 0x2ca622b86fe964f))))) (q (q (q (q (w 0x2cae1408ac906ed 0x1ed2596c32d06a5 0x1ee24b9c5b712e6 0xcc400647b98ede) (w 0x2cc61aa897b165f 0xd02599c279057d 0x1dbc3e94b3581c2 0x1f4e54882b68edf)) (q (w 0x109a548c25d1659 0x17ec00e8b3788ca 0x1ace12b86b30bf2 0xa5259cc3831561) (w 0xc4c029849712e6 0x25ce10c8931111e 0xbdc17780a711e2 0x1bdc3a182bf1677))) (q (q (w 0xcc422e84670d9a 0x3421380690976 0x9c11b825704ba 0x12413485f70bf2) (w 0x11b42308b3a967b 0x1d0c37b8679057e 0x12ec19886cd04d2 0x97412f800d00d2)) (q (w 0x2cee37d8049046e 0xa1c15c87430cf1 0x119421380251672 0x2cf43598b3b0bf6) (w 0x240a359c6fb0092 0x131a59dc54715c6 0x20c459ec7671032 0x2d0620a84c4967f)))) (q (q (q (w 0x182c30386b31675 0x2b942a384c11152 0x2cee3df82b68d67 0x1bfa40dc97f1035) (w 0x19342a3897f9626 0x9f448a4b43925a 0x2d0c4984b4591e2 0x201c2204b438e86)) (q (w 0x1acc5a18ae4900f 0xf4c1e682be9687 0x2cc61c68b31168f 0xd6c1aa8255165d) (w 0x2d264e08706965f 0x2aa25a5cb471185 0x2cba554c6c5074e 0x12413c838d1696))) (q (q (w 0x2d3618988f09697 0xbac3414b4f9262 0x1fb442a84110d42 0x124437f88750ece) (w 0x1d663ab8759109e 0x20d4427c85b10b1 0x2d462db86a710b3 0x1ecc3b388750dfd)) (q (w 0x2d443ac89910536 0x2c9410c86290626 0x1d0c496893111e2 0x2d2c2a382690c02) (w 0x240c06d80d10196 0x2b943598b1b1686 0x1cf44b046b39152 0x1cf43a1896a8eb3)))))) (q (q (q (q (q (w 0x2bde3778af69687 0x63c29b4b4b926a 0x2d2a5a9c6f50b46 0x27d64fa860d0c0e) (w 0x112415f86710bf1 0xa1c37a86f7053e 0x13bc17a83690e66 0x12437286e715ea)) (q (w 0x1f2c43b878c9697 0x2d5e013842696ab 0x24b45acc313158d 0x2d6e47889311206) (w 0x230a5aec21f0159 0x8c1aa4b5f81b6 0x2d8e00d806896c3 0x2c3a5b2c2d506a9))) (q (q (w 0x31419b4b0f81c2 0x2d9e03c82de818b 0x22225b4c497111d 0x2cb25b5c1f7043e) (w 0x25d42db4b6d8706 0x1d743ad899096df 0x2dce1c1897896e3 0x27d25bac66f0bf1)) (q (w 0x27543c646b38d66 0x1d543a9800493eb 0x1d5659e878c8ea7 0x2b025bbc6d91249) (w 0x2d1c5b683550046 0x2a7a560c32d0706 0x8c00680bd016e 0x1baa54fcb6d06aa)))) (q (q (q (w 0x216c3db4b798a32 0x16ca5bdc7910f6f 0x1b6448a4b7d841a 0xcb41c18a9e96ff) (w 0x4541f28b72953f 0x1e343f6815b081a 0x2e0626388190ece 0x2dca579c58515e5)) (q (w 0x14bc25f4b839452 0x2c24366873b0186 0x2ce416a8b8306e6 0x2a7c1da8b810196) (w 0x1fb2297c4c1065a 0x2e0e2098a9f9546 0x21d4262841515d5 0x2bae41887671032))) (q (q (w 0x240a5c2c5470b66 0x1245bf82810a5e 0x8642a3860b0c1a 0x2e061e38b808a5f) (w 0x2e1e26389f502b5 0x2e2637a85a30e75 0x16ca297cadd0a5d 0xe345bc4b8b8afa)) (q (w 0x241c26086070b5e 0x24d4572852f1636 0x26425bcc8a90d66 0x2e360ad81610232) (w 0x132c37f8415163d 0x1e343b3881910ea 0x1efc3ae875b171a 0x2e0c1e283b9056e))))) (q (q (q (q (w 0x151c3a1894b0626 0xa1c47a82e10432 0x181c024891916f2 0x24d4572852f0c16) (w 0x2e025bcc8a90d66 0xa0456088c7041a 0x241c2a3804916f2 0x24d4572852f1636)) (q (w 0x2b025bcc8a90d66 0x2cc41434ac18502 0x1ae45a08b1e9663 0x16dc37f848f0c96) (w 0x57c3c787691066 0x1d6c4c880050246 0xee415b87bf0eba 0x206443a8aa1078a))) (q (q (w 0x57a40cc2190a8e 0x26440028aa18246 0xadc3df875d0eb6 0x1fb452e83c50772) (w 0x86440c87670f1a 0xb84177827911ea 0x231c56089191662 0x32c06880df01b6)) (q (w 0x14bc58d890716f2 0x182c30686070092 0x24d457286b31152 0x1d6e433878e8a5f) (w 0x1e3e0ad875d8fde 0x1cf429747bf8822 0x206637787348a5f 0x26462a489d71599)))) (q (q (q (w 0x181c29785190dc9 0x14be2d784c10d66 0x1ace21a84831519 0x18342d78af70a31) (w 0x1aca4ebc6070dca 0x183402489d70a0a 0x1ace39e86070dca 0x11224ebc4b309f5)) (q (w 0x137c2318a5d8aba 0x10d428284b309c2 0x138c00e800c9583 0xd5c15886cb0662) (w 0x27fc597824f05a2 0x95425b800c963f 0x2ad44ff83570d9a 0x111c598857b163e))) (q (q (w 0x2aa428284350886 0x9e41c68b2f0dd6 0x27fc305860704fa 0xe8c39d4b1f8092) (w 0xb54598c2bf074e 0xa1c1968b3906aa 0x23ba5a0c60d0092 0x2d0414088f50db2)) (q (w 0x1bac28284350906 0x2c7c02489ff0c0e 0x23d25a0c6b30b5e 0x29842244b798db2) (w 0x290c26f84e108c6 0x2de4306842d0966 0xe0c14388ef05ea 0x23fc5728b410dc6)))))))) (q (q (q (q (q (q (q (w 0x1acc58f804913fe 0x10942fd4a618b5e 0x2e0636c89289683 0xf825c6c281122a) (w 0x10b428284b314a6 0xae43598049171a 0x29b40a84a53857a 0x112429586cd0662)) (q (w 0x137c27084fb08c6 0x10b428284b31486 0x1acc305860d0b5e 0xa0417a804913fe) (w 0x183437187389487 0x29b602484350906 0xd645c6c0270019 0x137c27286cb096e))) (q (q (w 0x2e342714b8f93fe 0xd541ad86cb0662 0x1244ff8b8f14da 0x2e3e5218a5305ea) (w 0x13825c8ca9b06a9 0x29a538c02714e2 0x1ae44b980ab0376 0x98c25b84e10bea)) (q (w 0x8dc5b18a71001a 0x2e445368a9b06b2 0x9a45c785390af6 0x27fc454860d0c0e) (w 0x29842d786b3163e 0xbbc17a82f70572 0x11ec223844314a6 0x12452184350906)))) (q (q (q (w 0x1d763ae815e8377 0x2cc24b9ca7b0529 0xb5428284350906 0xcb459c86eb06aa) (w 0x2c7c0dd82870706 0x181c02485af13fe 0xf820ddc6b30c1a 0x294e16d8a43874e)) (q (w 0x6ee29781bb124d 0x1c02530c52f124d 0xff439d4a6d8782 0x2a6e06e816094e3) (w 0xcf4380823714cd 0x2c7e024843494cf 0x2a2a598c0790151 0x252a545cb1f0a0a))) (q (q (w 0x1f2c43a86d914ce 0xf0420687ed0ece 0x2a2c36c8a468f97 0x231a533c91514c2) (w 0x299c4614a8b8db2 0xcfa533c8a914a2 0x56c3c98a199432 0x24d25c7c11516c7)) (q (w 0x299e5338b938d66 0x2e56274882f0b69 0x10ac5238af311b5 0x2a619280a8948f) (w 0x10b4524c5051491 0x2bce4548a610a5e 0x268602489a11185 0x2641488b6b11a9))))) (q (q (q (q (w 0x104c2db834503a6 0x1f340ad8161081a 0x1da43c687ed1062 0x2bbc43a88790ece) (w 0x16bc29c857b0e06 0xda44d083c10432 0x2a723e6c6eb06da 0x1b8c5c789a18d8a)) (q (w 0x1b0c1e082190f9a 0x121c22384430e42 0x9f45c98af3163e 0x22a43598a6114ce) (w 0x71446147cd8c0e 0x3416b82d5017e 0x2c2459284250bf2 0x1d0c36184e30c96))) (q (q (w 0x71638187010a72 0x2a7646d89811251 0xcf25b5caab16b5 0x1d0c5b54b8f846e) (w 0x1ecc54e8143001a 0x21d43b887671046 0xf0421581c510e6 0x7e40d981f6838b)) (q (w 0x137c29c857b148e 0x7144d086e306d2 0x111c24387cd0196 0x1b0c3908b1f0886) (w 0x181c02482690b5e 0x29840dd86b30c16 0x22a4533828104fa 0x2d6a0d9caf31726)))) (q (q (q (w 0x133c3b48a930f6a 0x103437586cd0fde 0x1cec1f2836906de 0x2d3a0e2c21904d2) (w 0x8643f684130e86 0x2a8c5c983c11152 0x1b321b7cb930782 0x712267c4b7066a)) (q (w 0xdbc2a781b30e86 0x181c5338b930782 0x6ec359860d0c16 0x22a4241844314c2) (w 0x1cea0d9c1bb1206 0x299c56b41c587ee 0x10b40dd81b304fa 0x6ee5bb894e8367))) (q (q (w 0x1b9c0dd83690e71 0x120c21681b315ca 0x6ce359860d0c0e 0x20ea1b7caf90869) (w 0x1ace2d980cb15f6 0x14bc4548a490869 0x6ce0248a610366 0x243c297c3131705)) (q (w 0x1f4419f47218e86 0x2ac03d84aa8ecf 0x2923b4c2270146 0x144c375477180ba) (w 0x181c28689c88f6b 0x1d2435e47cd8366 0x21ce39e8a8c9047 0x1243e684350906)))))) (q (q (q (q (q (w 0x293a3e6c9350c1a 0x2bba4d0c3c901ca 0x29261e08a478412 0x1db2530c0cb098d) (w 0x278419e476d81ca 0x299e32686fe93c3 0x1b32537c42d14dd 0x207a54ec3b1075e)) (q (w 0x1614524481f9432 0x24a43e68a198a8e 0x11044e1882a9493 0xbdc05149c38b16) (w 0x1dc6039877095af 0x1bdc14383f50e75 0x1bdc0e24ae5857a 0x2bce030800c838b))) (q (q (w 0x223a049c2f70125 0x62c0f84afb8436 0x121c3b8800d135a 0x230c58fc48308f6) (w 0x12457d843511b6 0x84c0fd81b31492 0x2d3e58f843495f7 0x236a5adc22311b5)) (q (w 0x1db44618049163e 0x2924024843516b6 0x104a3b6c7cd0366 0x16dc41b88390fe6) (w 0x151c4478317092e 0x20de49887cd0782 0x20da524c3110825 0x1db63a18afb0eda)))) (q (q (q (w 0x181c36d89b90dd5 0xe2448a48378366 0x1db40d986d9106e 0x14e40b58b82906f) (w 0x1b0c21a84df08f6 0xc4c17b82f50e76 0x2bfc0f788f5050e 0x144c3da83890722)) (q (w 0x12441b89371296 0x6cc306860b0c0e 0x1f341e0876d0e86 0x1baa0b5c0491606) (w 0xc4c53541ef94ee 0x824375839111e6 0x1db62868a7311ba 0xbd414383910dd5))) (q (q (w 0x7bc286835d0eda 0x1d0c0aa8049127e 0x82446c41ef8a1a 0xc4c17a8a731706) (w 0xe241c888ef050e 0x1db62a3850d0dd6 0x143441bc3890dd5 0x1db63b689209373)) (q (w 0xfb445d807d037d 0x66c43b87d706c2 0x5a409a84bd10ea 0x13ec3818449022a) (w 0x29cc39d86c30dea 0xa1c15c82f507ba 0x1bec134839115ca 0x268406586eb0a1a))))) (q (q (q (q (w 0xce44dc876d149e 0x5a62a383c10a1a 0x2a9c2d9820911b5 0x151c0b4857d0b52) (w 0x5a61e087430092 0x29bc5318a690e75 0xe241c8828705ea 0x181c02487b50966)) (q (w 0x1f3437d85af0c1a 0xf7621681b30a1a 0x10b41ee816903dd 0x1834305860702d6) (w 0x1baa0b4c7cd0366 0x1434481816b871e 0x5a40d9860703df 0x86c57585b687bb))) (q (q (w 0x2e0a3b6c547092e 0xe3c56a48758426 0x5a40d9815514ea 0x2d3c4454a4f87ba) (w 0x84c10d88d7117e 0x298e02481fb0412 0x662534c049169d 0x7140fb81f50262)) (q (w 0x10d42238483090e 0x4c6111804914d2 0x235c098876d1115 0x24145318b850b0a) (w 0x2402098c9070f6a 0x161446b813107fa 0x1d0c4878a63170a 0x24143e6860d0c16)))) (q (q (q (w 0x181c0d98a4f0f6a 0x4c60b483dd120e 0x2bca0b4c2d507c1 0x1db61ab82b10662) (w 0xcb414382f51721 0x28823e6cb2f06aa 0xa040b586db16fe 0x235e30381310366)) (q (w 0x1b3459580c3097d 0xb5415f83a70746 0x2406305832d1672 0xafc16a82d10ed9) (w 0xa1c554873b0746 0x120c3e688d71202 0x4c44d48435088e 0x1241ee8a4f0f6a))) (q (q (w 0x4c60d9860d0c0e 0xf761ef82bb07c5 0x12414383910dcd 0xf7e09881b30c0e) (w 0x6cc30383890dcd 0x144c37241b38262 0x1db657a8b0687c7 0x6cc1ef87cd85ea)) (q (w 0x183430380490262 0xe241c882868263 0x1243b682f50dce 0xf7e36c89448367) (w 0x1f3414348d79236 0x2b8c44547cd8092 0x175c05585391122 0x240657e81fb042a))))))) (q (q (q (q (q (q (w 0x241629c81fb0bad 0x24dc4838ae30f96 0x24623e5c6d9115a 0xf943e588a71202) (w 0x120c23d84870e72 0x1b9446b850f086a 0x1bbc5848af10376 0x13220ddc0490dea)) (q (w 0x27b420847cb95b6 0xa7c0dd8b0491af 0x1f3451882790546 0x181c305813115fe) (w 0x56a0ddc0490c1a 0x80407083611312 0x246c4848939023e 0xa7e2d4859511c2))) (q (q (w 0x3841e08a4d0e01 0x24e44ac89510c9a 0x2bc428489551212 0x1bd45848b4b0dca) (w 0x2be4134829f0e66 0xa7e57a83e515ee 0xa7c45785090dc9 0x28c413c81bb085a)) (q (w 0x181c0248aff0f9a 0x6ee098860d0c16 0x1240dd83690ed9 0x246a0ddc60d0c0e) (w 0x6ec373429f8db2 0x3843e541bb8c0e 0x182e1c186e68547 0x183430381b30375)))) (q (q (q (w 0x6ee23285f88367 0x6cc3b6c7451255 0x1e3c20941b38262 0x1f2e25984e08f1f) (w 0x1f361e3820b0825 0x1312480c5531341 0x1934380481b9036 0x219c41f85e69343)) (q (w 0x154c58a49ed90f2 0x1af423086b6949b 0x298e28286ea949f 0x2302534c2f7012d) (w 0x154c2634a6b81b6 0x7d2539c0db14df 0x22c0554a758122 0x29de28786e88157))) (q (q (w 0x184a553c74f0dcd 0x2b6e3188ad58bba 0x2b96004800702a5 0xafa575c079038d) (w 0x295441f4af58d22 0x2bde2c984f894ab 0x2bee1968b6116d9 0x2bf625c858d09f1)) (q (w 0x2bfe0a384bb09f9 0x223a581c1470019 0x167439b4b0580a6 0x5663aa8158960f) (w 0x203c3aac8710ff5 0x2c5606d8a4c8ff7 0xaec197826306a5 0x11c0248378963f))))) (q (q (q (q (w 0x2cbe11b835a9657 0x5fa5a5c5dd0c21 0x2c443824b4f8076 0x20fe433883e9623) (w 0x219e24e85930bb1 0x2d6e2c6855b0ba9 0xddc177813d0511 0x29543824b6186ea)) (q (w 0x13f430383788e0b 0x210642d884094ab 0x2dae0bf801902f5 0x5a25c2c6310dd5) (w 0x5a61ab83550746 0xdd25c8c0fb06b5 0x6341d94b938502 0x2e6628189d6972f))) (q (q (w 0x2e6e00c801b06b5 0xa1a5cec625125d 0x2e7e17a8373008a 0x5fa5d0c6610e2d) (w 0xbc45084ba38a16 0x2e9601e86129423 0x1cd25d3c10309c1 0x1b241a94ba98d82)) (q (w 0x2eb62598ba69757 0x125d7c4610bb5 0x165427f47638ec6 0x2ece16985fc9763) (w 0x7da5dac28506f1 0xfec5144bb78116 0x2ee615e83e09453 0xdd25ddc25f06ad)))) (q (q (q (w 0xfec39a8bbd85f2 0xbd41bc4bbf8dde 0xd5a5e0c32d12f2 0x165427d4b6596ca) (w 0x2cbe1da8b2e9787 0x2f1618983111131 0x2b9a1d3c3a70d99 0x1fdc3fa4bc78c9a)) (q (w 0x2f2651489788feb 0x2a5a5e5c2cf064d 0x28a5e6c32d177e 0x43a5e7c03b0082) (w 0xdd25e8c00b000e 0x159426f4bd3808a 0x2f5e20a802897ab 0x183a5ecc0e514dd))) (q (q (w 0x742704bdb8bba 0x19345a4840e97bb 0x1e863fb87a097bf 0x23025f0c8650821) (w 0x2c225f1c925078e 0x2f9639c87370d1a 0x2f9e4b383c71199 0x2fa649a83c71185)) (q (w 0x10742208aaf0ff9 0x2fae3168930955f 0x2fb6196813913a5 0x1a140e289c717c9) (w 0xafc1fb873697df 0xb5c1314bf19612 0x122c4c94bf3803e 0x20601080809327)))))) (q (q (q (q (q (w 0x24a534c04114d1 0xebc06240938082 0xebe3878a52818b 0x2eb2529c38117d9) (w 0xe0c57d4bad8a0e 0x1dc6113877095f7 0x1255fcbc1157d 0x1d5c00247618ec2)) (q (w 0x163af80048eaf 0xda00bc76b002d 0x1eec15b40378ee6 0x1dae3de82b68ebf) (w 0xbb215bc7c1056d 0x1f641d042ed8f8e 0xe863ed83a08ee7 0x11023ddc8030881))) (q (q (w 0x202422047bd900a 0x110640584408f83 0x1e7a23cc80d08f1 0x22043b9479f9102) (w 0x11e644084788ee7 0x5a1d0c8770741 0x216c176401790b6 0x1e4e41c879285db)) (q (w 0x20a23cec7f70f39 0x21bc3af47c790de 0x1eee43787ba8ebf 0x1d5a3ecc871108d) (w 0x21c43b5475790e2 0x1ef643887bc8ed7 0x1eaa3d1c8610f45 0x21843fe47ab90c2)))) (q (q (q (w 0x1fde42888128fb7 0xada002c8510009 0x20b43bd42b790a2 0x1e6641687988ef7) (w 0x20523fec82d0ffd 0x20b441347ff905a 0x1d8641687609007 0x1e9a3e0c82d0f81)) (q (w 0x1fa43d847a78fd2 0x1dde3f487768f63 0x1df23f1c7e90fc5 0x11144cc477d8fd2) (w 0x201611f83408fd3 0x1122404c23f0679 0xf04469480b8b32 0x18ac496480d877e))) (q (q (w 0x2d9400d82629027 0x284c404481586ae 0x20a641e85e8904f 0x20b609e81330019) (w 0x20e607283bf14fd 0x8fc3268a4b0e01 0x202e2c7880a908f 0x19dc428c2db0e31)) (q (w 0x139423286c310b7 0x1594430c9a309be 0x2d941f0835490df 0xdda1f0c6c50dee) (w 0x219420648719452 0xb1c22b89f890ef 0x1002440c5e90bd6 0x1bbc546873705fa))))) (q (q (q (q (w 0xcb412a83569333 0x189e313892c9497 0x2fb61e083c7117d 0x174242dc85b0e29) (w 0x24525fac599093a 0x216a5fbc8db07da 0x25ba5fcc4dd08ca 0x21042f44bfb877e)) (q (w 0x28ac19e4bfd8f9e 0x53c5e783789457 0xbc417d80a2979f 0x2ffe011835285f7) (w 0x104a58fcb1f065e 0x71a5e3c313178e 0x131a600c35b17e6 0x249c601c54901b6))) (q (q (w 0x104c3f689d51186 0xed41eb82190626 0x301e2a38926980b 0x24d4496864d0e0e) (w 0x104c3f6898b180a 0x301610c83b50626 0x36c0b089f50995 0x4643e949f58a92)) (q (w 0x4545b9891507d6 0x1e54208815b07ca 0x20842634c098fea 0x864028804f1812) (w 0x12545a84c0b8626 0x8645e3464f8c9e 0x303e28286e8981b 0x9b613682730fa5)))) (q (q (q (w 0x2c5a608c6ef0e6d 0x2c7c1aa4c13809e 0x12542204b1f865e 0x1b1438d4c158922) (w 0x1e403d83590cee 0x58260bc1c717e6 0x27cc35340d781ae 0x16042d949f38b6e)) (q (w 0xf2c1f8853f1833 0x1dac60a87dd0fca 0x306e1ce87c50ebe 0x1946328823b0bd1) (w 0xcbc5cb4c1d9836 0x57c1af829a983f 0x308e18984129843 0xcc425d81450191))) (q (q (w 0x3082612c0f30316 0x32610c7b90f2a 0x30a60398c27984a 0x1e2609780050f11) (w 0xa6c06f80d10066 0x1ee43ca816102be 0x1f04425865e9857 0xa742f284c4985b)) (q (w 0x3440918762985f 0x30c60b0815f01be 0x30ce08c80d102b5 0x30c4028804f0ec5) (w 0x4743b14c359866 0x30ac06f80d1186f 0x30e63ca816102be 0x30ee316862912bd))))))))) (q (q (q (q (q (q (q (q (w 0x304261ec53b0989 0x14ec60c4c3f8b52 0x310e08b815a9883 0x2cfc2d94c4581a2) (w 0x311e2cf8448967f 0x9d2624c11f170d 0x1ebc1738c4b8d9e 0x3442f28761052e)) (q (w 0x1c6c29c84c7098a 0x21b43dc86a10c96 0x21a4427886313aa 0x30742094c4d8dba) (w 0x1440278c4d05d6 0x1fd437d83391856 0x27cc431883d10da 0x21a4427886b13b6))) (q (q (w 0x2c5a60ec6ef0dba 0x30e4028804f188a 0x1e546208807182a 0xd6261cc4950922) (w 0x3415f810504b6 0x7dc0c680870116 0x53410f8c2503e6 0x247446585a9065a)) (q (w 0x30e460e88e3112e 0x218c4ea886d1806 0x276c10c89f3092e 0x1b74434884f10d6) (w 0x1fd420883e50dde 0x307636e886d0432 0x15f43de853b0b65 0xbac1f8873b0fca)))) (q (q (q (w 0xff4626839d0cfa 0x237c48c84110826 0x1440278c1d128e 0x12543698c391856) (w 0x1bbc10c89f30922 0x21ac4ed886d0fea 0x249c36e8869109e 0xadc3ef4c1d9876)) (q (w 0x15143274c4d8796 0x307660e89328c9f 0x138c60b82dd0101 0x15cc084871b038e) (w 0x71c5f983588103 0x20260bc5730212 0x1e0a040cc170d8a 0x90420d4783800a))) (q (q (w 0x10a260bc5e70bd2 0x2044614c4f804e 0x20614586990966 0x314608c80cd02b5) (w 0xfac6108b711675 0xf0c20883e716e3 0x1e5462887f50826 0x18242ef4c5190da)) (q (w 0xcb40a686cd0a02 0x10441f2873b122a 0x21b43fa85a918a7 0x315661d8c510966) (w 0xce460d83ef11b5 0x104460dc9f30df6 0x314462a84130786 0x1bbc43687f50102))))) (q (q (q (q (w 0x21a4427886b13b6 0x30ec60e82190dba 0x31561668c4c8103 0xf9439d867d0d42) (w 0x104420983e707d6 0x11946274c578b52 0x1c6c271835b189f 0x315c11885730212)) (q (w 0x1bec19c835d072e 0x230a62bc6ef0966 0x192c38d8c598ae6 0xf9439d867d0d42) (w 0x316e37785a90822 0x306c23282c10ced 0x1044209871b09c6 0x316c11885730212))) (q (q (w 0xa2c2d7815518ae 0x30ec37784b30d32 0x314c62886dc9837 0x306c0ce82310b52) (w 0x16bc0aa86ef0102 0x21ac4ed87f50432 0x1b74434884f10da 0x24a460e84b31876)) (q (w 0x8c608484de8103 0x137a60dc4690e31 0x2044994c1d8216 0x21b43fa84128103) (w 0xed461d8c518dba 0x20649980810432 0x2b2629c4950b6d 0x4740af407780ee)))) (q (q (q (w 0xc4c0404c57809e 0x316e2a386fe8103 0x20a262ec5470b6d 0x34458b48298c9a) (w 0x96c23482de98bf 0xafc2248105038e 0x63c0c6800d1852 0x7cc043808d0116)) (q (w 0x16d2614cc2503ee 0x305422086a508ee 0x1cc12d802898c3 0x3415f80cb082a) (w 0x22c0c684c7098a 0x1340fb81f3010e 0x30ac612814d043e 0x125c61c889d11d6))) (q (q (w 0x24942d985b70afa 0x1f8c32883ca831b 0xce40c6853b18c2 0x1b4c60188d30c9e) (w 0x104c20883e5073a 0x27543fa89610432 0x218c41e886b13b6 0x1b74434884f10da)) (q (w 0x151c4c58a66831b 0x340658bd68ca3 0x21c26384c51796 0x30a40fb809b05e6) (w 0x30940a6821f009a 0x247461c88e31856 0x16cc2be86990516 0x300c4658497112e)))))) (q (q (q (q (q (w 0xf9420983b50b6e 0x2dc204dc7f50822 0xee41e2809b1866 0x86432884130822) (w 0x1e543fa818d0a8e 0x218c43589db13aa 0x318204dc6dd10da 0xbac3e286ff0a7a)) (q (w 0x1a841dc83c5092a 0x86420984110d4e 0x26c4a1893b0c9a 0x262c43687f50626) (w 0x21a4427886b13b6 0x30ec04086dd10c6 0x63636789668137 0xa742f680510835))) (q (q (w 0x299e3fc8c168fc7 0x125437f853d0f76 0x20f432686a70922 0x21a442788631316) (w 0x24d44968b718dba 0x20404d84c10626 0x19445b8409b9876 0x26c4a3894f0626)) (q (w 0x20461d86dd10c6 0x5140a5800c8103 0x19460a78b028137 0x2a3a040c0811265) (w 0x1ef44074a8f823a 0xd6419683968f7b 0xcc14c4b0386b6 0x1ee43ca804f02be)))) (q (q (q (w 0x2f5e1fe8c1096e3 0x211432e4c298e7e 0x30a446d47bb8f76 0x1ef461a8c41122a) (w 0x15f4188849b102e 0x16cc23884171262 0x21ac4ed8abd0b6e 0x1b74431886d0f2a)) (q (w 0x30a60408219126a 0x1eea61cc0510531 0x542f64c3b858e 0x1ef63de849a98c7) (w 0x126c4078755182d 0x1976163865c98cb 0x5420d87631001 0x31a639f8a8c98cf))) (q (q (w 0x31ae490891f0d0a 0x177a636c01502c1 0x2a3419686cd0d0a 0x245425986ef0e7e) (w 0x3042637c931124e 0x8dc2f44c718e7e 0x31d617c8a9698e7 0x31ba63bc6ef0e75)) (q (w 0x30a4369857d0102 0x21ac4ed82190b66 0x2a3c4e14c298dba 0x30a66148934951f) (w 0x196463cc2c50e0d 0x1f0c3ff849a98f7 0x31fe1dc870298fb 0x31f232bc6570dfd))))) (q (q (q (q (w 0x276c2db865708e2 0x218c4c58c7f10d6 0x1fec24d4c7d8dba 0x31ec1828c7c8ff7) (w 0x1b74431898b0432 0x1e0e3c180ea98f7 0x30a4040831118f5 0x31ee11b8b029853)) (q (w 0x21ac4ed8c2915bd 0x31ac4924adf8dba 0x14406f81609853 0x31b60288c6c98d7) (w 0x5840af80b10ec5 0x21b2640c2910482 0x16a439b4c838f2a 0x23aa642c6ef07fa))) (q (q (w 0x113420d4c878b52 0x322e34286bc9913 0x30e2631c24118c5 0x211442687531902) (w 0x10fc21e849a9873 0xad422d87ba9903 0x17b215ac8810bd2 0x155222ac45508b6)) (q (w 0x179a3ddc0d1019a 0x1c62440cc170986 0x30ea60bc3590d8a 0x1f1c2c54c3b88b6) (w 0x1e0c075811d0f02 0x148c21d85450a9a 0x318c5474c8d8162 0x2a3e05885231876)))) (q (q (q (w 0x76a61dc4c318cd 0x1b72172c2e305ca 0x1a1439c4c639906 0x319e4b58967190e) (w 0x3343ed88250aa9 0x1f6e2618c3b0836 0x20960af8a8f02c1 0xd641eb873f119d)) (q (w 0x30ee2a48c6e951f 0x30a41968935151e 0x2fbc4664a8f8196 0xf5c1ea88cf1176) (w 0xff44754c6f982e 0x31ba633cc671907 0x30a45478c671876 0x15f441285870d9e))) (q (q (w 0x20f456f85390102 0x584065823710c6 0x1b7443687950522 0x197444048258432) (w 0x126c40787550fb2 0x30ee39f89209103 0x1cfc39d85a911cd 0x30ec196837d18ea)) (q (w 0xed4385840d07ca 0x12cc271470b9606 0x31be2d488d89877 0x31d440c4c8f9852) (w 0xed420683e506fa 0x319c1968c1718eb 0x324608a86cf191e 0x218c41e83111101))))))) (q (q (q (q (q (q (w 0x21b43ca829102c2 0x2a3a649c2190dba 0x454367870b190e 0xe7c0ec470b8196) (w 0x2c5c59d83e9081a 0x1c2c6484a8f98ae 0x16d46498475151e 0x2041458155104a)) (q (w 0xc2c1828adf0a72 0x21ac4ed87a10fea 0x2c40658241046e 0x1e54148815f02c2) (w 0x1c2e10c86dd10da 0x1c2c2278c8d0b69 0xa44120815f02c2 0x1e5410c8adf0672))) (q (q (w 0x1b7443589db10da 0xad629182b48e17 0x276c15a88810b69 0x218c41e845510d6) (w 0x1b74436879502b6 0x30e440187ba904b 0x1f6c2f6865d1096 0x1441478825087e)) (q (w 0x1ee43ca815f02b6 0x20f422a886d16e2 0x17a2147c6dd10c6 0x126c40787d90cba) (w 0xad615a85b508aa 0x197649a873f1261 0x1c641f283b50819 0x197463386ef1822)))) (q (q (q (w 0x15f42c386cf1852 0x1b7443687f50a72 0x1f6654787888f77 0x319c3778c750e31) (w 0x45c647832d0cba 0x16d423a86cf0fb2 0xc2c29c82b50f76 0x276c3d087950fea)) (q (w 0x20f44368b7110d6 0xa3c08a86dd10c6 0xa3e10c8311060a 0xa3c15acc6d0bd5) (w 0x86456f80810e16 0x218c41e886d0f2a 0x1cfc61f428f8dba 0xa3e369828e8cbb))) (q (q (w 0x1c2e377864b0e29 0x1eee4978281168d 0xcb41be88c31606 0x16a446d47d9922a) (w 0x10341f287d88fb7 0x8dc2a7875f0772 0x1e0c3c081230d9e 0x45406580b101d6)) (q (w 0x864182815f02c2 0x55416182910482 0x1e543fa828b0672 0x151c2a786dd10da) (w 0xa4623a85b481d7 0x1e242208587151e 0x22423c4c2190ec6 0x71c61d88dd043e))))) (q (q (q (q (w 0xdf43dd87d917e6 0x1eee4618915065a 0x1eea412c285125d 0xdf441287d9171a) (w 0x323ddc915065a 0x20943dd87d9820a 0xee420683e506fa 0x1eee48a832d1186)) (q (w 0x106c20686fd0bd9 0x1d7c3f287f907e2 0x1b3c3dd48818ed6 0x1e2405781171102) (w 0x14f42a5828b02aa 0x276c3d087950fea 0x14e42a3854f10d6 0x8645b88863107a))) (q (q (w 0xad408a86dd10da 0x864431883d0f2a 0x1eea15ac6dd10da 0x152c44088db029a) (w 0x1e2629c85470a9e 0x1eee1dc83e90819 0x161c2da847503a9 0x1e220eac7bb13f2)) (q (w 0x2cc48a81d50d9e 0x56c0288783015e 0xce40aa82b502be 0x1fd429e854b0516) (w 0x21ac4ed87a10f2a 0x218c41e85470a9e 0x1b74436821916e2 0xc44182830b0da6)))) (q (q (q (w 0x24b456f828f01d6 0x756065835881d7 0x131a147c04f1541 0xb1c63c42b581a2) (w 0x20f43af8a668f13 0x10441ce888190c6 0x1b7443687f50826 0x13ec084851e9123)) (q (w 0x1d42533c6c31606 0x2a3e39b873b0d0a 0xa2453386850e75 0x230c196837d104a) (w 0x24c4412c5a9122a 0xa5c11b88db0d9e 0x224417083ef05ce 0xa2c2d78155022a))) (q (q (w 0xf9420983b50f72 0x1b7443687f50822 0x220644086dc9123 0x22041738c7b052d) (w 0x554448815b0196 0xed43dc87950516 0x104c1e28411073a 0x1bf436e886d0fea)) (q (w 0x1fd4209854b0a9e 0x312a440c6dd10da 0x1eb411d829716e2 0x1ee43f287e70ed6) (w 0x1044209839d07e2 0x1eb636e886d0fea 0x1f8c13a87b11001 0x904028829c8f63)))))) (q (q (q (q (q (w 0xf2c0668c428fc7 0x1d7c3e187dd0ec2 0x115436787b08fcb 0x1f9411d82cd052e) (w 0x20f43ca87ad18ae 0x104c208839d10c6 0x21b43dc87e30fea 0x32042da44558dba)) (q (w 0x162c2da47ad8a46 0x1eb42aa843b089e 0x1f843e387f71006 0x10ee1e587dd0fbe) (w 0x24d4377873f034d 0x69449881a30342 0xb9c14d80530876 0x1ee419c82b307de))) (q (q (w 0xe7443589db0f3a 0x21b43fa84130822 0xce444084550dba 0xb342f441a38da6) (w 0x218c41e8c4d0476 0x15242a386dd073a 0xa143ec41a58672 0x1c6439f8963119e)) (q (w 0xdf449a86ef1606 0x2bc068815b022a 0x8dc6478753065a 0xa5c36787dd009e) (w 0xfbc17383cb1856 0xce40aa81a50566 0xed43ca85390516 0x104c208839d07ca)))) (q (q (q (w 0x21b43dc87e30fea 0x68c2a485470dba 0x56a0d2c08101d6 0xa5c2f6835f0986) (w 0x1f7c1e5823b059a 0x694619828f000a 0x1f8c0d185470a92 0x20f42098411073a)) (q (w 0x218c3fa87950f72 0x20419c86dd10da 0x1e4c0ad41a381d6 0x5845bd829c834b) (w 0xd7e3428614834f 0x58414e80cb18f5 0x12cc08484e28877 0x68e10c81a288ab))) (q (q (w 0x31422aac8650db9 0x5341be47ad876a 0x1e543dc843a8f63 0x204221dc28b02aa) (w 0x131c24d80d1162e 0x2af23f0c04f00a6 0x1eb421d47e5889a 0x1f943ca8c6b0fc2)) (q (w 0x276c2db85b308e2 0x21b4431886b13aa 0x20923d6c0810dba 0x24c446d8915029a) (w 0xb9c3678297046e 0xf943b582e107d6 0x104463f83b5078a 0xa2c2d7815518a2))))) (q (q (q (q (w 0x262c43687b90fea 0x203c07586dd10c6 0x218c4c586570936 0x276c2db85b308e2) (w 0x2040d186dd10d6 0x1f841e38c508fc3 0x10423f0c05301d6 0x196463e880387de)) (q (w 0x20402987e118ca 0x11c4075886d0fea 0x276c2db86570b66 0x218c41e898b10d6) (w 0x4ba32cc1a30dba 0x30841738b3b0f0e 0xcc3fa841118fe 0x58405887b90536))) (q (q (w 0x262c436879502be 0x10423c3c6dd10c6 0xa7411d878703a6 0x1ee43ca87f502be) (w 0x21ac4ed85b310da 0x68c07586590dba 0x322422687fa8cb3 0x17b41738c54889b)) (q (w 0x1ee4431883d052e 0x162a2f6c39d10da 0x1f7c3e387f71902 0x17b411d83cb0fba) (w 0x205a11dc39d08e2 0x114c037849b0efa 0x62400287968797 0xf2c0d480b50a4a)))) (q (q (q (w 0x8dc58180cb02b6 0x113411d83c30bd6 0xe7421d804f00a6 0x5546288411076a) (w 0x1e543fa828b0672 0x1f8c431883d0f3a 0x16cc238886d0f72 0x1b7443589db0b6e)) (q (w 0x2c0c11b85ea800b 0x56c02980cb089a 0x10441da81d30876 0x1fd4145815518a2) (w 0x1ee43f18863107a 0x1b74436879508e2 0x16dc0758081000a 0x1b7443589db0b66))) (q (q (w 0x15ea002c6590346 0x2a32040c4e108c6 0x19a44f340b58d16 0x3ac3d6418987aa) (w 0xafa002c0050346 0x86400240eb963e 0x68e39f89c4800b 0x1bfa002c0051259)) (q (w 0x31143e941a988a2 0x8ee3dd8c6b18ae 0xc2c18287f50f2a 0x6a423889f88787) (w 0x16dc2d98c4118fe 0xc141e1883b10fe 0x14021e1c5470616 0x1f4a1e5c73b173e)))))))) (q (q (q (q (q (q (q (w 0x315c62283ef078a 0x104420987bb18d6 0x16cc41d87f50f2a 0x204c002443b8a8e) (w 0x1b3c4a440059252 0xc1418587c2889b 0x1a2414086108b17 0x196636989188bdb)) (q (w 0x29a3bec73f0311 0x144994787812e 0xfc63f383f0800b 0x1e5e2088a7b0535) (w 0x1cea3d6c26b07d6 0x28a439b47c78d82 0x1f4e377873f0312 0x3aa3eec4b30a01))) (q (q (w 0xbe415f40eb952e 0x1b0437986130c1e 0x1f7e38e87190cd2 0x182a3f0c3c30875) (w 0x303a3f1c6350e86 0x1fde1c187e78e86 0x20843fa87bb1811 0x98c06582c1098e)) (q (w 0xcb45968afb06aa 0xfec5f247fb8706 0x300a407cb4707a6 0x203c3f688c313aa) (w 0x1d0c3fd83b50826 0x14414585470786 0x1f4c49a480f809e 0x2f3a407c8db101e)))) (q (q (q (w 0xc94087821f00f2 0xa2415f800b000e 0x2f0455f837907e6 0x249c407814d16e6) (w 0xa2c0aa87e30fee 0x1f8e1c1832d160a 0x13c45e0818901d5 0x1f8449a87490dd2)) (q (w 0x1f9c493857d11b6 0x3ae14583830fc6 0x152405180791185 0x32c15f8b3f064a) (w 0x2afc1f981e703da 0x3ac0a68b731782 0x1f8c2be87e7124e 0x3ae582804d0706))) (q (q (w 0x137c27084630851 0x7b600480f703cf 0x12842bd821f0149 0x2be23f1c447011a) (w 0x10dc31a87e78e86 0x1f8e2d786fb0fc6 0xafc54b86f30e2d 0x29c192831f0d62)) (q (w 0x2b0457c808d0942 0x843f189350e92 0x42c26f84e108c6 0x11c0f68151001a) (w 0x12cc28284fb09f2 0x262c32b88068943 0x161c06887ed162e 0x1f8462484110b02))))) (q (q (q (q (w 0x24ba358c5470786 0x2a3434287e38dae 0x2fdc35889350e92 0x2454027805111b6) (w 0x1bd4578860e8d63 0x1a1419287330d82 0x1f8c3a1863517de 0xbf45f8480f960a)) (q (w 0x6260c48c11151a 0x1284493880f0d61 0x2c14026800502aa 0x1f8a250c915125a) (w 0x230a358c7e70c6a 0x203e29c8549140a 0x230c50285750891 0x16944078c4901b6))) (q (q (w 0x1d24407c6ef0b3e 0x1ac449387e1126a 0x16a42be891511b6 0x3ae00280eb0942) (w 0xdd4346814f0511 0x1286196873912f2 0x1fbc065875b02c1 0xf94514841116ca)) (q (w 0x24d431a83c30942 0xa2c3a187d30c16 0x249c46d8383065a 0x309c5f443c38fee) (w 0x182c4978749050a 0x8dc14c86190c3e 0x10341da8b2d15f6 0x1e443ad87b70fde)))) (q (q (q (w 0xf94065826902c2 0x5345b98abf06f2 0x1b32250c383065a 0x13ac2ef86b18dde) (w 0x1d2430586e90c6a 0xf0c2be87e1126a 0x1fdc49384a111b6 0x24b448a832d0706)) (q (w 0x2cb457d82628787 0x1a2430a44a18706 0x13e402381508f23 0x12cc28281ed09f6) (w 0x31146358b168fc3 0x3ac1e147f798ae 0x14e435943c3800a 0x1382359c4dd09c2))) (q (q (w 0x184240bc4df1482 0x1d0c34287330d82 0x1b0430748258c6a 0x209434281310e66) (w 0x2f92412c7430c6a 0xf1c53c486587fe 0x2b9c20648818a9e 0x1eb618287ac9123)) (q (w 0x26260af898906c1 0x2622520c8250fc5 0x29040024a67823e 0x14143594a418786) (w 0x16a446e46b38966 0x2a862d48bf694f7 0x68c3c68aa5190d 0x42426d81611176)))))) (q (q (q (q (q (w 0x303c40b834d0196 0x1d0c2d4859f0b4a 0x15f435985050966 0xfb4359ca7b09b7) (w 0x12cc28284de954b 0x262408f86b295bf 0xd7a359c005154a 0x24f43a1863515d2)) (q (w 0x16cc0d088cc9313 0x20cc08481d7081a 0x1d6c40b879f0fde 0x47c31a815f0f16) (w 0x167c2d284db15f2 0x1414259857d0e86 0x9c41348989154a 0xf0c07580050d66))) (q (q (w 0xfb453341a19482 0x27742d944db8fb6 0x151c2a48c4c8d67 0x10342d9830b073e) (w 0x1fbc41981d70822 0x57c3c5875b0f3e 0x9ac3ed83ed023e 0x6842be833909b6)) (q (w 0x3ae07583c31482 0x279a0d0c14d13a5 0x151c3fd439f8e7a 0x128416c839f126a) (w 0x68446d8c05165a 0xc4c02780510516 0xf0e4938383065a 0xa6c26dcb7b02bd)))) (q (q (q (w 0xdd44bc8269022a 0x2c341bc47fb865a 0x1e5c3f782690eb6 0xe0c3fd83e50822) (w 0x24541898629065a 0x13823fdc92d1262 0x340858b39171a 0x7b43218a55029e)) (q (w 0xcb4259850514c6 0x24c448a83c30706 0x3ac00287fb0516 0x1fee39e8c108787) (w 0x87c0df81e90149 0x2d441da8be9091e 0xc4c49a864d181a 0x10b43f148338c52))) (q (q (w 0x8429c88331582 0x3408584e115be 0x1f8427c84fb008e 0x2c14026835d02aa) (w 0x141425981ed125a 0x67c05987828fc3 0x276c0eb815b0b66 0x1fbc3f9879f0eb6)) (q (w 0xfb408f84110fd6 0x249c3f0857d0fb6 0xc4c02780510672 0x317c60540b39262) (w 0x151c60683c51676 0xf9c1f587fb126a 0x75e027805107ca 0x24d432583d7073d))))) (q (q (q (q (w 0xa3434188290d42 0x55c1b0827104d6 0x230c21f853b098e 0x30d4601885318c2) (w 0x27543ad884f13b6 0x1fbc3f887f30faa 0x75c20887eb0fda 0x55e18986290c9e)) (q (w 0x10ec49a873d101d 0x2cc0ab857d0fb6 0x2ce49689310626 0x205c209855f17d1) (w 0x10b456f8ac10fde 0x57c497810b0eb6 0x11c08a86d7001a 0x14140f684f909f6))) (q (q (w 0x193462d41578966 0x30843fd887f126a 0x75e314831307ca 0x14ec61786830d41) (w 0x30c44298c61087e 0x1d6c54c884f13b6 0x1fc43f9827113aa 0x10443cb87ed0fde)) (q (w 0x55c493864f03ae 0x24b431487ad0626 0x1d720abc0b31262 0x2a843ed8411023e) (w 0x24c4189815706ba 0x308420840b38166 0x1405983c282af 0x151c2d9400581d6)))) (q (q (q (w 0x3ae21984fc8167 0x120ebc5471579 0x2fcc0df40058432 0x1c9430a428d86b2) (w 0x19545a484128787 0xbe4143443b878a 0x57a21fc6130c1e 0x235a327c54716de)) (q (w 0x2ffc1aa427184e2 0x1e5e17e86968ebb 0xe7a3d6cc1b073d 0x12ec00647e18cee) (w 0x20ce19681a0901f 0x214e333856f1349 0x235e34683ff0e69 0x12824c4c6d71291))) (q (q (w 0x24a2250c383179a 0x2d1c1aa4005800a 0x2c2c38149dd8212 0xb645b64a4182be) (w 0x1bbc5e684a10e2e 0x1b92250c3830e7a 0xc1c4014a558e86 0x7561da81d49007)) (q (w 0x212a531c4650851 0x1ff632d841d0ffa 0x16d232bc98b0cad 0x167c27c484b8b0e) (w 0x2a860d9861094cf 0x121421b4aa58c1e 0x1122560c603157b 0x10d2573c5630aae))))))) (q (q (q (q (q (q (w 0x13de023848309ee 0x1ba2574c0bf0335 0x276c4354af18a1a 0x2c2e07d835495f3) (w 0x1ba2586c6970e69 0x1d143744b498e96 0x2d2628a8b4896a3 0x1cca5b7c56509c9)) (q (w 0xec5d24b719582 0x2e7e28a8b5096f7 0x5f25d2c0e51179 0x26825e7c3790076) (w 0x27b43834bef8782 0x2ffe1e0864d13db 0x2bba601c14109f5 0x2f62577c54f0792))) (q (q (w 0x1740c04c0593aa 0x13f2605c0f91813 0x1a5a606c141146e 0x1a9a610c4850c06) (w 0x120c21b4c27892e 0x12ec27e8c2989f6 0x1de63d187789857 0x30be35288590b6d)) (q (w 0x30c60bd80390301 0x1fe63a987f90839 0x98a567cacf0e0d 0x18d4373426396ca) (w 0x3b407c800c9867 0x183c0988610986b 0x310e2ee85f89873 0x31263a1863b0dcd)))) (q (q (q (w 0x312e31885dd0bed 0xbbc0514c4d8c96 0xbf45de4c558116 0x315e25984fc977b) (w 0x2dca62dc28515b5 0xa225e9c32d17a6 0x177461c4c5f808a 0x18c43734c618c62)) (q (w 0x1cdc5de8b0898cb 0x280a633ca290e72 0x159438e4c6d8a06 0x2a461e98a9098eb) (w 0x315a63cc1051775 0x186c2f44c7b829e 0xf143c4841298fb 0x320629184c68f13))) (q (q (w 0x1f42644c5dd0d99 0xf044234c8d834a 0x137401284de991f 0x27d610689f49923) (w 0x16da649c73d0dd1 0x8640ad4c95841a 0x326625485d6992f 0x269a64dc6850e65)) (q (w 0x267264ec4b30a0e 0x166439c4c9f80fa 0xcfa651c68b1943 0xb641304ca581ca) (w 0x32a63478616994f 0x1ce22fac5f509c5 0x1bbc51f4cab8b3a 0x32be3b7833e995b))))) (q (q (q (q (w 0x1c62658c6d90009 0xed4659c6ef0e7a 0x32de37788d6996b 0x210a65cc49f0bb1) (w 0x120c27e4cbb8ede 0x141427d4cbd89f6 0x33061c78354997f 0x1382661c56f15bd)) (q (w 0x137a662c4df08c6 0x32ec19e40818102 0x332643f8702998f 0x32fa665c42d1309) (w 0x8242d94ccd8b4a 0x33461888410999f 0xec61d883ab0e6d 0x1b92669c7450dc9))) (q (q (w 0x1fd44214cd58c6a 0x336631886e499af 0x336e27c804709f5 0x13fa66ec4650ced) (w 0x10420a5c14b085e 0x141466d442f8412 0x1dbc56c4cdf8966 0x14243a786e495b3)) (q (w 0x338e2848cd299c3 0x1752672c04509f9 0x17bc3724ce78442 0x1cda2f7c9a316de) (w 0xcfa4d1c7330f2e 0x3f45064b6f877e 0x1ce2506c4b30a0e 0x1b0c66d4ce98d16)))) (q (q (q (w 0x33b65d7871c99d7 0x137a677c5950ba1 0xbc435d4cf1896e 0xb7616e867899e7) (w 0x28e267ac5dd0bf5 0x207c2644a398b1a 0x163c37a8536903f 0x1374361871499ef)) (q (w 0x1ba267cc45d08c2 0x8842e94cfb871e 0xb6c33c4cfd8ad6 0x340625c8cda99ff) (w 0x1a92681c6390dd5 0xf043834d058626 0x342642786a29a0f 0x129e253807b0159))) (q (q (w 0x342e37783d71741 0x62265bc73f196d 0xa2c32241898e7e 0x3436109840c8c8b) (w 0x16ca687c68b0d79 0x10dc27c4d118b0a 0x40c2838a029a27 0x345625c84fa9407)) (q (w 0x345e25c859f09f5 0x17da68cc32d06f1 0x346e36385fb194e 0x2f3a68ec27d0559) (w 0x1ca41bd4bcf827a 0x348612c85fa9a3f 0x1bbc330873f0e29 0x349628986e89a47)))))) (q (w 0x1b9a693c7490dcd 0x34ae31a8d298e86 0x10da696c8630db9 0x1ca43744d2f8092) (w 0x34ce2b284dc9a63 0x34d62b287411349 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(11,128450877253388956818538501),(27,125730867955240634914242567),(59,62871706577752443080212613),(64,623989487689483388551901184148),(73,113260906021007),(77,118208171532420),(84,72845455256526777146785932),(85,62870636662092569238446216),(89,12987070831177568526368),(90,1153060609002815695),(98,100067639189659),(107,10330320812410021150725),(117,8523368657784918950023),(150,118477903297335521668382726),(152,1121523314164293729),(165,8191327264457945768071),(171,8783075671440416604968886089228296),(172,27808429941757935089778696),(180,76169374120719644240347284),(181,1121523865061073049),(196,1139543211775533215),(198,138553901154425),(200,9224371956933029240979),(208,968375087236792479),(209,139104395952316),(210,1932061834005889044),(211,257506036793989633953746812936),(212,1711436584052203597),(217,136904701436071),(221,8560320698774472663204),(226,130856783405215),(234,815249400095285269),(235,1878069770600489028),(243,8412688192243149996164),(246,8412688192243150266515),(247,1121523864993734708),(280,8117540287063797440669),(285,53174799215596358576181502943336587289),(305,564556275180358766082617671812),(310,31131979875570177766735876),(312,31132127499066211769253910),(326,4624854909797813294788254985568404),(327,10330424401798990340103),(328,12986944728737727643663),(335,123157516910679),(337,562996687229329433),(346,1531274456545304595),(347,220455974060076),(366,1135039063399170189),(370,86441664311034065799340054),(374,128452426897000134244352014),(381,7047444454062500708488),(431,1085495069048881318),(439,77380439978837199902269574),(463,139104932954300),(464,1878035133500973082),(467,1017928977191755954),(471,138004615635100),(472,140752388055195),(481,9482671416008819392678),(485,619041958920279965994392551591),(494,138551150149788),(495,123159664394295),(496,9298289517823301746836),(497,1153058409375506585),(504,14757679017633627095070),(535,1441205211233648671),(541,4612194975766037241888),(543,70126220951332925597876358),(544,224306412503116),(550,126458199482454),(554,8117535783463230546077),(572,124825649582289029129879566),(592,9335174022960856342696),(595,72845344589573134576918664),(606,118207768879236),(615,1126024165952250003),(621,1337586683192983560),(635,14966907031),(663,4612194975766842515488),(682,21542936680),(709,222105241526313),(758,8892375605650314944687),(759,5192923331458787924176897320853652),(762,71637304411861567680061588),(773,1153058409375260853),(787,125352446664809),(802,1117020816129425449),(807,309514329408777521576945041416),(808,118209782145156),(811,1878069770868981837),(812,117659958976598),(814,1139543211305844895),(856,139103389237426),(857,1445708813008863264),(858,9445818464106941382829),(898,1607853793696514108),(901,140754468700269),(912,5213195816684317401372238150967328),(937,213856219611140),(938,3219781),(939,216055242866692),(940,1157562008733712484),(941,3449113),(942,846777897163571333),(943,213858904293420),(944,222652312633348),(945,224851335888900),(946,7748447747163028619411),(947,235299515310100),(948,4868332964280174423327107244474504),(949,216057927548972),(950,17249017952),(951,3547445),(952,7674552683927042113669),(953,1860020734991491098),(955,3350793),(956,2400525),(957,3318029),(958,139104395632813),(961,25389360799403214108672004),(963,4219251282054889266484086431613062),(964,14020966716625668907040),(967,2213825479221123923988),(968,8892375605648435830950),(969,3514649),(970,3547417),(971,1080995317645164735),(972,3318043),(973,3514653),(974,3547421),(975,3383583),(976,3547423),(977,3252517),(979,3350821),(981,3252519),(982,9445872513900680421564),(984,7932955736241568268447),(986,1121523864859771033),(987,3481897),(988,3547433),(989,1441220604194979871),(990,4132476041012858945552),(991,2287612455515962130452),(992,222657145061452),(993,222105241501740),(994,224854020571180),(995,130857119236286),(997,972895731307806868),(998,1441220603456757785),(1001,1139543211775549621),(1002,3383607),(1004,815237854217257094),(1005,14967037982),(1006,999917329072046230),(1007,633901773564580931693564182716),(1008,76473745650163271243104428),(1009,1884215),(1010,1878051627853291597),(1011,1121528813937418453),(1012,77380587593326035388268757),(1018,3547457),(1019,119996218156261733401092121),(1020,3689691126247949647876),(1021,139104932839614),(1022,33853944789819434383802372),(1023,3318097),(1025,1441177721429549073),(1026,1387164214124421140),(1027,217709342736460),(1028,1387164214594281513),(1029,15101321420),(1030,138548934582325),(1031,118211661054084),(1033,125352446599209),(1034,68915560935102388437680265),(1035,8043753310768959438996),(1036,140754468847806),(1037,563009333223923780),(1039,382843355748802580),(1041,76473745654672370307825840),(1042,1121528813870366817),(1043,1878056573977665577),(1044,15385147569556574478372),(1046,100615582834820),(1047,2892119),(1049,968375087236817055),(1051,1121523865061089433),(1052,382835108606115869),(1054,3416421),(1055,3449189),(1056,3481957),(1059,4612194980714644938793),(1061,12986944721041146249247),(1063,3481969),(1064,9445872513899875238061),(1065,1153060609002741965),(1068,3023201),(1069,77380587633869427754893516),(1072,633901773527669423100053332116),(1074,9445818455307022860447),(1075,77380144799408473029337248),(1079,633901773527669425848832401556),(1080,828762948696899734),(1081,139104932970718),(1082,4612122918172804644893),(1083,207262103076896),(1088,563003283896270877),(1096,563009331210453024),(1131,1153058959734988959),(1152,68725181423645),(1154,9445746397715198877729),(1207,1441184869798633501),(1208,626473226892776360600414953525),(1209,11843025890646184722440),(1210,2892057),(1211,828761848849604741),(1212,855785096552554646),(1213,6936804533563372576901),(1214,6383316631413488566420),(1215,563009333223923732),(1216,12618009843414641926169),(1217,1387155418501259289),(1218,972895731106570438),(1219,3383639),(1220,126458199195703),(1221,3416445),(1222,3121505),(1223,7564052382712138514580),(1224,3579091735397427052573),(1225,131401304367238),(1226,1071984270166614182),(1227,140753462083795),(1228,9445872498503289585822),(1229,837758051981418645),(1230,544759509646406076895413289100),(1231,959353042293014660),(1232,1711436585461653564),(1233,9445858997602965242062),(1234,140754468831452),(1235,972895731106177177),(1236,99516071190662),(1237,56826191963905616159858828),(1238,87421443301508),(1239,3121521),(1240,1387141674135953433),(1241,169328347684889),(1242,981885336094474395),(1243,139104932954332),(1244,1121523864993980569),(1245,119305065365528),(1246,136903761535072),(1247,119305065463832),(1248,3121473),(1249,3505286745255513260062),(1250,140754468700348),(1251,105015844110495),(1252,139104932921560),(1253,3449141),(1254,119307280056406),(1255,828762947891486870),(1256,6752228994339585573006),(1257,828762948696793238),(1258,3416405),(1259,999917878962200726),(1260,8560329705973257527465),(1261,3514721),(1262,7859141737249454276765),(1263,1445708813008764960),(1264,279256165802868768),(1265,1391646373744869408),(1266,3449173),(1267,140754468831420),(1268,139103322210492),(1269,9334908288592877338778),(1270,37782916828106975731023932),(1271,57429843203460139597349006),(1272,837769048171552933),(1273,500954135271504611083693451522241779335200),(1274,3579051193653321211912),(1275,9445872508951536042172),(1276,3320765255823988736044),(1277,132507191689388),(1278,846777897163399315),(1279,117110136283270),(1280,6936804533563641110676),(1281,990910129817165977),(1282,9445872513898734067869),(1283,1139543212782207150),(1284,175934678630432),(1285,65287861030954679275782280),(1286,1139528917520195737),(1287,121510330744989),(1288,105015844151461),(1289,3416373),(1290,9445872508950931939516),(1291,9445872508949925167261),(1292,4612122915425703338015),(1293,2793781),(1294,187470289600532),(1295,382843355278901268),(1296,119307280253014),(1297,8781695141206178586793),(1298,9334881264245931221140),(1299,7010591510958125162646),(1300,12819292332),(1301,270245117921886240),(1302,3514709),(1303,139104932921528),(1304,1153058409375244457),(1305,725165861937872926),(1306,1153060607593250925),(1307,950360688727212182),(1308,76472860116370793573269658),(1309,77380587521269540660576461),(1310,139103322153148),(1311,9445872513899069612189),(1312,37782326334100295773241352),(1313,1135045107491635356),(1314,77379554463061318557016224),(1315,4612122919274463854623),(1316,1441184868859117585),(1317,6789226077374068719749),(1318,562996686692261908),(1319,9445818464106941358256),(1320,563003283292266521),(1321,100617461948569),(1322,136905372795096),(1323,68725651185700),(1324,4612100382582011887636),(1325,117107988676660),(1326,1139532216055480524),(1327,34155880916661280966967316),(1328,186926976696405),(1329,130307430326404),(1330,176475643224084),(1331,986407080080064710),(1332,113260906135695),(1333,6715317451105014849557),(1334,208915598770229),(1335,1531292598487195668),(1336,1126030763625996447),(1337,1531292598487195673),(1338,67103020796438582157107354),(1339,1153058408905744568),(1340,563000535117430816),(1341,1004420928631373854),(1342,124259512500402),(1343,270245117921853460),(1344,1017933926738911410),(1345,100065759387672),(1346,83023128215684),(1347,711652310518079512),(1348,201766424133708),(1349,117658213605404),(1350,140754468847838),(1351,76171551124778208997392574),(1352,8449437548707872874653),(1353,76171182117838041390874820),(1354,623994324093810174514053849224),(1355,139100905971886),(1356,3449129),(1357,10330415389651463372805),(1358,124258908332187),(1359,176480005619772),(1360,9187550532977523704007),(1361,229256563753020),(1362,1121527164670107874),(1363,1121528813937500344),(1364,75867068878839691840135316),(1365,623994323909329235074650570885),(1366,229256563884092),(1367,3689754181594427990020),(1368,828762948898160788),(1369,194069977014340),(1370,99517816225964),(1371,9335097462319832735908),(1372,139100905914525),(1373,13134550210372348321833),(1374,131407076188294),(1375,6789226077373397647508),(1376,131407277514886),(1377,1126024165750956215),(1378,89464348029142593159110694),(1379,89464680070535919931039782),(1380,100617327853740),(1381,1139534965237235890),(1382,1531277205324603421),(1383,37782916796576829731733536),(1384,209463139803204),(1385,3579091739246321958944),(1386,1044962122512515238),(1387,53199193175658590463164552),(1388,1950127363832848409),(1389,1121523316177813670),(1390,563003285439946777),(1391,1121517267924459668),(1392,169333179719700),(1393,563000536660877337),(1394,963857191877664901),(1395,123709890928846),(1396,981886983952621719),(1397,66497856833787026402869393),(1398,279256165802835988),(1399,4612122919271846379549),(1400,1153058408234418329),(1401,761192459464155270),(1402,131407143190700),(1403,8302007728900404797638),(1404,3088737),(1405,1121499673590669445),(1406,1013430327178879174),(1407,972895730301067411),(1408,4612172460517015027737),(1409,74960337607122626161082516),(1410,79167588868105),(1411,1153058958661370015),(1412,16845750444),(1413,6936804533563976556697),(1414,77380476908363490189099182),(1415,810733700538114069),(1416,1535796199658586172),(1417,209463139803156),(1418,562996686692261913),(1419,218254266122244),(1420,68725651185684),(1421,684615869347307573),(1422,8412679136658873753686),(1423,8412562077158187901096),(1424,208923115102300),(1425,67102393593621030745907350),(1426,131956697178221),(1427,887308094182588581),(1428,1711436584052170821),(1429,896317493198864519),(1430,846777897297813668),(1431,828761847171096613),(1432,62870636653085369849487502),(1433,1040433780048076967),(1434,1387155418031357977),(1435,130306356584580),(1436,1121496924677243028),(1437,217707194990636),(1438,229254349103124),(1439,3579091739247865233428),(1440,8560320698775009263749),(1441,141303955292272),(1442,127004800630824),(1443,103915996954781),(1444,1139547610023395481),(1445,1071984270167023782),(1446,11275214897),(1447,65288783413198209519108231),(1448,136904298922168),(1449,990912328638914717),(1450,2531609),(1451,116561924366501),(1452,10920981453922841731110),(1453,77379554476576516559077533),(1454,62870636590033324993511560),(1455,85767611424789),(1456,569509848836932697064733999257),(1457,2213847997219260776468),(1458,828761849185280148),(1459,71333560125763489279221905),(1460,79172421296209),(1461,7969822190145161576581),(1462,1121499673590669476),(1463,169328347684884),(1464,9445858993754137485446),(1465,1121500773102297238),(1466,9335097462319832473764),(1467,138550679928919),(1468,117659018911784),(1469,1044962122310688903),(1470,12986944728738600034329),(1471,1491031),(1472,1753143),(1473,563000534983114784),(1474,1121523316177961144),(1475,3394583733124747935764),(1476,130856582103199),(1477,1585389670891225120),(1478,108312969494662),(1479,169335864131637),(1480,6936804533563037032601),(1481,8523251547150365376687),(1482,29319919505397767626555414),(1483,75564874335441879278280861),(1484,1013431976379195542),(1485,846777897163235461),(1486,126451958226985),(1487,136904298659993),(1488,9445872513900143747260),(1489,68010010282024888819695752),(1490,6198808617041080418325),(1491,7969952822025031950489),(1492,140753462124734),(1493,1022420481855627428),(1494,968391031027835033),(1495,77379997225458082443272352),(1496,1013428677844189334),(1497,8449626707038779580580),(1498,8523224525002509566087),(1499,67102393539577835217404049),(1500,1135011021691650204),(1501,8449437547608159715461),(1502,1076461478293684399),(1503,9445872477612367298735),(1504,828762948898250902),(1505,1013428677844287638),(1506,131951059410985),(1507,4612194980714644840480),(1508,828762948898226326),(1509,1080961229026295973),(1510,9445872480361213518005),(1511,65288783485265699161669767),(1512,954848893111279751),(1513,9187334333803909259399),(1514,9335065929974743187604),(1515,1153060607727427743),(1516,1531292598487392285),(1517,1071984270167023814),(1518,7969952822021810364549),(1519,309519165702405850142901403680),(1520,207262102978592),(1521,1135007172124975158),(1522,1153054010657718444),(1523,1135033560404377661),(1524,16912711741),(1525,131949516365865),(1526,98966516506685),(1527,1711436585461653557),(1528,1153043562075881631),(1529,125355601207437),(1530,9445818456959310561487),(1531,12215107647),(1532,42540427933789595742189732397735125202),(1533,1441182120885346333),(1534,1391671665465532452),(1535,37783101295547712826540085),(1536,4624934140076169162931527503552660),(1537,8191327264458147291289),(1538,1878069769794920477),(1539,116556621946973),(1540,65288783381669163501232261),(1541,65288783381671362860032133),(1542,65289927250955564112724121),(1543,1153058408234655928),(1544,140754468716734),(1545,14646899455855209553924),(1546,1837530776884428881),(1547,77380587498732848476881044),(1548,12986944727639021322271),(1549,9445872513899875115196),(1550,8117540287063797440645),(1551,75564874335441879479607453),(1552,1080995317846433966),(1553,1441214007192395808),(1554,968373436358566035),(1555,111225344855152483302244369),(1556,69521204589670402033369222),(1557,8486475169633473290374),(1558,37480722248671019093557292),(1559,279807698175895011507852148768),(1560,7969822190145161560199),(1561,1153058409979633848),(1562,86321931657350),(1563,15089576277628300705796),(1564,9187550532977523703905),(1565,990910129817288852),(1566,1531277205727518788),(1567,1153060607257723039),(1568,12986944727088862855199),(1569,1062977070912282788),(1570,10330559504839942021139),(1571,122609976590540),(1572,136905372770488),(1573,1121526065091354820),(1574,1121523316177797229),(1575,130307430326437),(1576,544992733543399456),(1577,12987016787981905797152),(1578,52896666541324006669254792),(1579,972895731307823254),(1580,139103053717532),(1581,9187519006128649724039),(1582,12987070831176964505632),(1583,1035923583082487959),(1584,1121527164602982497),(1585,18858582120),(1586,1153058409308528824),(1587,9445732866023918813356),(1588,139104396099806),(1589,10330559509787811454981),(1590,1013430876867567764),(1591,1004420926617862174),(1592,139104395968702),(1593,1603372184301797477),(1594,9445872506202488479932),(1595,139104194642110),(1596,8449437547608159789189),(1597,7969961830873688367239),(1598,13134590746619634556964),(1599,208915598639163),(1600,1531276106215890964),(1601,1135012121739755550),(1602,1153060607257665695),(1603,1135029716073283614),(1604,1126026915805282482),(1605,9445818460808339390640),(1606,1391629878721429524),(1607,563012082606710825),(1608,990910679573217413),(1609,139104932790456),(1610,12986944727638283100185),(1611,1261061223655587860),(1612,77380144799411771899379857),(1613,1153058959735447774),(1614,118211795476633),(1615,4462669916623847844076646281920645),(1616,1153052361591742654),(1617,1153054010859184318),(1618,1387155418501259293),(1619,1067452079008948356),(1620,1040455772629680294),(1621,1153052361591603359),(1622,1153060607928737949),(1623,238048294379540),(1624,8412530502474114867225),(1625,139104932823228),(1626,139104932823101),(1627,139104395583647),(1628,77379554490087314904318097),(1629,2924853),(1630,972895731106570390),(1631,9187478466036428849302),(1632,9187325324955051303060),(1633,9335174015816044224660),(1634,972894631594926228),(1635,196266852524068),(1636,237502900961340),(1637,1040450275608510671),(1638,9187446939739324276886),(1639,1585320401457348639),(1640,1441185968370745361),(1641,136904768757976),(1642,1153058409979633880),(1643,2924865),(1644,1153058409308528856),(1645,999917878962176135),(1646,1080994217999245484),(1647,1121518367436087431),(1648,1121528813937500375),(1649,136904768757975),(1650,7969961829224420794503),(1651,77379554490089514531545245),(1652,1153054010657857726),(1653,1130525566757953671),(1654,633901772974231069891986161824),(1655,9445746396616225120464),(1656,990910679572709523),(1657,77380144857966262831538351),(1658,1044962122512498852),(1659,1013430877135978650),(1660,77380587498748243787522253),(1661,1153058408301502617),(1662,68010268680583500598075549),(1663,1135039063399170237),(1664,999919528296767623),(1665,1121523315305283753),(1666,13577312605488242360361),(1667,1711436585126035509),(1668,15680241429891399680048),(1669,9445872508951535722653),(1670,1441205211233746973),(1671,9445818460806795878576),(1672,12986944727638752886815),(1673,69521425955105635693084806),(1674,999919528296767638),(1675,120411020517526),(1676,828762948898177174),(1677,70126147096801536703266948),(1678,70126220762173494038659208),(1679,9482630857770965188758),(1680,8560320698773868454021),(1681,139104396026076),(1682,1153058408100200601),(1683,1139547611097530552),(1684,136905372795064),(1685,136905372786872),(1686,27918278760),(1687,126457663250599),(1688,1121518917258830008),(1689,9335065929974743187652),(1690,139104060448981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751764,get4 s2751764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a69bc27d06f1 0xf46064d398206 0xe243da4c0d8076 0x34ee31a8d268f6b) (w 0x9d205ac5990169 0xb5c1304d3d8f56 0x35061fe837c9a7f 0x2ac26a1c37f06a9)) (q (w 0x17ea6a2c37f04ae 0xf0420644d989b2 0x251c36a895a9a8f 0x2d1c1fb8c1e9a93) (w 0xc7c60fc2bf1612 0x10cc4074d4b864a 0x702407c4ff09f6 0x1ada6a6c56b00f6))) (q (q (w 0x1c7455c8689063a 0x116c29184409a9f 0x354e28786e49aa3 0x17e42fb82d5164d) (w 0x19844fb87150d82 0x17744ec49f78e92 0xe0c08483569aab 0x8244434d57865a)) (q (w 0x8645434d598436 0x12dc07b8764950f 0x156425c8a388ecb 0x356e1d581989473) (w 0x35763618741160d 0xafa6afca291031 0x1c6438a82db0746 0x4c3b18d509ac3)))) (q (q (q (w 0xcf4381833f0e02 0x8c00c82a89aa3 0x299e25c8a669ac7 0x13fa09bc1371415) (w 0x17f2505c1410a16 0x18cc6aa4d658ce2 0xbfc24586969aab 0x35a62848b509acf)) (q (w 0x358a6b5c27d06e9 0x144c5d34d6385a2 0x35b62ca8a0a974f 0x35be12a80190559) (w 0x2d2a6b8c1fd0819 0x318c0ad4b4b8502 0x35d602981609ae7 0x109a6bbc6cb06ad))) (q (q (w 0x9745ba4d7984be 0xe5e14583969af7 0x1c6a6bec6851031 0x314429c864b076a) (w 0x125c10d85b70d4e 0x18242804d7f862e 0x192c62146098d9a 0x1cec36185009b03)) (q (w 0x36163a286e69b07 0x131a6c3c38f1a49 0x9e43c84d898a8e 0x17ec2328a948f23) (w 0x121421a4d8b8bf2 0x34426c7c6111b1b 0x1a145524d118406 0x364e1c386ea9b23))))) (q (q (q (q (w 0x314a51ac3b51469 0xe245a44d958a8a 0x366626a8c4a9b2f 0x176a055c31b0155) (w 0xccc5cb447d88fa 0x366e0238434972f 0x36426cec4151895 0x1f3c19e4d918c6a)) (q (w 0x1a445a547b78f6e 0x3686334871c9b3f 0xd04696ca131a59 0x33b62b48cec9b47) (w 0x369611684a90bb1 0x2f4a16ec46d05b9 0x12cc65f4bd38706 0x35f639f8d7c997f))) (q (q (w 0x2fd2525c37f1495 0x12cc6664bf58e8e 0x33e622f8cf8999b 0x3532685c73f1a15) (w 0x18dc3c84d4d8456 0x1fa62ae87e88f23 0x195a1f0c6ef07c1 0x2c61546578aa2)) (q (w 0x1eb637787ac9857 0x2202401c2051005 0xc3c21d48818426 0x353e31b8d4e8877) (w 0x1ae035800700d9 0x1b619482b90655 0xca62588443095d 0x1eb20f6c4b703d9)))) (q (q (q (w 0x113c3f2432b8e7a 0x12be31d89f6889f 0x256a0d4c5510351 0x70a258c6250c56) (w 0x11023d6c46308ce 0x17d23f2c53b0a8a 0x1c6438e8c170d86 0x17d608483d70ae6)) (q (w 0x1c743618c4f09c5 0x4241eb8a05182e 0x2c1445449f78ae6 0x305e2368676940b) (w 0xa62627c2470681 0x2a326d3c273009e 0x1d1c64c4da98e82 0x36ae1c386e69933))) (q (q (w 0x131c6d6ca1b0689 0x1c5438b8539076a 0x36c6232871c9b5f 0x17e46d9c46316ad) (w 0x36de3208daa9b6b 0x10a22f5ccbb0bd5 0x25926dcc0270be6 0x36f63688dbb8daa)) (q (w 0x15646dfc5690891 0xb6c6b08be49b83 0x11242c78a8d0d1a 0x37044f487150cce) (w 0x36926e1c6ef016a 0x2c2a6d2c5950a16 0x9ec1564b0b8716 0x12e42804dc580b6)))))) (q (q (q (q (q (w 0x7e410e81989b8f 0x15042624dc983ee 0x372e3b187f90882 0x5ea604c0ff1811) (w 0x34e26e6c13501de 0x24c2131c10304c6 0x1a4430a46278c4e 0x374638f86cc9b9f)) (q (w 0x253232cc6d10cb1 0x374e32c89230db2 0x31f2274c82f09d1 0x84445d47058e0a) (w 0x81c4424211910e 0x185a0ffc21103fe 0x11f42ea420795ea 0x11f62ca85008423))) (q (q (w 0x20be251856b0bad 0x29d26a1c32d1a85 0x12427f4a7587fe 0x127c2244dd5808a) (w 0x1d045eb4dd7894a 0x376e36384e29bb3 0x364a6eec5270b59 0x141c4a64ddf8c7e)) (q (w 0x144c4564de1916e 0x22aa6f0cde10a0a 0x36da6f1c9370a1a 0xc344fc4de58e92) (w 0x37846f1430d8f7a 0x26541bc4de18db6 0x379e0708aec9bc7 0x177413e86330c21)))) (q (q (q (w 0x37ae05c85369bd3 0x15c3bac7530ee9 0x37b62b0844880af 0x51c27d4def8aea) (w 0x118c6d84df18976 0xabc00d82aa9b63 0x37d636287149be7 0x3846fbc0d91189)) (q (w 0x37ee1c08bc09bf3 0x37f606385330331 0xf6a4ebc14113ad 0x2cb26ffc2b9057a) (w 0x10cc3094e0186fe 0x15fc4034e0384fe 0x9dc5644e058b06 0x2eea564c37b06ee))) (q (q (w 0x1cea703c0ff0702 0xefc6524e099452 0x382e2a38cce994b 0x1842706c10b09c5) (w 0x5041bc4e0f8c5e 0x337c2598d129c23 0x385632a89f89c27 0x317e1ba8c5f06ed)) (q (w 0x1ede11f87b70539 0x2c9e2fc8b270bed 0x1b725a7c045169d 0xe041314be197c2) (w 0x142421a4e17865a 0x386e51b84fa9c33 0x1f1270ec32d06e9 0x28aa70fc3b7077a))))) (q (q (q (q (w 0xf144fc4a2b847e 0x4b63ab812c9c43 0x10423bac77500a9 0x150437f4e238432) (w 0x33960248ce49c4b 0x104a713c68113f1 0xe24692433b8676 0x38ae21484dc9c53)) (q (w 0x203a359c6b30825 0x38b6112813b16d6 0x982717c043086d 0xed419f4e318046) (w 0x38d63af88449c67 0x38de59d826f162d 0x102a71cc3130d4d 0x1d4439a4e3b8626))) (q (q (w 0x16d429e8c149c7b 0x4943b14e3f8b66 0x114432f4e418236 0x390e1bf89788cbf) (w 0x2df26a3c2191a8d 0xf942064b7d8a9e 0x391e2aa840a9c8b 0x5f243bc8770db9)) (q (w 0x124c4fc4e498202 0xb3435344939006 0x393610d8cd09c97 0x3762727c0e7162d) (w 0x1d046084dd98b3a 0x10417b82889ca3 0x8846a083fd03ee 0x23046a088ba9ca7)))) (q (q (q (w 0x394e2ce8e529cab 0x16741fe87470e71 0x14c14e4e578d0a 0x230468589209cb3) (w 0x9b45ac4d0b923a 0xef412283449cb7 0x32b63a08cac848b 0x397648a8dd911b5)) (q (w 0x2f2272fca5311c1 0x294c46d4e618702 0xf4c6004e63922a 0x3ec1c08a249ccb) (w 0x397e72f891a944b 0xa5a733c38106f1 0xa143094e69849a 0x39b61968e669cd7))) (q (q (w 0x39be11c83bd0689 0x2f6a738c0870095 0x238a5edc62f0d0a 0x39ce48e89511bb2) (w 0x15062a88541100d 0x39d6495856d1185 0x39de1f483ef1675 0xa2273cc7130bf9)) (q (w 0x2f5c48a4e7b8082 0x7dc245873a9cfb 0x3a0611288ba9cff 0x17f469fc01f1a7d) (w 0x17743428e0e9d07 0x397e72f88ae9c1f 0x982742c62f0bed 0x17747424e878cde))))))) (q (q (q (q (q (q (w 0x397e72f89089d0b 0x3a264608a531175 0x1c1a745c3eb0f85 0x1b043994b2f965e) (w 0x3a3e31b835e9d1b 0x1cda0acc04d02b1 0x4e41fe89d30d8a 0x3a4e19789989d23)) (q (w 0x1f0a67ac63319e9 0x242274ac3b7077a 0x221274bc8af01c2 0x3944524e99842a) (w 0x22c274dcb0f113e 0x3a044644e9d81c2 0xef44fc4a339466 0x3a7e12b8cf49d03))) (q (q (w 0x2802732ca911cc9 0x28061fd8a29168e 0x399a750c2051105 0x2ae44e24e6784f6) (w 0xfec6b04ea38e82 0x3a9e1f789f89d4b 0xafa754c2571c01 0x1cca1f9c3f907e6)) (q (w 0x12242d64eab890a 0x2b22756cc111032 0x93c7004ac99452 0x9f42d58b0c9d5f) (w 0x274c4e78e910d8a 0xb5438e4b0d87fa 0x29ae53588a69d23 0x1c62758c6c5160d)))) (q (q (q (w 0x3cc3ec4eb3952e 0x399a75ac89f0fb3 0x16ac2244eb7865a 0x35544a84eb98b46) (w 0xe41544ebb92a6 0x3afe19a8d369d7b 0xafa760c32d1a6d 0x2a5c5964ec38766)) (q (w 0x3b1e24e85d69d8b 0x2c8e1f98b23057d 0x2f642a983c91621 0x3b260a1800c97b3) (w 0x184a486c6d51219 0x3b2e31c8d8f9b1e 0x3b3646880db116d 0xdd413b8b471a85))) (q (q (w 0xdd26a1c32d1402 0x3b3e5a3827707f6 0x1a92768c63f0dd5 0xb44514485990b2) (w 0x36f2769c3750552 0x22ba76aced304fa 0x36f276bc8c901b6 0x20b45e44ed99d82)) (q (w 0x2d945258ecd1db7 0x32766c0cb065a 0x3b762ef86cd0186 0x28a45e9837504fa) (w 0x2d9412a83e11792 0x35146a18ecd1672 0x240c06586d1065a 0xfcc5a38eae9d9b))))) (q (q (q (q (w 0xf1c5264eaf87f2 0x2d1c12783529dbf 0x9ec1ba83fb1452 0x350c0798105001a) (w 0x95476a4ee1865a 0x3b64196882d00c2 0x93c12a8eda9dab 0x3b8c76a835a9dc7)) (q (w 0x20b4733800c9dab 0xcb476a80ff01de 0x3b4c2a981589ccf 0x28a454b824f12da) (w 0x36f413e837507f6 0x3b64368832d022a 0x35ae6b58dbc82b3 0x5641ad824f1452))) (q (q (w 0x1b44468820b065a 0x2b941fe8d6a82b3 0x139c26080b7021e 0x22dc0ac8ed9065a) (w 0x3b343688ee11cce 0xcb47678b0a82b3 0xbc475e81529617 0x2d1c13b83751d5e)) (q (w 0x35ae0798351065a 0x2f4a733c1490019 0x399c0a98eaf9452 0x139c6b58b6d049e) (w 0x2f226b5c10501e6 0x2d1c733cb6d049e 0x2c2c6a18d6b1782 0x2aa476e4b0b82b2)))) (q (q (q (w 0xfca554c27704fa 0xdd26a1c3731ac6 0x2aa41968b651452 0x95419683551a8a) (w 0xcb45b28eaf1672 0xcb40b28ed29553 0x350c0a9416586a2 0x59605b8165021e)) (q (w 0x5945b6824f1451 0x23320b2c32d06ea 0xd461da86d5149a 0xd446a1c6d512cd) (w 0x9f413b8351952e 0x2c2c7668aa902ca 0x59626084e702b2 0x2dc0b28afb0019))) (q (q (w 0x43a0b2c1591552 0x59405b8007027a 0x2c2c0ac84c11552 0xd5454b816882cb) (w 0x2f04760835082d3 0x56458581651cce 0x359c0fa41599d9a 0x5660ac890282cb)) (q (w 0x2dd21a8c6390dcd 0xdfc4884aa984a6 0x5663688159070e 0x279a57dc6890c21) (w 0xf5c5c84b0b8e82 0x35163a088189723 0x17e20acc15916fd 0x2d1c1ad4d63966e)))))) (q (q (q (q (q (w 0x2c5c7024d6b81f6 0x399e3fa885e9c0b 0x2a9a3f0c32b0fc1 0x9459b4aa78c82) (w 0x247a59bc5fb0bf2 0x24ba757c6d50db2 0x1cf45184ebd8daa 0xd6c19789f09463)) (q (w 0x194c70a49f186aa 0x156c2b584489c2b 0x1a9c23986a09d9b 0x4600884c888e7) (w 0x1cea767c3d306b1 0x109c5494ed58d2a 0x3b7617e8ab89db3 0x36a2432c86517e1))) (q (q (w 0x149c2bc4ee18d1e 0x17746c84ee388d2 0x3b9e36889329dcb 0x8a44674ee98e8a) (w 0x7dc6b3873a9dd7 0x215e4e588569acf 0x17744e5c27d1d95 0x3bbe76f88c09ddb)) (q (w 0x18e468e883f18e5 0x1b544d0895310f2 0x344aa80610c9a 0xe440ac83c112a2) (w 0x3bce31c892e9de3 0x3472523c585148d 0x20fc779864d18e6 0x184471870310f2)))) (q (q (q (w 0x291c473800d11ca 0x4cc77885470daa 0x5641e08139027a 0x3ba45bf87430722) (w 0x1c9c4ca4ef19dce 0x34de13e8d3706f6 0x5fa77ac6d512a5 0x2f6415288c3043a)) (q (w 0x1b7c46d8b25139e 0x382a152c7430722 0x2c942c28d07131a 0xa962a38743054a) (w 0x24ba36fc585199d 0x1b541c882a51a6e 0x3bc45bf81591256 0x2552152cee71dd2))) (q (q (w 0x1dbc3a1887f1342 0xce474b8951067e 0x5641e08ee71dd2 0x5641528b1b054a) (w 0x2636595800c854b 0x329258dc6391a6d 0x24d250dcacd1436 0x11c76542a5854a)) (q (w 0x3aec2ee827d1a6e 0x3ba427386d512a6 0xa9431f83870bc2 0x3bb44724bd99dce) (w 0x32667c139027a 0x50c0a485dd1a42 0x105466788a11166 0x1c0c43c89e5098a))))) (q (q (q (q (w 0x18fc2738a470daa 0x333e56e85470782 0x333c36a8b1b125d 0x3b9c152838717b2) (w 0x3ba414f4bd982b2 0x9646c54ccf97b2 0x1d0c1c885dd00c2 0x229c46c891f135a)) (q (w 0x18fc52386d50db2 0x2f641e08ee7054a 0x5646678add0a8e 0x62c25f8c88935b) (w 0x8740f980c5031e 0x1c9c46086df11b2 0x24044ed87250e3e 0x1c0c48f887d18c2))) (q (q (w 0x139c26086d50db2 0x151c0ac83c10672 0x333c56e89ad1506 0xa94773815917b2) (w 0x4f47768d42818b 0x34dc4b349ad89ce 0xa9431f89ad0daa 0x26b67738387018a)) (q (w 0x17742fd82371669 0x132420a86d512ce 0x56c3c68a1313aa 0x350a523c0e1022a) (w 0x22e410c8a471636 0x18fc0ac8387135a 0x3144ac8ee7054a 0x3160628b771dd2)))) (q (q (q (w 0x3132152ce350cb5 0x125c2db49ad882a 0x2c5c73b4217842e 0xfe61fc837c948f) (w 0x3b9a59ac4a30bb5 0x24525ecc0c51b6e 0x31477386d91b6e 0x348636a88b2999f)) (q (w 0x6926c5c20102b5 0x227a0d2c1210402 0x36de19c8e9b1dbe 0x1bb271ac63f1b55) (w 0x1b4436a8ef3137e 0x31477383870b5e 0x1bb431c8eae9d77 0x3b9c06283910a2a))) (q (q (w 0x36aa376cebb1506 0x3b9c541c6d51de6 0x16746734ebb818a 0x1c04626891c99cf) (w 0x10543b7887f1342 0x3abc40f833f1242 0x38477383c10db2 0x1bb46678ebb02b2)) (q (w 0x207e1c383508ddb 0x3143768b771a86 0x289c58646ed9dce 0x286446d83fd0272) (w 0x3140ac892b1152 0x1bb45ec8ee7070e 0x289e56e892a9433 0x28663768a1902b2)))))))) (q (q (q (q (q (q (q (w 0x1b64453839106a1 0x31677380c51d5e 0x5640628add053d 0x2dda062ca190dda) (w 0x1a92062c0c51d76 0xc5c2084351892e 0x86c4ef86ed8436 0xc5c61349df892e)) (q (w 0xf9e1f38e8a9433 0x2c3634883ff1031 0x3ab25bbc56d1d45 0x309e2b08bd99452) (w 0x1614474857d17ad 0x31439e8ee6989b 0x1e4455c87de818b 0x247c6cb89528f23))) (q (q (w 0x333e28a85d88fbf 0x379648a8de51261 0x24526c5c1211b15 0x3160628ee71506) (w 0x2fc2541cab90e31 0x1c5c6f786690b56 0x1bbc46b8ab90e32 0x31636c80c491af)) (q (w 0x8fc50eca1d098d 0x1cd42448c109d17 0x363421f4ea38dde 0x20843b788049b1b) (w 0xd143258bfc9d77 0x3ba611f8daf1d97 0x1122776c2f906f5 0x36742624ef18a4e)))) (q (q (q (w 0x3bde17c86969b3b 0x17ea77cc2d504c1 0x184a743c5f71d0e 0x2fac4784efb808a) (w 0x3bfe34886109dfb 0x2012771cee313cd 0x2d541a24f019426 0xafc5998efe96ab)) (q (w 0x131c1df8dac9667 0x1c726d6c5391cea 0x1b0437985ed140e 0xe4c2d78dad0e32) (w 0x13040aa80e10a32 0x2dfa2f6c90309ce 0x8fc2f688a90712 0x24cc48186e70dca))) (q (q (w 0x3bfe31a89328bdb 0x3c0e33482d10d6d 0x3c0c782cd5f16fd 0x24b42f68eff0d0a) (w 0xafa2f6c73f1dfe 0xff465b8b97972e 0x1c642b08bd90dde 0xe7c33487490dde)) (q (w 0x1fec1b186cc97b3 0xcac2bc85270a52 0x1b9c377871917b2 0x1d242ef84e70982) (w 0x1b5c48a45798b5e 0x15e465bc92f17b3 0x1aa46af8bd88af3 0x1d24497839f0cd2))))) (q (q (q (q (w 0x362c4028e729e0f 0x131c41087950ede 0x38437787190a72 0x39ce1ae86e5137e) (w 0x28bc52a89bd0725 0x17b478385791ce6 0x2cfa2bcc9030e92 0x309a739c0e10432)) (q (w 0x36bc74d88d707b2 0x2332389c4e70e26 0x1f4455c8a2d159a 0x3846af83450d1a) (w 0x357a46bc3b51166 0x3a6c55c8c278d1a 0x17a4421876f068a 0x192c33488d70c3e))) (q (q (w 0x1c5246bc23f076a 0x8fc46b86ef0e26 0x1b9c1c48d490b5e 0x309a389c74909ce) (w 0x3ba246bcab907b2 0x1bbc46b88c301ca 0x1d243898619125a 0x187c2f44713876a)) (q (w 0x1f3c3258c279082 0x36be11f83451b5e 0x24bc6d78dc312a1 0x1d244df86ef01c2) (w 0x3843778dae9b87 0xe24454892d125e 0x17b43898dc30dd2 0x3abc2bc83b50e92)))) (q (q (q (w 0x15e62f6890d0bda 0x36f2389c6a91abd 0x14622bcc5ed0af2 0xe2437284e70982) (w 0x17b63a4863b0dce 0x16bc72e8d8b137d 0x1d24372835d0bda 0x131c41087950c76)) (q (w 0x22a22f6c4af0a72 0xe242f68dc381c2 0x17b631d87490dce 0x18ec2ee8db51895) (w 0x3ba610588c89b6b 0x36d475785ed0af1 0x15e42608661095e 0x13042578db5121a))) (q (q (w 0x23c449985790cc2 0x1b941c485188af3 0x19a438945ed8dce 0x24361fb89c68e27) (w 0x2d5a3efc7df1165 0x1b042fb85f91b62 0x18ec33087491742 0x2d5e3178c42938f)) (q (w 0x24c446d8313085d 0xa740178774885f 0xe24374477596b2 0xe2432186e69887) (w 0x357c3488ab89b6b 0x297c2d88e389e0f 0x36bc32589630c52 0x213c74586ef0e2a)))))) (q (q (q (q (q (w 0x258e11f83450f9e 0x18526d7c8550d41 0x8fc4964f0986d2 0x3c2e29c8a1d943a) (w 0x2482786c6911abd 0x17a2787c3d91e0e 0x3c3c31485e98e16 0x27141a087cf1082)) (q (w 0xf64783470b847e 0x247437787191e0f 0x258a385cf0b0e16 0x1bbc29c8719076a) (w 0x1c2c6a489531d16 0x1c2e36a86d909ce 0x10bc3f78a990ee9 0xf942be85ab13be))) (q (q (w 0x39c3478ea310e6 0x8fc18980e101aa 0x2ff419e442f8c52 0x1c6438a83b50c96) (w 0x18a4377842f1bde 0x22ca217c92d047e 0x24ac2178eaf1b6a 0x1b5438580e11262)) (q (w 0x84c209442f8af2 0x25444658313077e 0x20843fa8ebb12ba 0x255456688ce8e17) (w 0x254456688ca8eeb 0x1f3c42085e892c7 0x271431483b5068a 0x14e43ba8963047e)))) (q (q (q (w 0x10bc2bc870b098e 0x17a407288c28bd3 0x1a44782442f885e 0x15b44f48b7707b2) (w 0x1f440d288e48bd3 0x3abc1a087df1bb2 0x16bc11f86d90daa 0x139c2f48d490bd2)) (q (w 0x3b2c38a41a5885e 0x8fc37783bf1b5a 0x24c449688c30c52 0x1a5c40c45e98b5e) (w 0x15e40d285e88e17 0x2ebc42d41a5885e 0x8a43bac7150bd3 0x15e42b688a90dde))) (q (q (w 0x16bc0d280e1137e 0x69407288c3085e 0xbcc19341a591e2 0x69a217c0ad014a) (w 0x102a029c053042a 0x210641387df8fda 0x29fa0d2c73d0349 0x14e43778719076a)) (q (w 0x39f24b1c2191ce6 0x15f42c288db0db2 0x20624b1c31312c6 0x273c31885ab1dee) (w 0x4e42f68bd707fa 0x82446d8b7f0712 0x16bc27384c1167e 0x1a8442b833e93d3))))) (q (q (q (q (w 0x17b46af86190cfa 0xed41ec864b16fe 0x152438c87151186 0x22a437789e90a72) (w 0x16bc18984e70982 0xe7a42bc93112c6 0x286c33788c31572 0x236c3fd83ff17e2)) (q (w 0x215e42b857d0b0a 0x1c624b1ceb917ad 0x2e1c50985391c66 0x362c09082010f1a) (w 0x1b644958e5d0dde 0x22a46cb8b7e93d3 0x15e442b89e91256 0xfcc5cb4579834a))) (q (q (w 0x15e242bc71b0cde 0x18c475e45798e7a 0x139c26089150bda 0x15d438a49e98b5e) (w 0x1b644f44a1b8cda 0x17542c7844893d3 0x39d41148a1b0422 0x1bbc454892b1186)) (q (w 0x3840d289e9137e 0x23c439e857901ca 0x15e6027815e834b 0x2ae20d2c1a51205) (w 0x216a4f4c719161a 0x8a42ed4a7f88c2 0x1b644604acd8a2a 0x1c2e751870a96ef)))) (q (q (q (w 0x1c525c3c3a307b5 0xa041fc4a7f94fe 0x2e5e2138e8687f3 0x2ebe3378e9116e9) (w 0x3a525f8c2d50bf9 0x1a3c5384bfd8612 0xfbc69e8e7694e3 0x19fc7134d3d87da)) (q (w 0x357e34789969a93 0x31e0638533097d 0xece1998ac30766 0x275a299c59f1b8d) (w 0xcb470349d78a0e 0x36d61bf8ec09b5b 0x2d26e2c3851b89 0x187c55d40b58e82))) (q (q (w 0x29d62d58a748c3f 0x62255dc7471b49 0x141470941898b52 0x2c6e1c38b1a9b4b) (w 0x1c4a46bc73f11ad 0x165c71646ad8d5a 0x1c4e1968e928b2f 0x1e42500c37f1401)) (q (w 0x1d2c53b47918c6e 0x17d62fa89f69b8f 0x215a2cbc50b0b2d 0x18c451748579572) (w 0x2dfc0d283830942 0x28a4337839e93ef 0x2efc62f84a1179a 0x69419683830e7a))))))) (q (q (q (q (q (q (w 0x6964fb8eaf13ee 0x24524fbc2270301 0x2dfe31c8a2f070e 0x2efe5bf83871d5d) (w 0x24bc703c61b0189 0x28ba6f2cde5125a 0x2dfc5df8de50c7e 0x281a0d2c6d9034a)) (q (w 0x2ae438c871d0de6 0x2d46e08d22940f 0xe441c388a696ff 0x309e61387ce977f) (w 0xdf26f2c4630e29 0x6944994e138d8a 0x389e16686a0834b 0x2ede1f98bb71645))) (q (q (w 0x7ca4f3cc1b13cd 0x86444f4c1b831e 0x1b5c4594e2d8426 0x16ac1ff8ed49ce7) (w 0x36b45b28eda9ceb 0x5e273ec381065a 0x1a3c5524e8b80ba 0x22a2748c5dd0c62)) (q (w 0xe3c5cf4b5f96be 0x242c07288ca973f 0x3a4e40a817c9217 0x28ba75dc74919a9) (w 0xc243e24bbf977e 0x3c0c38b430f861e 0x35f43428a290cd2 0x109a760c6ef0e7e)))) (q (q (q (w 0x1b440d24ecb88ba 0x2b261c28ac8834b 0x24b430ec61d125d 0x24c4310892e9dab) (w 0x17b62f689408c43 0x24cc4938d531255 0x3bde77f8ec09db7 0x3bdc49183931a75)) (q (w 0x46c64683409def 0x10441738ac68237 0x3a5478087ed0f66 0x69c02780510ec2) (w 0x316438c411b8236 0x297c1a0c3b5077e 0x32365eb88e298b3 0x139c2f68c591259))) (q (q (w 0x1bbc10c85af034a 0x17b439e89328bdb 0x3bdc48188f11262 0x18a47808dae8bdb) (w 0x3bfe3a58d529b5f 0x3b6e495874b1db5 0x17b62f681a51266 0x24b462ccc59124d)) (q (w 0x69449886ef0e7a 0xc4c08d4f038432 0x257c4b48a5f047e 0x23c410c86191e06) (w 0x2ae4195411b9206 0x23844648b0d12c6 0x17a469a495f8e7a 0x82c4af850f0aca))))) (q (q (q (q (w 0x1cf462c81fb0402 0x24c40d289270dde 0x23c408d8649125a 0x46e77b85ed1206) (w 0x1ea4017c02f04e9 0x15cc65945e98ed6 0x297c1da83bf113e 0x27a22f6c1a51156)) (q (w 0x227c2b986ef0e7a 0x22ac2f68a870426 0xb9c2f445ed834a 0x10442f4c3b7077a) (w 0x216a3d4c31314be 0x84467c84490de2 0xa743d481fb0bb6 0x3c043f687b316b2))) (q (q (w 0x22bc287874b0aca 0x18a411f83130bda 0x228c45888b51156 0x180408d88b7114a) (w 0x46e48a8ef7034a 0x19842578d990a31 0x8dc55b42119d76 0x284c5eb83451d72)) (q (w 0x104c09087ed11b6 0x1bbc39e83410f1e 0x24c41898915124e 0x139c2d782190422) (w 0x3b6c31885dd034a 0x84608d8631034a 0x174a1a0c4b51585 0x3764474449f893e)))) (q (q (q (w 0x8461088932895f 0x174e2ae856f0891 0x19b415f83410891 0x1cf42e98715175e) (w 0x18c43778d9f1d22 0x84447e88f311de 0x240c08d85dd034a 0x21642da411b9152)) (q (w 0xd0601184e48423 0x5822f6c4251682 0x21444d247a998c6 0xedc2c548518dde) (w 0x46e368811a90b3 0x1042452c281057d 0x2924afc40d17fa 0x7a60c781e91bae))) (q (q (w 0x17f2046c08d03ed 0x28ba4b1c66d083e 0x25044f4c639070e 0x2dbc4684ab7834a) (w 0x25c419f4b6f903e 0x29c447449719636 0x1c444b84a718892 0x15cc08a8b6f0e12)) (q (w 0x2dbe40f8c4c92e3 0x2dbc384873d14e1 0x20ec2d98d110afa 0x8644b8815b0f2a) (w 0x25c629c855d0ade 0x18e44e5804713b1 0x37cc16c82669397 0x1fcc71142678556)))))) (q (q (q (q (q (w 0x2a1c538c15b0f26 0x99c18182d307e6 0x177438d837507ca 0x4544e586c10d92) (w 0x139c31c83871636 0xadc1f8426784fa 0x27141338932856f 0x99e08d8ab712e2)) (q (w 0x99a1f8c2f1057d 0x87c05542679c66 0x37d416d82bf07b6 0xf9444d837d0666) (w 0xed4209840d0132 0x45429c848f138a 0x16cc2da88e9009a 0x8646c5816102b6))) (q (q (w 0x26613e8b6f103e 0x24cc58d8115192d 0x1e4c4ed87ed0132 0x46c13387d11426) (w 0x2644f489568133 0x27a448840998236 0x26648a811b0132 0x12ba055c74b103d)) (q (w 0x2502133c0ab0242 0x2d8a1edc1a5147a 0x12bc10083db076a 0x2ae055891104ce) (w 0x248c48b86391dfd 0x46c0d280990156 0x177412c8b408133 0x26636880988157)))) (q (q (q (w 0x7a6039822103d1 0xdf2133c45d0851 0x2efa1edca290666 0x26436888b70c72) (w 0x104a04cc6d90236 0x46e1de83450586 0x2a0a161c6390725 0x107c22444af8ae6)) (q (w 0x25c610c88769247 0x36aa092c1250af1 0xdba4e2c6391636 0x376c23d8429000e) (w 0x2bec33386611046 0x3364437436f863a 0xa72411c74b0a1e 0x18a4496433b8676))) (q (q (w 0x9e41b749e99262 0x1a2431a8d4f0f22 0xe4c3a48573140e 0x143c75d882286df) (w 0x1e4636889568d13 0x208e3778b0d095d 0x15cc4288f0d095d 0x235c50b4a078dde)) (q (w 0x1fd43dc833a942f 0xdbe1b78d3a8677 0x1cf450380d91185 0x1a3c2d58872940f) (w 0x208c06c8b76947b 0x16b2411ca070e7a 0x12ba541c443088a 0x1bbc39e8c610d22))))) (q (q (q (q (w 0x12bc1b7885a895f 0xf444cc829f1506 0x208c5bb85730e32 0x1a24377873d140e) (w 0x26406c80cb09ce 0x69449340999dce 0xa7e48180998132 0x3a63a9878101d1)) (q (w 0x22a21b7c6d1116d 0xc5c444429f853e 0x4cc75f44af8626 0x21c0524781870a) (w 0x281e25184489047 0xdf255bc3911a05 0x4e44e74b0d866a 0x83406c8b629637))) (q (q (w 0x2dde25a86cc96df 0x2ebe15c82bb0801 0xcda5dfcb870fc1 0x358219bc3f707fa) (w 0x34921fbc6ef07fe 0x2d540b04bd78722 0x2dbe1df8b6e96ab 0x29541a584d50bfd)) (q (w 0x348c330863b1742 0x245226acc490dde 0x13545fec6d90942 0x313665d834489ab) (w 0x31662fe8e3109c5 0x185a631c58f1935 0x32ee34982830862 0x2cca67cc0b70219)))) (q (q (q (w 0x28f45d74d118c66 0x2f5c1f18bbf0c86 0x28f67518d871c52 0x15940b686ef0ee9) (w 0x1dd6287886f1b8e 0x1c6453186c31a65 0x2f5e1a6810b18ea 0x31d65e28a050539)) (q (w 0x17ba699c56517ad 0x24ba2f7c50f0aca 0x3b826a7c9310c46 0x1ad45144d8b8b32) (w 0x15362a685b69b33 0xc9a18fc31f057d 0x18b46284df385a2 0x12542a64e298626))) (q (q (w 0x38c60288e408a9b 0x2a6a06bc05101ad 0x398c4814a9b80a2 0x2be657c86dc9c67) (w 0x3906230845d0bed 0x2e40864e638956 0x22f45fd88d48173 0x2fc462c4bfb91da)) (q (w 0x1d041fb8d5c97e3 0x2d4e25a8b5287ef 0x35c26aec14906f9 0x23844648d71877e) (w 0xc5618a8e589d7f 0x38726aec2851ab9 0x17f270ec27d06fe 0x278272cc25f084a))))))))) (q (q (q (q (q (q (q (q (w 0xa7a76dc3bf0426 0x1d2431a83e309aa 0x3b9a1f1cebd1dce 0x135675e829f17fa) (w 0x2216109821b1109 0x23c44818a5f1261 0x3ab44118885125a 0x5b40b7800d177e)) (q (w 0x32c078810101fa 0x218460b8445076a 0x214442d8a7f0e32 0x361c1f184e7134a) (w 0x1bbc7738d250a26 0x28f4224416f9256 0x5bc2b9855d0ade 0x28aa0b7cee707c6))) (q (q (w 0x13521f1c213077e 0x5be773873d02de 0x33546998775053d 0x1d2c2878dc70d12) (w 0x5be773816f1d7a 0x183426ac4850d2d 0x1b0c709850105f2 0xaa217cc7370e72)) (q (w 0x9546b5831b15ae 0xe2c031822700e6 0x1a2611585d68637 0x26541bd87270dcd) (w 0xdec3948c428d2f 0x42c5dd47759c36 0xb6435686769047 0x2db41cf832b0be2)))) (q (q (q (w 0x35822f8c60b179a 0x140c27c46778e82 0x143464946ad8966 0x2186070815a90b7) (w 0x104c1f6831311dd 0x2202477c209081a 0x153c390488187da 0xe4447683c70426)) (q (w 0x1d144844721871e 0xe3c45f89130e42 0x9ae1358e368e43 0xa6c34d869d08f1) (w 0xb401880350b12 0x1dac70a8b171056 0x1a6c17640359676 0x4b401680310536))) (q (q (w 0x9ac1b086d9006a 0x1c0c2a1819f0ee6 0x1fac3ea87f114da 0x8e43f78a991316) (w 0xcfc069833d047a 0xc4c20587ed1426 0x17e43258a6c805b 0xb446588cd0bba)) (q (w 0x2104370833d046e 0x1b5c3f6898b1426 0xb640683130816 0xb4018c74512b1) (w 0x2cea016c72102aa 0x1dcc23b826b05da 0x8f458b82391aa2 0x4ac0e881cd067a))))) (q (q (q (q (w 0x150c07440358252 0x3a658b88070a82 0x20c0e587730f85 0x4b63a288c88107) (w 0x3a4041819f03b1 0x29b43818653006a 0x1fc409581290ec2 0xcfc4c587eb0f3e)) (q (w 0x284c19e823d0472 0x7f4189840b0fda 0x9ac0c283a0806b 0x4b401a80d306c2) (w 0xcf419f8239047a 0x1f54509802d0062 0xc4c20587eb0fda 0xb6390880d02aa))) (q (q (w 0x9ac3a9812b06c1 0x67c32d8773108a 0x38c536870308b6 0x35c43f587d501a6) (w 0x7f44f08239047e 0x1fb44c581fd15da 0x1d0c4aa40319ae2 0x23da016c02d0e8a)) (q (w 0xb61c8802d0e8a 0xf7a01accd311ed 0x23840728939193a 0x17403b408387da) (w 0xaec1938e630892 0x22c0218487001a 0x7dc36384bb1bfa 0x269c68a84ff03e6)))) (q (q (q (w 0xf7c66985a90276 0x104c0fd820f112a 0x20c19f8a130fda 0x25541898c8f12a2) (w 0x1d0c669895911c2 0xfb41f28721101a 0x1b840168035025a 0x127a016c3910dc6)) (q (w 0x1d1448d40358b36 0x23ba016c389005a 0x153c3a18921153e 0x2034460892511b2) (w 0x20e406887480ef 0x1b5c3838d811199 0x27843f682371316 0x22ec1f6820911de))) (q (q (w 0x20341c483910106 0x32c56f8a8a8107 0x22ec1f6820915da 0x2352069c5390a9e) (w 0x20c18988bd1102 0x20e406839101a6 0x239c46783ed0061 0xe44041803191f6)) (q (w 0x1c8403b8935101a 0xb41c886e10712 0x2d0c18983e28107 0x38e47f896111a6) (w 0x3a6647888111c5 0x1fb4326898b0e0d 0x232a094cbfb11f2 0x34c0948c8f01d2)))))) (q (q (q (q (q (w 0xe3c04180e30062 0xe441c48077101a 0xc2041c02d0e42 0x220446e4031901a) (w 0x34e10983131072 0x2fec4798c050fd9 0x151c54f40d381a6 0x34c45d88c511de)) (q (w 0x1dc406838f0062 0xb439083910712 0x39457640318106 0x23ac4a1821307da) (w 0x2034041803111a6 0xe441c4802d00ee 0xdf2016c7430e42 0x115c32d40318282))) (q (q (w 0x20e36a893c80ef 0x34e32686290d41 0x2fc1d281b10325 0x12b2071c71903ba) (w 0x3a622284470fd2 0x38e51c80e31a29 0x2c1a094ce670d45 0x1bc42ac85d503be)) (q (w 0x4ac1fb85368257 0x38a095c5590de2 0x4b62ac85d50de2 0x24a20c9c36d0c21) (w 0x1bc4071819f834a 0x24da071c5590baa 0x3a607481cb8da2 0x15642e885d5045a)))) (q (q (q (w 0x266a0e6c12d01c6 0x2f544838537079e 0x156437886d1096a 0x4ac3788719124e) (w 0x38c09685590baa 0x324405c853683a3 0xce40e584b517aa 0x734074822b03a2)) (q (w 0x15642ea85d10de2 0x266a05cc12d01c6 0x12d45ea8537074a 0x20a074c5590de2) (w 0x1b943578a7f19b2 0x24dc4a087150ba2 0x4b405c871901d2 0x4ac2ac85d50de2))) (q (q (w 0x45c61b408381c6 0x1b4449440b98882 0x854100888681c7 0x4ae024837c81d3) (w 0x2c9a096c4850d75 0x185a0e5c5f905ae 0x23c20e6c5dd114a 0x11ec22441d1940a)) (q (w 0x77e2c98cb883bb 0x54211ec58d0105 0x157c5a9426b800e 0xbb6279843885af) (w 0xc9e347842d0c1d 0x39421d0c3c91361 0x1bbc38d43a58b2a 0x1774318860e87ef))))) (q (q (q (q (w 0x2f6c0248e0e8873 0x11e63658cc488ef 0xc1e18383090f79 0x32224fc10918d9) (w 0x32625d8335028e 0x2b4a2a0c6310bf5 0x150e0fe85850a9e 0x34722acc3c10815)) (q (w 0x2a522c4c3870c72 0x3714579459b803a 0x1e041c2827d055a 0x1a7600288f48d37) (w 0x241a357c5a5188d 0x1d3c66a46f18da2 0x1d4e3308b568e43 0x21da3b5c5951b51))) (q (q (w 0x33142144773878e 0x1f5633685fc8f7b 0x1fa6377873f1741 0x360a415c3ed15d9) (w 0x20e60fb84870916 0x1ab2420c0d51c9d 0x11ec21b4875886e 0x1ce463b87509103)) (q (w 0x23be2ca8b98914b 0x175247bc63119a5 0x26bc06948ff88be 0x2b2483c3131342) (w 0x24e6213846708ba 0x266e2c685570ba9 0x21d6223858d10e9 0x104a4d7c14d1a81)))) (q (q (q (w 0x35d24d8c317042a 0x159c24f4a3d842a 0x2a2e0a68bb6893f 0x1d8254ac50909f1) (w 0x138254fc0d101be 0x165454a4ad38a0a 0x2bce03c81be952b 0x2d42593c50f16a1)) (q (w 0xb3c5d94b538706 0x183c13e86489733 0x163466d4ba18c2e 0x1b3429a84489767) (w 0x17f25dbc5dd085a 0x2a721d7c34b075e 0xdf254ec765096e 0x1bd45bb4bbb9452))) (q (q (w 0x2efe3a0808296ef 0x22dc48880e11281 0x2f5609e8eb6979b 0x308a5edc74519cd) (w 0xf1c10587071382 0x33146dc84e097f7 0x2922602c35b17fb 0x8142094a498436)) (q (w 0x17bc4374c178622 0x1ef45d345ef8a1e 0x136c14e47bd8a26 0x21be2a585b689b7) (w 0x2d52013c0270681 0xf044f043418782 0x2e9e189855896ab 0x30de3268cc718f9))))))) (q (q (q (q (q (q (w 0x248a569c4b315a5 0x203c27e85270906 0x122427c4c6d8966 0x122427f4c778c1e) (w 0x3bec21f4cb9890a 0x2bde2168af6998f 0x6fa59ac5631669 0x66a673c0b7017e)) (q (w 0x11c424d4d1d8a5a 0x174224dc5b70b66 0x1502692c49d0e9e 0x14340b545418bba) (w 0x12dc07b84de82d7 0x13c22c87f89a67 0x5840d684cb056a 0x1e4c3cd8a2d01ae))) (q (q (w 0x2a8421c42b581b6 0x25c3b844598bba 0x2a861028cd08997 0x2ec2645c7471915) (w 0x1cdc399836b0c06 0xdac39c4cd18b2a 0x33ac5e18a951582 0x14243a28cd10d86)) (q (w 0x388a54acd690b2a 0x39dc2084ac1860a 0x16dc5948ab299a3 0x15ea559c5470352) (w 0x327a594c443088e 0x222a64fc4450ad6 0xbfc04b488b841e 0x35463a28d5e85ff)))) (q (q (q (w 0x11226afce8d0c2d 0x14341c94d758b4a 0x360e2868ab69b03 0x43204dc09b101d) (w 0x33e40f3410d800e 0x90406f81a699f3 0x9062a98bfa834f 0x17e42fd84650b35)) (q (w 0x2ea461c459b84b2 0x1b9461084f89753 0x1b32610c7370d86 0x2dc05d84fb0a62) (w 0x31b406086cc8177 0x2ec26f84e10a56 0x3a1205dc5dd0966 0x32060c9230cc6))) (q (q (w 0x340421b453181d6 0x122c17f4c6d94ce 0x122e28586f085ff 0x17da57ccaf90b6d) (w 0x59439d4d878c96 0x36a64cb898482cb 0x345223fc47f08f6 0x13e268ac50d0276)) (q (w 0x2aba6dcc5050966 0xdc42804aaf802a 0x14e45c543718d96 0x1a2c2d28c689717) (w 0x2a2e10f8a8a98d3 0x37f62ee86331c05 0x380e19a814706f1 0x267a080c10117b9))))) (q (q (q (q (w 0x2a1465f499f820e 0x158c2244a8599be 0x436005810c97bb 0x30ea71bc6f51345) (w 0xca42374e4f884a 0x11d623a89f89ca3 0x388c20983ef1c41 0x214a710c2190f76)) (q (w 0xbf454648538e7e 0x358637787371ac2 0x14146488a8515bd 0x1cfc6b04e8d8966) (w 0x27ee4fd8e089d5b 0x327a75bc4ef0e75 0x3b86114800901f2 0x3984077825d1561))) (q (q (w 0x18cc5544ef78702 0x119c2134aa98bba 0x3ec45444278042 0xfc277dc9031186) (w 0x11ba1f8c3a305a2 0x7440ae4e839d06 0x74606c890282bb 0x140c1b7c36f1159)) (q (w 0x291a77fc5110a1e 0x2c5a523c117023a 0x1d7a781c117023a 0xeca782c3ef07d2) (w 0xbf41be4f0b9452 0x3c361408b4b05fb 0x17741be83a31e15 0x12dc36182bb065a)))) (q (q (q (w 0xd52785c0c30976 0xe8e19683a306d2 0x25e41a58d630bf5 0x1b0c00485dd0766) (w 0x30e06184bb096e 0x2f406183a31e15 0x30c58486cc8187 0xaec15e85dd065a)) (q (w 0x23f412089688187 0xaf64a088d1116e 0xb6c1ac80f7166d 0xa0415f825d0bf2) (w 0xe8e061832d0bba 0xece1be872d0d99 0x184419680b7017a 0xd621d1c5dd0746))) (q (q (w 0xb6e12e85f905b6 0xe8c16d8d9f057d 0x30e19685dd0186 0x231c4a28a0513e9) (w 0xe8e47a88ad126e 0xd6415f84bf074d 0x10d459b8665088e 0xe9e003825f0bf2)) (q (w 0xafa47ec6d111d1 0xb6c1ac8679079e 0x17ec2fc8b370846 0xa14006825f074e) (w 0x1774308860f1696 0x3b0a1d3c0c3065a 0x1a4451480c7152e 0x17746bd86b10dde)))))) (q (q (q (q (q (w 0x17e24fac3a7065a 0x111433c8a931af2 0x177458486cd097e 0x1a144fa80c3065a) (w 0x2cdc16d49f5874e 0x2d2e19685dd04ba 0x366c30949f593ea 0x27d414086931e1a)) (q (w 0xe9e1d3832d0bba 0xa144fac25f0019 0x366e5a0800c9af3 0x366a6bcc2851af2) (w 0x18426cdc00d04be 0xe9c06185dd1af2 0xb6c26985fa9af3 0x1cb451486cd04ba))) (q (q (w 0xa14309804706fa 0x30c19685dd1b36 0x366a16dcd79074e 0x39aa1d3c5dd0186) (w 0x1a1c33c44d38866 0xd642fc8449079e 0x340128b8d0846 0x27d42fd43cf8bba)) (q (w 0x2d2c15f8a81079e 0xcb4309860f0502 0xb6c26983a70186 0x1c3c33c43cf8bba) (w 0xafc366828115f6 0xd642248a810972 0x17ec2fc8b370846 0xcb45a5800d04be)))) (q (q (q (w 0x177426983a70186 0x30e16d83cf085a 0x1ac216dc6711451 0x18bc49843a78976) (w 0x12e456543cf8186 0x112421187d48cf3 0xe9c006468784be 0xcb42ee86790d0e)) (q (w 0x26c21d3c42d0866 0xc5411b8a3d03aa 0x21b43fa87950f72 0xcb445488f10dba) (w 0x41401441d59266 0x18640ea888e8e1f 0x75606186330c62 0xdf4514825d1d9d))) (q (q (w 0x1f56196814701e6 0x26740fd88771265 0x1ec22283e507e6 0x27405083009363) (w 0x11a44d887b1133a 0x17f41da83d3168e 0x108c082870f06b2 0x1ec3ea800d04be)) (q (w 0x186419685dd03aa 0x30c30386030c62 0x25b204ec4450866 0x2ab445c40a1857a) (w 0x7ec36e8d7310c6 0xf1c75a41d58c96 0x7ec0ea815b1172 0x57445441d58196))))) (q (q (q (q (w 0x21b43ca81d5085e 0x32c00c80a10dba 0xb74338846106b2 0x108c2fe83af0c96) (w 0x13d400686cd04be 0xdd41be8115028e 0x18c430c832d0bba 0x30c303862f0c66)) (q (w 0xf3c1d3809d0866 0x17f20eac2db0143 0x24ca15ec25f0846 0x175c18181fb17c2) (w 0x32428f834d05be 0xdac6a08197101e 0x380c51483e5065a 0x17f42138ecb08c6))) (q (q (w 0x1c8c514872f04ba 0x3425d86cd075a 0xcb42ee81d5057a 0x30c30386310c32) (w 0xf3c04e84450866 0x12e453e409d8142 0xcb42ee809d0892 0x380c006409d885a)) (q (w 0x2746d683810143 0x27606186070866 0x38c064c6311265 0x27415ec0c303ab) (w 0xdf40238ec8813b 0xcb412f825d07e6 0xe9e2348448869b 0xebe7278e590a56)))) (q (q (q (w 0x17f42b8834d032d 0x14d420f82db09c6 0x1d9454e837d176e 0x1b341d7800d028e) (w 0x10cc21684b313fe 0x1774303809d057a 0x65a04ec0c3065a 0x107c27185710b52)) (q (w 0x14d46ba85350966 0x51c3b28a9d0a02 0xcb425986cd013a 0x11a467f41978bba) (w 0x97c72c83590e1a 0x1cac30b42bd9c9e 0xb6e0a782850a02 0x65a15ec10b0579))) (q (q (w 0xb6c15e800d01ee 0xcb42ee84b30d9a 0x65e04e80c30c5e 0xaf612e83d506b1) (w 0xafc0e6828105f9 0x22b20e6c09d065a 0x1bdc10342db8da2 0xd362b7871a85fb)) (q (w 0x30c064819701c5 0xebe12e8d64832f 0x22ea230c0e91ae5 0x2ddc224452b8402) (w 0x4f45da45358d1e 0x3bdc2ca851e8c0f 0x51c25d8aff0a02 0x1c3e303800c8e1b)))))))) (q (q (q (q (q (q (q (w 0x1c8e1968dad0702 0x97414b82691775 0x30c30c832d046e 0xf341e981cc8e5f) (w 0xf36196872f06b2 0x8041ac83b51845 0x53400688db04be 0x1f3446183cd029e)) (q (w 0x1b7443687f50f72 0xc4c19687231152 0x30c30c86d11252 0x18c449489350e1a) (w 0x1b441e78197013a 0x2d9443843cd8186 0xf34478470d865a 0x236a1e6c0c30c66))) (q (q (w 0xf9420882011a82 0x414006828506fa 0x22a43e688c301e6 0x1b7443687f5126a) (w 0x1c8a397c313065a 0x1cbc478476581de 0x30c31983cf0c32 0x24a21e7c3cd0eca)) (q (w 0x35cc10088db029a 0x29bc75a472f822a 0x1cbc45688b9029e 0x1b4436e886313aa) (w 0x1d941e789270196 0x65c0618619079a 0xf3e77b8722879b 0x30c31883cd1265)))) (q (q (q (w 0xa041b68ec4879b 0x19bc4f582be8e47 0x941b581950bfa 0x2a5c1ac83530fb2) (w 0x1a1c39186170d26 0x53c0a6800d04be 0x27419685dd0cf2 0x67c4934195879a)) (q (w 0x23cc0d288f4833f 0x65c0ca819e8d27 0x51c0cf4195879a 0x6561e68197032a) (w 0x36c41d743cf879e 0x164c0e6844907aa 0x140428f86f30b7e 0x19e425d8aff0d9a))) (q (q (w 0x65c0ca83cf033e 0xf340618631013a 0x1c6a0e6c5dd065a 0xa6a1d7c7170b8e) (w 0xdf2379ca05178a 0x3414286170e62 0x67c33c85a50d0e 0xf3404e8197032a)) (q (w 0x1c8e0e685dd065a 0x28a4343810f0579 0xe946c58741147e 0x1bbc39184ff0a3e) (w 0xf3c0cf8679039a 0x2740cb83cd032a 0x177419680c30c62 0x118c77c8e78813b))))) (q (q (q (q (w 0x1cc43938d610e2e 0xd32061c66d0dde 0x10cc25f89631df2 0x28a455480c30c2e) (w 0x2742ee86b106fa 0x43e33686ef050a 0x6561d7834d0a2d 0x17f428b84630ced)) (q (w 0x18c40ca8ef912c6 0x28a455480c30c22 0x1bbc04e85dd07f6 0x351428b41978cda) (w 0x17e44b186310c06 0x6520cfc66d0bba 0x34420e6c6ef0656 0x67c0e68ef905aa))) (q (q (w 0x2742ee8433032e 0x14020cbc66d050a 0x1bbc38b81950e4a 0x25439281f2832b) (w 0x66423189390e2a 0xf6416889630bfa 0x5d402581951df2 0x30c1bd839902e6)) (q (w 0x2b6c30b82070d22 0x1b2c19981971aaa 0xa1404e85dd021e 0x30e224866d0dde) (w 0x2b6c28d8d350a39 0x30c023813d029e 0x30e22482850cda 0x32423081d11185)))) (q (q (q (w 0x173c5748eff0386 0x98423782bb094a 0x158c2fe8ef91a7e 0x52428d851d1246) (w 0x27408a813d029e 0x186456d8d550892 0x32614285dd0c26 0x2546a083fd1d61)) (q (w 0x12942e6806b0096 0xdea04ac56308de 0x12cc28087310732 0x1a4456d80950a3a) (w 0x17f469f82850c2e 0x2566aa809d0bba 0x6564888b5512d9 0x308a0cbc80d0679))) (q (q (w 0x244c48788ed17da 0x21b43fa876f032e 0xf940ca819f8dba 0xa140fd817306f6) (w 0x225410288e0839b 0x5dc02c81ff03a3 0x22fa0ffc33706c6 0x21b43b781971116)) (q (w 0x16b40ba8e710dba 0x67c0ff8a8f06f6 0x24cc36281cd050a 0x135c26685710766) (w 0x185c30986190892 0x5d62888507050a 0x24444688edb12ad 0x243c68288ec83ff)))))) (q (q (q (q (q (w 0x21a43b7884f032e 0x7fc15ec6dd10da 0x1d44362873707ca 0x23a44068542866f) (w 0x25b4468894d12ae 0xdf41f282bd1222 0x2a0c04f81c3066e 0x164738804b0336)) (q (w 0x5d4237848f0652 0xaec04a85070a22 0x8dc77c8d3f04c2 0x112404e89230bfa) (w 0x184c30c8adb1aaa 0xa142ee86170cfa 0x12e00680c30192 0x2561428adb1265))) (q (q (w 0x147c1cc8a3708f9 0x3543fc409f8a36 0x151c0eb84c7002a 0xac4ea86d1139a) (w 0x240c36e88630896 0x27c30c85e1126a 0x355456d85dd0c26 0x249c04e800d050a)) (q (w 0x1124064804b012a 0xe6200ac00d0186 0xccc1be8375027a 0x5433882bf1452) (w 0x355456d86170d22 0x1124142809d0bba 0x248c2fb4015801a 0x2561ed82be8097)))) (q (q (q (w 0x18cc67a8d9f04a6 0x70c2e7846e813f 0x19c40868bf100fe 0xccc51484e30336) (w 0x2cac1bd8a37139e 0x248c2b1809f0732 0x11c04e85dd0a36 0x32614284490866)) (q (w 0x249c74d8a1f1205 0xaf648088ce82eb 0x267420a823702e9 0x16e42fb85f90396) (w 0xafc39b86710b82 0x1b141998363160e 0x4446328d9f0766 0x207c3188aa5097e))) (q (q (w 0x1774064850f0e8a 0x10cc2248285013a 0x3260068015008e 0xcde2a08ca71895) (w 0x14644e283af9246 0x10cc04e80c90a3a 0x3260068015008e 0x22143fa8ebf1211)) (q (w 0x7fc36e819f10da 0x1d44541873907ca 0x6640e680a313a2 0x39420ccc5110a26) (w 0x180c0cc85710ed2 0xaec33885f70c32 0x8dc69f8261059e 0x30c224809d0bba))))) (q (q (q (q (w 0x10c023803d0866 0x1444491800d002a 0x384c71e41998192 0x17ec33886031452) (w 0x144c28881990bfa 0x112414285dd1246 0x3400a80470186 0x1a5c59541998192)) (q (w 0x11c14283890c62 0x65477e81cc83ff 0x8dc2eb81fb0452 0x17dc2fc8ecb08c6) (w 0x28a439887270ce2 0x11c04e837b07ca 0x184421981ff0a2e 0x24ca0e6c5dd050a))) (q (q (w 0x240446843cd9dfa 0x250448883cf92da 0x21b43b7819687b7 0x71c1ed86dd0916) (w 0x72c23182371df2 0xafc33885f70bf2 0x65e04e85dd0666 0x252c47a8ba7129d)) (q (w 0x72e43687f50da2 0x2672230c6dd0916 0x24044688ecd00fe 0x11844a0891112da) (w 0xdf46a083e51452 0x7340b98171032e 0x1124142809d1b3e 0x66428b80470186)))) (q (q (q (w 0x3240ff83cd0866 0x244203fc00d002a 0x16fc39a41718916 0x2bb20b9ce130e76) (w 0x65e474889b040a 0x24cc0e5c1cb0db9 0x145c1e68171039b 0x180c0b983e5013a)) (q (w 0xa140cc851700fe 0x7fc02384330186 0x1fe00680150192 0x18cc56482531b89) (w 0x11c064807f0187 0x244200ac00d002a 0x16746e4407f8de2 0xf3c4a0417187fa))) (q (q (w 0x1fc0fd8229033e 0x70c0894173879a 0x17dc231817302f2 0x11c01e84330bba) (w 0x34fc77c8237001a 0x5c4585819b013a 0x30c77c81ff0086 0x5ce04e800d008e)) (q (w 0x5fc0fd81cb0329 0x1b1439b83e506c6 0x7320cac3cd00fe 0x2a0c0ca837d07ca) (w 0x1fc0068047007a 0xf6a0cac751079a 0x27444f781fb033e 0x24ca0ccc3fd079a))))))) (q (q (q (q (q (q (w 0x26d409b80cb1b46 0xf40ca8d410332 0xf3403f82850086 0x27411b843303fe) (w 0x12c0b980470186 0x5415d86710bba 0x1c6a09bc00d0892 0x4dc3778e8708c6)) (q (w 0x30c04e85dd1df2 0x342248671008e 0x177422486710bf2 0x11c1428d9f012a) (w 0x31640894095801a 0x29403d846d08ce 0x17142e185bb02f2 0x109c76580a480f7))) (q (q (w 0x19b44b182230bfa 0x1b403d87510b5a 0x1b2c19982bf0602 0x384c1be873b0e6a) (w 0x2742ee82611452 0xf421980150892 0x11c06181ff0086 0x254301800d050a)) (q (w 0x25040d2894c80f7 0x4dc5e28c50826f 0x44c053817903f6 0xfdc42b83b505a2) (w 0x117423184670d26 0x19c415c83cd083e 0x16cc1df8a3282e7 0x7ec3fa89db0826)))) (q (q (q (w 0x1b740bc886d10d6 0x117c08980a7178a 0x1a4c09b85390aea 0x34fc1a6871b00fe) (w 0x5cc2fe8b991df2 0x17743a085ad0392 0xf42198015013a 0x7fc06183cd0086)) (q (w 0x15f4224807b0ce2 0xa1470987350e76 0x254301800d008e 0x24cc696833e826f) (w 0x1fc08987ad076a 0x5e40658e83083e 0x17142e185bb0336 0x1cd409b875102e2))) (q (q (w 0x2742ee8e130e76 0x10c01e8433002a 0x11c0ff80c3079a 0xaec04a8603050a) (w 0x34224807b0ce2 0x6dc03682de826f 0x5fc0be8113044e 0x5c60068047007a)) (q (w 0x5c41b186b10399 0x107c23384bf00fe 0x10cc04e85dd0be6 0x11c0ff80c3079a) (w 0x5c61f28671001a 0x43c1e681cd00fd 0x7fc0618433013a 0x8ca087c00d008e))))) (q (q (q (q (w 0x158c22f8173814e 0x3a0a0cac4dd01fa 0x89c11481b90652 0x5f469f81950226) (w 0xd8c2fe8b9902fe 0xff40b8810f0d96 0x1ec338813707ca 0x2742ee80c3012a)) (q (w 0x11c01e80150892 0x17da03dc00d0086 0xdec514867103aa 0x11c21982850bba) (w 0x25419b8398812b 0x263c0ba4095813a 0x287a061c4150336 0x8dc49389031b86))) (q (q (w 0x17741cc86310bf2 0x43e2328415013a 0x17e411b8ef90185 0x30e23281110bba) (w 0x26743a8829f0745 0x44e2d682350e66 0x4de0e58bcd032d 0x5c61e6807f0e82)) (q (w 0x44c0b88df5026d 0x1b1403682df076a 0xf6a089c3cd00fe 0x37cc38d898f0396) (w 0x180c2f98113014e 0x66c1e6807f0186 0xccc1f283fb1452 0xdec4e78b850d8a)))) (q (q (q (w 0x118c233810f1656 0x25420a845d08ca 0x10cc00a8449050a 0x340218047007a) (w 0xf603d809d0222 0x11e426e85710219 0x19c462540438d96 0xdf44c68a290732)) (q (w 0x27401e89230086 0x11c00a8449050a 0x27a00ac07b001a 0x94c599403d9246) (w 0xecc23283330bf2 0x37a431985dd013e 0x11c00a803d097e 0x3422482850866))) (q (q (w 0xa142188ca8802b 0x11b42338c4a807b 0x1ee1998a108087 0x1c1c171845113f1) (w 0x1e2463f8413081a 0x3a146d9875280ff 0x1bdc59940958cc2 0x18c422c409f8d82)) (q (w 0x43625486888187 0x2362087c22b1931 0x18cc05541118da6 0x44e02382ec8157) (w 0x2efa09bc74319a9 0x168468a41718b1e 0x65625c8bb282eb 0x35420cbc74b0bdd)))))) (q (q (q (w 0x169423f41998b32 0x6e639e85f0833f 0x327a0e5c5ab1071 0x10b463b41cd8012) (w 0x8ce2d28da883ab 0x1ef211ac6c105f9 0xc4402942618206 0x5760aa815c80a7)) (q (w 0xc320d3c051034d 0xbcc04b4285860e 0x244a168c0ad014a 0x2a8a171c8b901c2) (w 0x131a176c3c10986 0x318a179c4c5155e 0x2f9217ec7470dea 0xbbc30843079452))) (w 0x177c6c11612 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412530502476195242009),(8,1531270603892400133),(10,4868350302393597628638938247872644),(11,128450877253388956818538501),(19,990910679572848773),(22,77682782190751096734187673),(23,10847144912193109417993),(24,7932955736241568268441),(26,68010194893606652984156305),(27,125730867955240634914242567),(30,1040455772629557383),(33,1121523316177870989),(37,71335183677961896652873934),(41,3837107434709196111889),(43,1475820599486753849348),(53,92369178460297),(54,131953274978448),(59,13429734148748914237484),(61,860288146155643045),(63,7708107968795103873711117114507296),(64,623989487689483388551901184148),(65,9445872500154973249752),(70,67103020796430335752716433),(73,113260906021007),(74,9335137995816192155860),(76,76473081297118850762317849),(77,8523395679932774604932),(78,127008962437301),(79,1130531065322373289),(80,7932928714642998476932),(84,72845455256526777146785932),(85,1040457422299537541),(89,12987070831177568526368),(90,139104395993295),(92,27203708975695270909239300),(93,571997517233665424539738333316),(96,72846304058987637320040653),(97,136905171460325),(98,92915712581717),(99,117661972979867),(100,39881525677208352179670076945977196676),(105,111225787599531549271654441),(107,10330361346456203501573),(113,1753209),(116,86871082541081),(117,8523368657784918950023),(128,7969952822022145908869),(134,77380144799411771899355281),(135,8892344075504718160017),(136,100066162319390),(137,126458401448087),(141,11807303344999421444116),(146,10330568516987066195975),(148,11843318662559812943920),(149,7342659925882862485639),(150,77380144848943670346965168),(152,1121523314164293729),(155,136905372786904),(165,8191327264457945768071),(171,8783075671440416604968886089228296),(172,92914571714612),(174,10330933365181262250004),(178,619042563678369192688057835674),(180,57732997103667068974366868),(181,1121523864993964185),(183,1139536064345866327),(184,139103322202328),(185,4543774787472993519448473048547464),(186,1121516718168203417),(196,1139543211305771167),(198,138553901154425),(200,9224371956933029240979),(201,71939646596776408280129687),(202,1013430327178879111),(203,9335174029560744943764),(204,1121523315909484751),(207,1153040266292764879),(208,968375087236792479),(209,139104395952316),(210,16979255381),(211,257522056684467054420552785925),(212,1711436583582441549),(217,136904701436071),(220,1139547607271923893),(221,8560320698774472663204),(226,130856783405215),(229,7933032301282316247190),(230,68009641239055924328562821),(232,1008893187614048289),(234,70126220951342823417462991),(235,1878069770600489028),(238,119860794851527),(239,77379554463065167384281233),(243,8412688192243149996164),(244,557121078272726585324201902213),(246,1026939476591943827),(247,1121523864993734708),(255,75264155698206448295288967),(259,8523413684433733386406),(264,279807698175895012607363776544),(267,12987016787981905371153),(280,8117540287063797440669),(281,9445804941212290506950),(282,1130530513351966886),(285,53174799215596358576181502943336587289),(286,9445872500154771898583),(288,37783101313553311820128281),(290,1387164214124453908),(304,75264044945690459179786372),(305,564565040003244952883033219204),(307,125358352932996),(309,6715326495144419672197),(310,31131979875570177766735876),(312,31132127499066211769253910),(322,33853243727977340482306097),(326,4624854909797813294788254985568404),(327,10330424401798990340103),(328,12986944728737727643663),(335,1139537711398584407),(337,562996687229329433),(338,33853944789819433645621292),(346,8701401335782853755795872046882841),(347,2324550991755692310558),(350,8855139785649448198197),(353,75264229494182245739954328),(360,515045321926098099812703469702),(363,120410818732189),(365,117657945710616),(366,138554573168781),(369,9297969744653746610197),(370,86441664311034065799340054),(374,15385147554161062486037),(375,9261337509272361509036),(377,102762384430438871206576204),(380,77380107892408975294390422),(381,7047444454062500708488),(382,132506655138011),(383,131402243891334),(387,1153054010657661100),(391,224857711657009),(394,89464680084040120937947153),(397,6678482549341814923397),(399,1085469776657350801),(403,1044962122311327951),(405,139104932700348),(413,1072087508048020365558646218760),(416,37780887379976155371307016),(424,111225344864159682556985361),(431,1085495069048881318),(439,136353804386328),(440,8191322751510859112615),(459,1116994424628510761),(463,139104932954300),(464,1387177408263856153),(466,139103322169534),(467,130306960736462),(471,5050891988826462693983508990591108),(472,140752388055195),(473,72241656596151948914507926),(481,9482671416008819392678),(485,619041958920279965994392551591),(494,138551150149788),(495,123159664394295),(496,1130504673687732372),(497,3726679181193464061981),(499,222105577119788),(504,12819341489),(505,105015642783903),(507,139104060407996),(508,8523220018653901873302),(535,594274089346039146732810502280),(540,1121527164602982598),(541,563012082002665504),(543,70126220951332925597876358),(544,224306412503116),(550,126458199482454),(551,229253879308365),(554,8117535783463230546077),(569,13577312604388730724400),(570,27203819656174557982982159),(571,132506655170695),(585,6490611260739975555611008690282513),(589,871611341558262914637088686096),(591,1013428127954018461),(592,9335174022960856342696),(595,72845344589573134576918664),(599,92368641335345),(600,1035953266741813289),(606,118207768879236),(613,4219251281449836056367211893276805),(615,1126024165952250003),(617,8560329705974398378119),(618,1080995317645107374),(620,70126147164367078200475797),(621,257506036793989633953746829320),(628,1589822351347335190),(635,14966907031),(661,711654505246326809),(663,4612194975766842515488),(664,69823436044574056038678660),(665,120410953269398),(666,8818584123006198055090),(672,1121523316177797284),(678,12987016787980898795549),(682,21542936680),(684,1441220604396478512),(700,10330361346455935041543),(708,9187518980837935972488),(709,222105241526313),(715,8523409190179820527769),(717,623994323909329235072704127109),(745,139103053717710),(756,30829932964675598999150601),(757,1391669466240679972),(758,70126147164368727669645445),(762,1153060607123431581),(771,8523224525002509590663),(772,619042261483807790925434208406),(773,1153058409375260853),(782,126451958227045),(783,13134545706772720951337),(784,131956831363177),(787,131956697145449),(802,1117020816129425449),(807,309514329408777521576945041416),(808,118209782145156),(811,1878069770868924493),(812,14362787961),(814,1139543211305844895),(815,13429788191944442781740),(828,1139534965237276850),(841,1139528367697362984),(845,8560329682331811217561),(846,68916667739741308687400985),(854,1013431976379195590),(855,14967038156),(857,3579091739246187642912),(858,9445818464106941382829),(879,1585320401323089951),(886,1441214009675595793),(889,89469365773264254690205734),(898,309519165960709828213360525348),(901,9445872508401847091374),(902,828762948898046100),(903,69822255308820558566801540),(905,9445872498502954016926),(912,1121528813870391512),(938,3219781),(939,216055242866692),(940,1157562008733712484),(941,3449113),(942,846777897163571333),(943,213858904293420),(944,222652312633348),(945,224851335888900),(947,235299515310100),(949,139104194666711),(950,17249017952),(951,3547445),(952,7674552683927042113669),(953,4612231011161065390109),(954,616559429491307281518196629654),(955,3350793),(956,2400525),(957,3318029),(958,139104395632813),(960,1040432130579177619),(961,25389360799403214108672004),(963,4219251282054889266484086431613062),(964,14020966716625668907040),(967,2213825479221123923988),(968,136354475016279),(969,3514649),(970,3547417),(971,1080995317645164735),(972,3318043),(973,3514653),(974,3547421),(975,3383583),(976,3547423),(977,3252517),(979,3350821),(980,4464580457792821952520),(981,3252519),(984,7932955736241568268447),(986,1121523864859762841),(987,31435797822528365793714184),(988,3547433),(989,1441220604194979871),(991,2287612455515962130452),(992,222657145061452),(993,222105241501740),(994,224854020571180),(995,130857119236286),(997,972895731307806868),(998,1441220603456757785),(1001,1139543211775549621),(1004,99516339626118),(1005,14967037982),(1006,999917329072046230),(1007,228702579818544),(1008,9335174029560946065580),(1009,1884215),(1010,1837521980522930254),(1011,1121528813937418453),(1012,139104396026044),(1018,3547457),(1019,119996218156261733401092121),(1021,139104932839614),(1022,33853944789819434383802372),(1023,3318097),(1025,175925014814737),(1026,1387164214124421140),(1027,217709342736460),(1028,1387164214594281513),(1029,15101321420),(1031,8523395679932774531204),(1033,125352446599209),(1034,68915560935102388437680265),(1035,8043753310768959438996),(1036,140754468847806),(1037,563009333223923780),(1039,1153058409308151977),(1041,8449568153646822473861),(1042,1121528813870366817),(1043,1878056573977665577),(1044,15385147569556574478372),(1045,2213857015963857444884),(1046,100615582834820),(1047,77380144799411770892746909),(1049,968375087236817055),(1051,1121523865061089433),(1054,3416421),(1055,3449189),(1056,1787975784867209222),(1059,4612194980714644938793),(1061,12986944721041146249247),(1063,3481969),(1064,140754468700333),(1065,139104395894989),(1067,626473226191728011716364329117),(1068,1819487788119498793),(1069,1139547609352306841),(1072,10330559516384881221654),(1074,1153054010657570975),(1075,77380144799408473029337248),(1079,12987070831176628936736),(1080,828762948696899734),(1081,139104932970718),(1082,8486515704233505497222),(1083,544992733677715488),(1088,126457864577158),(1090,85771571437601),(1096,563009331210453024),(1106,9150666055327424430270),(1131,1139543209560957085),(1143,123709488275606),(1147,1121523316178034904),(1150,136350045757470),(1151,77379554490087315038904480),(1152,68725181423645),(1154,9445746397715198877729),(1155,4612194985665198784553),(1157,8412526031313100775445),(1158,12819202207),(1169,1031444175731146949),(1199,14906410425564644417568),(1207,1441184869798633501),(1208,4464580493529433210905),(1209,11843025890646184722440),(1210,2892057),(1211,828761848849604741),(1212,855785096552554646),(1213,6936804533563372576901),(1214,6383316631413488566420),(1215,563009333223923732),(1216,12618009843414641926169),(1217,1387155418501259289),(1218,972895731106570438),(1219,3383639),(1220,126458199195703),(1221,3416445),(1222,7342632904285098229892),(1224,3579091735397427052573),(1225,131401304367238),(1226,1071984270166614182),(1227,140753462083795),(1228,9445872498503289585822),(1229,77379554476576516559511712),(1231,117108525670534),(1232,1711436585461653564),(1233,9445858997602965242062),(1234,140754468831452),(1235,972895731106177177),(1236,99516071190662),(1237,56826191963905616159858828),(1238,1121523316177084485),(1239,968374537145335967),(1241,169328347684889),(1243,139104932954332),(1244,1121523864993980569),(1245,119305065365528),(1246,136903761535072),(1247,119305065463832),(1248,3121473),(1249,3505286745255513260062),(1250,1121523313090568342),(1251,9335174030110769184956),(1252,139104932921560),(1253,75264155684703895750516887),(1255,828762947891486870),(1257,828762948696793238),(1258,3416405),(1259,999917329071923353),(1260,8560329705973257527465),(1261,3514721),(1262,7859141737249454276765),(1263,508960090515554321),(1264,279256165802868768),(1265,1391646373744869408),(1266,3449173),(1267,1153060609606656188),(1268,131956697014313),(1270,37782916828106975731023932),(1272,6936804533563708219540),(1273,500954135271504611083693451522241779335200),(1275,65288783368158364619120776),(1276,3320765255823988736044),(1277,9224457526423246528684),(1278,846777897163399315),(1280,7047480494406002516116),(1281,990910129817165977),(1282,83572547723273),(1283,1085491219885859022),(1284,175934678630432),(1285,8302034750497363517593),(1286,1139528917520195737),(1287,121510330744989),(1288,105015844151461),(1289,3416373),(1290,9445872508950931939516),(1291,9445872508949925126301),(1292,13577312604388730871825),(1293,9445872513899338244253),(1294,8412129675510074908692),(1296,119307280253014),(1297,8781695141206178586793),(1298,1139511323186667673),(1299,1008875041712414745),(1300,12819292332),(1301,3726512548007251353632),(1302,3514709),(1303,139104932921528),(1304,1139547610493132969),(1306,1153060607592603709),(1308,1139534415481462938),(1309,77380587521269540660576461),(1312,37782326334100295773241352),(1313,1135045107491635356),(1314,77379554463061318557016224),(1315,2324487928715115945988),(1316,1441205211099373585),(1317,824258248953725061),(1318,562996686692261908),(1319,9445818464106941358256),(1320,563003283292266521),(1321,100617461948569),(1322,136905372795096),(1323,68725651185700),(1324,4612100382582011887636),(1325,117107988676660),(1326,1139532216055480524),(1327,34155880916661280966967316),(1328,186926976696405),(1329,130307430326404),(1330,176475643224084),(1331,120411020517574),(1332,113260906135695),(1333,6715317487940734992405),(1334,208915598770229),(1336,29318738738110273448755220),(1337,1531292598487195673),(1338,932341340871843994),(1339,1153058408905744568),(1340,563000535117430816),(1341,1004420928631373854),(1343,77380587633869427754893521),(1344,1017933926738911410),(1346,9187478466036428349572),(1347,86871619936289),(1348,201766424133708),(1349,67103315912816914783772817),(1350,140754468847838),(1351,76171551124778208997392574),(1352,8449437548707872874653),(1353,76171182117838041390874820),(1354,9187528014429228294327),(1355,139100905971886),(1356,3449129),(1357,10330415394599735599109),(1359,1824004580007124998),(1360,1441185968370737169),(1362,1121527164670107874),(1363,1121528813467402409),(1365,623994323909329235074650570885),(1368,828762948898160788),(1369,14020088499304699371552),(1370,99517816225964),(1371,1121523315305160857),(1372,139100905914525),(1373,1085491219684073617),(1374,131407076188294),(1375,6789226077373397647508),(1376,11806353090425982885913),(1377,1126024165750956215),(1378,89464348029142593159110694),(1379,89464680070535919931039782),(1382,77380439947315850935247001),(1383,37782916796576829731733536),(1384,209463139803204),(1385,1121514519011033236),(1386,1044962122512515238),(1387,53199193175658590463164552),(1388,1950127363832848409),(1389,1121523316177813670),(1390,563003285439946777),(1391,1121517267924459668),(1392,169333179719700),(1393,563000536660877337),(1394,963857191877664901),(1395,123709890928846),(1396,981886983952621719),(1397,66497856833787026402869393),(1398,279256165802835988),(1399,4612122919271846379549),(1400,1153058408234418329),(1401,56825896815999337094086801),(1402,131407143190700),(1403,8523409190731657134287),(1404,4464580493531446640672),(1406,1013430327178879174),(1408,4612172460517015027737),(1409,74960337607122626161082516),(1410,79167588868105),(1411,1153058958661370015),(1412,16845750444),(1414,855784545655636115),(1415,810733700538114069),(1416,1535796199658586172),(1417,209463139803156),(1418,562996686692261913),(1419,218254266122244),(1420,68725651185684),(1421,828762947891486873),(1422,8412679136658873753686),(1423,8412562077158187901096),(1424,208923115102300),(1425,549700692219197856098387468438),(1426,131956697178221),(1427,136904298897592),(1428,1135030266232430748),(1430,846777897297813668),(1431,940890047122979238019804659749),(1432,62870636653085369849487502),(1434,77380144799408472895103136),(1436,1121496924677243028),(1437,217707194990636),(1438,229254349103124),(1439,3579091739247865233428),(1440,8560320698775009263749),(1441,141303955292272),(1442,127004800630824),(1443,103915996954781),(1444,1139547610023395481),(1446,11275214897),(1447,7969822193993922060423),(1448,136904298922168),(1449,1121520016770392245),(1451,1085497268072390820),(1452,10920981453922841731110),(1453,77379554476576516559077533),(1454,62870636590033324993511560),(1455,85772108210197),(1456,569509848836932697064733999257),(1457,2213847997219260776468),(1458,828761849185280148),(1459,71333560125763489279221905),(1460,79172421296209),(1461,7969822190145161576581),(1462,1121499673590669476),(1463,436878302859436054),(1464,9445858993754137485446),(1465,1121500773102297238),(1466,9335097462319832473764),(1468,117659018911784),(1469,1044962122310688903),(1470,12987070831177568067609),(1471,139104396026081),(1472,1753143),(1473,563000534983114784),(1474,1121523316177961144),(1475,860291444757594268),(1476,130856582103199),(1477,1585389679212765216),(1478,108312969494662),(1479,169335864131637),(1480,9334881263145278742681),(1481,8523251547150365376687),(1482,29319919505397767626555414),(1483,5132024103121443089840328007811204),(1485,846777897163235461),(1486,126451958226985),(1487,136904298635417),(1488,614090803816416130059610931383),(1489,68010010282024888819695752),(1490,6198808617041080418325),(1491,11806479219254102499369),(1492,77380440005869244704604257),(1493,1022420481855627428),(1494,968391031027835033),(1495,105015575683230),(1496,1013428677844189334),(1498,8523224525002509566087),(1500,1135011021691650204),(1502,1076461478293684399),(1504,828762948898250902),(1505,1013428677844287638),(1506,131951059410985),(1507,4612194980714644840480),(1508,828762948898226326),(1509,1080961229026295973),(1511,65288783485265699161669767),(1512,954848893111279751),(1513,1121500773102297223),(1514,824258248953766023),(1515,42540427879315699914566099890743976085),(1516,1491047),(1517,9187491979584290939037),(1518,1013431426824708302),(1519,309519165702405850142901403680),(1520,544992733677617184),(1521,1135007172124975158),(1522,1153054010657718444),(1523,1135033560404377661),(1524,16912711741),(1525,131949516365865),(1527,1711436585461653557),(1529,125355601207437),(1530,1085491220020134095),(1531,12215107647),(1532,42540427933789595742189732397735125202),(1533,37783101313557160110825497),(1534,8597155632980245651604),(1535,37783101295547712826540085),(1536,4624934140076169162931527503552660),(1537,8191327264458147291289),(1538,576945348160505232766885339284),(1539,116556621946973),(1540,65288783476248604302254213),(1541,65288783381671362860032133),(1542,65289927187904617560219783),(1543,1153058408234655928),(1544,140754468716734),(1545,14646899455855209553924),(1546,1837530776884428881),(1547,1441184868859109393),(1548,12986944727639021322271),(1549,67103463518288104782012566),(1550,8117540287063797440645),(1551,815247201609703581),(1552,5192913425218759468370258703138990),(1553,1441214007192395808),(1554,968373436358566035),(1555,11400574282943886073892),(1556,69521204589670402033369222),(1557,1035946675980648595),(1558,37480722248671019093557292),(1559,279807698175895011507852148768),(1560,7969822190145161560199),(1561,1153058409979633848),(1562,86321931657350),(1563,37783101291044111051563044),(1564,9187550532977523703905),(1565,990910129817288852),(1566,1531277205727518788),(1567,1153060607257723039),(1568,12986944727088862855199),(1569,1153058408301519001),(1570,10330559504839942021139),(1571,122609976590540),(1572,136905372770488),(1573,1121526065091354820),(1574,1607818055877165076),(1575,1387164214124249093),(1576,544992733543399456),(1577,12987016787981905797152),(1578,52896666541324006669254792),(1579,972895731307823254),(1581,9187519006128649724039),(1582,12987070831176964505632),(1583,69520245219352135872135336),(1584,1121527164602982497),(1586,1153058409308528824),(1587,9445732866023918813356),(1588,139104395911375),(1589,10330559509787811454981),(1590,8486502193434690511054),(1591,1004420926617862174),(1592,139104395968702),(1593,1603372184301797477),(1594,89469365773264254690205732),(1596,8449437547608159789189),(1597,7969961830873688367239),(1598,13134590746619634556964),(1599,208915598639163),(1600,1531276106215890964),(1601,1135012121739755550),(1602,1153060607257665695),(1603,1135029716073283614),(1604,1126026915805282482),(1605,8892375605650248040624),(1606,77380587534780337327210526),(1607,563012082606710825),(1608,990910679573217413),(1609,139104932790456),(1610,12986944727638283100185),(1611,1261061223655587860),(1613,1153058959735447774),(1614,118211795476633),(1616,1153052361591742654),(1617,1153054010859184318),(1618,169330495365149),(1621,1153052361591603359),(1622,139103321890973),(1623,238048294379540),(1624,8412530502474114867225),(1625,139104932823228),(1626,139104932823101),(1627,1884342),(1628,1076479072627450006),(1629,1040455772629491847),(1630,972895731106570390),(1631,1121518367436087446),(1632,9187325324955051303060),(1633,9335174015816044224660),(1634,972894631594926228),(1635,70126220951332925597876375),(1636,237502900961340),(1637,1040450275608510671),(1638,1121514519011123350),(1639,77380439947316950446899353),(1640,14611262484649955557407),(1641,136904768757976),(1642,1153058409979633880),(1643,2924865),(1644,1153058409308528856),(1645,999917878962176135),(1646,1080994217999245484),(1647,1121518367436087431),(1648,1121528813937500375),(1649,136904768757975),(1650,972895731106242695),(1651,6936696433976968110220),(1652,1153054010657857726),(1653,1130525566757953671),(1654,77380587521266241387331744),(1655,9445746396616225120464),(1656,990910679572709523),(1657,77380144857966262831538351),(1659,1013430877135978650),(1660,4624924244112600478662396315099268),(1661,1153058408301502617),(1662,68010268680583500598075549),(1663,1135039063399170237),(1664,999919528296767623),(1665,1121523315305283753),(1666,13577312605488242360361),(1667,1711436585126035509),(1668,15680241429891399680048),(1669,76471273520681237493497884),(1670,1441205211233746973),(1671,9445818460806795878576),(1673,69521425955105635693084806),(1675,120411020517526),(1676,828762948898177174),(1677,70126147096801536703266948),(1678,995397782834733202),(1679,9482630857770965188758),(1680,126454038454296),(1681,139104396026076),(1682,75264524615086170844102863),(1683,1139547611097530552),(1684,136905372795064),(1685,136905372786872),(1687,126457663250599),(1688,1121518917258830008),(1689,990910679572979859),(1691,77682044239922806981468310),(1692,7859141737249454194841),(1693,1139547611097522360),(1694,3763419542005146181638),(1696,824256599485046934),(1697,138553901154391),(1699,11806479210458009477145),(1700,34156250045217882449068076),(1701,8892145892378008592529),(1702,8301958157414907936913),(1703,131956831232041),(1705,1153058409375604949),(1706,1040457421293019305),(1707,9187437916045448609949),(1708,86871083065377),(1709,981889732597473426),(1710,8523251546600273862791),(1711,9445804949459097403558),(1712,140754468716764),(1713,70126147164364328347664516),(1715,619042563678369192688057835670),(1716,136904298913976),(1717,6789217066326187810969),(1718,1013428126947401881),(1719,70124486754712069675851909),(1720,1441185969176043549),(1721,4464580457792821968916),(1723,950360688592978068),(1725,9335097462319832539309),(1726,139104396042430),(1727,7464798320405253631385951831597073),(1728,75263639126314292996374696),(1729,1121523315238051993),(1730,136904768757944),(1731,1044961022799544429),(1732,1531292599292960788),(1733,139103724904655),(1734,591805464999363113123472277638),(1735,8560329705974331129990),(1736,136905372786914),(1737,1121523865061089449),(1738,12987016787981436035104),(1739,1139547610023387289),(1740,77380144857964063808282807),(1741,70126147164364877029589126),(1742,102767882208768708227858517),(1743,1044962122512392367),(1744,9445872508950931800237),(1746,9187514498681872752846),(1747,89464348038143194538647559),(1749,1153058409375260841),(1750,1031424932129742981),(1751,279807698323486957053413761044),(1754,1040432131384615062),(1755,5756068766865921843224),(1756,1121518367436087494),(1757,136354877866071),(1758,16644882519),(1759,1139534415615705294),(1760,139103322218702),(1763,1139547610023633080),(1765,6896328780477671077391603794493444),(1766,65289927187903518518485139),(1767,1044962120431952038),(1768,1157556511042060466),(1769,16644751542),(1770,999917878961823879),(1771,123709689569425),(1772,139103321907359),(1773,1022438075987951764),(1774,8265145769249180598430),(1775,1121522215793647785),(1776,1121515609998917656),(1777,71939646596753318401589398),(1778,9445872513899808006341),(1779,3136225748696426610713),(1781,75566055071195379098886291),(1782,1139532215585702045),(1783,139103053660317),(1784,999917878961954963),(1785,1080967826297438376),(1787,7822122094977765023765),(1788,954848886466486293),(1789,824258249356419222),(1790,1040457422433755271),(1791,103915929854108),(1792,846777347407683748),(1793,968375087236694163),(1794,29319956398883712532529156),(1795,6235508460303348850773),(1796,1126030763625996460),(1797,12987070831177568526367),(1798,8117526774614708363397),(1799,132506655170726),(1800,7932928714643804045465),(1801,1130507972356915350),(1802,37783101318059662709833774),(1803,68916630855267512113897604),(1804,9187491977934352736390),(1805,67103352950426848959185046),(1806,1040435979809628329),(1807,224854221955118),(1808,6490680587498127771642425996730393),(1809,1441205211233648665),(1810,1711436585126027349),(1811,111225344864159680141066285),(1812,544997681345667104),(1813,68916889258320926755881092),(1814,85772108308513),(1815,126457663250575),(1816,15089828488003660734473),(1817,84116263829534),(1818,1153058409173934249),(1819,9445813956108596502734),(1820,13577312604388730732585),(1821,1441214007326769193),(1823,123323420671532149682978848),(1824,1044961022799651021),(1825,855784546662424726),(1826,175934678728736),(1827,544992733677715504),(1828,65289853400911829846261893),(1829,111225344837124888237309997),(1830,1441205211233591313),(1831,8449599695888791535749),(1833,569520426900938313425690534038),(1834,53803323994527478711566364),(1835,1085494518890291359),(1837,49183728011373275545993400808215035908),(1838,139103320850462),(1839,8264573720276410548248),(1840,824258249155092630),(1841,72544109497576526230200526),(1842,4462585730052859261148631011664020),(1843,3023169),(1844,49187358565167906820731697376048496644),(1846,824258248752439446),(1847,1387137825308483604),(1849,126454038192152),(1850,137452846440607),(1851,217707530518559),(1853,1035923583082487951),(1854,1031424932129742996),(1855,75566055012632637669105814),(1856,27203708975711765798494254),(1858,1085497268072390852),(1859,626467786025566774630070681732),(1860,6678424000340991131676),(1861,65287897906426778783719557),(1862,1121518367771648213),(1863,1085494517078237350),(1864,136904701681871),(1865,4624924235346818366299457526612116),(1866,222105442885678),(1867,8264952076524132671509),(1868,702640708921819161),(1869,810733705034899477),(1870,8412399899736201928725),(1871,1040457421158785193),(1872,684626310412361752),(1873,140754468593854),(1874,9445872513898734149815),(1875,27203708975712865310048287),(1876,1031427681043259561),(1877,1153058958460182727),(1878,139104395968732),(1879,15436529751),(1881,9445872513898734067886),(1882,6678405983748827086872),(1883,9224444012877531635902),(1884,14966947999),(1885,1139547611097522392),(1886,1884247),(1888,1139543212447031479),(1891,77380144799411771899764896),(1894,123709890871453),(1896,1121522215793655977),(1897,467996952189886081485147242632),(1898,126459139006569),(1899,8264843990133075779605),(1900,623994323909329235074583462020),(1902,1139542110183596189),(1903,68725181227028),(1904,8301958157964865118341),(1905,633901772937351095292698001564),(1906,136905372786917),(1907,2031703),(1908,1008892084880678937),(1909,8855450553817697746972),(1910,8818399452329718177942),(1911,6715317473097328017428),(1912,122610379243724),(1913,136904835407974),(1914,126458870366295),(1917,81917106159640),(1920,1878056573507805204),(1921,1787946096174227460),(1922,213859239821343),(1923,9445872503451293245597),(1924,71939646596761015520010423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177474f82571ac5 0xca615c8bb8861b 0x1a219bc5230e05 0x32034c0090016) (w 0x2e7c481434d827e 0xe8e2ca8cda86c7 0x338207ac0f519e1 0xe3468143cd8c76)) (q (w 0x110c6758d12879f 0x53c1be43db8d86 0x168c10e8c1a884f 0x1166369892488a3) (w 0x1762230ccfb1205 0x117c2ec4467833e 0x156c29b446d8baa 0x1ca41bb4479831e))) (q (q (w 0x1bd40c7816488fb 0x1d0c3428ba882cb 0x1bd42d1873688ff 0x13161c186ea8917) (w 0x2e1413086cb04c5 0x3fc077898c84c3 0x161c3e04263865a 0x4d425d8bc2899b)) (q (w 0x8dc38244d78a16 0x19341aa8357076a 0x145e04e89488a23 0x14760ad8e3102c1) (w 0x1104291cc1510dd 0x150e71f85830afe 0x33422bfc21918b9 0x335c61145838fee)))) (q (q (q (w 0x16b621084e48b43 0x131a2ddcbbd18bd 0xc9418f45bf953e 0x4dc21b8a66863f) (w 0x1b845b84325888e 0x12cc54281e68b87 0x110c22385768b8b 0x173e31d8a548b9b)) (q (w 0x13a62c284e90dbd 0x35522f7c9cb1389 0x38922f8c9c509e6 0x17ce42684410cb6) (w 0x201a054c0790151 0x164c50545fd8fee 0x8045044677885a 0x13d41be4687874a))) (q (q (w 0x1a5e2a78c948d13 0x1ac615f8b091585 0x1b7e280860d0e75 0x16da378c0f91d15) (w 0x198c35c407f80fe 0x1c162238e368d73 0x25e2243c4871c5d 0x145a391cdad105a)) (q (w 0x145e4a68dd30d9e 0x2522397c5991d8d 0x140c4cd47539afa 0x1da637a87368ecb) (w 0x13665d584d906b5 0x28ea3d6c5491285 0xe0438647bd8e9a 0x1fe636c89468fab))))) (q (q (q (q (w 0x3aa406c5630b59 0xf84481482d827e 0xcb41c08d389073 0x11e62c88478909b) (w 0x1ff21ddc3bb067d 0x38122c8c5e508ae 0x165418340cd819a 0x19ee234867a8bcb)) (q (w 0x1ff64818b0f1bed 0x231a226c6d10899 0xe41bd486f8da2 0x1b444a4488b8076) (w 0x151c2a788c4917f 0x2426368894491db 0x2f8c4608a6b1499 0x244615a87f2921f))) (q (q (w 0x270453649139846 0x18c418645598ab2 0x24e656e88a6861b 0x260a094c1290825) (w 0x133c49b4943876e 0x134c49449379be2 0x312a4b1c6310bba 0x17b4555842508d2)) (q (w 0x249c2f6c6310bba 0x24dc4b1800d131f 0x177461c871f0e4a 0x2b747728cd90c62) (w 0x263a49bc09d1206 0x2744818add1dca 0x266e56e8926931f 0x230a4cec09d1206)))) (q (q (q (w 0x26041d088db05ae 0x1fac3f689871426 0x23c41e082191846 0x10ac00a87eb9262) (w 0x2674267800d18b6 0x240c6ef8937131e 0x177461c871f013a 0x3b9466c8e910c62)) (q (w 0x18c441b88a9126a 0x1b6c26089ba926f 0x7fc28c4981926e 0x24dc2d78c5b1302) (w 0x3194393837683ff 0x177461c83890266 0xeba4c0c3350c62 0xebe26786f51d22))) (q (q (w 0x7fc00689810a32 0x24dc2ee85af013a 0xeba0ffc5dd0bde 0x24d21d7c09d0bba) (w 0x258c21580c90fd6 0xebc0068c5b0862 0x17bc0ff81550a32 0x17742d7809d1206)) (q (w 0x1402064c9371dca 0x1b341d9872b0262 0x194400683350976 0x177461c80c909a6) (w 0x1b8c39b40c98c62 0x13b4275837703ff 0x1ac45848a290d96 0xebe31885dd1b3e)))))) (q (q (q (q (q (w 0x24da1d9cb011269 0x108c6258671075e 0xecc45444eb8192 0x150412c864b095e) (w 0x12fc289809d1206 0x108c62586710d62 0x110c21a86130502 0x11142ee8631000e)) (q (w 0x24dc064800909d6 0x2f144b98a488767 0x23ec44c83c1140a 0x96411b83b312d6) (w 0x9a404e89030a82 0x19c435884bf0a26 0x184c14084231896 0x18c40038443086a))) (q (q (w 0x13ac2228ee50bba 0xece49b80c90012 0x7840f281ff13a5 0xecc05680a714d2) (w 0x2c245148bcb0d96 0x10d430982810d62 0x19c412c801b09d6 0x108c7318c4b0a82)) (q (w 0x18c42ee84430086 0x1c49b8ee50b5e 0x2b4468340ad8192 0x192c49a89270a8e) (w 0x2aac20a8b8d0bf2 0x27448180ad1526 0x2477286310bba 0x17ba056c0c9000e)))) (q (q (q (w 0x3262ee8ddf0be2 0x2dd433782d5073d 0x177449489c9075e 0x274056829f0c62) (w 0xe2451741e1922a 0x2454056863103c2 0x78614f8928815b 0x2e3419a84bb1911)) (q (w 0x79631885dd09a6 0x8f20ffca051689 0x1a2211ec74b0a12 0x28a40d982818d96) (w 0x18c42ee8d9f0d62 0x6ce625854105b2 0x2e14392836d09fd 0x183c30983af19b2))) (q (q (w 0xb640d985dd0c62 0x37420d9cc4b0a82 0xd9c1b68adb09ea 0xb562ee8cd9170a) (w 0x64a16cc5091255 0x177416c8b8505aa 0x108c22441938c62 0x17e438f81e485ab)) (q (w 0x79666c86310bba 0x7942328d170891 0x64c06182d91972 0x30e48a80ad0366) (w 0x64e48187fd0681 0x38620d9c76d19b1 0x111400a41e5890a 0x79400580071db2))))) (q (q (q (q (w 0x18c42ee8aa51d22 0x163c3b440158a1e 0x240c151892683cb 0x19c42fb8415137e) (w 0x143c36d87371612 0x36dc49342a38e8a 0x3a40ff81928683 0x11942fc82370682)) (q (w 0x2f468d80a50382 0x31c25f800900d2 0x17042ce86cd012e 0xa8c2de85b90e56) (w 0xda40f284490086 0x543098c5b06ca 0x24ac2878d850e8a 0x17747488aa51b3e))) (q (q (w 0x24d406181b30c62 0x245404e8903015a 0x5605681b3137a 0x1ed449381a51289) (w 0x6cc00a81e10a2a 0x2b404e86310186 0x14a46444015922a 0x3b9400a40438df2)) (q (w 0x17ba00ac9150192 0x1a636489d909e6 0xe1c69b872706ea 0x18e46d58d9304fa) (w 0xdd4034837a814b 0x18e46c9827d070e 0xaac190806480d3 0x9f41c386390b12)))) (q (q (q (w 0x24d41e08a40815b 0x13a446d40bd915e 0x7ec02680bd1252 0x2b4167897d055e) (w 0x146427185391652 0xe1c00684290f02 0x10ac31c8d9304fa 0x1a6a056c4350886)) (q (w 0x240a05ecae504a2 0x3405b8b65015a 0xfd41fe8ae9017a 0x111c7048a2f1b0a) (w 0x1b043638115086a 0x265427b804709e6 0x29451186111bc6 0xe1c13e8d9300d2))) (q (q (w 0x373a034c639002a 0x1a448a40a584f2 0x1a3c216823280d3 0xe4a05ec449015b) (w 0x2d4c48a40c38672 0x32664788f0818f 0x31e03480c71206 0xcb407f80ef0e1d)) (q (w 0x6ce5a989028327 0x31c458838916a1 0x1b6c4df8915002a 0x32449640c78b5e) (w 0xbea064c069002a 0x1fbc54c8c750456 0x2d1c5c983e51c76 0x205411b8bf3076a))))))) (q (q (q (q (q (q (w 0x27a41968b3906aa 0xbec0ae41c18706 0x32c0db81bd168e 0x31d411580a282bb) (w 0x2c7c11b8bf31422 0x2a643ad815d165a 0x27a40aa8e3b0fde 0x28c074415d87ca)) (q (w 0x2fcc50887bf03f6 0x5741da8b2d163e 0xf9406583830626 0x45401c87d917a6) (w 0x1f645da8149007e 0xe0c19688f10382 0x245400a80c91206 0xfe063815500d2))) (q (q (w 0x230a064c50f16a5 0x57659289270482 0xfc06380150192 0x32603488f1122a) (w 0x6de1e480d9195d 0x6de0db887f17dd 0x1f320dec8f9117a 0x3641e4831314ca)) (q (w 0x323c46540d99206 0x6f448180d90383 0xfc0638069002a 0x1b9201fc0c91206) (w 0x231a063c509152a 0x24a2064c8c5034a 0x54250829f018e 0x1d2c48a8d9700d2)))) (q (q (q (w 0xfe498803f126a 0x20c2063c3fb1725 0x16141e08e0b104e 0x6f6328853081b3) (w 0x2ea20ffc3c1104d 0x323c49642339e12 0x240c0f08241926a 0x24541c183891262)) (q (w 0x9e603488f1002a 0x36ba14fc51d0a85 0x17a414e42a38c96 0x1ecc611841116b2) (w 0xc4c314823f0fda 0x24541c488a8859f 0xb3e78082ce85f7 0x11242d2868f0e65))) (q (q (w 0x3c1c19587190ac2 0x9e448a873d0dde 0xefc2a489128683 0x864167893b1196) (w 0x1a400a860111e2 0xd043fe89031262 0xbee48a838305f6 0x324426e8a631349)) (q (w 0x12cc39e8ccb0ba6 0x9e400a82fb0a0a 0x9e412088f084f3 0x245449883831206) (w 0x23c213cc01500d2 0x11f457842fb80d2 0x4c427e84ff0d96 0x22a413c89150eea))))) (q (q (q (q (w 0x4c428688a88263 0x4c40a088a88263 0x144814131922a 0x324c27382410683) (w 0x240c07082ce86cb 0x24c2167c0050432 0x5413c813106ca 0x1804167436585f6)) (q (w 0x5409884e71262 0x249c00a892d05f6 0x249a098c3650a0a 0x24a412081a502de) (w 0xb3e02e800c8483 0x1a449881310481 0x90603488f1002a 0xd5417dc0cb12fd))) (q (q (w 0x31cc59c4365865a 0x279441f8d890196 0xd941da870710f2 0x24b42a386290c9a) (w 0x153c5fd4365926a 0xda632683679186 0x1cea1cfc92d1152 0xdd45948ddd0c0a)) (q (w 0x1ed40b483e1004e 0x40c70b8a530a26 0x249c4ee839f109a 0x12841b2832d018e) (w 0x240c250893511e2 0x5413c81310482 0x24c401f891500d2 0x1a401f892a80d3)))) (q (q (q (w 0x1a668e81be807f 0x1ccc39a85bd1b31 0x4dc6c886850d82 0xfc495874f0c6a) (w 0xa845274131922a 0x207c48a41698c2a 0x9e676089348483 0xa8648a803f0c6a)) (q (w 0x266a1b2c1e11269 0x335409889290a0a 0x245430589030542 0xe24454803f0c6a) (w 0xe7e01f89151866 0xfc31a83fd08fd 0x22841d7c9150262 0x228c45889bb01b2))) (q (q (w 0x240c09880150db6 0x335412086350c16 0x245401f8c330712 0x236a00ac39f0542) (w 0x123c5ca40d9875e 0x28a411986b50856 0x245431a868508fe 0x4842c2803f1866)) (q (w 0x5406c8203073e 0x283c64840158262 0x48656e834081b3 0x5601f87430029) (w 0xc4c069403f8db2 0x4c60d489f881a7 0x6a6259850509b9 0x150420f8cff09b1)))))) (q (q (q (q (q (w 0x79a119c5dd0bf2 0x283c2d6424181b2 0x166c18642a18892 0x22b2186c6390bba) (w 0x16a404d439f807e 0xebe01f89448137 0xece36d803f1441 0x22a21cfc39f156e)) (q (w 0xea43fd43e182d6 0x11221d4c59f0cf2 0x31a4277859f02d2 0xe7c6c188a882d3) (w 0x33645eb8392873f 0x1d2c2b281971b8e 0x143c390801506ba 0x1ce433e89068847))) (q (q (w 0x145447f8cce888b 0x11fe3478ca088fb 0x24d40d2816f11b9 0x235447388df191e) (w 0x12862ca859d11c6 0x238c46a844511cd 0x89423e8448888b 0x1fec49a83c1088a)) (q (w 0xfb467d89030942 0x79409b8cd908fe 0xf9400a85150e8a 0x1c378899283cb) (w 0x89609d809b03ee 0x22a41cf81e51255 0xefc4f1880883cb 0x3fc749444583fa)))) (q (q (q (w 0x33b223ec6cb101e 0x12fe1da83bf1dd6 0x7ec1168bc50811 0x24ec65288ca8813) (w 0x32422287f889b3 0x65c25084af0d26 0x176c566822d02da 0x36fc6b08a7f0b2a)) (q (w 0x118466c8ebb1692 0x1bbc6c580150e96 0x10220b6c51502e2 0x29fc50985db0fda) (w 0x8fc2b484bf067a 0x5b447d895d0892 0x11846c586ef02e2 0x14543a58ebb19b2))) (q (q (w 0x1a3c23d8d5e82db 0x145409b893082e3 0x203a0cbc8a91256 0x3b7c467422d869a) (w 0x3b345d288f2869b 0x16540ef85d515ce 0x1dbc36c833f11ea 0x224443f84af03f6)) (q (w 0x19341e089a10ab2 0x33ec4818cd911f2 0x77e00a85150e8a 0x3a342ea822909b1) (w 0x14e436c89470b2a 0x1fb4509898b0e06 0xf040ef8ba7108e 0x1d1466c8cfb1206))))) (q (q (q (q (w 0x540b68935032e 0x24ac28a839f03ca 0x20b4006416d9152 0x12cc56f8c9101e2) (w 0x12ac0b9818081e3 0x37cc0038021012e 0x332c12081010652 0x30141308c9d08c6)) (q (w 0xe7c07884b30206 0x5ac5c2816d0b5e 0x8b409a880e812f 0x10b42d38db88203) (w 0x1a4455a8dd082e7 0x6ee0dd8540832f 0x541ae8d8d1549 0x796660890283bf))) (q (q (w 0x1fb42fc8a13171d 0x2da435184130c96 0xfc4944229895e 0x262c5978828845b) (w 0x32120c5470c9a 0x373407d8c091862 0x132a130c50d071e 0x1c947318101000e)) (q (w 0x318466c8e910d22 0x323c47185dd0c62 0x356428682611206 0x228447388d51176) (w 0x7ec11685af073e 0x26a204c16d0426 0x702222c22d0a1a 0x22f401280230a82)))) (q (q (q (w 0xe7c02e86f102f2 0x14340b6821303f6 0x6c2a04025845a 0x3e444b8179003a) (w 0x944448885191e 0xe7c286813b088a 0x5b410d81fb045a 0x26a012c9031152)) (q (w 0x143409d838f16d6 0x7ec11680251152 0x4ec378809a804b 0x22d446788990a1a) (w 0x84c10d8409004a 0x96116816d03f6 0x2e144d385a908f9 0x4ec286839f071e))) (q (q (w 0x242c49d41c1845a 0x23b41f28aed17be 0x88c10e873b095e 0xe7c3758b6b0c06) (w 0x327448183c102da 0x16a427f89a70d86 0x1026116813b0a1a 0x1fb43268a1309b1)) (q (w 0x12bc5b484130252 0x4a61e08223043a 0x1fb40d58c231179 0xcfc3b38a130f36) (w 0x60c02e81790196 0x8940f9899311da 0x19f4393812903ee 0x5b41cf86e1154a)))))))) (q (q (q (q (q (q (q (w 0x327400383c10276 0x14344d386c70b52 0x170c3724129845a 0x1c48184090252) (w 0x16a427f89a70d86 0x4a6116813b0a1a 0x1f3c111884f0451 0x8c00d833d02f2)) (q (w 0xb5433e8541046e 0x10b4094863118c2 0x269c2d486c709fe 0x5d4286816d073e) (w 0x240c1e0822d0276 0x8e0e08931088a 0x236a04bc0971759 0x8e45480250046))) (q (q (w 0x4043b8800705fd 0x1c940168e630452 0x2e147488cd90cfa 0x16bc2ee863118c2) (w 0x1fc442781c90df6 0x22a428683c1081a 0x5b4104839f1206 0x8b400a802307da)) (q (w 0x151c078893a804b 0x9438189a10a72 0x1fb44c588a90a1a 0x8b448183c1081a) (w 0x8c104801507da 0xe3c04b402582da 0x24b2016c6fb045a 0x22a4286838f170a)))) (q (q (q (w 0x3bec1204097845a 0x2f1c20883c70fda 0x5ac30c88f10626 0xfb4116839f071e) (w 0xce40b68209002a 0x14340168927012e 0x8b401280231152 0x18d41f040239262)) (q (w 0x34aa012c22d0046 0x541ae81371b02 0x94011822d073e 0x167c68085c28047) (w 0x272449a402594ce 0x14344968631005b 0x8c01640978046 0x19b46f2402d8c62))) (q (q (w 0x28bc1c78b971d0e 0x24d400386ef0e7a 0x18c4016851303be 0xb6011839f0bba) (w 0x251c0d2816f1275 0xe7c04b802d12c2 0x10c224402d8046 0x3acc15f832b065e)) (q (w 0x1a441c98d7b152e 0x3a44377873d145e 0x22e42ee863118c2 0x541ae802d1162) (w 0xb6011816d073e 0x26da011c0231269 0x2b432584490aea 0x1bbc39e85e7004a))))) (q (q (q (q (w 0x9601689c91926 0x19a021c73d08c1 0x89c00d86cb01d6 0x2e440bd817d06aa) (w 0x81a033c38f07ae 0x2ae41ec83d10506 0x3ac22486c70656 0x2f204bcd170866)) (q (w 0x3ae39e8d170656 0x10443f6883d0049 0x540b683ed0412 0xe7c5a688db0046) (w 0x4a639e8d60804b 0x9bc563416b8afa 0x1ddc13080551206 0x277c5b48c15044e))) (q (q (w 0x276c3f78a990b6a 0x15618984110fe6 0x15842ba873d0179 0x98448140bd82d6) (w 0xa745b4823f044e 0x16cc29d80550b6a 0x276c4938419017a 0x10443f787f31532)) (q (w 0x540b683ed0412 0xb447883130046 0x9601288db073e 0xe7c01289e911e1) (w 0x8c75d802d0bc2 0x960118ebb1262 0x1560118ebb1261 0xc4c3db83b501d5)))) (q (q (q (w 0x13402a88f113d2 0x87403381791206 0x17841cf80250276 0x960118ebb005a) (w 0x8c01683e30085 0x1541cf88f10626 0x960b680251186 0x330c2ae8ccb0891)) (q (w 0x8c01284b301e2 0x3e404b800c804b 0x2b4649816701da 0x11841f188c30e7a) (w 0x8c01683130e7a 0x23c40b68055004a 0x22a41d9822d073e 0x22c1ff81f48047))) (q (q (w 0x307c5a38af2804b 0xb6079818b004a 0x940df8079183d 0x19e1e38b1480ab) (w 0x30e204bc64d17f5 0x120c24283df0b86 0x1b1c2598d77086a 0x307408580270d86)) (q (w 0x2f66998015001a 0x1cd430b82f5050d 0x32c45bc40eb8d1e 0x1b84075844881e3) (w 0x13946bb843f0842 0x9c36186c7096a 0x541ae8c1d0216 0x34cc00680bd079e)))))) (q (q (q (q (q (w 0x24ac65888f0804f 0x2f61e78023002a 0x1447840eb8c62 0x5407883ae81f3) (w 0x5ae1e781678046 0x12cc6dc8ce50785 0x3ac372802702d6 0x137c1a48dd082d7)) (q (w 0x5b62ee86eb0dca 0x5d6272834f0a81 0x1b2c0ba841f0a69 0x5ac2ee843902da) (w 0x5d2075c0eb0dd6 0xf7a0b5cb851246 0x12d40b580f181e2 0x3ac01384330862))) (q (q (w 0x5ae0118015079e 0x1774318816d0c21 0x3ac024816b017a 0x2f647b8027804e) (w 0x38aa075c4330c29 0x9c22181991922 0x16542e2416b817a 0x5d62ca892882db)) (q (w 0x4243fa87cd118d 0x99c35384e510be 0x2c742e285d1091e 0x8c18981750b8a) (w 0x334c30c8745017a 0xf3c47a894b004e 0x9c39080bd02da 0x108c49a80150db2)))) (q (q (q (w 0x9c1e7802302aa 0x12d44068448817b 0x5ac05e8c1d0216 0x231a013c903004e) (w 0x23c11740bd878e 0x2262ec848d0112 0x32ec02281f10801 0x1b042e581710902)) (q (w 0x1ccc04483ad1ab6 0xd74218880b08fe 0x1a3c0118155002a 0x29140fd8a78808b) (w 0xca414381710c2e 0x1b043628359076a 0x1ccc2708bfd07ca 0x541ae819908fe))) (q (q (w 0xf3c34786e5126a 0x33640f6800d0216 0x155c29c80450b32 0x7b42b285670ac6) (w 0x155c224874519b2 0x1a744a240458ac6 0xda40b789348113 0x24b44788931000a)) (q (w 0x2e1437586351256 0x9c02283cf0046 0x25c49a408f9206 0x32c44aa89511192) (w 0x25e4788023002a 0x22422484b31995 0x25c0b7855d0ade 0xf3c01180450a72))))) (q (q (q (q (w 0x25e022892a8113 0x17e426883471911 0x177438487111896 0x11a4025416b8c62) (w 0xd1c0cb8535096a 0x24d20b6c5dd04ba 0x24c40b7c02306ce 0x17740b685f90c96)) (q (w 0x25c630816b0c62 0x33640b580451652 0x4dc1e788f10112 0x2264818027011e) (w 0x18c45498e911245 0x2ff41ac408f8bba 0x25e39989970d8a 0x36e40f385a704d5))) (q (q (w 0x59c259842d197a 0x4dc04781ed0892 0x15cc084855f0ae2 0xd7401380450112) (w 0xf3c0118155002a 0x1449540279206 0x23c4011863109ce 0x540788903079e)) (q (w 0x18c448183cf0046 0x2d6c6eb85d8808b 0x2fdc20840898456 0x15ac42f8bdb0fea) (w 0xc4c24784ad1c72 0x3b342e8408f9262 0x2244478215011e 0xd743a280ad0b2a)))) (q (q (q (w 0x5745928023002a 0x3582044c9310046 0x8f46c585951b7e 0x24a404489350e96) (w 0x1ce43488c208113 0x18c430c8088811f 0x23c40228027007e 0x24aa022c903079e)) (q (w 0x8c4f480050112 0x13fa002c3cf11e2 0x2d740b74089998e 0x192c16e82d3003a) (w 0x17e42a0800d02a2 0x65c6e8825d0662 0x55400a835d09ea 0x2a9449888f10046))) (q (q (w 0x1502078c4330bba 0x345c407825f05aa 0x2da4327415d9d22 0x57408a80f1160a) (w 0x398c39282190112 0x1d147488aa51256 0x249c49a80050bba 0xf3c01188f11262)) (q (w 0x139c372801506ba 0x8b44818045004e 0x1609b80451392 0x9e31885dd0375) (w 0x12022c38d1a55 0x2a32044c22d05b2 0x3aa078c68f0b4a 0x3ae31c800d04fe))))))) (q (q (q (q (q (q (w 0x1412b82330619 0x57631c8903071a 0x22448180f90045 0xfc4988ee501f3) (w 0x1164818931008a 0x27c20b3c5051251 0x27f4075869105f6 0x55428c838d12f6)) (q (w 0x1bec0ae8b250b5e 0x8c48180450d32 0xfc0b389270a8e 0x3912075c089000a) (w 0x27c43f8eb70fea 0xf4c3838691014a 0x151c07583b5168e 0x146459289270432))) (q (q (w 0x2242d7802302aa 0x18e4002803f02ce 0x11434c86fb02ba 0x2c4c383409f9206) (w 0x2c944938be901b6 0x57404f88ed1186 0x11437d86990046 0x1401f81670112)) (q (w 0x2fa448887cc813f 0x230c493820d0626 0x8c02286fb11e2 0x23b404f80f90bc2) (w 0x224002803f02ce 0x194c6848834814b 0x388a06dcd95092a 0xbcc1f388210fea)))) (q (q (q (w 0xc4c21d80db0f82 0x8c02288f10432 0x318433e85e1002a 0xfc044809f01f2) (w 0x1a7c20e881a81b7 0x1dfc14a82990eaa 0xba40138085046e 0x10ac24280370892)) (q (w 0xa3c21f83610406 0x4091804f04de 0x178400a835d0056 0x3e463086310bba) (w 0x10f401f809f11e2 0x1e343eb80db0a42 0x8c41882170f66 0x372a000c089008a))) (q (q (w 0x9e6c480d101be 0xae3e183eb1581 0xac3b08119192d 0x2161cd8af4806f) (w 0x1c401b8051002d 0x10f410b802b0ef6 0x2140158a9f046e 0x312c2fc841504ba)) (q (w 0x21f4712864b0caa 0x4013881d145a 0x240c3f6878d1062 0x178400a8023008a) (w 0x3e463086310bba 0x23c4052819d0112 0x36c21e803f013e 0x30f44d68e248003))))) (q (q (q (q (w 0x36c00089d51316 0xfc04f80f90112 0x27543258d9c8003 0x1bfc01f809f01f2) (w 0x20c42bf40179316 0x8c0008491002e 0x249a000c089008a 0x151c000401782ce)) (q (w 0x224002803f002e 0x18e431880f88003 0xcac1d48448804f 0x3a443488a97057e) (w 0x3e42ee8c611af6 0x69401380891206 0x240c5188001126a 0x449a81a5004e))) (q (q (w 0x449a81a51252 0x436c80168003 0x322000c015000a 0xed41df832b1bda) (w 0x1fec6b083e51bce 0x1639e80010046 0x1cf41958ef10e31 0x264406440278dde)) (q (w 0x142be80271572 0x86400086910d1e 0x16ac5d740058046 0x379c1da80270fc2) (w 0x318440c887307ca 0x541ae8219000a 0x1a6439e80230002 0x2fdc1da8de6800b)))) (q (q (q (w 0x8c1ae85a9004e 0x1cf407880150002 0xcac6f688c2804f 0xf946f383b5077e) (w 0x86401387fb1ac2 0x5c0b3800501e2 0x55400083390132 0x5a2002c73d0046)) (q (w 0x1a1469d86350e7a 0x34ec412839306ca 0x541ae80051262 0x8c0aa83390df6) (w 0xce40f040058002 0xb6401181550002 0x19b44054005800a 0x9e3a589b71ac2))) (q (q (w 0xd7437282c30dd1 0xce40118155002a 0x1639e80050002 0x2015c3b715d9) (w 0x24d201bc02314a2 0x1f44652403f800a 0x249c4808000808b 0x3a32038c005126a)) (q (w 0x16542598af715ce 0x334c1618b50810b 0x419c815506ba 0x24d2044c023002a) (w 0x8c0008005036e 0x26c4b788e08133 0x255404c89510bda 0x284c3f683c9026e)))))) (q (q (q (q (q (w 0x400289350742 0x2244a28023002a 0x14144a2408980e2 0x22603880890a1e) (w 0x2240028037129d 0x47c6438cbe8133 0x400a8b6f022a 0x2640118005006e)) (q (w 0x54201bc0710112 0x1c06c8cbd02e6 0x55400a835d0012 0x2625985050046) (w 0xfc0008add0045 0x12c23481a880e3 0x3405d89230892 0x141425980ab03aa))) (q (q (w 0x249c6fe86310bba 0x5c5c2408980e2 0x5541ae80890726 0x8c00a80010672) (w 0x2404d408980e2 0x541ae88c317ee 0xc9446740998a0a 0x1c1c46580810c9a)) (q (w 0x79c29c80070012 0x1fb4065898b15be 0x12cc04c8d4715da 0xf0404489270a0a) (w 0x1401180710432 0x401b803f0b5e 0xf046f389268013 0x23c2ea83e503f6)))) (q (q (q (w 0x165405681371d9a 0x142401180010e8a 0x21400289351186 0xdc004892b0a12) (w 0x600a86d91252 0x245436c8ce31251 0x24a2002caa7070e 0x38d4671892d1c0e)) (q (w 0x354c4938001125e 0x1600289310e8a 0x1448a85091701 0x2675589a2800b) (w 0x249a002c00519a5 0x35a453b8929018a 0x1430c8745070e 0x160028ef317b2))) (q (q (w 0x2ffa00ac38d1205 0x51427d40238c36 0x82c74c40378976 0x1c649184dc807f) (w 0x216000858f0e09 0x2262e989230351 0x16944c284851519 0x26659086ba811f)) (q (w 0x39fa04fc75d1205 0x16ac04640a58b56 0x2ae24f8902811b 0x3492056c1091205) (w 0x128c3de40bb8b26 0x1a346798734818b 0x3462d488648193 0x240a06cc5111205))))) (q (q (q (q (w 0x27546c440db81f6 0x3e65b9890281d7 0x3ee0fc81af03ed 0x42624a8653159d) (w 0x466223859f18d9 0x2f3a091c3311205 0xff424541378712 0x5466568902828b)) (q (w 0x154c664879d0359 0x5a61e9890282bb 0x240a0b5c25b1205 0xd4c481416d849e) (w 0x5c61ab890282df 0x240a0b9c9771205 0xd54481417592f2 0x5f61c1890282f3))) (q (q (w 0x240a081c1031205 0xd6c481418386b2 0x6664d58902832f 0x240a082c1051205) (w 0x3bc48140f381e6 0x3de07b890281df 0x240a07fc0ff1205 0xe2c481410b8216)) (q (w 0x6de12a8902835f 0x240a0ddc37f1205 0xcb448141c18702 0x77e12b890283ab) (w 0x240a0f0c25d1205 0xce41cc41e784be 0x7c619c839483db 0xf720fcc33904c9)))) (q (q (q (w 0xd2c48142178672 0x8a61ea8902844b 0x240a116cb2d1205 0x2afc481423396da) (w 0x9065a38902847b 0x240a127cb391205 0x2e6c48142558c16 0x96e529890284af)) (q (w 0x240a12ecbad1205 0x2a5c481425f96ca 0x9965e4890284c3 0x240a133cbc11205) (w 0x3094481426b9756 0x9fe525890284df 0x240a141c8151205 0x1df4481428f8fa6))) (q (q (w 0x6260c48902852b 0x240a14cc4551205 0x277448142c39606 0xb565e9890285a7) (w 0x240a16ccc011205 0x20cc481428d851a 0xba6548890285bb 0x240a179cc791205)) (q (w 0x35bc48142fb9352 0xc3669c890285ff 0x240a192cab11205 0x355c48143299406) (w 0xcb66a589028657 0x240a197cc091205 0x383448143318bea 0xd267008902868f))))))))) (q (q (q (q (q (q (q (q (w 0x240a1a5cdfb1205 0xce46ff434f9b5a 0xd56685890286a7 0x240a1abce431205) (w 0x39844814359944a 0xd86736890286b7 0x240a1b3c3391d2d 0xce474d43698e26)) (q (w 0xe0675a890286ff 0x240a1c1cdb51205 0x27f4481438b983e 0xe3e7548902871b) (w 0x240a1c9ce651205 0x3a2448143959402 0xe6e6b589028733 0x2e1a1cfce7d1205))) (q (q (w 0x387448143a18672 0xc6e18d89028753 0x240a0dcc1b91205 0xce467c43ad97aa) (w 0xb8e19c82e2875f 0x240a1d9c70d1205 0x1f6448143c39b36 0xf3e41189028793)) (q (w 0x240a04ec09d1205 0x98c48143d19a32 0xf4e391890284c7 0x240a1eac84d1205) (w 0x145c48141938326 0xf76262890287af 0xd921efc7d51205 0xb448143398672)))) (q (q (q (w 0x15602a8902805b 0x240a04bc0971205 0x11742ff42318462 0x18521b2c6630d7e) (w 0x288c36086c70796 0x10b42d283270d1e 0xf8600089888797 0x2532138c31304e1)) (q (w 0x1b5c49043e39b7a 0xfae11b819687cf 0x10261208aeb0715 0x1c2206c3950751) (w 0x902038c5030966 0x422012c055004a 0x156c08740558a96 0x7040ba41098b1e))) (q (q (w 0x108e110882e821f 0x6be07f81af032d 0x10ae37a859f0e65 0xd020d2c1a51269) (w 0x5041ef4431813a 0x10e62ca8466886b 0x71a21ec86f11a1 0x3b4006443f80d2)) (q (w 0x29b422d865a888b 0x246222ac3c10e06 0xfc435b43e187c2 0xbb40eb445b9032) (w 0xf5a176c5471632 0x1b3c45943d78db6 0x118e367895288c3 0x4aa233c6cf123d))))) (q (q (q (q (w 0x1b5c4a9412b808e 0x11f6368891888d3 0x1cd223fc68b0f8d 0x30b435344819452) (w 0x1bbc3948ea48907 0x6e60be81b8891f 0x60a24fc7471945 0x7840c144a182d6)) (q (w 0x104c1638a6c895b 0x23c04442c78782 0x23e56c886c8113 0x12be0398105038d) (w 0x5da25ac50b1805 0x10da02cc059027e 0x4fe2848afd032a 0x772072c0e51679))) (q (q (w 0x1b0c27c85d107b6 0x7761428e20832b 0x4fe0008447027d 0xf6e25d81470a01) (w 0x1c72223c0cb0305 0x1d043b583a51dba 0x39c62744bb8ada 0x177c5408dbe897f)) (q (w 0xda434289991ac2 0x2d43b5828f0312 0x15a450a44c58b2a 0x134600087e28997) (w 0xdfe6fc837f1155 0x1bbc38583530e31 0xe3e1c788f086a7 0x13ea26cc2ed10c5)))) (q (q (q (w 0x35a42ca836b132e 0x1e5a26fc7450a12 0x35a426f836b1972 0x234a26fc0010a12) (w 0x9a271c8ed0f5a 0x1fd403f40278aca 0x276c431898b10da 0xac4478407f90d6)) (q (w 0x77e0ef88f08563 0x13a6077812302e1 0x5e2275c32f1135 0x3b4447844ed8d8a) (w 0x60400d800c89e7 0x1b4c48d41819862 0x16e02d88f089eb 0x143400081351855))) (q (q (w 0x13de5fc8714826b 0x16002884711e1 0x23c2287c6650d75 0x5b41a442ad855a) (w 0x14460a0835a8693 0xe9a28bc6670891 0x3a8c38b87190a4e 0x2f44a786ef1822)) (q (w 0x9dc12043a7876a 0x14760dd81d506ea 0x1486459825b11c9 0x34039805d0145) (w 0xdd409e813305ee 0x904514851d16c2 0x23a40f2825f0766 0xe6444380db0d9e)))))) (q (q (q (q (q (w 0x7541ae825b0382 0x6c62a40a38a42 0x97c006838b00e6 0xdd41c08143049e) (w 0x7540be82d501f2 0xb7416d41e587fa 0xa2212fc1e5116e 0x2a2c0fb82b9010e)) (q (w 0xb6c16ec3fd0b52 0x22dc1fe81d506fa 0xe640a682da8733 0x79445b825f0376) (w 0x28c54388831c5a 0x7ec10982090436 0x7960be8b268147 0x5a403c8ce7087d))) (q (q (w 0x5045d1425f8576 0x23240ac88c70733 0x237a21fc1c1118a 0x238446e81590732) (w 0xc341cd843f03fa 0x7ec0ea82b902da 0x237a031c0630382 0x7f429081598daa)) (q (w 0x28c12d80630a22 0x93c21e430d9152 0x3407f831b036e 0x14441328133061a) (w 0x70412d80a300c6 0x10f2031c8a9075a 0x3b4c0a083730a3a 0x1840d78177049e)))) (q (q (q (w 0x7ec0ea80ff036e 0x3bc1ef40ff8382 0xeb407f800d0266 0x83c0fe888681df) (w 0x22a412d806301de 0x3be47e88de80c7 0x1245a78d6d0a2a 0x96c1a583610512)) (q (w 0x145447e40ff8382 0x4cc46f800d065e 0x221c07f8141027a 0x7ec10781fd11c2) (w 0x22a40e0825b0146 0x5040ac41af80c6 0x96c470852101fe 0x566275800c81ff))) (q (q (w 0x1b44449832f0019 0x5040e081b302b2 0x24a20acc133027a 0x11320d9c8a90282) (w 0x14540d98dbb0282 0x18c07f820502b2 0x56645481fb0146 0x2d841ba8ad718bd)) (q (w 0x1cc12f805d1452 0x232444a800d01b6 0x75409e813302b2 0x3fc10281c104b6) (w 0x28c4548063035e 0x145421e405d83f6 0x5dc06d88c91ada 0xa2401d8049169e))))) (q (q (q (q (w 0x6bc02e834b06c2 0x28c45481c100c6 0x22c73d403b83f6 0x16741fe81f706ae) (w 0xd7401f88bb1caa 0x82c10081fb03aa 0x394c46d403f8076 0xfc01d820103aa)) (q (w 0x5cc079800c8093 0xde4132839504f6 0xfc02481bb06ae 0x24244ab403f83aa) (w 0x350407c835705ba 0x232444a88e107fa 0x8540fd81d5007e 0xec10582010432))) (q (q (w 0x53477a8944807f 0xe2c12084a08093 0x12602488e080bb 0xdd413b83490715) (w 0xff40ea81bb0a3a 0x28e245844880c7 0x16743a3849f0846 0x11741a3851a81ff)) (q (w 0x1124766846d0bae 0x56434a805c82b3 0x16745838cab0d86 0x7a4036405d820a) (w 0xe2c14680910602 0x60c0b5801b03ce 0x44c246401b820a 0x1b40da8dd7006a)))) (q (q (q (w 0x904048830114ea 0x6e2ce871f0036 0xe2c120816b0585 0x174082801b1cea) (w 0x5542ce80ff02ca 0xf0c33a401b83f6 0x146c2108ddb08de 0xd603e810519fa)) (q (w 0x129422e806b0051 0x1f40828647006a 0x224c368889a8053 0x5a41128028806b) (w 0x1124766807d038e 0x7540be836d0036 0x59408280631bb2 0x5240a1800d01fe))) (q (q (w 0xfc024859d029a 0xec0aa82190402 0xd200dc3fd03f6 0x1d140fa828303d2) (w 0x317c1798cab05ee 0x41400d83750b76 0x5240a18063001a 0x7542ce83fd029a)) (q (w 0x864100803f0092 0x236c0fd803b042a 0x231a00dc03b0402 0x233445d814d0daa) (w 0x804105803f0036 0x4773401b8076 0xa600d814d1252 0x6c000820101dd))))))) (q (q (q (q (q (q (w 0x6c000836f0052 0x16e42e383b0806b 0x7c16c81bf057e 0xe6c12081730302) (w 0x181c06d80c7001a 0x7ec0ea80350382 0x9fa00fc01b013a 0x3a3c31b898d05fe)) (q (w 0xee13e81bb03aa 0x1cc43938ecd0ba9 0x9ac5d0851b007a 0xf2406d816d131a) (w 0x28a412082d3020a 0xea4063803b072a 0x7ec0ea801f0376 0x7e00d809d0002))) (q (q (w 0x28a4120897d032d 0x65a01dc36b07f6 0x31c1208ce717e6 0x2dc206809d03aa) (w 0x18443a38648807b 0xfe00087c70e72 0x35340748ea11141 0xfc2c785990892)) (q (w 0xdb414682410d22 0x2fc206803b007a 0x75400f80b70266 0xa400d809d03f6) (w 0x82c0fe88a0803f 0xec295889e8077 0x40fe843c8077 0x4077801f0036)))) (q (q (q (w 0x10ba00fc0290036 0x1d1c16c82570b92 0x7540638c670482 0xf6039840d013a) (w 0x347434786f70e75 0x1cc25781bf1d9a 0x8d42168448807f 0x904348873b0dea)) (q (w 0xf601e836d007e 0x50401fc2011151 0x28a401e4049803e 0x3a408281cd04be) (w 0xec02488a1001a 0x5042ca8147029e 0x6c0fd8029003e 0x238410088ae803f))) (q (q (w 0x5040a68029950e 0xd600f80350077 0x6fc54783f51a39 0xb642e68bf31bba) (w 0x904169839b09da 0xd6406d80c7081a 0xd412d81c10266 0x27400081fb03aa)) (q (w 0xd600f803b0036 0xf610982091175 0xf472f81fd1191 0xd740aa825b0093) (w 0x22ba02ec035003e 0x174031ce2d1dd2 0x22a200fc01f006a 0x3201ac8c30416))))) (q (q (q (q (w 0xf240c5805d8942 0x16740f98b230482 0x7541fe8d5d07f2 0x7ec00f88db00d7) (w 0xd4454801b0402 0x1e40cc805c80db 0x22bc1c0821b1106 0xa41c581fb033a)) (q (w 0x414250405d8482 0x225403c8199001a 0x90402e82150432 0xff46ae83f90716) (w 0x75401a806d0052 0xd600d801f03f6 0x356444a82051cbd 0x29a42bb845f1662))) (q (q (w 0x28444be85cd0a5a 0x36c169839b0726 0x7541ae804906b2 0x96c0aa838303f6) (w 0x7040ba83610696 0x7c01a835b0576 0x36c1d940498036 0x7f4077405d8382)) (q (w 0x40bd850b087a 0x12402e81c104b6 0x7ec00d801f006a 0xd40e0860705f6) (w 0x74200fc1d50036 0x1b3c47240359ab2 0x1762cf85168093 0x279a036c74d0995)))) (q (q (q (w 0x19f471340738dde 0x15f42c0873b13f2 0x12544ed884f0b66 0x2be443588690922) (w 0x3054425407d8dba 0x8241de8e1f13f2 0x2de3a38cee8123 0x21205fc5390345)) (q (w 0x169c0a540858e8a 0x3a653981a4818f 0x1cba077c0011b49 0x41c15040ff8e8e) (w 0x30622180c0820b 0x98a089c0011345 0x7041e941498382 0x5660e081928297))) (q (q (w 0x2a3a0b2c7470bc9 0x45d0416b8002 0x60600088a482ef 0x1022012c21f0049) (w 0x1cfc22d4183843e 0x64e3a084c48317 0x420ccc21914e1 0xe44478401181be)) (q (w 0x6be32088f081bf 0x23c20d9c32111e1 0x94447841b58646 0x5b60b688f0837f) (w 0x23c20e6c63f11e1 0x18cc47841d18c7a 0x7a631b88f083cf 0x23c20f9c38711e1)))))) (q (q (q (q (q (w 0x18447841f5863a 0x17e02f88f080c3 0x23c20dbc1b711e1 0x6ec47841fd870a) (w 0x81615388f08377 0x23c2105c27711e1 0x94c478420f84fa 0x89612c88f0842b)) (q (w 0x23c211ac27b11e1 0xaac4784015802a 0x94615488f0849f 0xa1a129c2af11e1) (w 0xa2c14442578516 0x7e614581f884b3 0x7b212fc28b0c85 0xa2c06141ed8516))) (q (q (w 0x7c614581f08187 0x3062131c237088d 0x136436e42658a7a 0x143406f86ea84d7) (w 0x95e17a825684ef 0x218c4c5833700fd 0x21ac4ed85b708e2 0x9ee10c8c5080ff)) (q (w 0x2860fe80610141 0x282a13ec1fd1c21 0x5ae0b5873b0c1a 0x9fe1ff86910301) (w 0x7d60da81f5057d 0x11d2141c5471a0d 0x31043df85b505ca 0x1cfc50b41db83b6)))) (q (q (q (w 0x76c2488ea6850f 0x31043c5879f0b6a 0x80c0ad87951076 0x2ee28480ba82b7) (w 0x9620edc6d11295 0x53c1bd4289810e 0x3034222428b846a 0x2dac0a0817f02f6)) (q (w 0xddc1fd825882f7 0x83c13e417f9c06 0x34bc698837a851b 0x504601838909fa) (w 0xa9e65e82a18002 0xfec3948dd504b1 0x26e41bc8377039a 0x40a083891886))) (q (q (w 0x9de0e682768553 0x1392155c0011de9 0x32157c571083e 0x4de36584b7026e) (w 0x3922044c4b30111 0x30a462b42bb80c2 0x17741128b408587 0x10943e542d983ce)) (q (w 0x976212825c85bb 0x40c1ea813717f9 0x31ec006413787ba 0x12cc16142e5931a) (w 0x28610780a08587 0x5fe19a814702fd 0x94a09bc34f026d 0x1ee1bd837900f6))))) (q (q (q (q (w 0xccc1bd820b057d 0xac217ac8711452 0x77c19242b1836a 0xaae155879085ef) (w 0x94e10781e904a5 0xb5217fc62b1589 0x6dc0b6800d1452 0xc360d78d268603)) (q (w 0x34a203dc07b0559 0xfc4127431b835e 0x11ec096431d86ea 0x98422f80c8825b) (w 0x1bbc33380730e2a 0x167c2b08d6080e7 0x1f7428f84fe8193 0x67c35e4321886e))) (q (q (w 0x1b3c49743238d16 0x5260a48434864b 0x16540788dc11ac1 0xc1e6d0830681e3) (w 0x74433281b50d7d 0x39607288d2865f 0xcde2ca83a31a25 0xbc4212867b0259)) (q (w 0x345d784010f96 0xe8c26b89d702c6 0x127c0f18bf50966 0x1bdc281843911de) (w 0x165435684850e66 0x322c35a82ee82c7 0x6403242ef8d0a 0x1ce424283368033)))) (q (q (q (w 0x165425985030d5a 0x1af4287864480cb 0x1aea178c49d0d16 0x11221a3c4a30cd6) (w 0x22c1444349966a 0x219c3b283488117 0x8542fc42898a06 0x18400643498cde)) (q (w 0x5b4116405b80b6 0xd2e0db817080c3 0xd5e2d483fd1acd 0x6ec11a814f07a1) (w 0x6ec114806086b3 0x8a6155894480c3 0x16a41fe814d05f1 0xc3e18784408557))) (q (q (w 0x13e2162c2c51c95 0x1ce43618ceb157a 0x1e8c424435b8e6e 0xa1c461424b8496) (w 0x7c453436d922a 0x1b4c48a436f8432 0x85e10b82de8707 0x112216fc6d308cd)) (q (w 0x35c444f40c5818a 0x19a41f288a10976 0x59445c83a51bb2 0xe1e05a8dc0870b) (w 0x1c72064c0c90a2d 0x1d1c63486691b82 0xafc1d58a388723 0x1b41c8868d0892)))))))) (q (q (q (q (q (q (q (w 0x1b61d2876b18d2 0x1b72125c24b08a9 0x2dfc0c942bf811e 0x127c0514193924a) (w 0xec420040a38e8e 0x156c2158cf70d1a 0xe462ca87470972 0xd94224849d1a1d)) (q (w 0xd963a381d103be 0x11e21c9c68b0131 0x212a1cac6f50972 0xc3c20943998922) (w 0x257c1f783e90122 0x1fd46ca83990f82 0x21ac4ed8c4110da 0xc5e18b83508737))) (q (q (w 0xaac4538add1249 0x200c59d43518ea2 0x311408e8f0300ae 0xc1a1d4c01100af) (w 0x235c224859f0ac2 0xc1e39f8c69050e 0x38408d89430751 0xeae104839a8753)) (q (w 0x69449a87e9128d 0x11221d6c3b50782 0x2361118451011a 0xdd404f820b04c1) (w 0x1844388a290ca2 0x65a030c1d50376 0x319c1da816d14c2 0x151c2d9857d00fe)))) (q (q (q (w 0x21ac4ed886313aa 0x1fe00f81bb03aa 0x1b7204fc0671191 0xda433c407f80fe) (w 0x88e0b682b0832f 0x35b20eec47103b9 0x4c435341498292 0x2482098ce2508e6)) (q (w 0x243c0c942b18da6 0xdcc1f8825086d3 0xec6106854c86e7 0x5040fe80a100f5) (w 0x79c2ee84d3041e 0xeac46d40a19152 0x5040fe89cf1262 0x28445486270dba))) (q (q (w 0xe0c4958325041e 0x28a414086b08787 0x2b546cf85dd0692 0x24d2140c20f03ce) (w 0xc94140834995ba 0x1b2c27d43d39256 0x236c3ed83fd0f62 0x147c192820f0756)) (q (w 0x45436e86db02aa 0x189c07082191ae6 0xf0c495893107a6 0x7f445443c38706) (w 0x363c5bd804700f6 0x83c2ee81e715aa 0x7f458d88de808f 0x1b744a588ad0756))))) (q (q (q (q (w 0x8a402386270da2 0x2b7419c4047841e 0xf0c023890902aa 0x3c2023c3250706) (w 0x10546c3407b8e82 0x28b443f84c914da 0xf0419f87d10ede 0xa0405080e1126a)) (q (w 0xe0c19285dd03ce 0x5040fe8e1a8143 0x83c2ca88a90a16 0x1ea402b8d7281e3) (w 0x91449a8e5d0402 0x250c496808f097e 0x1e543b780f101c2 0x189c36e886d0fea))) (q (q (w 0xe0c192835d0142 0x11e3688929008e 0x9f202bc0951a45 0x1a141c1820f132a) (w 0x11c454832503d2 0x7a413c8914811f 0x11c0478a270da6 0x24e448d408f864a)) (q (w 0x2860d28928812b 0xfd402d81f504a5 0x7f46f183750266 0x1a140f4820f132a) (w 0xc9456e891505b6 0x11c11486d30142 0x824415408f811e 0xbbc1938a068143)))) (q (q (q (w 0x1d1c2ca8c9b0d82 0x6d41a340f185fa 0x1b0439984811016 0x7a4342820f0c22) (w 0x23c07886590e8e 0x11e192804703d2 0x11c49a80611229 0x23e0ea828c80c3)) (q (w 0x1fc04f4133922a 0x3451488a902e6 0x380c1ac83750c4e 0x7540dd820f013a) (w 0x11c1928133122a 0x1b6c03086fb0ea2 0x1cc215844880c3 0x8b203fcc690e7e))) (q (q (w 0xd6400681b7063a 0x7540dd820f1c06 0xc9403081e9122a 0x18607186d3008e) (w 0xc94030807b1269 0x27e03388c280c3 0x3451488a902e6 0x380c1ac808f06ea)) (q (w 0x24540ea81bb041e 0x1b4c0308325008e 0x3822023c92701c6 0x18615c83fb1dda) (w 0x23e5f0885910ed 0xddc39d84d506e1 0x210419f413386f6 0xe6c36e41b59cee)))))) (q (q (q (q (q (w 0x4ca0f3c2090c5a 0xa42c1406180c2 0x1b1403041338392 0x384c0458092848b) (w 0x5341ab81cb03ee 0x24e06a84c68117 0x4ac39d8cb90641 0x13ec27f86c30d96)) (q (w 0x22e1fe808a8257 0x19f4350864b07ed 0x10cc29942538302 0x70c61a80ed0336) (w 0xfd45148079038e 0x215a076c14104a6 0x197c350419b9bde 0x1d7c33e88451a0a))) (q (q (w 0xfbc1f482390302 0x38ec404833d07ca 0x1a3c6f741c38626 0x1a20e3c18104a6) (w 0x131c21680cb07b6 0x3b403c85391bde 0x28a420881fb006a 0xed40e383e507ea)) (q (w 0x7240f388c90386 0x213c43189d50fea 0x1dbc652831310d2 0x11c31686dd10da) (w 0x66a01ac325122a 0x236c49681cb04fe 0x20240fd83e51186 0x5043778c231c76)))) (q (q (q (w 0xff40e34069994a 0xed403cc8c311b6 0xc4c652803500d2 0x213c436876f0fea) (w 0x11c31686dd10d2 0x24aa01ac325122a 0xd43ed804703ce 0xf9417c4035926a)) (q (w 0x1a637d8ba70ea2 0x1b7443687f50db6 0x1f6a076c1410c5a 0xd4076892b03ce) (w 0xd63698047122a 0x71a076c1e7008d 0x9ec71183b507ca 0x213c3fa88a11176))) (q (q (w 0x21b43b78ca510d2 0x1e448a419b8dba 0x21a44278ab900f3 0x66c461827f0dba) (w 0x1b74436876f194a 0x18b418983250fb6 0x23aa0cdc047006a 0xd436d819b06a2)) (q (w 0x1b2c36f419b81da 0xff40d081c3939e 0x2b741a888a0838f 0x1b6c0cd80ed0df6) (w 0x39bc09940ed806a 0x5340e3419b8626 0x7b40cd88e10b52 0x1fd419286db0dde))))) (q (q (q (q (w 0x1b74436876f0f2a 0x22bc48d80470c5a 0x71e01a80ed06ce 0x1dbc3ca87f50335) (w 0x22bc31686dd10da 0x3b4023803506ce 0x23843a882aa806b 0x3b448d81c7006a)) (q (w 0xd649886d30db6 0x1d8408d8e77011d 0x1443fa876f162e 0x1ea44368117023a) (w 0x23e10186dd1ae6 0x7c44608c0b1119 0xc60b5803081db 0x3b425a86c30d96))) (q (q (w 0x308c60b83e503f6 0x240443687f5174e 0x18b42ca86db0dba 0x11c49a83c10a16) (w 0x165c46c40ed8da6 0x240445d411783e2 0x112401883fd1dc2 0x12d468b86c30d96)) (q (w 0x142c2ca86770282 0xc436981168063 0x142c08080ed126a 0x165419286db00f6) (w 0x1a82076c047006a 0x213c1898e3b146a 0x1b7443688690fea 0xe946e0867d07ca)))) (q (q (q (w 0xc943a08d8b0ed6 0x45e023862d006a 0x35cc6358a470821 0x1fd418982010236) (w 0x1b74436876f0f2a 0x45c45c82e30c5a 0x308a08ec0ed008e 0x1b7443687f5007e)) (q (w 0x3b402383c10c5a 0x45c49a403f823a 0x4764c188a6822f 0x6840a686c50385) (w 0x5ac4c188a082d7 0x1dbc5d383e5023a 0x7b436e886d0fea 0x18b42ca86db0782))) (q (q (w 0xd41928117008e 0xfe369803f01da 0x7242248ee10579 0x19dc0a080311a2e) (w 0x1654285810112d6 0x3b65f580468063 0xfc03d80310561 0x22d2018c325006a)) (q (w 0x25ac0768031057e 0xc9401a803f00f6 0x28241bb403181c6 0x7540e0801f0282) (w 0x21b43fa8313122a 0xc4023862d0dba 0x5641d940358da6 0x126201fc1c10282))))))) (q (w 0xb34408831508e6 0x4cc3fb82c50592 0x1e5418988af11c2 0x308c434884f0f72) (w 0x1b7443687f50052 0xed8c5a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,75263933868855918030454837),(4,9445858997602965242055),(8,1531270604227944453),(10,136901613223976),(11,136903760986196),(12,684629066641383558),(13,126456118542369),(15,12281348129),(17,37783101291044113199169589),(18,67101249760377172659413044),(19,1139547610292166869),(20,123155906756641),(21,279255616047022100),(22,67101286662874168533590068),(23,10847144912193109417993),(24,1080980466922332213),(26,72543482231676687352733781),(27,999917878961758355),(29,1008924526313136161),(30,86871888371745),(31,1040449723704746036),(33,1139547609419161652),(34,235301193031709),(35,14228070440),(36,126454441386014),(37,71335183677961896652873934),(41,3837107434709196111889),(42,4612194978516762591264),(43,1139543212379906260),(44,64986551926765506207555719),(45,84122438541352),(46,9335137999114324336846),(47,79723788017704),(48,5071196681653200539107054826479766),(49,123155772538913),(50,9445768917363073917118),(51,68725181227033),(52,3568456831754268956610528710220554169934585897),(53,571996306979428004234259513396),(54,1139543211977138364),(56,69219305198682468769243342),(57,1153060609002676276),(59,13429734148748914237484),(60,33617359029587839488800823210605558291700383989788),(61,139103724904663),(62,22838081818804661550916486612345603060647189544991),(63,1139543212849553460),(64,623989487689483388551901184148),(65,9445872500154973249752),(66,136905305628891),(68,633901773859715318926941020373),(69,594280740282933116392103469097),(70,61662227279252760223203473),(71,299612925157279070506103021588),(72,58488323967009082303010369849107267615),(73,1531274456545533971),(74,67706561197877932602081333),(75,5192886188421647789356854897967156),(76,940911810001746959790855135324),(77,1040450275608092804),(78,127008962437172),(79,85770296270873),(80,3578938596517422030868),(81,1085491218946179231),(82,9224304386441984860310),(84,72845455256526777952116878),(85,1013428127953821748),(86,117108525670452),(89,12987070831177568526368),(90,139104395993295),(91,8892344074404938571984),(92,27203708975695270909239300),(93,9187564039927376830671),(94,963856090553565245),(95,139104395690077),(96,8892371100950639321293),(97,833265996822650921),(98,76473450434700799884591310),(99,972895730904850567),(100,77380587593335380968587421),(102,1967628966458616865710637108477956),(104,1153054010187808927),(105,13577366650333441073193),(107,10330361346456203501573),(108,3732404118460760474107254697328692),(109,86321931657268),(111,136901614051368),(113,1753209),(114,126039814556467958842564661),(116,1531271707766267929),(117,1878069770600488980),(118,4543650986214034121512338917523497),(119,1121518367436087502),(120,1085495069049102551),(121,86321663205428),(122,990910679572783251),(123,117107988783156),(124,1121500773102043188),(125,67102393467518591308046478),(127,1085491220020060320),(129,117108257234996),(130,8043753310768690602117),(132,1085491219952541841),(133,117107988668468),(134,77380144799411771899355281),(135,855784544783220788),(136,100066162319390),(137,9445859002551438655694),(140,126458535805143),(141,11807303344999421444116),(144,68913383840948738905677849),(145,12013690932),(146,10330568516987066195975),(148,139104932839644),(149,41210733378205472897016320038788071574),(150,9445818463005751959728),(152,517290344743213578144654712556770879193132),(153,53174799460728737301029396209765441561),(154,136903627317395),(155,75264081852691054882660404),(159,136904298946775),(162,140752186695839),(164,1013428125940523060),(165,1031428780554657844),(168,139103321694260),(171,8783075671440416604968886089228296),(172,1040432129505402932),(173,153823748644470053112070408883471942598676),(174,37782068079683264107937804),(177,633901471333094494042316202137),(178,1085491219684319404),(179,136903762026582),(180,103915459944500),(181,69823657405491947719024799),(182,95118829191208),(183,846777896962129972),(184,828760198978109492),(185,828757449729155124),(186,855785096552300596),(187,72544330867513709645316279),(188,846777896961998900),(189,534855083523314630902953484438),(190,136901614297140),(191,69521167556555819269013545),(192,8855509139100526166206),(193,66497340261900917880791092),(196,1139543211305590836),(197,9335137999664952705213),(198,138553901154425),(200,9224371956933029240979),(201,72846082634988560839000116),(202,5192918373956085552022920720220375),(203,633901773011133566888598290484),(204,3578947599866506952724),(207,1153040266292764879),(208,968375087236792479),(209,139104395952316),(210,8322211925),(211,257522056684467054420552785925),(212,1121517267924459716),(215,136905372803112),(217,97318390079528),(218,762596756198021058612879941638),(219,90718635196456),(220,139104932519988),(221,101717106917416),(222,69823436044574058253271172),(223,95118829854760),(224,101717107744820),(226,130856783405215),(230,136904835899432),(232,132506789388328),(234,12282388532),(235,1878069770600489028),(237,131955757621360),(238,435582201118105437235551065367468535177241),(239,125905154768936),(240,125905692565556),(242,1121520016569065524),(244,132506789404712),(246,1116994422614433833),(247,1121523864993734708),(249,136901614297128),(250,132503634845736),(252,1026911433608568873),(254,101717107744808),(255,1878069770868662313),(258,128105520898088),(259,8523413684433733386406),(261,100617059360808),(263,127005875298344),(264,279807698175895012607363776544),(266,125905692565544),(267,623993112917222048522187145269),(273,72846340749789057327202344),(274,125905155432488),(276,15034138720),(278,846777897297674292),(280,8117540287063797243956),(281,1121499673590530100),(282,100616522227752),(285,53174799215596358576181502943336587289),(286,6789226065278165745716),(288,103915527053364),(290,4868347824397788121022504761712790),(293,7707625168251068642908011262943236),(295,8560118009300832780328),(296,6789194543930004275240),(298,1153058409375260724),(299,860287595594170409),(300,1035923583015108649),(301,100615985504308),(302,8449577176787116400692),(303,1080992019110461481),(304,139100905914420),(305,846774589970489365),(306,12987070831177366765599),(307,828762948495392820),(309,4612231011163414634549),(310,31131979875570177766735876),(311,968361341596360756),(312,34155954712645874571542550),(315,1121522215726293032),(317,4464580493529298894873),(319,8855477610054709272735),(320,9335092958719466987560),(321,14020088505352818696245),(322,33853243727977340482306097),(323,1139543210634698909),(324,9445818456958974992544),(325,7932955736791659372584),(327,1139543211775549492),(328,12986944728737727643663),(330,139104395567156),(332,8117535783463230349364),(335,58491711198744486430295583891032055828),(336,75263602232839891083255961),(337,586817734834412952495115804692),(338,33853944789819433645621292),(339,75263602232839889539506326),(340,75264081852692154394493081),(341,1153053460432085151),(342,8560118003803140194344),(343,8449581680390233628820),(346,8701401335782853755795872046882841),(347,2324550991755692310558),(349,65289853400911829846237224),(353,8486475169637701173382),(355,14020966716623051661344),(359,689131017068421254),(360,515045321926098099812703469702),(361,7859141735599918260276),(362,1121500773101920308),(363,120410818732189),(364,1040457422299242536),(366,8449581681490282053765),(367,15436529785),(370,534855084593230303423527796868),(372,8449437548707335872564),(374,1878069770600489013),(376,5192910949640580324625887889039401),(377,8449437545957482864692),(378,828762948294066216),(379,8449437548705657290792),(381,84122639843380),(383,89464975218441099283865638),(384,9187302798158673117224),(387,1139543211305787549),(390,1139547611097137192),(391,4169369527510876241969),(395,13577312605488242499601),(397,136905372401704),(398,574461306762619314506298589224),(399,132503634845841),(401,77380144830933670420930736),(402,1884281),(404,990910129816936500),(405,9187437916044307701812),(406,8892127868083760144436),(407,9445818459157528158248),(408,1153060607123234868),(411,8486515702584238031054),(413,1072087508048020365558646218760),(416,8412152194057900466201),(420,1134960438115999769),(421,6789203541231573303336),(422,8855139785649448198164),(423,1031424930250530868),(425,633901773527678430297562775605),(426,76471273209926263048142876),(428,968374534258720808),(429,9445768915713873600702),(431,1085495069048881318),(432,824250001542791220),(433,136904298405940),(434,72846230253996941488062504),(436,41875570485077334205584991649872134196),(438,1139543210633642012),(439,684600473298567201),(441,472950223541218124266982146088),(447,954848893110493205),(448,5608481308422950846488),(449,1491065),(450,6490967828277480366472510988263448),(451,139104395993309),(453,783720903834050612),(454,846777895552704564),(455,1031427681042202664),(456,596755109093548898612698923165),(457,940911810001611851252278206556),(458,1013430327111311517),(459,1116994424628510761),(460,12987016787981033013279),(463,1031424930250653748),(464,860291444220592181),(465,1013428677844287623),(466,139103322169534),(467,9445696840523622039613),(468,3791562296360821858168415221871209868844785673),(470,8892294468829547307061),(471,4624924244112600370573806167687221),(472,12987016787980898770969),(473,828762946817654836),(477,1387177408666705940),(484,86321663098932),(485,1044962121573064887),(486,1121528813736173783),(487,8449568153646620778548),(488,828762947891413044),(491,1031441970532892724),(494,1121523865061089332),(496,136903560446038),(497,136354878636152),(499,131953610063975),(501,846777894947946533),(504,12819341489),(505,105015642783903),(507,139104060407996),(529,77380144799411770892738717),(531,7932955736241568268423),(533,140753462059223),(536,69822218027972258880102425),(541,563012082002665504),(550,15436791929),(551,229253879308365),(556,138550679928953),(560,126454038732824),(561,126458870571104),(564,126458870366263),(571,132506655170695),(574,117659958976566),(575,1085492319665905854),(577,500916249433725891381393812782068896497708),(579,15436669071),(583,1139533316036747447),(585,6490611260739975555611008690282513),(589,871611341558262914637088686096),(591,132506252337342),(595,72845344589573134576918664),(598,8449455560357066211380),(600,1035953266741813289),(602,8302034750498168823961),(606,118207768879236),(607,1387164216272003077),(614,14942299601101434486815),(615,1126024165952250003),(616,2039863),(617,8560329705974398378119),(621,257506036793989633953746829320),(623,9187559536327413719223),(625,1135023664799686749),(628,828752501658509364),(633,1121522215793655848),(634,123157517115488),(635,5192923331761425220960975106777298),(656,8486326488716785467416),(657,1010265462141191370202694656032),(663,4612194975766842515488),(682,21542936680),(700,10330361346455935041543),(703,12987070831176964505625),(709,222105241526313),(712,4132561602806427197444),(720,1607847193405104160),(735,14943393974161282113542),(737,75567051253923803100029062),(743,136905372770520),(745,139103053717710),(757,1391669466240679972),(761,8276163990502802806015771724578860),(766,5679297543922090788337194671267865),(772,619042261483807790925434208406),(782,126451958227045),(783,13134545706772720951337),(784,131956831363177),(787,131956697145449),(808,118209782145156),(811,1878069770868924493),(814,1139543211305844895),(829,1135037413527888044),(835,96723400635099747889438745),(843,12987070831176628543513),(854,1013431976379195590),(855,14967038156),(856,1017928976788996268),(857,3579091739246187642912),(860,72846562326921515114274992),(886,1441214009675595793),(889,89469365773264254690205734),(937,9335137986467725099094),(939,216055242866692),(940,1157562008733712484),(941,3449113),(943,213858904293420),(944,222652312633348),(945,224851335888900),(949,139104194666711),(951,3547445),(953,4612231011161065390109),(956,2400525),(961,25389360799403214108672004),(963,4219251282054889266484086431613062),(964,14020966716625668907040),(967,2213825479221123923988),(969,3514649),(970,3547417),(972,3318043),(974,3547421),(976,3547423),(979,3350821),(981,3252519),(988,3547433),(989,1441220604194979871),(992,222657145061452),(993,222105241501740),(994,224854020571180),(995,130857119236286),(997,972895731307806868),(1005,14967037982),(1007,228702579818544),(1009,1884215),(1010,1837521980522930254),(1011,1121528813937418453),(1012,139104396026044),(1018,3547457),(1019,119996218156261733401092121),(1021,139104932839614),(1023,3318097),(1026,1387164214124421140),(1027,217709342736460),(1028,1387164214594281513),(1033,125352446599209),(1035,8043753310768959438996),(1036,140754468847806),(1045,2213857015963857444884),(1047,77380144799411770892746909),(1051,1121523865061089433),(1052,1130504672009945140),(1054,3416421),(1055,3449189),(1056,1787975784867209222),(1063,3481969),(1064,140754468700333),(1065,139104395894989),(1069,1139547609352306841),(1072,10330559516384881221654),(1075,77380144799408473029337248),(1081,139104932970718),(1082,8486515704233505497222),(1083,544992733677715488),(1088,126457864577158),(1093,855785096552194183),(1096,563009331210453024),(1119,126458199482470),(1143,123709488275606),(1152,68725181423645),(1154,9445746397715198877729),(1158,12819202207),(1169,1031444175731146949),(1185,1387155418434150425),(1199,14906410425564644417568),(1208,4464580493529433210905),(1210,2892057),(1221,3416445),(1226,1071984270166614182),(1227,140753462083795),(1231,117108525670534),(1239,968374537145335967),(1241,169328347684889),(1243,139104932954332),(1245,119305065365528),(1249,3505286745255513260062),(1251,9335174030110769184956),(1252,139104932921560),(1257,828762948696793238),(1258,3416405),(1259,999917329071923353),(1261,3514721),(1264,279256165802868768),(1270,37782916828106975731023932),(1273,500954135271504611083693451522241779335200),(1275,65288783368158364619120776),(1276,3320765255823988736044),(1277,9224457526423246528684),(1282,83572547723273),(1284,175934678630432),(1286,1139528917520195737),(1287,121510330744989),(1288,105015844151461),(1289,3416373),(1292,13577312604388730871825),(1293,9445872513899338244253),(1294,8412129675510074908692),(1300,12819292332),(1301,3726512548007251353632),(1303,139104932921528),(1313,1135045107491635356),(1315,2324487928715115945988),(1319,9445818464106941358256),(1320,563003283292266521),(1323,68725651185700),(1324,4612100382582011887636),(1325,117107988676660),(1326,1139532216055480524),(1327,34155880916661280966967316),(1329,130307430326404),(1333,6715317487940734992405),(1334,208915598770229),(1341,1004420928631373854),(1346,9187478466036428349572),(1348,201766424133708),(1357,10330415394599735599109),(1359,1824004580007124998),(1360,1441185968370737169),(1369,14020088499304699371552),(1373,1085491219684073617),(1378,89464348029142593159110694),(1385,1121514519011033236),(1390,563003285439946777),(1391,1121517267924459668),(1392,169333179719700),(1393,563000536660877337),(1395,123709890928846),(1398,279256165802835988),(1399,4612122919271846379549),(1403,8523409190731657134287),(1404,4464580493531446640672),(1412,16845750444),(1414,855784545655636115),(1416,1535796199658586172),(1419,218254266122244),(1426,131956697178221),(1439,3579091739247865233428),(1440,8560320698775009263749),(1441,141303955292272),(1451,1085497268072390820),(1452,10920981453922841731110),(1455,85772108210197),(1457,2213847997219260776468),(1459,71333560125763489279221905),(1470,12987070831177568067609),(1471,139104396026081),(1473,563000534983114784),(1476,130856582103199),(1477,1585389679212765216),(1478,108312969494662),(1486,126451958226985),(1495,105015575683230),(1496,1013428677844189334),(1505,1013428677844287638),(1506,131951059410985),(1512,954848893111279751),(1516,1491047),(1518,1013431426824708302),(1520,544992733677617184),(1521,1135007172124975158),(1522,1153054010657718444),(1523,1135033560404377661),(1524,16912711741),(1525,131949516365865),(1530,1085491220020134095),(1531,12215107647),(1534,8597155632980245651604),(1539,116556621946973),(1543,1153058408234655928),(1545,14646899455855209553924),(1546,1837530776884428881),(1553,1441214007192395808),(1555,11400574282943886073892),(1559,279807698175895011507852148768),(1563,37783101291044111051563044),(1565,990910129817288852),(1566,1531277205727518788),(1567,1153060607257723039),(1568,12986944727088862855199),(1569,1153058408301519001),(1571,122609976590540),(1572,136905372770488),(1574,1607818055877165076),(1576,544992733543399456),(1577,12987016787981905797152),(1582,12987070831176964505632),(1588,139104395911375),(1589,10330559509787811454981),(1591,1004420926617862174),(1592,139104395968702),(1598,13134590746619634556964),(1599,208915598639163),(1600,1531276106215890964),(1601,1135012121739755550),(1602,1153060607257665695),(1603,1135029716073283614),(1606,77380587534780337327210526),(1608,990910679573217413),(1609,139104932790456),(1613,1153058959735447774),(1614,118211795476633),(1618,169330495365149),(1625,139104932823228),(1626,139104932823101),(1627,1884342),(1630,972895731106570390),(1634,972894631594926228),(1636,237502900961340),(1638,1121514519011123350),(1646,1080994217999245484),(1647,1121518367436087431),(1648,1121528813937500375),(1650,972895731106242695),(1652,1153054010657857726),(1666,13577312605488242360361),(1667,1711436585126035509),(1670,1441205211233746973),(1679,9482630857770965188758),(1680,126454038454296),(1681,139104396026076),(1687,126457663250599),(1694,3763419542005146181638),(1697,138553901154391),(1699,11806479210458009477145),(1700,34156250045217882449068076),(1703,131956831232041),(1712,140754468716764),(1716,136904298913976),(1720,1441185969176043549),(1721,4464580457792821968916),(1726,139104396042430),(1727,7464798320405253631385951831597073),(1730,136904768757944),(1738,12987016787981436035104),(1743,1044962122512392367),(1747,89464348038143194538647559),(1756,1121518367436087494),(1757,136354877866071),(1769,16644751542),(1776,1121515609998917656),(1779,3136225748696426610713),(1781,75566055071195379098886291),(1783,139103053660317),(1793,968375087236694163),(1796,1126030763625996460),(1797,12987070831177568526367),(1799,132506655170726),(1801,1130507972356915350),(1802,37783101318059662709833774),(1807,224854221955118),(1808,6490680587498127771642425996730393),(1809,1441205211233648665),(1810,1711436585126027349),(1812,544997681345667104),(1817,84116263829534),(1824,1044961022799651021),(1827,544992733677715504),(1830,1441205211233591313),(1831,8449599695888791535749),(1835,1085494518890291359),(1837,49183728011373275545993400808215035908),(1838,139103320850462),(1839,8264573720276410548248),(1843,3023169),(1844,49187358565167906820731697376048496644),(1847,1387137825308483604),(1849,126454038192152),(1851,217707530518559),(1856,27203708975711765798494254),(1858,1085497268072390852),(1862,1121518367771648213),(1866,222105442885678),(1870,8412399899736201928725),(1873,140754468593854),(1878,139104395968732),(1879,15436529751),(1884,14966947999),(1886,1884247),(1888,1139543212447031479),(1894,123709890871453),(1898,126459139006569),(1899,8264843990133075779605),(1903,68725181227028),(1905,633901772937351095292698001564),(1911,6715317473097328017428),(1921,1787946096174227460),(1922,213859239821343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36541cc8c410bf9 0xe741f7807c8203 0x21b43fa841107ca 0x2d7c640407d8dba) (w 0x37bc2d9807d1386 0x1a84325871b0a72 0x604248867d0d1e 0x10441da83e513e6)) (q (w 0xd42738c231b2a 0x21b43fa8313064a 0x21a4427886313aa 0x18b436e886b13b6) (w 0x26a03ec6ef008e 0x9fc1c581730a3e 0x7c0148063072e 0x11c36d807d00c7))) (q (q (w 0x1f619280350062 0x1a841758a890d05 0x14e429d83f70c96 0x27cc20885b30922) (w 0xed43fa89db109e 0x38a4436886b10d2 0x18b418980290dba 0x15f42d486af0896)) (q (w 0x180401a804700fa 0x131a03ec6ef064a 0x1c6c29c8def1dae 0x19f434786a10c96) (w 0x218c4ea86ef0302 0x308c1da8869109e 0x1fd4189841107ca 0x26e31686dd10da)))) (q (q (q (w 0x16a4357844b01d9 0x3b4031809a81db 0xc9401a80470db6 0x1162031c07d0062) (w 0xc427383250862 0xd403188b912b2 0xfbc70a4063808e 0x98c640407d9882)) (q (w 0x270c15b82e7052e 0x1b1437f86d300fa 0xf942be84710e6e 0x10442d98af9076a) (w 0x139c21d8ab31846 0x21b43dc87f50626 0x31fc4ea886b13b6 0x18b436e88631316))) (q (q (w 0xc436d87510a8e 0x1f603186fb008e 0x1b4c04dc01f1229 0x31ba03ec07d0062) (w 0x45e00f80ed8412 0xf14155813311c1 0x1b6c1898c230ea2 0x1e543fa88af0df6)) (q (w 0x1f4231411d90da 0x18b408e86dc82e7 0x7c031807d008e 0x13d40b98031007e) (w 0xf1473b403f80fa 0x8043fb8c230822 0x1f623080638626 0x21b43ca87f5126a))))) (q (q (q (q (w 0x12b208ec62d0dba 0xfbc098416982d2 0x10443dd864d078a 0x27400f88b11846) (w 0x4c61898063114e 0x1e544c5884f126a 0x21b443188690fea 0xd4023862d0dba)) (q (w 0x1a1c49a417380f6 0x1b7443687f50626 0xfc02384610c5a 0x1e543fa807d006a) (w 0x18b401a86dd10da 0xfc0b9807d808e 0x22c02441738062 0xfc2ca817305be))) (q (q (w 0x5340354049808e 0x1240b9891511b6 0x2492035c031007e 0x12403d8a6b1dde) (w 0x5ce01f803500d6 0x7c0cdcbe91845 0x1b7443687f502e6 0x12403d80470c5a)) (q (w 0x1b4c0358031007e 0x1ae04f89348093 0x22841f681310239 0x22e41e3889f0442) (w 0x308c20883e5074a 0x1e543fa81fb0626 0x213c431898b10da 0x27e31686dd10d2)))) (q (q (q (w 0x55c273811d025d 0xcc3ab878502a2 0x28140af81610162 0x1fd411586f3178a) (w 0x7ec04f8c6b0f72 0x18b436e886d0f2a 0x1f472e806a823b 0x12404f811d0da6)) (q (w 0x11c018803f006a 0x10441598d3c80d7 0x18042738275025e 0x1ebc3c281570066) (w 0x2c40198a9f0eae 0x2f14502815f02c2 0x1ee43fa822b0de6 0xce3ca81fb18d6))) (q (q (w 0x1b7443687f50335 0x1ac03d80330c5a 0x1240fd8031013e 0x18b401a86dd10da) (w 0x22a019c047007e 0xcc4984035843e 0x7040ac81788067 0x314421883b5115a)) (q (w 0x754189801f089a 0x251431680311232 0x1b4c02386d10066 0xbec1f58296807f) (w 0x5d41ba813d04d2 0x1e92024c1d50382 0x1bf4027824d0b7e 0x34c350829b052e)))))) (q (q (q (q (q (w 0xf1415b82eb05ce 0x18e1ce831300c6 0x24d43a08151074d 0x1244568c6b00c6) (w 0x308c20883b507ca 0x1e543dc89d5109e 0x21b443188690fea 0x7c189862d0dba)) (q (w 0xc402386d11232 0x76c3698033007e 0xcea018c9270066 0x23c73b80cf1826) (w 0x86454d87f51c46 0xef436e886d0f2a 0x147c095403384f6 0x1d8c2918806807f))) (q (q (w 0x35cc02780cf162e 0x21b43ca8a9b02be 0x21ac4ed82650732 0x314a031c62d0dba) (w 0x2e4031406b8a96 0x1e5454d839904ca 0x21ac4ed806b10da 0x18e101862d0dba)) (q (w 0x1ee2d1818f0049 0x132440285450839 0x1dbc00180d50126 0xe43189d510da) (w 0x24d203ec7531269 0x11c0188b9d1afa 0x27e63880308117 0x31442d983b5017d)))) (q (q (q (w 0x24ac435820913b6 0x15f404580310dba 0x2c61f28935013e 0x22ea05cc7e91269) (w 0x31c461f8c6f060e 0x112205fc9350e7e 0x4e410e80a5028a 0x237c377873f050e)) (q (w 0x246449a88ad118e 0x84c62840a5817e 0xeb2069c3bf1256 0xadc17382ff017e) (w 0x38410c827b0236 0x1fd43dc876f1286 0x1b74069886d014a 0xf94018808b1256))) (q (q (w 0x2fe0588047034a 0x1acc1da8ee30345 0x67439f809f0afa 0x29449a85490426) (w 0x27e0d280311cbe 0x1fa449284310319 0xc41a0827b076a 0x2382069c047034a)) (q (w 0x46e4a289590312 0x27c08d808b01a5 0xf9401880b1017e 0x151c5c1408b834a) (w 0x22c49583c10412 0x2c61e08b82813f 0x223c18f8e410d71 0x7143e384491026))))) (q (q (q (q (w 0x11c30c85a91712 0xf2c46d80310d0a 0x9ac30c8915173a 0x2c410d809f07ca) (w 0x38c04580470a8e 0x994266409f9256 0x276c3e18ab31c16 0x218c43583c51316)) (q (w 0x2c610486dd18a2 0x1894459814b0961 0x34e04e8812817f 0x16da05fc047017e) (w 0x2acc705826503ba 0x1e544c587f31076 0x39dc3fb878d0f26 0x245405f8b83078a))) (q (q (w 0xfa41f782090162 0x11c1f280310d32 0x38cc453411b8a8e 0xb9c3d38e68823b) (w 0x2acc23882b70be6 0x317405985e1078a 0x48413d821918d6 0x276c43687b90f2a)) (q (w 0x218c4c58c7f10d6 0x1642095c5470dba 0xa6c61e8e25001e 0x11c417389c3052e) (w 0x1e2455985b3056e 0x4ac08e801f15f2 0x27544c589db18fe 0x218c43587f50f72)))) (q (q (q (w 0xc434c86dd10da 0x46c2738547008e 0x5a2007c08b013e 0x9641c5804101f6) (w 0x16a40a689af05c2 0xee44728be7056e 0x2e0c2188121078a 0x24540ea801f017e)) (q (w 0x139c08d800f0c4a 0x27c02386fb07ca 0x251a007c08b0a8e 0x18943158949013a) (w 0xfbc36889190162 0x96c456404187d2 0x1a64368812b11be 0x11c020847d0062))) (q (q (w 0x238c12d88b08163 0x22fa05fc521013a 0x10c207dc0470c4a 0x18ac05f80fb0da2) (w 0x10423e80b10c4a 0x27c023808b001e 0x504087400f9256 0xa74173802e8083)) (q (w 0x2392017c23f158a 0x311a045c9670cba 0x1cfc6388c6900e6 0x2c622b82a4813f) (w 0x262c0eb80770e0d 0x1b4c00740778a8e 0x1c042a882a4801f 0x1a140c640bf8e06))))))) (q (q (q (q (q (q (w 0x1d1c1d285950e72 0x3c1f280fb8062 0x43c367807c821f 0x1f636883e50062) (w 0x1fd420989050e05 0x43e431898b10da 0x1b3c48f84b51165 0x21b43ca8e770fee)) (q (w 0x46e36e810f080a 0x1b3c5f3842311c9 0x1bec36e810f0236 0x1bd434284490946) (w 0x165439b87390d86 0x3c24f80470e8e 0x46e03e83e50062 0x262c0188699017d))) (q (q (w 0xfbc1f486dd10c6 0x1243fb88ac817f 0x1261da83c1080a 0x1b441f28e77017e) (w 0x1b7443687b90f2a 0x2f408740bf808e 0x167405184230946 0x1b7405f80a391be)) (q (w 0xc43a386d107ca 0xf9402440bd801e 0xbc13981b48093 0x124209801f158a) (w 0x28c48c8e770f56 0x1fd43ca87b90ede 0x1d1c1f286dd10da 0x246405e80470062)))) (q (q (q (w 0x3c368807d0236 0x3c45ce402f8da6 0x186401880470093 0x16545f2407d9252) (w 0xbc16089290e8e 0xf9400786d100fa 0x824052400f8062 0x24ac2088e230426)) (q (w 0x21c167402f8062 0xb40fb808d094e 0x223446c813b065a 0x3934104811706de) (w 0xf1c00f88c11236 0x102c0fd802f0782 0x1b7443687f50822 0x1b440078031008e))) (q (q (w 0x243446c402d8da6 0x323448e40879452 0x24bc25f826c811b 0x14e4049808d158a) (w 0x1fa43348c9b0e3a 0x1ee401886ef0e7e 0xed443189d50ede 0x21b43fa840b076e)) (q (w 0x24e00780470dba 0xa52051cc831249 0x82404380a30126 0x21b43fa84110062) (w 0xf2049c00f0dba 0x28c2d48c6f060e 0x104449582090126 0xc436e886d0fea))))) (q (q (q (q (w 0x2a2049c02d001e 0x60c2bb81eb08be 0x36c03d80250572 0x45c446808711b2) (w 0x246c726820906de 0xf041e3801f1182 0x1fd4208840b03f6 0xc402386dd10da)) (q (w 0xb400780930df6 0x383c23b8256804b 0x963698024805b 0xba03dc07f1269) (w 0x24641fe801f0782 0x104410488df0816 0x1fd4017c6d3128a 0x3c01286dd10da))) (q (q (w 0x34408840258da2 0xbc018873f0412 0xef4495801f126a 0x1fd4208840b078a) (w 0x1b4400786dd10da 0xe12012c0250582 0x2a84100889d1576 0xed403689250146)) (q (w 0x312017c4110816 0x16543a380b50106 0x3ec2aa802e8107 0x11c012800f0062) (w 0x21e00f8be0805f 0x3c018802f0326 0xbe3688929004a 0x1122049c3c11c8d)))) (q (q (q (w 0x1d1c24f87370dea 0xe541c840a98b2a 0xe5c508816e816b 0x142c36286f70132) (w 0x3fc43387330a72 0x2d4224849d0d16 0xed45f1882f0152 0x104420581fb003e)) (q (w 0x21b443187f51316 0x11c01887470db6 0x24c36e85950df6 0x960078025005e) (w 0x24c012808708f9 0x96369800f005e 0xbe17683c10fbd 0x21e0238b9d0049))) (q (q (w 0x258202bc0571269 0x186401880571d82 0x34a02bc0470c56 0x21c4958057005e) (w 0x11c012800f122a 0xb6016891c801f 0x1f2007c6d3001d 0x3e00780250da2)) (q (w 0xf46388b8b1a45 0x9639f8307190a 0xbe10482190149 0x276c49580250319) (w 0xc436e82df10d6 0x75c63f80b0804b 0x118c4c585470506 0xc2c18285e10d32)))))) (q (q (q (q (q (w 0x28a03ec6dd10c6 0x21e1fe88bb060e 0x82443b83b50171 0x9465283e5010e) (w 0xc416f807d1256 0x1b74436876f001e 0xa440ec4025808e 0x276c43687a10b0e)) (q (w 0x27c0c6407d90d6 0x3432049c031004a 0x24943f48355076a 0x24d204cc5e10d32) (w 0xf9404c8a29052a 0x1fd4018892b0126 0x24e01286dd10da 0x1dc2038ab30935))) (q (q (w 0x1f0c3af87ff108a 0x1de4c5854718fe 0xfe0a685a9007d 0x22bc01f823b11c1) (w 0x1fd436d814b007f 0x276c03b886d0f2a 0xc2c36e886310d6 0xc434c85e1060a)) (q (w 0x6c00780470622 0x23241da8b668133 0x1dcc43b866503c2 0x6c04c83e51452) (w 0x24c03b891b112a 0x218c43589db004a 0xc44182830b0dba 0xc0c0188699008e)))) (q (q (q (w 0x232a012c5e1001e 0x16da049c961060e 0x1f43e087e5089e 0x276c4318c41030e) (w 0x22a03ec79910d6 0x1d8403e80a51b4e 0x32943dc802f0006 0xedc201823f097e)) (q (w 0x202470f88011d2a 0xc436e886d0ede 0x1b440078047060a 0x21c001807c805f) (w 0x3a54400802f080e 0x202420183b71c3e 0xc465289150126 0x21b43b7800f060a))) (q (q (w 0x65a001c0470dba 0x1cc03f84490e62 0x1cfc634809f0312 0xc44958003126a) (w 0x126a001c0250bbe 0x195c2c587ff0136 0x151c03b8c7f05da 0x262c18583050622)) (q (w 0x1b7443589db10c6 0x1ce0ff8950805f 0xc1436d8041007d 0x21b43ca87f50616) (w 0x6c00780470dba 0xd8402c8258807f 0x50406d81c1044e 0x2384464823b115e))))) (q (q (q (q (w 0xf941fe83fb0ee6 0x2254039801b007e 0x1e54001802f1236 0x1b7443688630fea) (w 0x11c18883050616 0x9400780310d32 0x1b4c0238b9d089a 0x10ac1b684488007)) (q (w 0xc4342873f18d2 0x1dbc0018ca5126a 0x1a1403d86dd10da 0x1b4449480310006) (w 0xbc023401b8da6 0x6c00780310d32 0x245200dc92b0da6 0xc369802580ae))) (q (q (w 0x295c069402f8036 0x6c1498003122a 0xbc2a38047001e 0x2472001c92b0da6) (w 0x24d200dc92516fe 0x3b34072402f9a46 0xbc40178539070e 0x11c3a383030db6)) (q (w 0xc0188165001e 0x2341f28d70805f 0xbc4b08093074a 0xc00d85950e8e) (w 0xa3c49a402f8062 0xba020c031007f 0x1b7443688630fea 0x1654018801b0082)))) (q (q (q (w 0x18bc4b0401b8006 0x6c34280f10ed6 0x24d200dc0030062 0xc400d894716fe) (w 0x24d200dc0030da2 0x1dbc40483b500da 0xc448a803f10da 0xc2ca801b008e)) (q (w 0x6e36889290dba 0x944b38b7f12b5 0x11c00d86250c56 0x6e36980030062) (w 0xbc44618ecd0219 0x11c012c6db111e 0xc43a3800f0606 0x92017c0030b2a))) (q (q (w 0xc4401887470606 0x11c0018595001e 0xb7c0b2801b1202 0x1122012c0030062) (w 0x4242b585390726 0x2aec2548369021a 0x165437d8747111a 0xbc03388a8807f)) (q (w 0x3c02383110036 0x262c01f814902ca 0x11c18886dd10c6 0x3c18180030036) (w 0x8ea012c0250062 0x12d447188b10402 0x265c39c802d1cae 0xb62ca87470d0a)))))))) (q (q (q (q (q (q (q (w 0x395c454823b11b5 0x7fc01f8149003e 0x1fd43ca898b005a 0x6c36e886d10c6) (w 0x11c18583050622 0x3c4317800f0606 0x3e01280310006 0x11c00786190091)) (q (w 0x38c36980310006 0x296c1d94003924e 0x31a452e8eac801f 0x6ec1a5401b90a6) (w 0xdda012c65103aa 0xcd4006402d848a 0x1944280837d0866 0x275c454402f841e))) (q (q (w 0xfe00183830063 0x19cc61d8deb0891 0x341da83f714c6 0xf94514843312e2) (w 0x12cc328802f0a02 0x174c19282810dde 0x6cc3c340418006 0x6c41fb8cdd0572)) (q (w 0xb5c29b888f05a2 0x8400e84490956 0xa040838c3b0842 0x21ac4ed8d7f064a) (w 0x1bbc36e8869109e 0xe0c01f8041000e 0x230c00185d30966 0x21b43b7803f1366)))) (q (q (q (w 0x24c449a892b0dba 0xb645928a6c803b 0x12cc6a383e5005e 0x262c43687f5064a) (w 0xc01f86dd10c6 0x942020c92b0706 0x388c0af8303009a 0x21b43ca87f50432)) (q (w 0x19440df892b0dba 0xf94514836b022a 0x1a3c21681810a02 0x12cc01f8041003a) (w 0xe0c0018325041e 0xfe5738c90803b 0x2bdc47786510006 0xc941c1801d0a06))) (q (q (w 0x182200ec0030966 0x1844006872d066a 0x1774328802f09a6 0x7430c862705b2) (w 0xc942598383041e 0x42c012401d8006 0xd6470183d1001a 0xe0c012c20f0376)) (q (w 0x760018325003a 0x24ac43687f51a8d 0xf9449a88a90dba 0x7a410786110f8e) (w 0x7400d83250d0a 0xbe1c1800313ae 0x1a2c1998d2f06f9 0x2c22020ce0913f6))))) (q (q (q (q (w 0x1060208e130416 0x1f1c1be868b1a5d 0x199410a85f90d92 0x283a020c5010082) (w 0x8947278b4108fe 0x51c5b180cb001a 0x12cc0208115029e 0x4c4c5824a8083)) (q (w 0x278457682c10fda 0x1041f28a291a8e 0x29441e082191186 0x24ac30e8ed51152) (w 0x7400d8699126a 0x18641c1800313ae 0x178c1254041805e 0x278457688910026))) (q (q (w 0xb046a387ed1316 0x38241f280291256 0x1b043e389af0782 0x18444ca89351152) (w 0x18640208685041e 0x7400d8699005e 0x4e001838313ae 0x51c006810b0695)) (q (w 0x7540dd8359001e 0x3e00183830026 0x4b40e88baf0cf5 0x1ccc37b81f50646) (w 0x1943458bf503c6 0x23bc00d84b3066e 0x1d1c14486ad0a06 0xbe0f480f08027)))) (q (q (q (w 0xebc03a805f014d 0x275c0fa832f045e 0x4c1fa8a2907fa 0x1d1c032828911de) (w 0x1ab41d18881090e 0xbc19b8bf50ace 0x29a009c5030966 0xc8c10284290042)) (q (w 0x20e43e5822f06ca 0x1bdc52d816303ea 0x1ccc2b3801303c6 0x2204221868b17ea) (w 0xcdc43a8065090e 0xe8c3568289005e 0x3c3a388ef0a06 0xc259801d0036))) (q (q (w 0x4e0188002801f 0x1e200ec14d0059 0x9ec01983b5077e 0xd7400989350626) (w 0x2fac36e8869109e 0xe0c4988325001e 0x18c46d40139256 0x1b6c3a882ab1152)) (q (w 0xe0c4eb80130df6 0x86498800f0006 0xf04034803b0825 0x4c1c186db0626) (w 0x18b436e886d0fea 0x4e010800f12aa 0xc009801b1269 0x3c0c2bc8b168037)))))) (q (q (q (q (q (w 0x39dc06e80cf0f2a 0x25c4047886d0616 0x8610c86dd04f6 0x2e3437a855f0321) (w 0x19947428b570096 0x367c2ee84770d62 0x12cc30c88130796 0x236a016c00f0006)) (q (w 0x25c401083e502d6 0xf044618325005a 0x1b6c0f688a914a2 0xc1c189d70026) (w 0x4e495801b001e 0xc4c03583991c41 0x10c4192401b84ca 0x3c27389d71152))) (q (q (w 0x24ac00983830006 0x12cc57b803e801f 0x51c00683250a06 0x140c25983a311de) (w 0x3e001800f0706 0x5dc103872510a1 0x13c41be86c90666 0x15bc247885309de)) (q (w 0x4e2d2859f0892 0x6f2016c9231875 0x50410782bb1c06 0x22a4192850703fa) (w 0x1ac2017c0030966 0x177449185fb042a 0xc30c86271b3e 0x3b54331804a8063)))) (q (q (q (w 0x167c224800309a6 0xee30c800f0b4a 0x1ca41fa81f5149d 0xec36484270e62) (w 0x16942cf84490c32 0x331201dc235001e 0xfe25985070206 0x9600180250649)) (q (w 0x1f143e48c150631 0x314443b83ef1e0a 0xf043dd82c70926 0x218c4c5886d0fea) (w 0x1b7443589db04ca 0x11e50689348083 0x24b2017c02f0705 0x13740658a5f083e))) (q (q (w 0x15bc1df8cc51262 0x11c49a88c310a6 0x16942cf84490966 0x11e0018507001e) (w 0x11c1e08e291261 0x8fc2f588088093 0xabc272892d082a 0x12e1e0857101fa)) (q (w 0x15f40258aef1185 0x3c2d2859f0892 0x204a025c0030a0e 0x12c026cb9d0182) (w 0x167c22480030092 0x22a4023800f0b4a 0x8243ed402f805e 0x22a2017c00f005e))))) (q (q (q (q (w 0x1124001802f007e 0xbe00785a50b3e 0xc94140820f0025 0x16d448a8041126a) (w 0x1b7443589db0da6 0x167c224844b0afa 0x3c3ed80030b4a 0x188401883828027)) (q (w 0xc2cf85a50966 0x83c1af4031801e 0x18640188383064a 0x4e00784ef0026) (w 0x83c3288b0d0379 0x24d4192848f1922 0x16d448a85390082 0x21ac4ed86d30b66))) (q (q (w 0x112c2be84b30dba 0xc2d2859f0892 0x106009800f0fb6 0x15c408280f50019) (w 0xe0c528803b1186 0x1040188853126a 0x16942cf84490026 0x4e0178003001e)) (q (w 0xc4c49a88531261 0xc01080330782 0xc60268bea8043 0x167c22487db0042) (w 0xc007802f0b4a 0x80c3ed40138026 0x4c01283828043 0x96007802f0042)))) (q (q (q (w 0x201c42984911261 0x35c29f8f03126a 0x32c4618d7316fa 0x16d429c802d0532) (w 0x21ac3ca89db0b66 0x112c2be86dd10da 0xd0449187db0892 0x8400984e7004a)) (q (w 0x1694001859f005e 0xc0128031001e 0x3c2d2859f0892 0x3e00785951256) (w 0xfdc03086730d5d 0xbd4377837b041e 0x123c27882f507b2 0x321c00e88ea8027))) (q (q (w 0xc5a00ec9250146 0x324a010c6ed1cce 0x24cc0f981290026 0x1d6c00881608027) (w 0x1fb43f78f0313aa 0x201c187895f0332 0x38410c802b0f82 0x284c12183428023)) (q (w 0x104c3c787ed1e06 0x201c18789f91c3e 0x8640708491182a 0x4e29c8012804b) (w 0x379a015c0df10b5 0x4a2016c219196a 0x24cc01683ed0fb6 0x22a2016c9150a72))))))) (q (q (q (q (q (q (w 0x4c01689330056 0x31a406489b68027 0x14e400989330e92 0x11944db4013924e) (w 0x4c74681a90d5e 0x4a2009c5391266 0x174094402b8b52 0x14e4016cc69136e)) (q (w 0xd4c33983a0805f 0x4a4659873d0d5e 0xbc018c001136e 0x4e49980130a72) (w 0x303a016c02d0061 0xc60f986511a3e 0x14142598c91122a 0x2b7c4cf8ce51d1a))) (q (q (w 0x236a019c4b30a0a 0x16bc01483c11056 0x2b7c07e80cb0066 0xb0a019ce8d0b52) (w 0x23043288031046a 0x401e88bb1056 0x324401985a90a0a 0x32c74685050966)) (q (w 0x14e42a783c115be 0x4c4998c07126a 0xce0e686e68063 0x4e00980311269) (w 0x187a018c1f30635 0x248c496823f189a 0xf0449781190b4a 0x32c20a85050002)))) (q (q (q (w 0x249c74681a915be 0x14e400985471266 0x74c74a878e8077 0x161c3e0801107de) (w 0x4201ec0e10432 0x352452382110922 0x69c1de83b702b6 0xc4c070821914be)) (q (w 0x39bc24140418c46 0x1fb43f88a13109e 0x1ee472d40478626 0x28ac42183bd076e) (w 0xa8a024c3130c3e 0xef41db871b1a92 0x12e1898a5f076a 0x11c427867f1a09))) (q (q (w 0x1aba023c6230fe2 0x1bbc094873d1436 0x14341c4817a809b 0x24cc000892e80af) (w 0x8fc2d08c7c80b3 0x29ec1da893b0412 0x4a4659804d0c96 0x13da02ec93f136e)) (q (w 0x12cc377873d009a 0x14e449a805d0a0a 0x174016893480bb 0x24cc01d80130a72) (w 0x19fc352405d80b2 0x12442085b1100e 0x1ee442a8b5904e6 0x14ec30f8843107a))))) (q (q (q (q (w 0x130c07380d50a8a 0x2472024c6230626 0x1434621805f8dae 0x15a030ce9d0eb2) (w 0x13403040578282 0x12649a85390092 0x2d0c2868c4307cd 0x1260708049116a)) (q (w 0x124016c02d09c5 0x102024c4c10a72 0xd2020c313007a 0x227402088eb190e) (w 0x249411f862300a6 0x276c04840358dae 0x3414010885d07de 0xef41db84971a92))) (q (q (w 0x7ec1138a5f113a 0x22e41c48057003a 0x14ec0008925006a 0x12436b86230a8a) (w 0xac014804a803b 0x216a010c5af0dde 0x3b402540298712 0x8401486ef0252)) (q (w 0x14ec29c86d7003a 0x9200ec0490a8a 0x124400883ef07d2 0x19fc1f48e808023) (w 0x8447118c230d02 0xc4c01e8011008e 0x1b2c15340218c46 0x9628681410552)))) (q (q (q (w 0x238a010c2190041 0x134458402b8056 0x134010802a806b 0x13402f4021806a) (w 0x7449a80210052 0x14e429d85450092 0x8fc6138344803b 0x13432583b512ba)) (q (w 0x744b589b71966 0x130401680490a72 0xec009853900ba 0x24d2009c0591266) (w 0xec4998013005e 0x112425180b68027 0x7628480bb027e 0x17440cf81950225))) (q (q (w 0x863a280850b2a 0x5fa014c4d11229 0x24aa005c0010016 0x401040138026) (w 0x4c00ec01d0a12 0x402009c9330a72 0x164c038402193b6 0x3104008402b8b1a)) (q (w 0xb610c8d950b6e 0x275443083a902c1 0x20c43fa87950ede 0x33a2016c02d1076) (w 0xf04297402f8b4a 0x321401688da806b 0x1cf410c87e3122a 0x38449880010026)))))) (q (q (q (q (q (w 0x22a44998505124e 0x141445489270692 0x24cc284892b1266 0x1fd45048818805b) (w 0x16dc617883b0cfa 0x442c08b3e8077 0x1b5c48a8c8511b6 0x864189803b092a)) (q (w 0x44978d4f0e7a 0xd24008c0e11262 0x24ac28288a9124e 0x24cc0098509005a) (w 0xee063800c805b 0x46401ec73d0111 0x7cc65b40418002 0x1260008c93008f))) (q (q (w 0x24bc27981f317b1 0x112c2bd404b8002 0xa2c400899f0836 0xf9418487c503e6) (w 0x351c20983bb122a 0x1fd43b786d70196 0x91c43f81a909c2 0x8c61b8707082a)) (q (w 0x10ec025892d164a 0x130425982190782 0x46449788a90b5e 0x12449a89310002) (w 0x1345718926809b 0xb40098049126a 0x249a024c9331152 0x272412f803d0022)))) (q (q (q (w 0x24cc00080130232 0x4602488a9005a 0x24c445482190069 0x4c0248011126a) (w 0xd60f984f28023 0x1d141ad84df0051 0x24cc000892b0b2a 0xaa008c011005a)) (q (w 0xa82015c59317ba 0x12cc2868141199a 0x245406580a0805b 0x32740168ad311b6) (w 0x230c06589f6805b 0xb44938ca515c2 0x1dbc4278a19111e 0x105443f887b1256))) (q (q (w 0xf040118d07000a 0x186c6498935164a 0x16c4978931125a 0x4009827701be) (w 0x4449981350a1a 0x9412f8836800b 0x2f64011c50d0002 0x40088005125e)) (q (w 0xf0452c40059266 0x31a442984488023 0xbc1b58ccc805b 0x2492017c743181e) (w 0x249a01ec917012a 0x8fc00840498692 0x205c065892d126a 0x6bc061802d005e))))) (q (q (q (q (w 0x1f9c60785cf0232 0x1d0c00084b30a0a 0x24f456e89668023 0x4023830c805b) (w 0x16bc36b803c805f 0x4017802d0062 0xad4022402d8022 0xc1c1da89271186)) (q (w 0x17840088219138e 0x1240168c490186 0xa4499402f8022 0xdfc50e89268063) (w 0xb40088031060e 0x4c4998005005e 0x24cc00280110092 0xf3449540118026))) (q (q (w 0x6bc670892a8027 0x15ac2358216805b 0x1aac003844903f2 0x265c2e186a90d16) (w 0xdac5e18bb10d86 0x1ba404180c302ca 0x742ca8ce106b6 0xb44958509027e)) (q (w 0x1d0c00080110026 0x1e4548933000a 0x46014850d1885 0x24cc00280070e86) (w 0x1e36a8928800b 0x350a009c0011d79 0x24a200ec9290002 0x1a2c52e4005800a)))) (q (q (q (w 0xb642988731ac2 0x1600280131265 0x2462009c20b06e9 0x3c494402f801e) (w 0x1436880050063 0x174c25e8cbc800b 0x141c259832904ba 0x36ea01ec005126a)) (q (w 0x4da022c005013a 0x374a023c0050a26 0x1260028103073e 0x1402485130085) (w 0xc201ec935007a 0x1b441eb40318da2 0xb92007c00f000a 0x1414025400b8016))) (q (q (w 0x12608582dc8087 0x102026c00f1265 0x10649a804d0a0a 0x1b544b2809d1ba5) (w 0x140078041129a 0x14c020801c80a7 0x62c24485d2803b 0x18ec3f48d23005a)) (q (w 0x3482016c73d0cc2 0x1044948001007a 0x734517403d80a6 0x26da02bc005002a) (w 0x3a8c75c85d30cda 0x9c41f28bf70ff6 0x230c106873d06ba 0x49c498873d0662))))))))) (q (q (q (q (q (q (w 0xb60028057005a 0x15e00281b91229 0x24ba013c0271255 0x402b8027005a) (w 0x1400a8032804f 0x74013803c805b 0x7602080531252 0x9e09180f702e1)) (q (w 0x9a019c0050091 0x1b4c4994027800a 0xa7a017c6d1005e 0xec406b8125019a) (w 0x222a01ec20d16fa 0x6ec12782ad07e2 0x2532020c005046a 0x337c0064045808a))) (q (q (w 0x22a409a803f0d5e 0x24a4002804d0066 0xfe02684c11bc2 0x8c4137803b141d) (w 0x173a01dc0050966 0x9c2024c04d0a0a 0x14e5fb88db023e 0x16a401d8a850101)) (q (w 0x24c408c821900a6 0x12cc00086fb1256 0x449789150a0a 0x2ebc52180968077) (w 0x1d1403286e50012 0x121400080ab0a0a 0xdc00280ef1b72 0xac66f8a85001a)))) (q (q (q (w 0xcc024803b027e 0x7437d85050086 0x13401f83e1009a 0x2602680011d5e) (w 0xe3c01380410019 0x5f40ea83cf03be 0x3122013c005009a 0x14004804d02fa)) (q (w 0x1340e680268057 0x59c0058928804f 0xce002817d03aa 0x12dc01bc2d50019) (w 0x2b41748bfd1452 0x5f40ea83cf0656 0xee002804d07ba 0x5f40ea83cf0065))) (q (q (w 0x140048027009a 0x1d6c4ed803c8067 0x230c61187ef0fe6 0x1bec454893117d2) (w 0x274c0a18036807b 0x140be81d507fa 0x9c01d803c806f 0x134023802b0066)) (q (w 0x1400e8009003e 0x54c05787828077 0x136c16a804f00a2 0xed401b8a290f1e) (w 0x8dc1d98179022a 0x67419580ad05d2 0x26ec498803d0626 0x353c0ea83cf0982))))) (q (q (q (q (w 0xcc2738001004e 0x1b6c023817d0056 0x74004801f009a 0x2a00ec0050076) (w 0x140be81d50a0a 0x740f282288017 0x7541e780270016 0x14026800902fa)) (q (w 0x80c3c980208013 0x7600489268017 0x8648a84d10099 0x1fcc00d89750265) (w 0xc4c0aa85af0016 0x2e10c85470876 0x5c200dc00502dd 0x1407b4027800a))) (q (q (w 0xce002810a8057 0x75201bc0050491 0x14116403b800a 0xfe0028232807b) (w 0x8f2021c00501f1 0x141204047800a 0x13e00282548093 0x99a028c00504c1)) (q (w 0x1441c4053800a 0x166002834080af 0xba202dc00505a5 0x14179405d800a) (w 0x186002834e80bf 0xe32031c0050701 0x140dc4065800a 0x1a600281ee80cf)))) (q (q (q (w 0xd8a035c0050139 0x141e8406d800a 0x1ce00280d880e3 0xbea03ac00501e5) (w 0x140be4077800a 0x1ee00283c880f3 0x77a00ac0050029 0x140db407d800a)) (q (w 0x7e002801e80ff 0x5b2040c0050375 0x142744083800a 0x21e002838e810b) (w 0x88a044c00505ed 0x14180408b800a 0x160028358811b 0x12a016c74f0059))) (q (q (w 0x1464025408f8a12 0x1b4499404b8012 0xc45b406d9152 0x24e0e880408123) (w 0x2449f88ab00ee 0x204044808700fa 0x82c18e40778042 0x25a44b681d100a2)) (q (w 0x21c040807d0076 0x2d0c02740958042 0x840078095039a 0x184042800c809f) (w 0x186010808100fa 0x1403080090121 0x18445a8c490042 0x2160108081000a)))))) (q (q (q (q (q (w 0x22dc4b4809300c1 0x246010808700fa 0x1040308edf00c5 0x2140718091039a) (w 0x32c043807d00ee 0x13c01080810112 0x3c624894080c7 0x24fc01080810012)) (q (w 0xa1420740778012 0x14944e181cf030a 0x2cc0d5847108a6 0x1fb4418879d0d2e) (w 0x151c075815d1992 0x32c1da895711a2 0x1dc031801f0112 0x124273800f009e))) (q (q (w 0x1f40e8831d0416 0x84043803b0102 0x24c401080811892 0x22c2548018810b) (w 0x7443a38165065e 0x14042808f12d2 0x55401080810112 0x8200cc00f00c6)) (q (w 0x2046248045808a 0x21600c800f0042 0x554042804b12d1 0x18e00c800f00c6) (w 0xec02f80750019 0x17e01080810112 0x6600780190089 0xb4020807b0699)))) (q (q (q (w 0x1dc0318019039a 0x32c043807d009e 0x6601080810112 0x3c4a080170069) (w 0x5e01084e70012 0xc7410580511269 0x21c01d808100fa 0xb6010804d039a)) (q (w 0x6140e7830f081d 0x230c46d81ab04ca 0x1e742bf80b30922 0x15466487ed1062) (w 0x22a4495854701d6 0xec00b81a1005a 0x2240658087076a 0x18400f80190102))) (q (q (w 0x16010800500be 0x16002808f0099 0x84035800f07c5 0x14025400f800a) (w 0x1f40e6804100c2 0x3614010800f010e 0x84040800f039a 0x13403c8c48800b)) (q (w 0x2f42007c9310042 0x14c1f9825900ba 0x534023804300e2 0x1e4002806b0012) (w 0x9445440098042 0x24aa00bc021009a 0x5c03389350016 0x1340078005003a))))) (q (q (q (q (w 0x2446d40058042 0x134002801702aa 0x8402680791ad2 0x1ac49786d51252) (w 0xcc00640058042 0x1fc01340098056 0x164739400b8066 0x3402b84ce801f)) (q (w 0xec1fd8012801b 0x2400640138102 0x20c1b9803c801b 0xde41ba80391452) (w 0x2c02d800d046a 0x2e00980810076 0xa006c02f1265 0x5e00285df0016))) (q (q (w 0x9c1b980390011 0xc51480830036 0x5c107837906ea 0x24cc00680810076) (w 0x24c2004c0290007 0x14496892f00e6 0x5418d8930801b 0x19404640178006)) (q (w 0xc00a8049007e 0x249a009c0090026 0x2400085df0016 0x3a2005c0050006) (w 0x1de403740199622 0x31f450c82cb006e 0x1e7441f884f035a 0x21e443d84170832)))) (q (q (q (w 0x32c38389ed10fe 0x2c944618be90c36 0x24d4496892f001a 0x1304033801309c6) (w 0x400b86990016 0x7c01d8003002a 0x24a2006c0050012 0x2fa46b485530032)) (q (w 0x24ac0368b251186 0x4c00a831b0016 0x1b6c0048067126a 0xe002800d0006) (w 0x24aa004c0311265 0x1400188a900b2 0x139c00487430022 0x412f80688017))) (q (q (w 0x14001800b0012 0x139c000800e801b 0x423480050006 0x246c02c88a6801f) (w 0x22008c003000a 0x139c0068011001e 0x3e0118002801b 0x3c27380591151)) (q (w 0x3449580050006 0xa2001c0090016 0x240018d6900f2 0x24000892f000e) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h36 h44 h58 h59 h64 h100 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2751764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z783 32),(R Z1600 u96 96),Z2594⟩,⟨⟨(R Z296 u69 69),Z3881,(R Z296 u69 69),(R Z296 u69 69)⟩,Z980,(R u101 Z1988 101),Z2813⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,Z1180,(R Z2222 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z617,Z1423,Z2386,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,Z807,Z1756,Z2652⟩,⟨⟨Z396,Z3919,Z396,Z396⟩,Z1020,Z2047,(R Z2881 u64 64)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1220,Z2276,(R u127 Z3240 127)⟩,⟨Z681,(R (R Z1470 u25 25) u61 61),Z2421,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2691⟩,⟨⟨(R u65 Z446 65),Z3945,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1076,Z2117,(R u121 Z2939 121)⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2335,(R u127 Z3293 127)⟩,⟨Z719,(R u32 Z1513 32),Z2468,Z3522⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,(R Z930 u81 81),(R u101 Z1934 101),Z2790⟩,⟨⟨Z475,Z3972,Z475,Z475⟩,Z1129,(R Z2167 u122 122),Z3096⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4146,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),Z2365,Z3325⟩,⟨Z755,(R Z1550 u96 96),Z2541,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z787 32),(R u32 (R Z1627 u28 28) 32),Z2632⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,(R Z985 u81 81),(R u101 Z1998 101),Z2839⟩,⟨⟨Z504,Z4041,Z504,Z504⟩,(R u32 Z1191 32),Z2255,Z3187⟩,⟨(R Z644 u5 5),Z1430,(R Z2405 u63 63),Z3427⟩⟩,⟨⟨⟨Z87,Z3750,Z87,Z87⟩,Z816,(R (R Z1761 u97 97) u100 100),Z2660⟩,⟨⟨Z403,(R (R Z3928 u36 36) u100 100),Z403,Z403⟩,Z1036,Z2057,Z2886⟩,⟨⟨Z524,(R (R Z4104 u36 36) u100 100),Z524,Z524⟩,(R Z1233 u96 96),(R u101 Z2307 101),(R u127 Z3247 127)⟩,⟨Z693,(R u85 Z1484 85),(R u127 Z2427 127),Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z904 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2699 u100 100)⟩,⟨⟨Z455,Z3952,Z455,Z455⟩,(R u21 Z1081 21),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z555,Z4126,Z555,Z555⟩,Z1317,Z2342,Z3301⟩,⟨Z724,Z1519,Z2475,Z3545⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3862,(R Z191 u100 100),(R Z191 u100 100)⟩,Z936,(R u101 Z1939 101),Z2794⟩,⟨⟨Z481,Z3978,Z481,Z481⟩,(R u21 Z1143 21),(R (R Z2192 u41 41) u44 44),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z597,Z4162,Z597,Z597⟩,Z1372,Z2369,Z3333⟩,⟨Z761,(R u32 Z1556 32),(R (R Z2563 u49 49) u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,Z792,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2642 u123 123)⟩,⟨⟨Z346,Z3907,Z346,Z346⟩,Z1001,Z2019,(R u127 Z2850 127)⟩,⟨⟨Z509,Z4047,Z509,Z509⟩,(R u32 Z1199 32),Z2262,Z3198⟩,⟨Z651,Z1440,Z2412,Z3436⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z826 u96 96),Z1810,Z2675⟩,⟨⟨(R u1 Z408 1),Z3932,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1041,(R Z2063 u100 100),Z2898⟩,⟨⟨Z539,(R (R Z4110 u36 36) u100 100),Z539,Z539⟩,(R u121 Z1271 121),(R u101 Z2316 101),(R u127 Z3257 127)⟩,⟨Z700,(R u85 Z1493 85),Z2450,Z3506⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,Z921,(R u37 Z1908 37),Z2766⟩,⟨⟨Z463,Z3958,Z463,Z463⟩,(R u85 Z1104 85),Z2148,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z559,Z4133,Z559,Z559⟩,Z1331,Z2346,(R Z3316 u96 96)⟩,⟨Z742,Z1536,Z2482,Z3569⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3868,(R Z271 u5 5),(R Z271 u5 5)⟩,Z945,(R u37 Z1960 37),Z2798⟩,⟨⟨Z489,(R (R Z4022 u36 36) u100 100),Z489,Z489⟩,(R u85 Z1157 85),Z2203,(R u121 Z3137 121)⟩,⟨Z607,Z1381,Z2373,Z3341⟩,⟨Z772,(R Z1579 u63 63),Z2580,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z796 32),Z1732,Z2647⟩,⟨⟨Z372,Z3914,Z372,Z372⟩,(R Z1013 u28 28),(R Z2033 u36 36),Z2859⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,Z1205,(R Z2271 u100 100),(R Z3207 u122 122)⟩,⟨(R Z669 u69 69),(R Z1446 u96 96),(R u127 Z2416 127),Z3447⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,Z894,(R (R Z1815 u97 97) u100 100),Z2682⟩,⟨⟨(R u65 Z437 65),Z3938,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1060 85),(R u121 Z2102 121),Z2908⟩,⟨⟨Z544,Z4115,Z544,Z544⟩,Z1288,Z2329,(R u127 (R Z3262 u123 123) 127)⟩,⟨Z710,(R u32 Z1504 32),Z2462,Z3515⟩⟩,⟨⟨⟨Z172,Z3829,Z172,Z172⟩,Z925,(R u37 Z1912 37),Z2771⟩,⟨⟨Z471,Z3965,Z471,Z471⟩,(R u85 Z1109 85),Z2158,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z587 u44 44),Z4139,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1339 u122 122),Z2358,Z3320⟩,⟨Z748,Z1546,Z2486,Z3589⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,Z969,Z1983,(R Z2803 u117 117)⟩,⟨⟨Z496,Z4026,Z496,Z496⟩,(R u85 Z1168 85),(R Z2217 u123 123),(R u121 Z3150 121)⟩,⟨Z613,(R Z1391 u123 123),Z2377,Z3375⟩,⟨Z776,Z1596,(R Z2589 u122 122),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,Z784,(R u32 Z1608 32),Z2626⟩,⟨⟨Z320,Z3895,Z320,Z320⟩,Z981,(R u101 Z1995 101),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z501,(R (R Z4038 u36 36) u100 100),Z501,Z501⟩,Z1182,Z2250,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z618,Z1424,Z2387,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,Z1757,Z2654⟩,⟨⟨Z400,Z3922,Z400,Z400⟩,Z1023,Z2051,(R Z2883 u64 64)⟩,⟨⟨Z520,Z4062,Z520,Z520⟩,Z1221,(R u37 Z2278 37),(R u127 Z3241 127)⟩,⟨Z690,(R u85 Z1475 85),(R u127 Z2424 127),Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3783,(R u65 Z127 65),(R u65 Z127 65)⟩,Z900,(R u101 Z1889 101),(R Z2696 u100 100)⟩,⟨⟨(R u65 Z447 65),(R (R Z3949 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1077 21),Z2135,(R u121 Z2940 121)⟩,⟨⟨Z550,Z4122,Z550,Z550⟩,(R (R Z1313 u25 25) u58 58),Z2339,(R u127 Z3295 127)⟩,⟨Z721,(R u32 Z1514 32),Z2469,Z3524⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,(R Z932 u81 81),(R u101 Z1936 101),Z2791⟩,⟨⟨Z476,Z3973,Z476,Z476⟩,(R u21 Z1131 21),(R Z2168 u122 122),Z3097⟩,⟨⟨Z592,Z4150,Z592,Z592⟩,Z1368,Z2366,Z3327⟩,⟨Z756,(R Z1552 u96 96),Z2554,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z789 32),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2636⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,Z989,(R u101 Z2000 101),(R u127 Z2840 127)⟩,⟨⟨Z505,Z4042,Z505,Z505⟩,(R u32 Z1193 32),Z2256,Z3188⟩,⟨Z645,Z1434,(R Z2408 u63 63),Z3432⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,Z818,Z1765,Z2662⟩,⟨⟨Z404,Z3929,Z404,Z404⟩,Z1037,(R Z2058 u100 100),Z2892⟩,⟨⟨Z529,(R (R Z4105 u36 36) u100 100),Z529,Z529⟩,(R Z1234 u96 96),(R u101 Z2310 101),(R u127 Z3251 127)⟩,⟨Z694,(R u85 Z1487 85),(R u127 Z2428 127),Z3501⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,(R Z906 u17 17),Z1905,Z2753⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u21 Z1082 21),(R (R Z2143 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z556,Z4129,Z556,Z556⟩,Z1325,Z2343,Z3302⟩,⟨Z735,Z1525,Z2476,Z3564⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3863,(R Z192 u100 100),(R Z192 u100 100)⟩,Z941,(R u101 Z1940 101),Z2795⟩,⟨⟨Z484,Z3979,Z484,Z484⟩,(R u21 Z1144 21),Z2197,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z599,Z4163,Z599,Z599⟩,Z1373,Z2370,Z3334⟩,⟨Z764,(R u32 Z1558 32),(R (R Z2565 u49 49) u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3692,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z793 32),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2644 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3908,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1002,Z2020,Z2851⟩,⟨⟨Z510,Z4048,Z510,Z510⟩,(R u32 Z1200 32),Z2265,Z3204⟩,⟨(R Z665 u69 69),(R Z1441 u96 96),Z2413,Z3437⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u96 96),Z1811,Z2677⟩,⟨⟨(R u1 Z411 1),Z3933,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1044 21),(R u121 Z2093 121),Z2900⟩,⟨⟨Z541,(R (R Z4111 u36 36) u100 100),Z541,Z541⟩,(R u121 Z1274 121),(R u101 Z2320 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z701,Z1496,(R (R Z2458 u44 44) u64 64),Z3509⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,Z922,(R u37 Z1909 37),Z2767⟩,⟨⟨Z465,Z3959,Z465,Z465⟩,(R u85 Z1106 85),Z2152,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,(R Z1336 u122 122),Z2348,Z3317⟩,⟨Z743,Z1543,Z2483,Z3570⟩⟩,⟨⟨⟨Z284,Z3873,Z284,Z284⟩,Z946,(R u37 Z1961 37),Z2799⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,(R u85 Z1158 85),Z2205,(R u121 Z3138 121)⟩,⟨Z610,Z1384,Z2374,Z3342⟩,⟨Z773,Z1591,Z2583,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z797 32),(R (R Z1734 u33 33) u36 36),Z2648⟩,⟨⟨Z382,Z3915,Z382,Z382⟩,(R Z1014 u28 28),(R Z2034 u36 36),Z2860⟩,⟨⟨Z516,Z4056,Z516,Z516⟩,Z1214,(R Z2273 u100 100),(R Z3209 u122 122)⟩,⟨(R Z670 u69 69),Z1447,Z2417,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,Z896,(R u37 Z1873 37),Z2684⟩,⟨⟨(R u65 Z440 65),Z3940,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1062 85),(R u121 Z2106 121),Z2909⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,Z1305,Z2330,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z712,Z1507,Z2464,Z3517⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,Z926,(R u37 Z1913 37),(R Z2776 u53 53)⟩,⟨⟨Z472,(R (R Z3969 u36 36) u100 100),Z472,Z472⟩,(R u85 Z1111 85),Z2161,Z3052⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4141,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1340 u122 122),Z2359,Z3321⟩,⟨Z749,(R Z1547 u96 96),Z2487,Z3591⟩⟩,⟨⟨⟨Z288,Z3877,Z288,Z288⟩,Z970,(R u101 Z1985 101),(R Z2804 u117 117)⟩,⟨⟨Z497,Z4030,Z497,Z497⟩,(R u85 Z1169 85),(R Z2219 u123 123),Z3158⟩,⟨Z614,(R Z1392 u123 123),Z2379,Z3378⟩,⟨Z777,(R u127 Z1597 127),(R Z2591 u122 122),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3663,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u32 Z785 32),(R u32 Z1609 32),Z2627⟩,⟨⟨(R Z324 u5 5),Z3896,(R Z324 u5 5),(R Z324 u5 5)⟩,Z982,(R u101 Z1996 101),(R u127 Z2837 127)⟩,⟨⟨Z502,Z4039,Z502,Z502⟩,(R u32 Z1187 32),Z2252,(R (R Z3183 u58 58) u61 61)⟩,⟨Z621,Z1428,Z2389,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,Z810,Z1758,Z2656⟩,⟨⟨Z401,Z3923,Z401,Z401⟩,Z1025,Z2052,(R Z2884 u64 64)⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,Z1224,(R u37 Z2291 37),(R u127 Z3245 127)⟩,⟨Z691,(R u85 Z1481 85),(R u127 Z2425 127),Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,Z901,(R u101 Z1891 101),(R Z2697 u100 100)⟩,⟨⟨(R u65 Z449 65),Z3950,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1078 21),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,(R (R Z1314 u28 28) u58 58),Z2340,(R u127 Z3296 127)⟩,⟨Z722,(R u32 Z1515 32),Z2471,Z3525⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z933 u81 81),(R u101 Z1937 101),Z2792⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,(R u21 Z1132 21),(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z593,Z4151,Z593,Z593⟩,Z1369,Z2367,Z3328⟩,⟨Z759,Z1553,Z2560,Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3680,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z790,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2639⟩,⟨⟨Z335,Z3902,Z335,Z335⟩,Z992,Z2009,(R u127 Z2841 127)⟩,⟨⟨Z506,Z4043,Z506,Z506⟩,(R u32 Z1196 32),Z2259,Z3192⟩,⟨Z647,Z1435,Z2409,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,Z821,Z1808,Z2665⟩,⟨⟨Z405,Z3930,Z405,Z405⟩,Z1039,(R Z2060 u100 100),Z2896⟩,⟨⟨Z534,(R (R Z4106 u36 36) u100 100),Z534,Z534⟩,(R u121 Z1265 121),(R u101 Z2311 101),(R u127 Z3252 127)⟩,⟨Z697,(R u85 Z1488 85),Z2430,Z3503⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R Z908 u17 17),(R u37 Z1906 37),Z2764⟩,⟨⟨Z460,Z3954,Z460,Z460⟩,(R u21 Z1085 21),Z2144,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z557,Z4130,Z557,Z557⟩,Z1326,Z2344,Z3304⟩,⟨Z737,Z1532,Z2478,Z3566⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3864,(R Z193 u100 100),(R Z193 u100 100)⟩,Z943,(R u101 Z1941 101),Z2796⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,Z1154,Z2200,(R Z3103 u123 123)⟩,⟨⟨Z603,Z4165,Z603,Z603⟩,Z1375,Z2371,Z3337⟩,⟨Z770,(R u32 Z1559 32),(R Z2567 u58 58),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z794 32),Z1712,(R Z2645 u123 123)⟩,⟨⟨(R Z350 u69 69),Z3909,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1010 u28 28),Z2025,(R u127 Z2852 127)⟩,⟨⟨Z512,(R (R Z4053 u36 36) u100 100),Z512,Z512⟩,Z1201,Z2268,(R Z3205 u122 122)⟩,⟨(R Z666 u69 69),(R Z1442 u96 96),(R u127 Z2414 127),Z3439⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z828 u96 96),(R (R Z1813 u97 97) u100 100),Z2678⟩,⟨⟨(R u1 Z417 1),Z3936,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1046 21),(R u121 Z2096 121),Z2906⟩,⟨⟨Z542,(R (R Z4112 u36 36) u100 100),Z542,Z542⟩,(R u121 Z1277 121),(R u101 Z2322 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z707,Z1500,(R (R Z2460 u44 44) u64 64),Z3510⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3827,(R Z163 u36 36),(R Z163 u36 36)⟩,Z923,(R u37 Z1910 37),Z2768⟩,⟨⟨Z469,Z3963,Z469,Z469⟩,(R u85 Z1107 85),Z2154,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,(R Z1337 u122 122),Z2354,Z3318⟩,⟨Z746,Z1544,Z2484,Z3572⟩⟩,⟨⟨⟨Z285,Z3874,Z285,Z285⟩,(R Z962 u17 17),(R u37 Z1962 37),(R Z2801 u117 117)⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,(R u85 Z1166 85),Z2211,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z611,(R Z1389 u123 123),Z2375,Z3351⟩,⟨Z774,(R u127 Z1592 127),Z2586,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,Z804,(R (R Z1735 u33 33) u36 36),Z2649⟩,⟨⟨Z384,Z3916,Z384,Z384⟩,(R Z1015 u28 28),Z2045,Z2871⟩,⟨⟨Z517,Z4057,Z517,Z517⟩,Z1215,(R Z2274 u100 100),(R Z3210 u122 122)⟩,⟨Z671,(R u21 Z1449 21),(R u127 Z2418 127),Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,Z897,(R u37 Z1875 37),Z2686⟩,⟨⟨(R u65 Z441 65),Z3943,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1066 85),(R u121 Z2109 121),Z2910⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2332,(R u127 Z3291 127)⟩,⟨Z714,(R u32 Z1511 32),Z2466,Z3519⟩⟩,⟨⟨⟨Z178,Z3831,Z178,Z178⟩,Z927,(R u101 Z1932 101),(R Z2777 u53 53)⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,(R u85 Z1112 85),(R Z2164 u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4144,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1341,Z2361,Z3322⟩,⟨Z751,(R Z1548 u96 96),(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨Z291,Z3878,Z291,Z291⟩,Z971,(R u101 Z1986 101),Z2806⟩,⟨⟨Z498,Z4031,Z498,Z498⟩,(R u85 Z1170 85),(R Z2220 u123 123),Z3178⟩,⟨Z615,(R Z1393 u123 123),Z2382,Z3380⟩,⟨(R u32 Z780 32),(R u127 Z1598 127),(R Z2592 u122 122),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z786,(R u32 Z1620 32),Z2630⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,(R Z983 u81 81),(R u101 Z1997 101),Z2838⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,(R u32 Z1190 32),Z2253,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z643 u5 5),Z1429,Z2391,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3747,(R u65 Z71 65),(R u65 Z71 65)⟩,Z814,(R (R Z1760 u97 97) u100 100),Z2658⟩,⟨⟨Z402,Z3924,Z402,Z402⟩,Z1035,Z2053,(R Z2885 u64 64)⟩,⟨⟨Z522,(R (R Z4103 u36 36) u100 100),Z522,Z522⟩,(R Z1230 u96 96),(R u101 Z2304 101),(R u127 Z3246 127)⟩,⟨Z692,(R u85 Z1482 85),Z2426,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,Z903,(R u101 Z1895 101),(R Z2698 u100 100)⟩,⟨⟨(R u65 Z450 65),Z3951,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1080 21),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1316,Z2341,(R u127 Z3298 127)⟩,⟨Z723,(R u32 Z1516 32),Z2473,Z3540⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3861,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z934 u81 81),(R u101 Z1938 101),Z2793⟩,⟨⟨Z479,Z3977,Z479,Z479⟩,(R u21 Z1140 21),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,Z1370,Z2368,Z3331⟩,⟨Z760,(R u32 Z1554 32),(R (R Z2562 u49 49) u58 58),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z791 32),(R (R u32 Z1630 32) u64 64),(R Z2641 u123 123)⟩,⟨⟨Z344,(R (R Z3906 u36 36) u100 100),Z344,Z344⟩,Z995,Z2011,(R u127 Z2849 127)⟩,⟨⟨Z507,Z4046,Z507,Z507⟩,(R u32 Z1197 32),Z2261,Z3193⟩,⟨Z648,Z1436,(R u127 Z2411 127),Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z824 u96 96),Z1809,Z2674⟩,⟨⟨Z406,Z3931,Z406,Z406⟩,Z1040,(R Z2062 u100 100),Z2897⟩,⟨⟨Z538,(R (R Z4107 u36 36) u100 100),Z538,Z538⟩,(R u121 Z1268 121),(R u101 Z2313 101),(R u127 Z3253 127)⟩,⟨Z698,(R u85 Z1490 85),Z2435,Z3505⟩⟩,⟨⟨⟨Z149,Z3820,Z149,Z149⟩,Z920,(R u37 Z1907 37),Z2765⟩,⟨⟨Z462,Z3957,Z462,Z462⟩,(R u85 Z1103 85),Z2145,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z558,Z4131,Z558,Z558⟩,Z1328,Z2345,Z3307⟩,⟨Z740,Z1533,Z2479,Z3568⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3866,(R Z270 u5 5),(R Z270 u5 5)⟩,Z944,Z1957,Z2797⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,(R u85 Z1156 85),Z2201,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z605,Z1378,Z2372,Z3339⟩,⟨Z771,(R u32 Z1561 32),Z2579,Z3616⟩⟩⟩,⟨⟨⟨⟨Z61,Z3696,Z61,Z61⟩,Z795,Z1729,(R Z2646 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3910,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1011 u28 28),Z2031,(R Z2855 u117 117)⟩,⟨⟨Z513,Z4054,Z513,Z513⟩,(R u32 Z1202 32),(R Z2270 u100 100),(R Z3206 u122 122)⟩,⟨(R Z668 u69 69),(R Z1445 u96 96),Z2415,Z3446⟩⟩,⟨⟨⟨Z113,Z3762,Z113,Z113⟩,Z883,(R (R Z1814 u97 97) u100 100),Z2680⟩,⟨⟨(R u65 Z434 65),Z3937,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2100 121),Z2907⟩,⟨⟨Z543,Z4114,Z543,Z543⟩,(R Z1282 u81 81),Z2325,(R u127 (R Z3260 u123 123) 127)⟩,⟨Z709,(R u32 Z1501 32),(R (R Z2461 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3828,(R Z164 u36 36),(R Z164 u36 36)⟩,Z924,(R u37 Z1911 37),Z2770⟩,⟨⟨Z470,Z3964,Z470,Z470⟩,(R u85 Z1108 85),Z2156,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z567,Z4138,Z567,Z567⟩,(R Z1338 u122 122),Z2356,Z3319⟩,⟨Z747,Z1545,Z2485,Z3574⟩⟩,⟨⟨⟨Z286,Z3875,Z286,Z286⟩,Z967,(R u37 Z1972 37),(R Z2802 u117 117)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,(R u85 Z1167 85),Z2214,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z612,(R Z1390 u123 123),Z2376,Z3359⟩,⟨Z775,(R u127 Z1595 127),(R Z2588 u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,Z805,Z1755,Z2651⟩,⟨⟨Z388,Z3918,Z388,Z388⟩,Z1017,Z2046,Z2872⟩,⟨⟨Z518,Z4058,Z518,Z518⟩,Z1218,(R Z2275 u100 100),(R u127 Z3239 127)⟩,⟨Z678,(R u21 Z1455 21),(R u127 Z2420 127),Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3778,(R u65 Z125 65),(R u65 Z125 65)⟩,Z898,(R u37 Z1879 37),Z2688⟩,⟨⟨(R u65 Z443 65),Z3944,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2112 u97 97),Z2911⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2333,(R u127 Z3292 127)⟩,⟨Z718,(R u32 Z1512 32),Z2467,Z3521⟩⟩,⟨⟨⟨Z179,Z3832,Z179,Z179⟩,Z929,(R u101 Z1933 101),(R Z2778 u53 53)⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,Z1128,(R Z2166 u122 122),Z3095⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4145,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1358,Z2362,Z3323⟩,⟨Z753,(R Z1549 u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3602⟩⟩,⟨⟨⟨Z293,Z3879,Z293,Z293⟩,Z972,(R u101 Z1987 101),Z2812⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,(R u85 Z1171 85),(R Z2221 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z616,Z1422,Z2383,Z3384⟩,⟨Z781,(R u127 Z1599 127),(R Z2593 u122 122),Z3639⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
