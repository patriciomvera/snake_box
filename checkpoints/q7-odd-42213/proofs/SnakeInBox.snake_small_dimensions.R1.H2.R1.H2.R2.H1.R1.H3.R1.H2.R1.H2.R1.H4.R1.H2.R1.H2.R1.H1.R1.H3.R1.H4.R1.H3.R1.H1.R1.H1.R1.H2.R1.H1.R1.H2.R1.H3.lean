import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2750126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 97318121824393) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 17043571204103) (lf 123156577386536) (lf 17043571204103) (lf 17043571204103)) (lf 1080961229026328744) (lf 16846119067) (lf 2089087)) (node (node (lf 14429905047) (lf 876616) (lf 14429905047) (lf 14429905047)) (lf 1024045) (lf 1153045214430625952) (lf 3457327)) (node (lf 10805829777) (lf 963883583311200390) (lf 136904835899561) (lf 3539303))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 117112149942421) (lf 2056419)) (node (node (lf 7674566190327676371080) (lf 125356405981236) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973625493) (lf 1008927827197329612) (lf 141304358904033)) (node (node (lf 87970997764232) (lf 123159664394326) (lf 87970997764232) (lf 87970997764232)) (lf 140200551866551) (lf 1062975421309026468) (lf 3178821)) (node (lf 1351717) (lf 1925327) (lf 68727060930661) (lf 3408249))) (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 122060220809414) (lf 7852433461)) (node (node (lf 46732801122309) (lf 12214689846) (lf 46732801122309) (lf 46732801122309)) (lf 100617327796375) (lf 140202833862875) (lf 3547567)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 581699) (lf 1044962122311188646) (lf 3211601)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 69826572574799) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 1925283) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719401) (lf 1549304248956256328) (lf 17181909176)) (node (node (lf 117110136283269) (lf 1925187) (lf 117110136283269) (lf 117110136283269)) (lf 1116994424628740264) (lf 1843297) (lf 3227941)) (node (node (lf 122608365609119) (lf 16643981419) (lf 122608365609119) (lf 122608365609119)) (lf 125908377182341) (lf 62129454227497) (lf 3375457)) (node (lf 127005875298439) (lf 16040845519) (lf 8855513644349823500462) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 128104447385737) (lf 5704933395) (lf 958563)) (node (node (lf 113811198713999) (lf 15771959336) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 68725987057749) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 1015880) (lf 118209782210711) (lf 118209782210711)) (lf 1564735) (lf 15504023779) (lf 3408183)) (node (lf 15100813469) (lf 40136939708425) (lf 1117020816129425576) (lf 3342703))) (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 117112082825364) (lf 1859763)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 99517749035156) (lf 69825498701915) (lf 141303889133792)) (node (node (lf 101165808386184) (lf 15772336214) (lf 101165808386184) (lf 101165808386184)) (lf 140200551768223) (lf 108203214782563847118798918) (lf 3293511)) (node (lf 88253503491431971867082756) (lf 5436448837) (lf 68727060930605) (lf 3506553))) (node (node (node (lf 1543626759) (lf 1597603) (lf 1543626759) (lf 1543626759)) (lf 91277957943850287122137102) (lf 999917328870719638) (lf 8121147447)) (node (node (lf 99516339626131) (lf 12214829110) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552431766) (lf 123710025162911) (lf 3293455)) (node (node (lf 720662262378037388) (lf 131956697071716) (lf 720662262378037388) (lf 720662262378037388)) (lf 1630403) (lf 62129454243941) (lf 3424597)) (node (lf 30239321546759) (lf 6376005711) (lf 110620845065368920025317422) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 16644333688) (lf 40134926016521) (lf 40134926016521)) (lf 3288703017) (lf 6376087635) (lf 8523849851)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 123710025212065) (lf 3375401)) (node (node (lf 8191210140077751713934) (lf 17046683755) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630279) (lf 66528037642313) (lf 3514795)) (node (lf 8486322021408760414342) (lf 1712209) (lf 13577312605488510992464) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 10469998620) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 14295916691) (lf 974899)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 105180088500219139439820828) (lf 140204578824383)) (node (node (lf 10134659209) (lf 125358553464916) (lf 10134659209) (lf 10134659209)) (lf 4228309023) (lf 107598678076773038304280612) (lf 3522871)) (node (lf 303139) (lf 99135754491495030974873608) (lf 909419) (lf 3457393))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 6376054855) (lf 8121131109)) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (lf 11437512784544503578662) (lf 52232909938719) (lf 3227907)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 1144019321196232862) (lf 108203214782563847118569510) (lf 3424585)) (node (lf 125906229469349) (lf 7315497029) (lf 132507057823917) (lf 3375485))) (node (node (node (lf 10134560903) (lf 14228414548) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 6510272585) (lf 7986798679)) (node (node (lf 12147990677) (lf 14227767363) (lf 12147990677) (lf 12147990677)) (lf 136901614297269) (lf 140202699612375) (lf 3227927)) (node (node (lf 18144022454295) (lf 15435915366) (lf 18144022454295) (lf 18144022454295)) (lf 55531042054213) (lf 66528037642343) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 132507192058063) (lf 92368640737296))) (node (node (node (lf 11342520453) (lf 17046986878) (lf 11342520453) (lf 11342520453)) (lf 62125695639569) (lf 14967087323) (lf 8523833403)) (node (node (lf 10671546515) (lf 1597564) (lf 10671546515) (lf 10671546515)) (lf 1126004372998078618) (lf 123709890896033) (lf 3506473)) (node (node (lf 6509830175) (lf 139654083887216) (lf 6509830175) (lf 6509830175)) (lf 56630687883271) (lf 132506789404901) (lf 3391845)) (node (lf 22542605918217) (lf 62128917192777) (lf 141303419363565) (lf 10940022812)))) (node (node (node (node (lf 873787397950718084) (lf 92369580261406) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 8043744303020015894674) (lf 811091)) (node (node (lf 82209907429036952849055752) (lf 12080185396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 6863008549520194945170) (lf 123709890928845) (lf 1153061708313116862)) (node (node (lf 12416376969) (lf 131955623329876) (lf 12416376969) (lf 12416376969)) (lf 8523341855) (lf 128108474179749) (lf 3440961)) (node (lf 1351843) (lf 1794253) (lf 1958123) (lf 3391859))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 103367511432038389123694614) (lf 8389566549)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 93696104730988573316399126) (lf 69825364418591) (lf 3326211)) (node (node (lf 837756402579759250) (lf 15772418144) (lf 837756402579759250) (lf 837756402579759250)) (lf 401441) (lf 127008828350631) (lf 3195211)) (node (lf 125906229436549) (lf 15906513101) (lf 1957999) (lf 3473789))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 8120967253) (lf 1693419988264583272)) (node (node (lf 14295670933) (lf 15033172035) (lf 14295670933) (lf 14295670933)) (lf 12416622761) (lf 140202699579551) (lf 3522847)) (node (node (lf 86441664369572614550798350) (lf 15436054630) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 97926090784102505085681668) (lf 66527500754985) (lf 3391835)) (node (lf 127004935774343) (lf 14027448463) (lf 140203773452495) (lf 13087408144))) (node (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833321) (lf 14967070931) (lf 16846119099)) (node (node (lf 12282224791) (lf 14362001480) (lf 12282224791) (lf 12282224791)) (lf 434221) (lf 1013431976714698912) (lf 3244331)) (node (lf 10625756950164884652048) (lf 127008023109831) (lf 132506789404841) (lf 3359079)) (node (lf 10920940892388331929608) (lf 132506252353743) (lf 141303419314353) (lf 10469531676))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 1080978823360118928) (lf 9445818464106941382832)) (node (node (lf 43432789811215) (lf 125355600674856) (lf 43432789811215) (lf 43432789811215)) (lf 1080961229026328720) (lf 9224371956933029675162) (lf 14093884496544902529118)) (node (node (lf 118208171532435) (lf 1925192) (lf 118208171532435) (lf 118208171532435)) (lf 1024029) (lf 1859683) (lf 3391797)) (node (lf 15100813471) (lf 1035941177349128326) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 4630618117) (lf 10603790366) (lf 4630618117) (lf 4630618117)) (lf 1925307) (lf 121510330671253) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167217918116) (lf 1008927827197264028) (lf 141303956250849)) (node (node (lf 101165808402580) (lf 125358687682646) (lf 101165808402580) (lf 101165808402580)) (lf 140200551866527) (lf 1062977070777794724) (lf 3227973)) (node (lf 55528357437477) (lf 1794243) (lf 62129722662989) (lf 3424633))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 122060220809366) (lf 8523817079)) (node (node (lf 10537312403) (lf 15772074038) (lf 10537312403) (lf 10537312403)) (lf 855785096552530086) (lf 123710025195679) (lf 3383707)) (node (node (lf 6241361947) (lf 126459138850916) (lf 6241361947) (lf 6241361947)) (lf 680003) (lf 1071984270166769830) (lf 3342673)) (node (lf 1368103) (lf 15906480269) (lf 69826572574767) (lf 3441023))) (node (node (node (lf 1122313) (lf 16107044899) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 1794139) (lf 16712007864)) (node (node (lf 7822230220957683957892) (lf 1597547) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 12986944728738600452128) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 16644923512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1026937276964839618) (lf 66527500738633) (lf 3408225)) (node (lf 6715398561535624495238) (lf 14966972559) (lf 9372026984762365821102) (lf 125353990062096)))) (node (node (node (node (lf 1335429) (lf 15771861020) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 6107586579) (lf 958515)) (node (node (lf 113810124955783) (lf 131952670539816) (lf 113810124955783) (lf 113810124955783)) (lf 3691405331) (lf 68725987057693) (lf 14093884494345342271550)) (node (node (lf 118209782145159) (lf 17046683720) (lf 118209782145159) (lf 118209782145159)) (lf 4228341815) (lf 8634112179769926238370) (lf 3424567)) (node (lf 123705863938193) (lf 5436416071) (lf 1117024664621465768) (lf 3375473))) (node (node (node (lf 9463472261) (lf 125354929586206) (lf 9463472261) (lf 9463472261)) (lf 368677) (lf 990909030104334484) (lf 1728691)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 101167217803412) (lf 69825498701911) (lf 3162371)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 860289795624386718) (lf 108203214782563847118798886) (lf 3342663)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 68726792429645) (lf 3539321))) (node (node (node (lf 2617434119) (lf 589859) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 6510272597) (lf 8523800679)) (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 855784546461073558) (lf 140202833862863) (lf 3490065)) (node (node (lf 990879889489084564) (lf 136354743648356) (lf 990879889489084564) (lf 990879889489084564)) (lf 1728707) (lf 66527500755045) (lf 3359063)) (node (lf 56628540153895) (lf 7449747535) (lf 110621361578709332567638062) (lf 85771570872336))) (node (node (node (lf 9731907719) (lf 1015843) (lf 9731907719) (lf 9731907719)) (lf 7583703085) (lf 8255168603) (lf 8389615707)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (lf 16845889723) (lf 141302345490641) (lf 3408169)) (node (node (lf 1318945) (lf 17047576702) (lf 1318945) (lf 1318945)) (lf 56630151028807) (lf 66528037642281) (lf 3539297)) (node (lf 8486322024707295297670) (lf 62127843434569) (lf 13577312605488510992432) (lf 9664692240)))) (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 14698602707) (lf 1007715)) (node (node (lf 82208726765350394861289480) (lf 100067638165556) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12550856883) (lf 123709890978005) (lf 1153061709118554334)) (node (node (lf 12416376981) (lf 126458065109076) (lf 12416376981) (lf 12416376981)) (lf 8523341879) (lf 107598678058756990325784612) (lf 3277117)) (node (lf 319523) (lf 12175328519692063703106) (lf 876643) (lf 3482023))) (node (node (node (lf 10000375941) (lf 136350046027806) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 6376054807) (lf 8121131093)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578646) (lf 69825364451359) (lf 3252619)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 1144019320927797406) (lf 128108608643271) (lf 3490121)) (node (lf 125905424130181) (lf 7315628109) (lf 130307497500845) (lf 3391869))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 8120967255) (lf 7986798647)) (node (node (lf 14295474325) (lf 14228676692) (lf 14295474325) (lf 14295474325)) (lf 12416639145) (lf 122610245099679) (lf 3277079)) (node (node (lf 52229017165847) (lf 15772467302) (lf 52229017165847) (lf 52229017165847)) (lf 55530236715013) (lf 62129454243913) (lf 3539287)) (node (lf 88859811120685952352403462) (lf 14027448519) (lf 132507192058031) (lf 98965710602256))) (node (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 7583703057) (lf 14832853203) (lf 8255135803)) (node (node (lf 12282159251) (lf 17046683715) (lf 12282159251) (lf 12282159251)) (lf 483381) (lf 141302345474209) (lf 3522857)) (node (node (lf 2214830097) (lf 16644014200) (lf 2214830097) (lf 2214830097)) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3424613)) (node (lf 57727649128487) (lf 53331750363153) (lf 132507192107217) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 1744981) (lf 811059)) (node (node (lf 79724190736521) (lf 116560312827956) (lf 79724190736521) (lf 79724190736521)) (lf 1482805) (lf 123709890928797) (lf 1148555359906676926)) (node (node (lf 12416458901) (lf 136353669906516) (lf 12416458901) (lf 12416458901)) (lf 69823216705591) (lf 1062977070778040516) (lf 3473729)) (node (lf 1368227) (lf 1925325) (lf 1925347) (lf 3539315))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 122609976631495) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015777091751) (lf 69825364353055) (lf 3350935)) (node (node (lf 981871590655615122) (lf 131956428636256) (lf 981871590655615122) (lf 981871590655615122)) (lf 175926021586976) (lf 131407143297191) (lf 3244363)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 69826572574823) (lf 3539325))) (node (node (node (lf 11208417415) (lf 15301640227) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 8120868937) (lf 141303956185273)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 136901614280873) (lf 140202699514015) (lf 3211553)) (node (node (lf 86441664369572614550765582) (lf 139653412798566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 125908377247941) (lf 57731273269289) (lf 3178845)) (node (lf 100617059360903) (lf 14966972615) (lf 140203773452463) (lf 9664266256))) (node (node (node (lf 95118293082253) (lf 11274879016) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 16846151899) (lf 1144052309766652090)) (node (node (lf 14429708439) (lf 15033172040) (lf 14429708439) (lf 14429708439)) (lf 434205) (lf 1153045214564941984) (lf 3260715)) (node (lf 10805829789) (lf 118211393151111) (lf 136904835915945) (lf 3408231)) (node (lf 10920940892388331913224) (lf 123709085573265) (lf 132506789224625) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402121) (lf 1728595) (lf 974965)) (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1466419) (lf 1810525) (lf 14093884496544902529086)) (node (node (lf 118209782145171) (lf 16107044936) (lf 118209782145171) (lf 118209782145171)) (lf 8389042205) (lf 6913040483) (lf 3522869)) (node (lf 123705863954577) (lf 44535120453701) (lf 1117024664621465828) (lf 3244399))) (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 120960574963908) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167217918100) (lf 995415378645057692) (lf 141304291852528)) (node (node (lf 101165137297544) (lf 126458199326806) (lf 101165137297544) (lf 101165137297544)) (lf 105015642808479) (lf 1892455) (lf 3293509)) (node (lf 55528894308389) (lf 1925339) (lf 62129722662957) (lf 3449251))) (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 118211594469526) (lf 8121147495)) (node (node (lf 12147925139) (lf 131953610063926) (lf 12147925139) (lf 12147925139)) (lf 855785096552530070) (lf 123710025162959) (lf 3178765)) (node (node (lf 6241394717) (lf 15301697636) (lf 6241394717) (lf 6241394717)) (lf 811075) (lf 1071983720075411622) (lf 3375445)) (node (lf 30239724216359) (lf 1695823) (lf 69826438291535) (lf 3473791))) (node (node (node (lf 40134925950983) (lf 16107462768) (lf 40134925950983) (lf 40134925950983)) (lf 3288719377) (lf 6376104027) (lf 140754200363192)) (node (node (lf 1237015) (lf 1925315) (lf 1237015) (lf 1237015)) (lf 516155) (lf 123710025212113) (lf 3211559)) (node (node (lf 8191210140627843104918) (lf 1015915) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 954875284410613892) (lf 66527500738601) (lf 3473761)) (node (lf 8486322024707362447522) (lf 16040714383) (lf 1974385) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 128104984289417) (lf 14430150867) (lf 1007735)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282405043) (lf 68725718556749) (lf 141304358887647)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8523341883) (lf 1876069) (lf 3473719)) (node (lf 15100813457) (lf 4899528713) (lf 1925227) (lf 3408241))) (node (node (node (lf 10000343173) (lf 126454441230366) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 120960574849172) (lf 137454121795762)) (node (node (lf 10403094675) (lf 12080611380) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 69825498701855) (lf 3187075)) (node (node (lf 10404369013426366930962) (lf 136353804124246) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1144019321196298414) (lf 108202919607636519910162470) (lf 3375433)) (node (lf 99517413531813) (lf 7315529805) (lf 110016824881924623630434348) (lf 3187075))) (node (node (node (lf 4764917767) (lf 1335368) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 5839167561) (lf 8523800663)) (node (node (lf 117110136283283) (lf 589891) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974313) (lf 123710025097375) (lf 3522833)) (node (node (lf 990879889489035404) (lf 15301836900) (lf 990879889489035404) (lf 990879889489035404)) (lf 1859779) (lf 57731273498697) (lf 3424599)) (node (lf 56628540203047) (lf 6375989319) (lf 110621361574202983892762670) (lf 86871082516496))) (node (node (node (lf 11342520455) (lf 1335420) (lf 11342520455) (lf 11342520455)) (lf 3288670225) (lf 6376087579) (lf 8389615675)) (node (node (lf 47832447049751) (lf 16644595832) (lf 47832447049751) (lf 47832447049751)) (lf 12550824091) (lf 141302345490593) (lf 3424553)) (node (node (lf 2214846493) (lf 136355548954736) (lf 2214846493) (lf 2214846493)) (lf 56630687899719) (lf 62129453998121) (lf 3342691)) (node (lf 1384489) (lf 62127843418185) (lf 13577312605488242360368) (lf 139647641436176)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 14430134419) (lf 1007699)) (node (node (lf 82209907429028706310520840) (lf 12080144436) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12282388627) (lf 123709890977949) (lf 1153061709118554302)) (node (node (lf 10805764233) (lf 14227955796) (lf 10805764233) (lf 10805764233)) (lf 4228243487) (lf 107598678076773038304034852) (lf 3375425)) (node (lf 417827) (lf 1695949) (lf 1007723) (lf 3539313))) (node (node (node (lf 11074117765) (lf 10604216350) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 5839052823) (lf 8121131061)) (node (node (lf 12013723795) (lf 12214403126) (lf 12013723795) (lf 12013723795)) (lf 11437512780695877238806) (lf 69825364418639) (lf 3260675)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (lf 516145) (lf 131407277777095) (lf 3539273)) (node (lf 99517413499013) (lf 14027432133) (lf 1080994218401956012) (lf 3416479))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 8120885321) (lf 7986667575)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (lf 136901614297257) (lf 140202699579599) (lf 3293467)) (node (node (lf 86440483642843358226989070) (lf 131956831289446) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 55531042086981) (lf 62129454243881) (lf 3227993)) (node (lf 100616656707719) (lf 14966989007) (lf 140203907735759) (lf 100065222246416))) (node (node (node (lf 756683911430455428) (lf 100066832859176) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030849705) (lf 16846135515) (lf 17114816731)) (node (node (lf 14429642899) (lf 17047249022) (lf 14429642899) (lf 14429642899)) (lf 483357) (lf 141302345375905) (lf 3162411)) (node (node (lf 6509830173) (lf 139654620758136) (lf 6509830173) (lf 6509830173)) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3457381)) (node (lf 10920940892388331929636) (lf 62127843385361) (lf 132507192074449) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 100066161770526) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 102762974726246480931749908) (lf 679987)) (node (node (lf 114908697059465) (lf 117659824472116) (lf 114908697059465) (lf 114908697059465)) (lf 11363716796102272647188) (lf 123709890863261) (lf 141304358969585)) (node (node (lf 12416458889) (lf 14228095060) (lf 12416458889) (lf 12416458889)) (lf 69823216672815) (lf 1062977070778040484) (lf 3522881)) (node (lf 1466531) (lf 1695939) (lf 2056427) (lf 3252619))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 118211661586583) (lf 7852564565)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 105784551419033653416149022) (lf 3449251)) (node (node (lf 981886983818403986) (lf 136354475212896) (lf 981886983818403986) (lf 981886983818403986)) (lf 1597507) (lf 1071984270166999238) (lf 3293515)) (node (lf 8412526040113757855906) (lf 15906480325) (lf 62129856897103) (lf 3359103))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 8120967241) (lf 17181909224)) (node (node (lf 117108525670533) (lf 15301640259) (lf 117108525670533) (lf 117108525670533)) (lf 16711622837) (lf 9371954918371161129118) (lf 3293473)) (node (node (lf 105014166282395) (lf 16107044971) (lf 105014166282395) (lf 105014166282395)) (lf 117111747289221) (lf 66528037642341) (lf 3211615)) (node (lf 127005875364007) (lf 16040714439) (lf 131407143362735) (lf 116557896908816))) (node (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 14967070875) (lf 8389501021)) (node (node (lf 12282159239) (lf 15301640264) (lf 12282159239) (lf 12282159239)) (lf 1024053) (lf 9445746397716005126304) (lf 3309867)) (node (lf 88521357631633) (lf 127007486173319) (lf 136905372803301) (lf 3424615)) (node (lf 97318121824421) (lf 132506252353741) (lf 9445818464107210014928) (lf 10469572636))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 128104984289445) (lf 6107603027) (lf 1007733)) (node (node (lf 113809185431687) (lf 11275165736) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 68725718605909) (lf 14093884496544902398014)) (node (node (lf 118208171532423) (lf 16643981384) (lf 118208171532423) (lf 118208171532423)) (lf 11658900732827557789724) (lf 106993846205060452603936802) (lf 3359031)) (node (lf 10805813393) (lf 4899528773) (lf 1080992019110461608) (lf 3285391))) (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (lf 401453) (lf 120960574963860) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828761849185206420) (lf 1826911) (lf 141304291786976)) (node (node (lf 101165808402568) (lf 14362173526) (lf 101165808402568) (lf 101165808402568)) (lf 140200551833775) (lf 61029808365639) (lf 3342661)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 68727060930637) (lf 3473785))) (node (node (node (lf 4764803079) (lf 1335363) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 122060220711062) (lf 8121147479)) (node (node (lf 14295408787) (lf 136351656640566) (lf 14295408787) (lf 14295408787)) (lf 828762948696850582) (lf 140202833862871) (lf 3211535)) (node (node (lf 121506840682651) (lf 15772450916) (lf 121506840682651) (lf 121506840682651)) (lf 1614019) (lf 1908841) (lf 3391829)) (node (lf 56628003282983) (lf 5436465223) (lf 69826438291503) (lf 3506559))) (node (node (node (lf 40134925950981) (lf 16643981347) (lf 40134925950981) (lf 40134925950981)) (lf 7583703087) (lf 6241869907) (lf 2056315)) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (lf 12819325107) (lf 141302345490653) (lf 3227943)) (node (node (lf 8191210140627843072142) (lf 1925244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1026932878448541828) (lf 57731139051561) (lf 3490145)) (node (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 62129856946225) (lf 131951059927056)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 14698586323) (lf 974931)) (node (node (lf 927837191354310790) (lf 11275305000) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550840499) (lf 68725718556701) (lf 141304358756543)) (node (node (lf 10805764245) (lf 123159530176596) (lf 10805764245) (lf 10805764245)) (lf 4228309039) (lf 107598678076773038304280644) (lf 3506487)) (node (lf 1335331) (lf 5436416009) (lf 893035) (lf 3441009))) (node (node (node (lf 11074084997) (lf 15771877406) (lf 11074084997) (lf 11074084997)) (lf 892973) (lf 1761367) (lf 8389599349)) (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 69825364451415) (lf 3195139)) (node (node (lf 87421711769747) (lf 14362312790) (lf 87421711769747) (lf 87421711769747)) (lf 1144019321196298398) (lf 108203214755541699262988326) (lf 3408201)) (node (lf 99517145063557) (lf 6241755205) (lf 132507057823949) (lf 3219847))) (node (node (node (lf 9597689991) (lf 14227767331) (lf 9597689991) (lf 9597689991)) (lf 11879702671) (lf 8120885333) (lf 8523800631)) (node (node (lf 10537312389) (lf 1597512) (lf 10537312389) (lf 10537312389)) (lf 12416639157) (lf 140202833862815) (lf 3211543)) (node (node (lf 1302559) (lf 139653278580836) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 57731273498665) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 140203907735783) (lf 10939924496))) (node (node (node (lf 9731907717) (lf 17046683683) (lf 9731907717) (lf 9731907717)) (lf 7583703081) (lf 104576584825608357357961242) (lf 8523833435)) (node (node (lf 10256777031044682629126) (lf 1015875) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16845856923) (lf 141302345474257) (lf 3457321)) (node (node (lf 2214846481) (lf 16107143280) (lf 2214846481) (lf 2214846481)) (lf 56630687948871) (lf 66527500509225) (lf 3375461)) (node (lf 26940786663461) (lf 62127843418129) (lf 13577312604388730732592) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 14698569875) (lf 1007667)) (node (node (lf 82209907429036952849072136) (lf 13087703092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550824083) (lf 121510733455517) (lf 1153061709118423230)) (node (node (lf 12416458903) (lf 15772319828) (lf 12416458903) (lf 12416458903)) (lf 8523341871) (lf 130307766132933) (lf 3408193)) (node (lf 811043) (lf 1679555) (lf 1941739) (lf 3359091))) (node (node (node (lf 13221601413) (lf 139648580960286) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 52232641372183) (lf 8389566565)) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (lf 11437512784544503480342) (lf 52232641437727) (lf 3293443)) (node (node (lf 120407060603027) (lf 15033262176) (lf 120407060603027) (lf 120407060603027)) (lf 516129) (lf 128108608413863) (lf 3162443)) (node (lf 125906229502117) (lf 14832771277) (lf 1067481769849749676) (lf 3441021))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 6510256201) (lf 2039929)) (node (node (lf 14295408773) (lf 14362894422) (lf 14295408773) (lf 14295408773)) (lf 16711622839) (lf 122609976598687) (lf 3359007)) (node (node (lf 86441664369572614550798358) (lf 136354877866086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55531042021381) (lf 66527500755017) (lf 3293529)) (node (lf 127005875314855) (lf 16040730831) (lf 140203907735727) (lf 9664225296))) (node (node (node (lf 9887797121271134789636) (lf 11274838056) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030849681) (lf 14832853147) (lf 17114816699)) (node (node (lf 10671546503) (lf 14227767368) (lf 10671546503) (lf 10671546503)) (lf 1024059) (lf 1153045214564942032) (lf 3195179)) (node (node (lf 6509830161) (lf 17046683772) (lf 6509830161) (lf 6509830161)) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3539301)) (node (lf 10920940888539839889416) (lf 101553310987325458780586000) (lf 141303419347153) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 121510330785989) (lf 111830139851395718072385586)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716973740197) (lf 121510330736797) (lf 141304358969569)) (node (node (lf 828750302433935496) (lf 139652204838996) (lf 828750302433935496) (lf 828750302433935496)) (lf 69823216672799) (lf 1044961022799544484) (lf 3547567)) (node (lf 1859747) (lf 1794255) (lf 1941613) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 122609976533143) (lf 7852564533)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 105015642841255) (lf 123710025195735) (lf 3514795)) (node (node (lf 981886983952621714) (lf 15033401440) (lf 981886983952621714) (lf 981886983952621714)) (lf 565315) (lf 1071984270166999206) (lf 3342667)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 62129856897071) (lf 3383707))) (node (node (node (lf 13356032135) (lf 1335403) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 1549304248285167688) (lf 140754200363192)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 16711622825) (lf 9371950412022486253726) (lf 3178789)) (node (node (lf 105014166282391) (lf 16108052592) (lf 105014166282391) (lf 105014166282391)) (lf 125907840311429) (lf 62129454227529) (lf 3318163)) (node (lf 127005338427527) (lf 13893165199) (lf 140203773255855) (lf 117657408552976))) (node (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 797232803100295312) (lf 14698569883) (lf 14020088513050675347548)) (node (node (lf 14429642887) (lf 15435874376) (lf 14429642887) (lf 14429642887)) (lf 368669) (lf 1153045214564843680) (lf 3326251)) (node (lf 123705863954589) (lf 127008023044231) (lf 132506789388457) (lf 3457383)) (node (lf 101716705222823) (lf 123709085556881) (lf 8892402629997261095088) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e622e845911ed 0x25ee4868453121d 0x25ec22c844f1241 0x36c0da82aa92f7) (w 0x25f614682c4836b 0xc7c4bfc6690d0d 0x8cc0a449818c9e 0x183c30a86869307)) (q (w 0x18563da87708c1f 0x135422047718f1a 0x1d2e3df874a930b 0x261e297861b0569) (w 0x26024c4c7bf0e0d 0x1ed43d9498b895a 0x26362dd86848f67 0xaca4c7c6230d25))) (q (q (w 0x1c3c4c8c6870c2e 0x1d4435e86bf0f86 0x130c1d346bd8e9a 0x32c00c46bf899a) (w 0x264e21284270076 0xaca4cac623084d 0x26660768997850e 0x1ef24cdc0fb0885)) (q (w 0x267e3d8899d8f7e 0x268607880f70031 0x19fc4d1c7b30f19 0xb6c33149a58bd2) (w 0x26a60c18126934f 0x1e7a4d5c5050a51 0x109a4d6c7bd0f7e 0x1ebc39c49af81b2)))) (q (q (q (w 0x1ef43df87608e73 0x1b0c3cb861e9363 0xb6416e888c8f2f 0x1d1e3da87469367) (w 0x138c3b3c7690ecd 0x1e943a449b58f8e 0x26de26484428e93 0x26cc43982df1155)) (q (w 0x6c44a382249367 0x1a1a4dcc199035a 0x1efc38a49bb8626 0x26fe319841c937b) (w 0x1ffa4e0c9890e29 0x3ba4e1c7f501b2 0x90415849c58d9e 0x1c1c1584241848a))) (q (q (w 0x2726143829c938f 0x272e43e80d910e5 0x22da4e6c7bf0f15 0x22b24e7c89301b2) (w 0x247a4e8c91d01b2 0x1cf24e9c8af01b2 0x85c1c986fd0ebe 0x275e0ea82c693ab)) (q (w 0x3344ecc2910549 0x85c35d86fe93b7 0x277620684268dff 0x26024cdc4d91335) (w 0x4824d8c4e31362 0x1e7436849df82f6 0x344069889a8da3 0x127c1d349c39386))))) (q (q (q (q (w 0x1ed438149e1892e 0x21a447680188e07 0x221c16988c091db 0x21ec16f890693c7) (w 0xc86190822493cb 0xcec4dec9bd0f79 0x6240bd882893cf 0x27ae3d287a293d3)) (q (w 0xcec32c89ed8e32 0x27c6264844693df 0x1dbc4f9c7bf0ef1 0x27de337868693eb) (w 0x14ba4fcc62b058d 0xa1416349f593ea 0x1bf637e821693f7 0x27f60c184cf09fd))) (q (q (w 0x27fe44082df1279 0x1a143dec9cd0f79 0x11c41dd83a6939b 0x105c09b84829403) (w 0x192c4de898c882f 0x3fc07a80189407 0x205c4108018940b 0x3ec07f80f5102f)) (q (w 0x235c4d088269043 0x210a4d0c82110aa 0x281e0cd819d058e 0x264a504c28d0549) (w 0x1e943db499393c2 0x35c063801893c3 0x283617e892e9417 0x198c507c2dd113a)))) (q (q (q (w 0xd7423a84a29423 0x264e21484271326 0x284e48484571239 0x18b44c98a1585fa) (w 0x3d421e8a050532 0xab427083490226 0x110c2068a14942f 0x18b250bc2dd142e)) (q (w 0x3d450282991326 0x10342218a198226 0x285c44c84571136 0xb7415684e10692) (w 0x10a45008426942f 0x115c44d4a019416 0x284c17e8a0b9132 0x285c21d8a011437))) (q (q (w 0xb74110821f0692 0x18b44c98a1a8877 0x3d421e8a050532 0xab427083490226) (w 0x103450084429327 0x281616e889a9403 0x66c156843b03c5 0x224a21dc1ed00be)) (q (w 0x286250bc2d705ba 0x230c0f18a01043e 0x1384206819b05ae 0x286650b829b03da) (w 0x22d250dc2d7116d 0x286450d845705ae 0x10ee02f83490876 0x286645a8457116d)))))) (q (q (q (q (q (w 0x198a50dc3130561 0x14e450883790876 0x264c500443b8a6e 0x21d40f18889043e) (w 0x198c16b82dd05be 0xde402f819b0692 0x10ec29b85391422 0x264e22b887c8a73)) (q (w 0x279632b82df13ca 0x198a500c99310f5 0x14dc21d853913ca 0x14e606781288877) (w 0x279637687a50e31 0x2846228844b11ed 0x1c4421c86c10ea5 0x287e17e8908943b))) (q (q (w 0xb7444c843b08a2 0x14dc331843b08a2 0x19e633c862c8877 0x1d32510c1a103e9) (w 0xc6419d474d8f4a 0x1e943984a2382e2 0x1f0c3d2870a8e63 0x289634382b10e17)) (q (w 0x1be4513c79d0d61 0x8d42da4a29800a 0x1bb211ac51b0a3e 0x289c39d46ed8f4a) (w 0x8d2513c393000a 0x1b0c4e34a2b86c2 0x271e3278a1a8d87 0xac2516c61b0561)))) (q (q (q (w 0x28c63278a2f850e 0x59c0b182e90659 0x1ae635d86b89467 0x143a35dc2910175) (w 0xa4c3164a358c32 0x1d463b48750946f 0x19fa4ecc0c913b1 0xc4c5184a398cd2)) (q (w 0x28ee1898a249463 0x28f60d285670a25 0x28fe45e85a11189 0x8c630182310bf9) (w 0x16da4ccc6551331 0x892520c5fd0462 0x1da43994a438cee 0x12522c6f10e67))) (q (q (w 0x2412358c6b30d62 0x19e2359c8fd0b42 0xd4445a46798826 0xec433f4a47917a) (w 0x292e14682a29493 0x229a526c3f30fa5 0x1b043794a4f851a 0x1c4636087108de7)) (q (w 0xc243424a518562 0x1b06360870494a7 0x85a382ca29042d 0x184c28746f98df2) (w 0x1cee39d83929453 0x1d943c8c7930f21 0x25dc34e896e8ecb 0x295e30a86ea94ab))))) (q (q (q (q (w 0x53252cc0390549 0xb445254a5b80f2 0x297e168897c94bb 0x286c530c6170d0d) (w 0x1ab435580049437 0x1ab63c986ee8d57 0xada377c59d1485 0x147a521c6550622)) (q (w 0x18441574a219442 0xa1c15a42af856e 0x298e1b0851e856f 0x10b21c0c3490701) (w 0xa543164a6586c2 0x1bc0504a678822 0x28ee3278a3a94d3 0x1ba2535c2fb1019))) (q (q (w 0x4cc0a54a6d8f7e 0x29c616f888e94df 0x48a539c2df0cc9 0xc445174a7582d6) (w 0x29e618c868694ef 0x198a53dc5a10cfd 0x10342214a7d85be 0xbbc176862c94ff)) (q (w 0xe4c39c875c85db 0x2a0603c8a688e73 0x17aa541c2dd0cc5 0x98c542c6830f7a) (w 0x19a44dd42638b86 0xaba543c64d0956 0x2a2e19d8a899382 0x197a546c5370cb9)))) (q (q (q (w 0xef428e4a8f85a2 0xbf44bb4a918a3e 0xf6c1e984f89527 0x2a0c4574a958936) (w 0x198a54bc5371526 0xbf444f4a9985ae 0x1bcc0fa4a9b927e 0x14dc5418a9a953b)) (q (w 0x2a3454b869f0876 0x2a5e2068428951b 0x1dba54dc9ff0cc5 0x23ea383c7070f7e) (w 0x12e453c4a9f889a 0xb5c07c82c494f3 0x2a8e129808e9543 0x1a0a4e6c9cd0bd5))) (q (q (w 0x1ef42f64aa58b76 0x1f0a554c683154f 0x1a8c32f4aab8f4a 0xcc2557c577155b) (w 0x1502558c2190436 0x892559c5730a12 0x27843b94ab58bb6 0x2ae62628440956f)) (q (w 0x29661468a5914b9 0x297620984bf0881 0x2aee02e805f058d 0x178a55ec1a10555) (w 0x171c4ea4abf87ba 0x18642974ac18b8a 0x2b16284853e9587 0x1df42f587a50f1d))))))) (q (q (q (q (q (q (w 0xb1412881e6958f 0x2752564c62b13f2 0x16a418d831d095e 0x1a1434183c9075a) (w 0x1e2c3e185ed0bd6 0x1de43be87bf0f4a 0x192c33481cb0a62 0x2b1c2954acb8b76)) (q (w 0x2b360298126958f 0x14142dd85a1158d 0x4a401782a6959f 0x12e44c04ad181aa) (w 0xae430e843895a7 0x17aa15cc70d0e9e 0x184c2944ad58ee2 0x3b425c82b895af))) (q (q (w 0x1e943b942b9863e 0x2aae555877c8ee7 0x206a554c6691551 0x1afe44b88a70d7e) (w 0x13fa3bfc7930efd 0x132427f4ad987f2 0xfe426284fe95b7 0xff424e850095bb)) (q (w 0x12fc24a84fa95bf 0x1de6536877895c3 0xb1a536c44d1139 0x1dd2571c4450a6e) (w 0xb409147758f26 0x15cc3314ae5824e 0x2ba606882aa95cf 0xbc23d1c9e10f45)))) (q (q (q (w 0xd3c28941318262 0xb401782aa93c3 0x15bc2ac88fe95d7 0x18bc319891c95db) (w 0x24642dd891295df 0x2bce02a854095e3 0x17ba57ac0d90851 0x1a524d1c67f1346)) (q (w 0x18a41514af78c42 0x2bee2068af495f3 0x268a35cc6b90009 0x131c2234afd8cd2) (w 0x14242b8854095ff 0x2c0e0f082c69603 0xa9a190c3270641 0xfa427f4b058372))) (q (q (w 0x25f412882c6960f 0x14142954b09851a 0x2c3626384429617 0x43600480070219) (w 0x1d463e387510871 0x1f1e0e183090591 0x1f9a587c5bb0bd5 0x4a2588c26f04da)) (q (w 0x1c7c38e4b1389e6 0xb2412981668e3b 0xfd42f74b15864a 0x2c6601a814c962f) (w 0xdb458dc5050a5d 0x9c44b74b1d8ca2 0x16c1614b1f8fd6 0x1df63d2877c9643))))) (q (q (q (q (w 0x14f23d2c4a709f5 0xc42144b238a12 0x1b6638f86d8964b 0x1fba593c6690d09) (w 0x19a453c4b298606 0x2ca6594883494f3 0x2324595c3030fed 0x1a5c2eb86ee965b)) (q (w 0xc0c40345d78d32 0xc0c3fe4b2f92b2 0x279a599c9091663 0x241259aca790632) (w 0x232259bc56f0ad6 0x253259cc83501da 0x6fa59dc90906a2 0x2a8a59ec0350466))) (q (q (w 0x66459e4aa380ae 0x7a60cd81e8967b 0xa620f2c19b03c9 0x167433d4299833a) (w 0x17862cc85e08cf7 0x142a1c1c3490705 0xd1c1b1434d869a 0x10661a5841886c7)) (q (w 0xd9a1b2c34706c9 0x66c0f14367868e 0x7ae0cd81ea83c7 0x178a0f3c19b03cd) (w 0x165c2da450b8b32 0x16de2cb85b68b6b 0x6ea0dfc199037d 0x6640e041bb8332)))) (q (q (q (w 0x6f60cc81bc8383 0x16b22f1c599157d 0x64c0e745ad8b1e 0x74e0c981d2839f) (w 0xdca0e8c19303a1 0xd041bb43738682 0xdd61a0837486ef 0x172a0d4c1910351)) (q (w 0xcfc1ac45cb8b22 0x17362c885cc86b3 0x141a2e4c5910b91 0x6440d545078b26) (w 0x272631a89c88357 0x2a0252cc2d114b1 0x153458e4a81830e 0x2c76325898c957f))) (q (q (w 0x26ea59fc6430d0d 0x18fc51e49bb8c9e 0x290e0768a42947b 0xae253cc64d14f1) (w 0x193c35e42b98c9e 0x2b3e2a48ace8d7b 0x2cd2512c64f1449 0x16445604b358c9a)) (q (w 0x2b2e2aa8aca9583 0x1235bc6b70009 0x1ad400246af8d5e 0x1ad637a8216800b) (w 0x85a37ac6f7042d 0x1c0412442178df6 0x1bde39b83928493 0xe4a37dc73d0725)))))) (q (q (q (q (q (w 0x1d6423743938e7e 0x141e3b6850688df 0x187a380c7990c3d 0x1efc36b461f8f36) (w 0x11be3da846e8daf 0x922380c7b50e01 0x1da436542498f26 0x1b3638f86cc8d97)) (q (w 0x1bda35ac7ad0d69 0x1ebc35746f78f5a 0x1bd63d786f48d5f 0x1b9a370c79d0dc1) (w 0x1e7439146e78f3a 0x1c8e3ce87548e3f 0x85a002c7870009 0x1d7c36442178f0e))) (q (q (w 0x1b563af86d48d93 0x1c9236ec75f0db9 0x1d7c39447258ebe 0x1cde3af87568e53) (w 0x1bea35bc75f0d6d 0x239400c46fb8ebe 0xe761ce80188e7b 0x621a5c34b0031)) (q (w 0x211400c4347868e 0x1d5647180188e7f 0x6219ec33d0031 0xe5c00c43498692) (w 0xe8e1d18018872f 0x623abc8790031 0x234c00c4759919e 0x1da647880188ebf)))) (q (q (q (w 0x623b6c8f50031 0x235c00c478791d2 0x1e6645980188f27 0x623cdc8db0031) (w 0x1f6400c479d912e 0x663fd80188f5b 0xe9a00bc017074d 0x341d347af9092)) (q (w 0x4e00983a6801b 0x1cf21d3c8610f5d 0x67c1a6473d90c2 0x1cfe0c7873e869b) (w 0xcf23aac85f0ea9 0x65c283433d908e 0x1d5e41d87568a0f 0x1d7a3acc84d0eb1))) (q (q (w 0x21b43b4475f90a2 0x1db6438876c8ed3 0x1e4a3c3c8650f0d 0x210c3cc479390aa) (w 0x1e6e42c879a8f33 0x1eb23cec83f0f39 0x1fc400c47ad8f9e 0x1ebe3258ace8033)) (q (w 0x20423dac31913dd 0x23f23dfc2fb05fa 0x23b23e7c56f0aca 0x258c0068013002e) (w 0x3f407983468fb3 0xc4407682b28fe3 0x20ee0d882aa8ff7 0x210e2d783fd0bf9))))) (q (q (q (q (w 0x211626084cb0025 0x1ecc0ab81430cfd 0x2b4c3e487c10db2 0x168433484b9063e) (w 0x212618f89988287 0xa9a426c6250549 0x2c5a428c1b10522 0x23da432c2730b42)) (q (w 0x2442438c44f08aa 0x275243cc6330c62 0x144c2c782290762 0xdb445148978a22) (w 0x12c437d48b39132 0x16ec45144b1896e 0xd4448546fb9152 0xc4446548cf929e))) (q (q (w 0x9cc4f748d38632 0x236e0d782a691af 0x238e45e855d1189 0x239641585631045) (w 0x23a62ae856911f9 0x23c645e85631169 0x23d6488856311ed 0x27be488855d1231)) (q (w 0xbf4567c3030fe9 0x27e40ea834a962f 0x18bc318894c9683 0x132c1fc84f69687) (w 0x2d1e2088346968b 0x22d25a4c42d135e 0x22825a5c8230622 0x50a5a6c8990ac6)))) (q (q (q (w 0x3cc3ce41438c6e 0x19c44dd4b4f81fa 0x2d4e01c82a296a3 0x532390c72106b1) (w 0x19fa59ec2ab167a 0x18543d985110c26 0x101c5134b558c6e 0x72c2954a278812)) (q (w 0x27da5abc5050b76 0x72c58544a98952 0x4c6147813093ef 0x2d662c785910bd5) (w 0x2d6e0c9819103e9 0xa4420a81030175 0xaca5aec0c9025e 0x1ab43d34b5f8516))) (q (q (w 0x15ac2b0894a96c3 0x2d9626887d896c7 0x85e18382170e25 0x14ba183c5bb1615) (w 0x12b434547138396 0x193c5ab4b67863e 0x135c26987d896af 0x2dae30b82b096d3)) (q (w 0x25ac00680130ed9 0x14142dd852896db 0x65c288885a96df 0x1b640ab4b718322) (w 0x26464ce899096e7 0x23bc5bac5a10a1d 0x2dde19f834511ba 0x2de62d0848916a9)))))))) (q (q (q (q (q (q (q (w 0x2dee0c8885b10d6 0x10ac1df803706cd 0x19fa5bec0df029a 0x135c2234b7f8b2a) (w 0x8f411f86849703 0x2e1608484449707 0x163c37b87830b59 0x16b611485ac970f)) (q (w 0x14ba5c4c5930a21 0x163c5bf4b8b8c36 0x2e36026852e96ff 0x2e3e11f823b1615) (w 0x2e325c8c7750f4d 0xc241584b8d8096 0x2e562e786029727 0x14525cbc5050a1d))) (q (q (w 0x1a0a1d9c3af0766 0x2c6a5ccc5950b22 0x163c5c44b1b8c8a 0x2e6e01e83469713) (w 0x1aa2012c02503ed 0x2e7634b869b0b9e 0x2e6a5b0cb6103f5 0x4241654b9b8332)) (q (w 0xda42538446973f 0x24e04280929743 0x143a18ac3150675 0x1a125d1c58f0b26) (w 0xeec2514ba58ce2 0x1dfc3d34ba78852 0x2eae3c485c89753 0x9a613082690df9)))) (q (q (q (w 0x2eb62e981dd0a7d 0x5c00680130f25 0x27940fc4baf9252 0x183434449e58676) (w 0xcec4de86898d16 0x2ec655586888d17 0x27da4c8c9891321 0x1de40fc4bb38ca6)) (q (w 0x144c52b81f68ef3 0x143a5dac5050396 0x16ac1d4867f156e 0xf3c29743a98c6e) (w 0x194c282854f13ee 0xda422349f78396 0xd9a5dcc0e5176f 0x2eee21384290776))) (q (q (w 0x25da5dec009019a 0x6fa5dfc835095a 0x2f061688a4b14b2 0x2f025e1c69d0cc1) (w 0xd9a5e2ca5f1562 0x10a41dd8bc7801a 0x1c443c04bc9884e 0x1b0e36186e89797)) (q (w 0x2db64b5801716d9 0x286a5e6c64f0d09 0x13644114a1b933a 0x15dc32e4bcf9216) (w 0x19725e9c69d17a3 0x136440f4bd58d3a 0x1de42974bd791e6 0x153c28286530396))))) (q (q (q (q (w 0x2f662d085ee8ef3 0xa8a5edc3dd0d35 0x1112151c19d0332 0x194c3894bdd86fe) (w 0x1c544c482b297bf 0x2646327899097c3 0x138a5f1c0cd0691 0x26423b2c5ef0eca)) (q (w 0x9540f149918626 0xd325f2c5410a7a 0x72c545434d8b36 0x2fa60e589e497cf) (w 0xab421e8a071591 0x281e5a982a4887b 0xaba564c2590bc1 0x280c19d4b5381ca))) (q (q (w 0x11d433d4a038cd2 0x2c2c0f785ea97d7 0xd2a5f6c7910a22 0x19a43414bef882a) (w 0x2fce2ea8a4097e3 0x19825fac07d0299 0xc643454bf78d4e 0x1a6a5fdc4ad17f3)) (q (w 0x99418a4bfd8656 0xc3c0e682b084cb 0xf1c29443158ca6 0xac05143cb8796) (w 0x13442204bff814a 0x2a36546853e9803 0xe0a601c6810a7a 0x301e29a8c0587ba)))) (q (q (q (w 0x1741ed843f0701 0x302606882a4887f 0x26962dd86691349 0x5940b182570119) (w 0x302e38087c084af 0x192c2dd86691509 0x17862f08694950b 0xcbe197821f0665)) (q (w 0x50a199c69f0cc1 0x19a44e6414381da 0x129c4dd49cd8b42 0x1dcc51a841c981b) (w 0xe0a3a4c7b70e92 0x110c22284c500aa 0x303e07d89b6946b 0x1d2608c06f0805))) (q (q (w 0x10041fe8013001a 0x2bce0298af29827 0x2bd260ac5af0a45 0x4042214c178062) (w 0x306e03781289833 0x27e42224c1d819e 0x1a743324c1f8202 0x308e1ed83829843)) (q (w 0x309e2228c258886 0x3dc0934c29882a 0x14a2615c06b0302 0x1a221b5c5bd06d6) (w 0x3940924c2d8b76 0x3fc0934c2f80c6 0x155c4424c3180d6 0x2bac0924c3390f6)))))) (q (q (q (q (q (w 0x1540924c3581aa 0x49261bc0ff088a 0x1440944c3981fe 0x6dc28e4c3b8246) (w 0x33c3ab4c3d8b62 0x10ec29f4c3f8186 0xc945504c418a7a 0x310e284851c864b)) (q (w 0x1a7432fc57d0cbd 0x15cc284851a988b 0x3126326897e988f 0x297a625c40d0889) (w 0x3102590c28d1642 0x2a92626c5730a12 0x18dc5ba4aa58c96 0x1ef42f44b758a0a))) (q (q (w 0x313e20684248f7b 0x2c12628caab0d09 0x42c6254c5381b6 0x14142a4851098ab) (w 0x64c0ca82b098af 0x316e284862c98b3 0x23ba62ec31311e5 0xec2134c5f85fa)) (q (w 0xb7444a4c61884a 0x1a8c2014c6398be 0x4a427d84f900de 0xc0c3fc80cf0312) (w 0x11f41cc839f11de 0x115c4664c6588ee 0x23446328c6791b2 0x110c059833d18c2)))) (q (q (q (w 0x318c23b847d08fe 0x14e6038853898cb 0xaac15282911735 0x13ec34f8c5c98d3) (w 0x31ae35e843898bb 0x2b419e4c6d8972 0x31c6630842718df 0x2332639c47708fe)) (q (w 0x31de46a8c7588a2 0x2c5c4774c7998ca 0x1fe263dc0d5019e 0x22540c48c7d85f6) (w 0x198446c82dd09f6 0x31e623b847d18f2 0x304627c8c110251 0x62463fc3030ff1))) (q (q (w 0x225416e8c111903 0x304635188ef05fa 0x31e4608844b11b1 0x11f41cc839f18f6) (w 0x31cc46888d508ee 0x31fc4774c1198ca 0x304419e841718cb 0x105e23e84770902)) (q (w 0x3b453c84b90ea1 0x1d4632a83430682 0xcf2608c0d718dd 0x2e442874c6f81aa) (w 0x18c42ae8b918cb2 0x233263cc345067e 0x31fe4688c7b88b6 0x31fa641c40109f9))))) (q (q (q (q (w 0x105e20b88eb18e6 0x2364639c45d1199 0x321e16c883a990b 0x1d4a644c5cf0d25) (w 0x10344cd4b7396e6 0x31c62068c709917 0x4ea646c07f0299 0x31fa647c1890306)) (q (w 0xd046364c7198e2 0x10e2636c0ed0686 0x2dce1a1834116e6 0x2354648c4551199) (w 0x1a62638cc711927 0x325e2ea8c958996 0x326600b800d0679 0x126c6324c9b87f2))) (q (q (w 0x31c663f8c8518e2 0x59a64ec45511a9 0xd043894c9f87b2 0xff464d4713868a) (w 0x31be0568c6e9937 0x2b605680dd0679 0x1dda650c40d18ed 0xac0904a9d953a)) (q (w 0x1982651c0cf029a 0x2bac0944ca585ba 0x32a61fd84fe994f 0x1112655c6c10eed) (w 0x2342656c44307b6 0x5ac0a64caf98ce 0x32ce16e82a49963 0x1cc08f4cb5912a)))) (q (q (q (w 0x31d446c4cb78302 0x32ee1dd84289973 0x32f62068ba713b9 0x109a65dccbb084d) (w 0x32f463b4ba7974e 0x2252608c8d91822 0x32fe16e8cbd85fa 0x10a40a380310252)) (q (w 0x23ac4778ca1084e 0x304419e80ad18e2 0x26120a3c8d9082e 0xc445b94ca186f2) (w 0x330626a844296e7 0x51c05b82fd1969 0x23ac20b8c11015a 0x1c4a056c8ef18e2))) (q (q (w 0x32ba05bc6530ab6 0x9b419d40ad815a 0x105e4708c9a828f 0x304617782e90d2d) (w 0x225264dc6691375 0x23bc657c2fd1506 0x1972661c547196b 0x195450e4cc58d3e)) (q (w 0x235418880ed1332 0xd0426784c7103e 0x326a4ccc4a70686 0x23cc32786691816) (w 0xd141a184a71332 0xcca31dc63b050e 0x23ac05688ef197e 0x2aac294499998e2))))))) (q (q (q (q (q (q (w 0xd042dd8b1d1817 0xa146594cc7868a 0x18dc5bb876f0f2e 0x331c46f8ae711ba) (w 0x31bc33086a311ce 0x19a418982fd112a 0x330c4cc88f30c9e 0x2b465f83450686)) (q (w 0x22c463888eb11de 0x237431b8b76815b 0x331c46f8ae71333 0x32ba637c8ef0cd2) (w 0x2252638cc6f0a8e 0x302c552463b8c76 0x19a41a283410b76 0x1dfc3e28c9a9817))) (q (q (w 0x21dc16d863a995f 0x129c3278caf0e26 0x1c4e35186608c77 0x2c1a657c5730cb9) (w 0x121427c4b0782d6 0x17bc33f816b07d2 0x1c743c687b90676 0x2ddc3bb86150eea)) (q (w 0x23bc46e86370b42 0x32fe2a386628eeb 0x10b2661c6a30cb9 0x104c09f4cc98932) (w 0x110402e84429997 0x11f426c813e999b 0x3c2068ccd05da 0x38c24e84fa999f)))) (q (q (q (w 0x49c09082dd0cb6 0x4c22b88d9191e 0x104c02a837b119a 0x3c4708ccd088e) (w 0x38e46880ff000e 0x1b460986a30a01 0x302c24e812711ce 0x23cc09d80130c76)) (q (w 0x131c64784c9098a 0x129c07f800f11c2 0x151c31dcc6708fa 0x304e47780e311a2) (w 0x13244798981103d 0x1dbc46c899d098e 0x239c4668b7708ae 0x151c60988df0aee))) (q (q (w 0x38c25388d10c72 0x18ec46f4b7791de 0x23440718b770ae6 0x239a071c8ef0a8e) (w 0xd345eb857d1816 0x4f409d82ed029e 0x237c0098cbb01a6 0x129c23e837f06f6)) (q (w 0x38c2068ccd088a 0x22c447088ef01fe 0x38e2a380ad001e 0xcea31dc37b088d) (w 0x33325bbc31102e2 0x15546634bd7881a 0x319e1898cc69827 0x142a071c0e31969))))) (q (q (q (q (w 0x150429e81df07c2 0x189c07f8444996b 0x330c65a4cd186fe 0x150402d8aff088e) (w 0x115c4684cb586fe 0x33561b2851e99a7 0x334a66bc05b0889 0x23cc4668cd1199e)) (q (w 0x33346088cca999f 0x2bfc263869f020e 0x23cc1bf8ccf11b2 0x38c329864f11be) (w 0x38e056800f1162 0x1dd2665c18909f5 0x9cc32e85470ae6 0x1a643eb86670612))) (q (q (w 0x17641fd88e70d26 0x13fc24e801307f2 0x238409e817f09f6 0x333e34f8c11001e) (w 0x11dc34b815d09f5 0x57634f8ccf0902 0x1a5c2edc5db0655 0x57409f84810d26)) (q (w 0x1a7c056800f1822 0x19540b58b7282bb 0x5bc0ab4b7381da 0x14041ff87d70622) (w 0x10e43a986d916e6 0x207c09d849d01da 0x129c23e84cf108a 0x4ac1a188e10682)))) (q (q (q (w 0x57434f8655001e 0x38c46a80ad1162 0x5763b885e882af 0x16cc0dd47718a1e) (w 0x32e2608c51f16e7 0x55e07188d502ae 0x9bc4ce8c0d0ee9 0x15ec63788770ede)) (q (w 0xb743318ae70a8e 0x19a418982fd112a 0x236435188ef11ce 0x31be479865518ea) (w 0x198263acc5f1129 0x11344684c6398c6 0x55c6378c62999f 0x55e07188d51162))) (q (q (w 0x318e14383130565 0x239c334855318cd 0x1a7c35188f311de 0x31be16f866098cf) (w 0x4a668c5830cb9 0x140423e83d507fa 0x3dc0b34cd389f6 0x22c174800f191e)) (q (w 0x4c09d813d099a 0x113446884990936 0x236400788e108ee 0x23cc2a98c0a8117) (w 0x334c25384cf11ce 0x1954470818309f6 0xbbc17485e09817 0xf5409f84df043e)))))) (q (q (q (q (q (w 0x13ec2808cd308fa 0x175c479421f801e 0x86c17487510806 0xe6423e813909ee) (w 0x323c0c4818d073e 0x302c10f881f108e 0x238463388ef0116 0x237c46c8655001e)) (q (w 0x2b2434b408b91aa 0x1c444e341398d26 0x22c466421f8f02 0x55c45880e3015a) (w 0x22c0718c768117 0x38e31582a48117 0x55e0458c7311d5 0xbbe23f8477084d))) (q (q (w 0x4ea26fcc9111d5 0x14a209dc47d0992 0x33322ebc6591752 0x181c32c45e18c46) (w 0x211e3248313163a 0x11fc66684df11a9 0x3fc64e447d88fa 0x34c24d842689bf)) (q (w 0x1034223813b1593 0x31ce1fe84f89817 0x34c24c88e70276 0x4840098557198e) (w 0xdfc02a837b11be 0x23cc33483131816 0x2354468840d161a 0x1924470845508b6)))) (q (q (q (w 0x233426f800f191e 0x236445880ad08fa 0x22c47588ef02ae 0x26bc2068c928117) (w 0x105a056cc7b11a2 0x10344d7413b8026 0x105e3cf865882af 0x31414884150175)) (q (w 0x131c27b447d81ea 0x302e208842689bf 0x4ea63bc0131931 0x31da09dc3f911c2) (w 0x126c63f4c7791c2 0x2b447783030ff2 0x31ee0c48c64815b 0x131431dc0ff0c75))) (q (q (w 0x8de11b85b498ff 0x323e25f84c518ed 0x324626086750905 0x324e26684c318ed) (w 0x21260768a1d1091 0x2b647780ad1979 0x319250ecc7b09f1 0x23ba50eca1d093a)) (q (w 0x113446a4c65860a 0x3194652889498f7 0x18546384c658ff2 0x129c4778c9b0f82) (w 0xc4c35188e70c9e 0xccc4798a1d194a 0x13e250ecc7505ba 0x22c2638c49d02fe))))) (q (q (q (q (w 0x287605688eb143a 0x323c24d8ccf11a9 0x28740c484ff0a02 0x233416e889518fa) (w 0x23ac33080ad11d6 0xfd42f64c7d815a 0x212440f4c9984e6 0xd0426084c311e6)) (q (w 0x207a1a1c4a70686 0x323c46a87511926 0x151c4d388768ea3 0x19a44738cc71826) (w 0x9bc3ba484991de 0x151c2b9857b10ee 0x21244d3c8df1506 0x193c33483130ea2))) (q (q (w 0x23cc47788e7112a 0x31f434f86a318be 0x2b447588b1143a 0x28762098ccc8ea3) (w 0x124c20789af1979 0x287446a844d11a2 0x31c19e4c13919a 0x124c2078c61084e)) (q (w 0x12542778c6498fb 0x239c4d3889498cb 0x13ec3518c5f18ce 0x199c32783131902) (w 0x22c4648848311e6 0x269e05688eb0116 0x31944d3841318f5 0x23346098c7d11a2)))) (q (q (q (w 0x269e3a880ad11d6 0x2dc0e1854511bd 0x1cb437989f303f2 0x9c403483910e6a) (w 0x239c46687d70ada 0x4ec1fd83d707a6 0xcfc1a089a718ee 0x269e3a883e91162)) (q (w 0x70c46f8ab31331 0x18544f981f9016e 0x1cd4397872d0de6 0x15b413880690722) (w 0xf4c47388cd0fae 0xd0463b813b07f6 0x120a138c3e9067e 0x269c310862718ca))) (q (q (w 0x23ac3a882710116 0x9c647788b1015a 0x23cc40f831f18d9 0x31dc32a84c10986) (w 0x9c464783d511aa 0x2252138c7511162 0x198432a82db0686 0xd0e64784eb11aa)) (q (w 0x23ac241c6a319a1 0xb6c63a4735815a 0x9c443b80ad11d6 0x207e05688eb0cc2) (w 0x237c4d3c57b0cc5 0x2254327884905b6 0x13d462f88f318ba 0x207c16dc69f09de))))))))) (q (q (q (q (q (q (q (q (w 0x23ac45883430e6a 0x9c443b8751015a 0xf5416d8c6e8687 0x22c41a18c770276) (w 0x21dc3a880ad11d6 0x2664477413b84e2 0x2dc62388de84e3 0x1cb430a89f304e2)) (q (w 0xd0403483910e5e 0x31bc43b856d067e 0xfa405688eb1162 0x239c46683b9076a) (w 0x4ec1ff87d707fa 0x157c3ba40b78ea2 0x319c46f8c4711ba 0x3174327866904e6))) (q (q (w 0x13d427588f311de 0x239c3eb80b70d3e 0xff41dc83ff119a 0x1d4409d83b7076a) (w 0x2de05688eb1162 0x9bc2f6413b9972 0xcfe2c08a7c85b7 0xeec1b3800718d1)) (q (w 0x26bc57a80d905ba 0x233422b88d1081a 0x4ec46a80b711b2 0xcf21a0cc5f112a) (w 0xb7423e8361186e 0x23442068af501b2 0x2dc46c808b08ae 0x317c44a813b11aa)))) (q (q (q (w 0x2772045c8cd0682 0x7b42c4413b81a6 0x23ac05b8c84867b 0xe0c220408b8116) (w 0xd0607282b4816f 0x48a1a1c4130885 0x90c2e545898312 0x1cbe0e1852e8e5b)) (q (w 0x2f142238161024d 0x79c34e8abb00a6 0x94415f81010b0e 0x1fe40688a088e6b) (w 0x23bc17e8303112a 0x1264212475185ae 0x1f5e0eb82c68eeb 0x28223fcc0d9054d))) (q (q (w 0xec092481f81b2 0x15460f48498062 0x2b464248b180a6 0x23361cc84dc815b) (w 0x22c056875111d5 0x6c406282a6815b 0x237626386928ea3 0x2ea46fc2330375)) (q (w 0x113448e4137826e 0x23ce484892f11cf 0x1a841ca83f917e5 0x3400b875e9333) (w 0x4c25f9c9170026 0x3543af41318646 0xdfc5f74c13818a 0x2a6261bc4470886))))) (q (q (q (q (w 0xf40dd4c5d8afa 0xdae2a9836a98bf 0x31960bb81710f99 0x319e30586050565) (w 0x2552636c2e90279 0x300263ac5570ad2 0x31b40b14c018826 0x31de080844698db)) (q (w 0x2fba1e3c3c706e9 0x3ec4cd8c2b15ca 0x20f617e883c97df 0x214c63dc4511095) (w 0x32061468cb298fb 0x1982642c5bb10b9 0xdb42974c8f85a2 0x65c0c986511923))) (q (q (w 0x2aec5a0843c9927 0x111c2218c37018a 0x297c34782a5140e 0xb44146818f0202) (w 0x215a0c7cc7d191e 0x63e168818f0666 0x2d0640a83091541 0x1dfc3e28a790d0a)) (q (w 0x65c0c985bb0a56 0x2dc263ec64d0cd2 0x18dc2d08b5b14ae 0x15cc41c885b04de) (w 0x297a52bc5470af6 0x1dfc08087c514a6 0x16ec63e852b10a6 0x218c52b885d0c96)))) (q (q (q (w 0x2a0c33085470d46 0xb4414681970326 0x21ac0c7886f0cd2 0x1a142568b4094a7) (w 0x14ac3bf87c5154a 0x192c0cb81930b76 0xd4457a884e9683 0x1c042898405069e)) (q (w 0x65c0c881950c2a 0x307c39a8a5e98fb 0x214c1b486610202 0x31f43bd8c930a5e) (w 0x15f442d884b0c6e 0x151c5a088630b06 0xb4414681970326 0x294c42b886b0cd2))) (q (q (w 0x63c437885d0c96 0x198a39ac2d10cc6 0x15dc5fb477b85a2 0x63c52987350ef6) (w 0x2adc33f418f85a2 0x1cd642d85a116e2 0x212a529c1010889 0x212a52fc84f08b6)) (q (w 0x2dc64298b4188aa 0x212a5fbc4c718ed 0x2ea42954c9d88ba 0x2d044334ba98cb2) (w 0x31406a873e9683 0x2b160ee8ac49967 0x32e6200818d0149 0x26bc22184e90245)))))) (q (q (q (q (q (w 0xb3c080840d01b2 0x117422d8857109e 0x2dc40c788671096 0x212a0c7c18f10ce) (w 0x105a274c8390ade 0x324c42544179312 0x18ac1534b718a8e 0x32f60dc83649927)) (q (w 0x21ba63dcc7b10ad 0x327442b4cc7938e 0xcec4e08c58993b 0x334616e8cbe999f) (w 0x213a5d8cbb10a55 0x1cd4242848902ae 0xb743318ae70a8e 0x1a7c34e885710c6))) (q (q (w 0x214c306860510d6 0x2174327886f0caa 0x18160c788410ca6 0x1cd62bb8a5710c5) (w 0x194c42e86050cba 0x1816435818f1082 0x394437836915fd 0x27cc15a89c70a5e)) (q (w 0x65c0ca81931312 0xc4c385868494af 0x6540c98669138e 0x1c2e435818f1082) (w 0x1e542f683f11095 0x218c1378b5b0de6 0x1bac5ad4c45988a 0x213c4318b7b04de)))) (q (q (q (w 0x31143308c8b0d3a 0xfc40ae484f85ba 0x18dc2d0884b0a22 0x21ac0cb819110b6) (w 0x2dee2c0866282bb 0x30820aec2dd02ba 0x5744318c218b06 0x57616e884f1072)) (q (w 0x2172427c3bd06c9 0x20e43bf852b134e 0x333c62c826f0e1a 0x57440a81710622) (w 0x63c42081970326 0x57666882dd0c0a 0x1e3462c83350bdd 0x14443bb86150e22))) (q (q (w 0x216c1f886370b42 0x65c0c885811096 0x1814435818f1082 0x110a0c8ca8319a2) (w 0x205426c869b0c46 0xad4184831101ca 0x2d6c374898918b2 0x16e40c8883904de)) (q (w 0x21040ca819302ba 0x5766688605031e 0xb740ae8bc310c5 0x57616e833310ae) (w 0x216c425863718f9 0x198c35385470afa 0x19a416e86050cc2 0x1c24270886b10de))))) (q (q (q (q (w 0x21040ae886f138e 0x6460c98195031e 0x1a8c39a8c8510c5 0x64442b86610cc6) (w 0x21ac0ae886f0e16 0x331a0aec2dd0c0a 0x21040ca81930666 0x2dc442e4191831e)) (q (w 0x1c343bf86630e6a 0x574429886b0322 0x5744298c7b05ba 0x64616c8cb682bb) (w 0x28ea0cbc15d1681 0x129c263886f0cd2 0x210443581950326 0x64e0cb8853031e))) (q (q (w 0x192432c8a570f3d 0x574433886b0c5e 0x65c429818f1082 0x6542ab884a832b) (w 0x217464e815d10ce 0x219a0cac15d10ce 0x297a302c15d193a 0x5744338c0f081a)) (q (w 0x1c2e302819710a6 0x2f9439f82d911b5 0x3d431586271966 0x654223844101fe) (w 0x18140c9819710a6 0x26243cf86590a8e 0x1c2c40a831118b2 0x219c435862f0c92)))) (q (q (q (w 0x64e0c7884102ba 0x1816206849b135d 0x158c16c883b10b5 0xdfc4258cb309d2) (w 0x26243cf86590326 0x1c2c40a831118b2 0x19240cb8853032a 0x219c317818f1082)) (q (w 0xe020aec86b02ba 0x64e29f818f87ba 0x19620aec15d1079 0xb5c33041958ad6) (w 0x13a61ea8500832f 0x4a2385c58314f9 0x100427f473580e2 0x574435473f831a))) (q (q (w 0x20561df836682bb 0x2a9241cc5510cb1 0xd14283483b9556 0x8de1e18236868b) (w 0x304a283c2d11641 0x1a845a2483d81b2 0x212e2a58b1a9083 0x1d42429c40d1981)) (q (w 0x193c5b3475185b2 0x216e2aa8b5690af 0x1fea42ec54916dd 0x157c43247fb8caa) (w 0x21960078c2890c7 0x2662132c16f04c9 0x3645a448678742 0xea61d583a890d7))))))) (q (q (q (q (q (q (w 0x211a437c17117f5 0x190c3da48478aa2 0x236e2a78bb48f6b 0x2eca3a8c2910ea1) (w 0x192c42e49998a9e 0x28ee2088bbc90bb 0x144a52bc64b1761 0x297e28281a50c7e)) (q (w 0x1c12555caed1865 0x8f417280a9171a 0x28bc15a81f5053a 0xa1c38886f30d82) (w 0x1c160ae81cb0ca6 0x1bcc382822703e9 0x1b0c0fa47058396 0x194c2a78b8f048e))) (q (q (w 0x1ada123c9990396 0xad40138b8d0152 0x18544c4829d0a26 0x18fc37586e90e06) (w 0x1414156808b050e 0x72c2a781a50ca6 0x7414e40a982ba 0x22c14386c10e0a)) (q (w 0x102430f46c3855a 0x16b435b83590cd6 0x841c483b10bce 0x1ddc2898511112e) (w 0x7dc0fa80470d86 0x1ad439287830152 0xab4045863f0dfa 0x72c2a7852f13ee)))) (q (q (q (w 0xa1c12385050ca6 0x5744cc8591034a 0x19cc205861e8153 0xd64513861e848f) (w 0x1cec5c3871f0cda 0x1c82205c15d0762 0x91c30f86ab080e 0x8a4054840b0ce6)) (q (w 0x14441c483b10bce 0x18fc36187770a26 0x16444fb82ad0116 0x7dc02381f51332) (w 0x194c0e5854f0a5e 0x172a023c15d0a0a 0x1e142c886f90b4a 0x1a8464141f782ba))) (q (q (w 0xa746558512848f 0x28b429543898c7e 0x8f611f823d0763 0x101e01e851906cd) (w 0x48c56880510695 0x14a2205c62b0252 0x16b6282851986da 0x1db22e5c4c70e7d)) (q (w 0x2f8a30fc0ff01ea 0x5ec09e466d81c2 0x6aa339c16702d2 0x35460d46ab8dbe) (w 0x3d406281228d87 0x1c7e06c82a48e0b 0x1c8632186491195 0x23a44a485631209))))) (q (q (q (q (w 0x191c32488b88e4b 0x231c32a892c8e77 0x166455a47778e76 0x117447c47838a8a) (w 0x13a427d489788a6 0x289e263844889d3 0xacc158804b01dd 0x3344288a3a945b)) (q (w 0x16c02f844690a3 0x14402a8446956b 0x26b64d686589637 0xaba553caa70d11) (w 0x1a0a590c31f01da 0x27525a0c66f095e 0x2d160ae84af096a 0x2d261ff83fb0019))) (q (q (w 0x2b02565c15d1595 0x5740024ac182ba 0x1abe0ae86ae800b 0x1ac235cc15d0d71) (w 0x57435b46b182ba 0x1bf60ae86fc8d6f 0x1be237fc15d0dfd 0x57435a46f982ba)) (q (w 0x1bd60ae86f48d6b 0x9a24eac15d13a9 0x57410b426982ba 0x85e3088a6082bb) (w 0x1372308c457120d 0x11444834a6188e2 0x1724358878496af 0x1e161f888f88b93)))) (q (q (q (w 0x23fa5adc57b14f9 0x23f25b3c91308ae 0x2dc64888b6f88ae 0xc1a5c3c073041d) (w 0xfc455343078386 0x2e361f885ec954f 0x5c00680130f35 0x186c2954b8f9272)) (q (w 0x105408284429763 0x2ed60d2829c9767 0x2ef6321864512b5 0x482584c2cf1611) (w 0x29fa5e1c0ff1636 0x1d6c2484be38202 0xe0c22344918dee 0xf242f446f7986e))) (q (q (w 0x1e7c4ce85c10d06 0x292a341c7a70f22 0xdfc2a0475b859a 0xb3c58241d983b2) (w 0xee427c4bfb81aa 0x116c4864c138782 0x240a60dc87111f2 0x345f98c2988b6)) (q (w 0xc401d812897e7 0x1bb43e14c3386ca 0x15540e5868503ea 0x3116334864f0b76) (w 0x14fa62cc1c30a89 0x6940fd4c7b8ae2 0x31a43158af498fb 0x320e06c8c3b054a)))))) (q (q (q (q (q (w 0x321629f805f0a79 0xb1a64ec59b0b32 0x2ac0944cab8202 0x3f439e4cb3824e) (w 0x72c5174cb781e6 0x2636334898c9983 0x2b02663c5bb1399 0x2b06342897f0966)) (q (w 0x32cc09380ff0e79 0x32dc14c862c999f 0x30cc06c80d70842 0x14840948cb3024e) (w 0x7d40fc81a100c6 0x165c1cd82230b3a 0x22244af85550b36 0x2f5c20680b6996f))) (q (q (w 0x2ede5db853097af 0xb0a668c5a913a9 0x35c6674cd383ce 0x72c0fc4ccf8252) (w 0xc6c11780a899b3 0x27cc4c4864b1982 0x1bac30a85110dd2 0x2a62a78505034a)) (q (w 0x334a18dca9d0a21 0x7d2375c507051a 0x103431640a98152 0x2a76146859b0b3a) (w 0x317e28e8c5f0a35 0x334e2cd8597043a 0x336e06280d50e79 0x3c02e80590ce5)))) (q (q (q (w 0x344062813c8ce7 0x337e2068c0e99bb 0x116c22e89171272 0x16c5664ce19206) (w 0x338e0b687b4959b 0x126c4b586311016 0x15c428085cb128e 0xa040c685f90bf6)) (q (w 0x97c110821d04fe 0x6346674ce58a8e 0x8342bc820b0506 0x1034607882f19ca) (w 0x115422e89291272 0x245c110821d1206 0x117449c4ce59852 0xe84217838099cf))) (q (q (w 0x3d4063812499d3 0x202c181896699d7 0x240c22e89390312 0x7fc6748929199e) (w 0x14fc61489170402 0x1664672853d193a 0x18bc4d64ce98b36 0x190c18c896712fe)) (q (w 0x117449c8b0d12d6 0x240c41784a70ade 0x1034670810117c6 0x33a444481e30702) (w 0x339429f8c9d0a7a 0x166c1d082210b32 0x240a64ecc29122e 0x33964948ce188aa))))) (q (q (q (q (w 0x198a64ecc9d12c5 0x15ec29f8ce983fe 0x33b664e859b0b32 0x24e435184010bf9) (w 0x9fc14085771882 0x166410e8c9d19da 0x32762cd85970442 0x33b602e80591465)) (q (w 0x33b40b4817d0279 0xe94007805d00b2 0x5a61108223065a 0x5f614682cf0e3d) (w 0x8844a389b90a39 0x26e62cd85970446 0x1eac3cf87111435 0xaac068880a9437))) (q (q (w 0x259a676c175114e 0x110a677c8a705fa 0x25fc4b349f993f2 0xc544ea4cf1894e) (w 0x19bc1d6822f0796 0x17b45d286170c26 0x15442dd8b1d161e 0x191412f88e10b1a)) (q (w 0x27cc4c48c9d12a6 0x229a1e5c313133a 0x136434d4b0f85fa 0x131c34d4cf392d6) (w 0xaba67ac5990b3a 0x33cc4174437886e 0x167418483110626 0x1c1439e4cf38b32)))) (q (q (q (w 0x2bec48b4cf780da 0x1c4481836708b6 0x33e667089290736 0x33ac06c8c390e79) (w 0x30e461489169873 0xb6410981af19ca 0x33bc4dc850d19f2 0x16642ce88dc9873)) (q (w 0x30e453e896291bb 0x33ae08482c89873 0x240a663c549198d 0x2a0c6694cf988a2) (w 0x69431f80a899a7 0x229a054c54f0396 0x251c054c0a905ba 0x32744a9888919a6))) (q (q (w 0x230a669c66304be 0x334e61c8cd31532 0x192c0e58b8b138d 0x1e7c4f987ab0e22) (w 0x20bc18c8b3e99f7 0x10345f18c0f094e 0x33641c68cfa99fb 0x24a448b8cfd1186)) (q (w 0x97c481845508b6 0x26743d586f30cd2 0x259c31786590f3e 0x192c44485591272) (w 0x258c61c8c9d12a6 0x1ae43954cfd99a6 0x271235cc3cf06e6 0x240a4e2c28b0d5e)))))))) (q (q (q (q (q (q (q (w 0x258c67e8cff88ba 0x1a842fe4cd399a6 0x339c2cb85990802 0x9fc1408cd312d6) (w 0x240c110821d1872 0x33f6228892899cf 0x88c110832b09b2 0x339c5ea89629a03)) (q (w 0x30e41408cd312d6 0x340261cc221043a 0x16743498695032e 0x11744b14cd38b32) (w 0x1cf2669c90319a6 0x16844b34ce78186 0x340e2c089471a03 0x61c682c3031015))) (q (q (w 0x115c4948917199e 0xa0c481896708a2 0x17e4140820b041a 0x1962683c221043a) (w 0x33fc4b14d098c62 0x30e46838cd29a17 0x30ac29c873c99a7 0x5d4417880b1966)) (q (w 0x1be2683c16b02e2 0x121c33f46e18dc2 0x36461d4d0d8cd6 0x1b0c1cd83650e7a) (w 0x165c290818d0ea2 0x82c2c28b0f0b36 0xa0c1408967040e 0x88410e869f0bf2)))) (q (q (q (w 0x334c49c8c39193a 0x81c46e8ce4840f 0xac2141ccd31272 0x1ac39e45859716) (w 0x65c1954751824e 0x258c34a8693099e 0x334c49c82070506 0x88c11085990b3a)) (q (w 0x254c12f80a8840f 0xb5c46140a9993a 0x2224103896b0152 0x874140857d128e) (w 0x17e43308c390442 0x30e4110821d0502 0x97c66389668153 0x257c2c089470c96))) (q (q (w 0x25ac61c80a90b06 0xa0e64e8953040e 0xc4c4178ceb1185 0xa0c34ac3090632) (w 0x2a4105820712d6 0x34042f542839872 0x97c28c89f30f16 0x1414481864b0a8e)) (q (w 0x257c2dd8581128e 0x25ac61c80a90b06 0x2a664e8953040e 0x24a246ec0fb088d) (w 0x245a054c0a90506 0x258c221840d08b2 0x26a449c42838152 0x83661c820d0506))))) (q (q (q (q (w 0x132449c80a91a15 0x5a41c1420d841a 0xab41038c9d0742 0x111c110821d04fe) (w 0x2892141c20d02d3 0x286c32c860b0c0e 0x72c1418b8b894e 0x30e42a3820d1112)) (q (w 0xc4c64e89530c96 0x2a44b1820712d6 0x72c50d420d81f6 0x9f427f8889094e) (w 0x257c3f285f90bf6 0xf2c0b5816f1272 0x1c743c8833b1446 0x97c3d5879f0f4e))) (q (q (w 0x32744a9864b1872 0x258c103896b0626 0x18bc4b3427d8152 0x30e42a3827d0cb2) (w 0x25ac64e89530c96 0x9f60548963040e 0x181c51284a702d1 0x192c2a386590c16)) (q (w 0x258c103896b0626 0x22240e580a901f6 0x9f4417820d0416 0x5a664e89531872) (w 0x5a467d8ba11435 0x82c44480fb0396 0xc4c13e882f041a 0x254c3258c390a8e)))) (q (q (q (w 0x5a6103896b193a 0x33c44fc82cf19dd 0x32744a9864b0202 0x5a4461820712d6) (w 0x33ba105c79f133a 0x424165820d851a 0x82c1848319105e 0x5a4461820712d6)) (q (w 0x229c54e89168417 0x196213ec6350c66 0x192c61c85470416 0x81c4b58c9d12a6) (w 0x258c0b488c304fa 0x33844b141698152 0x5a449480a9040f 0x286c38884368153))) (q (q (w 0xc4c32587ab19f6 0x4040f541698396 0x245a105c127159a 0x115422d892918aa) (w 0x79c0f2805f1206 0x9f60548c9d0442 0xbec45380d90555 0x245c10581891016)) (q (w 0x117422d89291272 0x80464e822108aa 0x2a413e81fd03fe 0x2f8c19541fd9206) (w 0x88c11084c719ea 0x17c62a41ff9916 0x335a100c1e703ca 0x1bfc3c4420b80be)))))) (q (q (q (q (q (w 0xa0e02f838284fb 0x33a21e5c5bf13a9 0x7f44b180a90406 0x258c2fc8a988407) (w 0x79410e828103fa 0x327405482210406 0x88410181e5032e 0x7f44b18c9d0152)) (q (w 0x198c16e8b0e8153 0xd9c21241e592ce 0x27cc3b98bec83fb 0x14143d887b70f72) (w 0x4ee09d880a8407 0x1214244848b122e 0x17e614189f8886f 0x1f142f583351639))) (q (q (w 0x16844f9877f0f16 0x341a2fdc6690b76 0x1ee60bb87e500e6 0x109421480d30945) (w 0xe1c306872e953b 0x143c33f81a1041e 0x1ecc5aa89f300e6 0x1d8c3b087e50c2a)) (q (w 0x2a43b284e304e6 0x1cbe31b83f10a0a 0x1cbc242848b0275 0x115c48b8bd7094e) (w 0x259c67c89290f72 0xe8434f8d031272 0x251c2bd89530a8e 0x160c4af89030b02)))) (q (q (q (w 0x4ee0f288890cc2 0x1e4428783850bd1 0x26343e087c50c2a 0x2c2c49481c30d2a) (w 0x16842fd885d0b5a 0x192c2dd89670c6e 0x257c282813b12d6 0x160c4a989471206)) (q (w 0x151c444857b0b02 0x2f04453413b83ca 0x4ec0f6821d05fa 0xe160698122843b) (w 0x19843518cf91271 0xcb4339448b92be 0x111c31583831576 0x12b441780fb0886))) (q (q (w 0xe841118221094e 0x230a2d6c96b074a 0x333c0e581610592 0xda41c180550a5e) (w 0x3ec3e184450efa 0x2f5c34a84dd0d0e 0x115c48b840d0402 0x19a424589290b5a)) (q (w 0x25ac49c89670c96 0x1414330869d0d46 0x15dc2be8953128e 0xe84110895f1206) (w 0x7b40f28547074a 0x1bac45341618276 0x1bc1b3448b9186 0x245c069842d0252))))) (q (q (q (q (w 0x12261cd84850912 0x2d5417e81a119d9 0x16842f7878d0912 0x5d43f2880b12ce) (w 0x7942a3816b02ee 0x240c1f8813b04de 0x2ff2244c50d02c2 0x229c3b2828d094e)) (q (w 0x168417e84370c5a 0x24a44b3840d1916 0x122422b8451122e 0x88c11085990b3a) (w 0x9bc0f285470b36 0x58448183f10276 0xbf452788c28913 0x1dac38e833b19e6))) (q (q (w 0x2f5c31684a709c6 0x24a44b3840d086e 0x167422b8451122e 0x4ec137859b0742) (w 0x15cc0b0890307e2 0x10de244894703ca 0x5dc3f28bef19f9 0x5c4417890310c2)) (q (w 0x275221bc43702d6 0x19c4244c5a50b46 0x1e444dd84a90bde 0x170438a871b133a) (w 0x33cc345833b0b86 0x12a6470858d0c9e 0x251c254820d1185 0x4ec13781e50a8e)))) (q (q (q (w 0x10dc4b5816107e2 0x166c2ce840d0c5a 0x115c48b84511252 0x1a54553420d9206) (w 0x15cc4a982010b76 0x7942a38221041a 0x58409d826f03da 0x115c48b843712d6)) (q (w 0x80648184511252 0x12b422180fb105d 0x24a42068201094e 0x240c22b8451122e) (w 0x339a100c43712d6 0x3ec615812315ca 0x20bc0bb87e502d6 0x8040ba880b02e2))) (q (q (w 0x24e2100c90319fa 0x33ba106c2010666 0xc2418988c30dd6 0xccc4b585bb0d16) (w 0x24e40b0826f0442 0x254c09d81ed0402 0x216c184848a886f 0x259c2fd8cc705fa)) (q (w 0x7942a3822112a6 0x4ec0b0826f03da 0x2cf2245c20d12d6 0x202c45384a981a2) (w 0x5ac0a282fd090a 0x1c743d9833b0cfe 0xc4c64d87c90f82 0x51633489470c6e))))))) (q (q (q (q (q (q (w 0x1cf22d1c21d12cd 0x30ec094840b182e 0x102e43080d91476 0x60c07d8ae5186d) (w 0x27541f685ee8b4b 0x1c6c17b83010f22 0x1684470858d0676 0x1b0c5e1873c8b5b)) (q (w 0x1c1440587e501a2 0x16b40b5816d02de 0x17042d2882f0966 0x5144e684a70b86) (w 0x874461864f0626 0x7942a388611206 0x8344b585a104de 0x24e44a382fd114e))) (q (q (w 0x4ec0b081ed0402 0x5ac2e185ac843b 0x102c4e684af096a 0x230c48b8313028a) (w 0x24a42d1844d0c9a 0x7942a3821d1206 0x8344b585a104de 0x251c4b382fd114e)) (q (w 0x51609d816103da 0x5144a9864b0915 0x516106896b128e 0x8760f681cb196d) (w 0x49c57288b10e79 0x874461810110ca 0x2a940b587c90de6 0x58413785e5086e)))) (q (q (q (w 0x7942b989530276 0x25ac4b38669028a 0x30cc290421d841a 0x311450181a102d6) (w 0x166c2cb839b0626 0x17e463b440b84de 0x2f5c20588c30202 0x5841d0821d094e)) (q (w 0x254c106896b0276 0x259c0f281450ae6 0xd840728750843b 0x68430c85210872) (w 0x1df43f281fb0a32 0xfd41c786f30e9a 0x2aa40b587c90f86 0x192c2cb8437154a))) (q (q (w 0x245c53386690b76 0x230c2cd8547089a 0x9bc481836d1596 0x24a40f2857312a6) (w 0x8344b58967043a 0x163447081610276 0x58a205c59d028a 0x34c39e813d009e)) (q (w 0x3e44d4812315ca 0x129c25c882f0306 0x230c48b8a670816 0x24a41b68acb089a) (w 0x88c2ce8967043a 0x23842cd858d074a 0x24e409d816104de 0x254c106896b0402))))) (q (q (q (q (w 0x7940a289030ae6 0x4ec16e8cee8277 0x5161898be88277 0x222202cc0590705) (w 0x1adc13441619372 0x69c1ab851283cb 0x8361868ba48403 0x1ac210ec2430dfd)) (q (w 0x17ba134c6f90392 0x119433f435784de 0x89c4ea440b8cd6 0x10de02e8380844f) (w 0x25fa245c6691549 0x168e3178643135a 0x39415982850c59 0x166c2ce840d14fe))) (q (q (w 0x166e09d89630c92 0x17ba2cec6f50dc9 0xeac2f445ad8756 0x1e843d985a70cfe) (w 0x7422fcc7a70f22 0x2b5c58e41d18b3a 0x245c06c81228b3b 0x81e09d82068ce3)) (q (w 0x58c08f80d10279 0x79c007805700a6 0x15e1d282230442 0x3e40c1844f0ce1) (w 0x1e7c4ce8a79105e 0x190c4b3862f0cb2 0x4f6167813b12c6 0x26a45728cf700ad)))) (q (q (q (w 0xcc40c184c90b4a 0x24a4080897d058e 0x2184167828d027a 0x15e34082230442) (w 0x2d142d385ad0cfd 0x1e44470858d05ee 0x1e843d983010f4e 0x267433486850b86)) (q (w 0x190c31786590f3e 0x13ea09ec13b12c6 0x4f42f3867f090a 0x1ecc34085e50d4a) (w 0x267433486850f42 0x190c31786590f3e 0x4f6253813b12c6 0x17fc39e85711475))) (q (q (w 0x13c046840100de 0x8842cc80d90242 0x28cc05485970742 0x17222cbc1830442) (w 0xa2c0e281c90036 0x3dc15982af0e7a 0x245c2cb80e501e2 0x23840b48953089e)) (q (w 0x129c3d587110d02 0x257c334868507a2 0x2b4c4178183027a 0x19643cf899d1936) (w 0x4ec4b186430c5e 0x259c02b88c30626 0x47c036808c827b 0xb641d082210322)))))) (q (q (q (q (q (w 0xe94519816519ba 0x5961108223065a 0x70c03881af041d 0x3c407b82af0e7a) (w 0x222416c816501ca 0x2b4c4178183027a 0x1eac38886810152 0x230c64d84a70626)) (q (w 0x19643cf899d00ae 0x4ec4b186430c5e 0x166c5f940a992ce 0x218467d8953186e) (w 0xc4c1d283a10736 0x326c253844706d2 0x15c46180a91252 0x1eac388879f133a))) (q (q (w 0x258c321862f0cb2 0x33da09ec9670276 0x222416c812715ca 0x4f60548929027a) (w 0x72435883010df1 0xa2c14488e10b1a 0x4ec4b186430566 0xc4c07282af0486)) (q (w 0x3fc07a873d0036 0x222416c873482cb 0x3d466d873d02ca 0x1eac388813d01fe) (w 0x15c46183130d0a 0x19643cf899d0cd2 0x258c32189670c5e 0x15e05489290276)))) (q (q (q (w 0x259c02b81891a09 0x2a6018812880af 0x15e49c805719dd 0x14c209ec0dd14c9) (w 0x70c15741658386 0x4ec61489628323 0x81c49481ff122e 0x15e49c805712d6)) (q (w 0x258c2b7856302c1 0x15c48185470276 0x184c295405799de 0x7fe2dd8aa502c3) (w 0x15a103c0d70249 0x15e09d896319fe 0x1651680050da5 0x51a09dc6491a11))) (q (q (w 0xf242f6422182ee 0xbdc37c422387a2 0xe6e13985ee865b 0x2c2a1d0c2cf12f9) (w 0xa2437e41ef83de 0xf261678a08874b 0xb3c163458d81a2 0x16661378b588b2f)) (q (w 0x922cdc1e10a81 0xb3c464401d803a 0x165e1468596804b 0x16b62b885cf1645) (w 0x19fa122c2450109 0x60c3f745c98c2e 0xd601a88de8bcf 0x19c628485cf18f5))))) (q (q (q (q (w 0x1da2339c1cb0a61 0x94504469581fa 0x146a369c8ad1192 0x3a45af46e58ae2) (w 0x1b9628486e481d3 0x28aa112c0570449 0x15c11a46eb80ae 0x1cbe02b8a40846b)) (q (w 0x32190c0570641 0x15c009400d80ae 0x5e02b80168027 0x2f2239ac0571089) (w 0x15c5e3473d80ae 0x15e02b8b488ea3 0x1e723b0c22d0355 0x16ec16d4763801a))) (q (q (w 0x1dae00b87688ecb 0x5c3b1c0130ec5 0x3400b87568f73 0x202e19482248fcb) (w 0x1daa417c079007d 0x1bf23b5c00d0026 0x1fca179c2f305f2 0x141428947f38606)) (q (w 0x216e2dc8698908b 0x179e4f485e71005 0x21860bd81810f95 0x21843f781870f99) (w 0x14562d0851490c3 0x222606180cf0f35 0x1fea3adc1b10eb5 0xf7434948a7850e)))) (w 0x5c00980189187 0x19ac23748df801a 0x8df 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421969742839352174943318742096617521856516),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,10920940888539839766533),(18,101716973289526),(26,98967322140813),(35,59488956659663841706005026728650768388),(43,1013429776952729733),(44,126457663250575),(69,1491011),(73,370272078236985594391291418254612587675654),(84,887310292400373893),(86,67),(91,8486502191235264528518),(113,116010826244244),(116,11437512798288868728851),(134,963870386419851397),(152,9408965480315199152285),(155,66196437058138960729112723),(156,77380661420845722727334094),(157,1693419987324936247),(158,1031445275242373253),(161,2576175538829464527169595507990557),(162,314468205850073573737623715848),(163,1441185968370745361),(171,120960709206197),(174,37480611379034499618013212),(176,108203399286036679835312166),(178,108205022599515166275854406),(180,113945944440104513876451369),(190,14295687349),(199,131406002446470),(200,1396207697866973206),(201,70126220951341722831732870),(202,13872496543863466237993),(203,17181909175),(212,10773132750418941878276),(213,10773348927599370608644),(218,828761848849604741),(221,810742502202318980),(222,1026919682631073957),(223,1026915284316102788),(224,1026919682362613892),(231,10846928735012546469894),(232,262474118076930293647676858374),(233,10847144912193109417990),(236,8560329705974398263431),(241,819750800968704134),(242,262463237744567271133242507268),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981531652230),(247,7261394825205866787613916289900581),(251,980486596373007170792585642030),(254,8412706206641659936900),(255,7748766872050815147554488925798438),(256,881448370657337264749968433157),(257,63306876910826094671536316229660483625),(259,959367885767114885),(261,118211594215559),(262,1720444884563640379),(267,1720444882952634419),(270,15089936610131060293671),(271,1616862088905768998),(272,1441205211233591313),(273,13577312602189103489072),(274,102266259734690),(275,262470492037476332793191866414),(280,9445818464106941382829),(282,8855482116403384385732),(283,16108069005),(286,7261870196598804012843447135625254),(288,11437512780695877312527),(290,9961593115210722435078),(291,77077913344508114605703313),(292,128452426897000134244352014),(299,549707643026093256057979797638),(305,2576168112700828905866535981408297),(306,175925014814737),(308,17613609726801645310645872814238875652),(312,1603406819253616707),(318,1652879341253935148),(321,126457663250599),(332,837769598330101906),(337,12349513891),(343,1396149973036613654),(347,11437512780696078565398),(348,128150822743997068924469279),(365,13577312605488242360361),(374,124258908332187),(375,120410818699412),(377,222108462784558),(387,886415545467305669203459891301),(394,1396172513025081391),(397,2353026940507877404979661744947236),(400,1148522920622260386),(402,1121496924476006559),(406,1783494179029368876),(407,139650796011678),(409,140204444491960),(414,1117020816129425449),(415,16711983273),(416,11437661434118532382758),(417,122060489285782),(418,224307217989731),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,15436906723),(427,13577312604388730732585),(428,11953868503918762827780),(433,125358554316997),(434,116561924366468),(435,125358017388676),(437,108203214796074095909396553),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504854511622),(448,117661570228358),(449,126457663250566),(450,959367886438375574),(452,257522057164172478927826354196),(457,15053020595190753755202),(459,923326993851793540),(461,13577312604388730732561),(462,932334193106534532),(464,104465887043734),(465,986377388634980484),(466,14905446623357811671084),(467,119860593524899),(468,37783433336941040001228877),(472,7261870196599025378302320429162534),(473,107598678058756989990314020),(483,12027736547755672788998),(484,12282405012),(485,18777597050402363529304283675741339692),(515,128106796458149),(517,14020088509751603486811),(523,1400686012485501032),(524,981902380739747986),(539,117661570228375),(541,1121523314164293729),(542,569517405619501529370367164550),(543,14966907031),(567,126035128804232467466305562),(574,118209647952019),(577,136905372737705),(580,2292182188181463838263381710028846),(581,14093884498193834369118),(584,2150173130585465956269840052797468),(596,68916889114188143675048093),(600,122407650373614628820762655),(623,9445881507354093740240),(628,1153045214430617760),(643,1121500773102297223),(645,1144046262788145326),(650,881451091183207301929778053156),(652,886400735498763035597200875593),(668,828755250907422853),(706,7261870196598804012851694345314342),(708,1013411081765437588),(710,12282405021),(715,100617462005910),(716,1657386792460812329),(717,8560329705973257527431),(718,63477898215840277688793395428265082942),(721,4686036011203080994878),(722,69823768117495331263103135),(726,1148550411634647238),(730,131957301805228),(731,130307430383788),(740,14020088509751603462195),(741,9445881516150522306705),(742,13503584176538181550126),(747,299617157098880736327386284102),(749,77077839584536372819968158),(752,138003609215111),(753,1144046262788087982),(755,88517128732700),(764,933444573054567718107344601165),(765,108505778346419773464436837),(770,1013428127954018461),(775,1720444882952806462),(776,136347495702613),(778,3416421),(783,1144032512986611838),(797,122060220784775),(815,1153058409979617464),(822,7859209291242790887558),(824,1148550411634647206),(825,886400735498763035595321565225),(828,1017933926738911410),(829,139654822838458),(833,933445177517486532621052477519),(836,1720444884026638398),(837,4685968442362444513312),(842,824241754735673468),(853,14315123789751604518916),(854,3481897),(855,1769950938648330244),(856,1787965337157812228),(857,1080989263283986504),(858,1751958533056086060),(859,1823994134176776196),(860,274848683283127074027672223748),(861,7748447747163028619411),(862,12655038443398636167190),(863,8302039248048467902494),(864,3547445),(865,828761847977091205),(868,3318031),(869,3514641),(870,3547409),(872,3252503),(873,81372182396980),(874,3318043),(875,3383583),(876,3547423),(878,3318049),(880,1319612968828518444),(882,1085497268072390852),(883,3252519),(885,72544109497576525491961989),(886,3449129),(887,1148555905367113890),(889,3547433),(890,1769972931565568044),(891,67103316016394208050987140),(892,1783483730447679532),(893,8855473082259450224692),(894,1819512527466643500),(895,1842030525603495980),(896,126035018231867610875183154),(897,3416373),(898,968375087102427283),(899,2924855),(901,16712081577),(904,3547447),(905,136905372737720),(910,3547457),(911,117110337872050),(912,139650191532151),(913,3252569),(914,131956697145449),(916,3318087),(918,13503584177088541343783),(919,77380144857964065150599372),(920,3449161),(921,3514697),(922,1148541615004549255),(923,3318105),(924,12950091770787864870978),(925,117659958976631),(926,8412697199442405212308),(927,1153054010859307153),(931,3416405),(932,7727885293725235147024144244703252),(933,3383639),(934,3449175),(936,1026940575633998021),(938,80273342496875),(939,756685010740740136),(940,80273342496840),(941,125906363785385),(943,954843394345042004),(944,10773389486384832880644),(945,8043708269822869651508),(946,111225861386504545709457449),(947,3514721),(948,80273342496892),(949,119860593524860),(950,1143994578694602878),(952,2353039321721917269672125079879748),(953,3449189),(954,1013427028241260740),(955,136353804632183),(956,31133566412661804285370376),(957,136904768413877),(958,3449191),(959,3481959),(961,631419243840446821342454792354),(962,963832449174519889),(963,1080944183911415920),(968,3481969),(969,963850593599782998),(971,124826092412252981700476978),(972,819735405523927094),(973,1008886589873487968),(974,810728206269186100),(977,3121529),(978,1153045214430232671),(982,657604719426961424),(983,38388006967746293204910118),(985,3416445),(986,38387859407305048609521695),(988,981897982156111924),(990,14130714927699797540944),(991,1278005),(995,828762946816958503),(999,125352446599209),(1003,8523224525002509721750),(1004,1117012568181407864),(1010,8043708269822064246824),(1016,887309742778802308),(1017,92369446740008),(1020,959367887847833764),(1021,1396163716932059167),(1029,9408699767386824523935),(1034,125357547167876),(1035,711649014467035166),(1039,117110337888437),(1040,118207634505758),(1047,59243416400319521383055493),(1052,13872496543863466238055),(1053,13245334269153927553118),(1054,99515802632276),(1056,1148550411231920335),(1057,77380144857964065217847501),(1058,107598678058758090038738980),(1059,115466288296764196480933943),(1060,108314244595845),(1061,13208413748962578186278),(1062,138001058799764),(1063,130306356584580),(1064,959367887847760019),(1065,1148536116775346326),(1067,14093884489946423025695),(1069,1153061707239112815),(1070,13208440776058035019846),(1072,88512699531280),(1073,13577366650332836864017),(1074,126458266828947),(1075,9408924972660719100111),(1077,8117526758669507674244),(1079,572017632325533727),(1080,14228070487),(1084,125358553636981),(1092,1008892638194090080),(1099,14362288225),(1107,1396163716932083743),(1112,968375087236456583),(1113,1035926876180766772),(1121,9445881521098123239623),(1126,9371954918370355814558),(1127,1144039658134085701),(1129,139650191056927),(1131,299617157098894247123516391441),(1133,287233222680611878381157646344),(1134,122060220711071),(1135,981897982155915292),(1137,8855464076159304409142),(1138,1026907584580100126),(1139,116556554756169),(1140,125352446664809),(1142,1116972980930379896),(1144,1026920778719633462),(1145,14363033724),(1146,1026937271394050132),(1212,14228070497),(1213,123159665344633),(1214,855785096552554646),(1215,14093884498194169839678),(1216,14093884498192558907423),(1217,6383316631413488566420),(1218,1148536116574019782),(1219,7261870196598804012851693875413014),(1220,3383607),(1221,14093884498192760234015),(1222,115457101809206640602046526),(1223,1153061708313116883),(1224,1860056471401062422),(1225,954855486489436200),(1226,138003474981012),(1227,11437512784544503603222),(1228,13208364209366676987945),(1229,140202162667679),(1230,3383679),(1231,3137917),(1232,83021986971678),(1233,2535603292889062655211326757535792),(1234,2576175539736601708340871393149008),(1235,136904701313193),(1236,1013411081899655304),(1237,108203214782563847118823494),(1238,1724945185656176744),(1239,120960574963893),(1240,2576175533993503016825790451154975),(1241,101712879058984),(1242,14130642861308592652320),(1243,1013428127752511638),(1245,1720444884831944759),(1246,3137857),(1247,102763159193687218027266068),(1248,2629943),(1249,81919253839900),(1250,212945636062480596847296561156),(1251,1396185707164614694),(1252,11363739315200122454036),(1253,756686656652083240),(1254,2576175540341064627155385100779568),(1255,819737051435286580),(1256,81921938456628),(1257,1143996227424780340),(1258,262470492037476332793191841836),(1259,6789226075724801294471),(1260,101167217746067),(1261,117110337872019),(1262,120960709206164),(1263,716158662482231432),(1264,107601666485341776270606372),(1265,101712006660136),(1266,31434358922440823179313160),(1267,210560637861920),(1268,88521222914078),(1269,3449209),(1270,3088705),(1271,8855464092651978825812),(1272,1013428126947205270),(1273,3383655),(1274,107900983300638041969311782),(1275,13208332683068297371689),(1276,8191322743814277611670),(1277,828762947891413043),(1278,1153061707440586911),(1279,1008908029410410536),(1280,116559507628072),(1281,38388006967746290587664416),(1282,1121512867863625780),(1283,101167217918085),(1284,101167352160404),(1285,116560312934452),(1286,14362001461),(1287,136903560470614),(1288,14227873879),(1289,14228095073),(1290,14227873845),(1291,136901613240372),(1292,116560447152182),(1293,113945944503149959179591718),(1294,122060489285767),(1295,589877),(1296,6004167716078464845957481334382630),(1297,1441221706256875551),(1298,38387896201690914952200230),(1299,9408852905719624155286),(1300,107598936367221066481573956),(1303,11437512784544503603238),(1304,1396185707164639270),(1305,628940642055360348704992313486),(1306,8486515702034146181257),(1307,1126024165750956215),(1308,14020097521899197530204),(1309,125358621237395),(1310,107598124629397786098835497),(1311,8855464076159572877366),(1313,1396163716931960863),(1314,2695465),(1315,1026920776303419446),(1316,114852565098911131373248581),(1317,101167352160420),(1318,6641476438213530296372),(1320,15975411826677053276198),(1321,118211594469559),(1322,1157562001888608368),(1323,314470019275912684102266372134),(1324,136901480063109),(1325,8117288054694178070661),(1326,123709756727494),(1327,107598235332395619655786537),(1328,9371954918371362455710),(1329,8560320698775009263749),(1330,1031445275242299525),(1331,1126024165952250003),(1332,7674566190327676371077),(1333,131951865233461),(1334,963869282008637492),(1335,8117553768722198667412),(1336,136901613813800),(1337,140754200363177),(1338,101165137297441),(1339,11437512780696078565407),(1340,1720444885033213983),(1341,114852565098911132782731356),(1342,16712007849),(1343,122060220833942),(1344,936835043887792261),(1345,16712007861),(1346,314474553079800153585719427120),(1347,14093884498192760496183),(1348,1445689568937689110),(1349,2287643989510319243286),(1350,75264413966151874183225470),(1351,1153058409375260853),(1352,1044961022799618212),(1353,17046683701),(1354,8301994213702737592477),(1355,118211795779732),(1356,16712007863),(1357,9187523506974262820904),(1358,8265123246852728783044),(1359,123151745474645),(1360,1121500773102272671),(1361,113260906135695),(1362,14093884496544566927454),(1364,2576175540341064627155384631164976),(1365,126455112474729),(1366,1121528813937500344),(1367,1121528813870391480),(1368,139650795937950),(1369,1121523316177813670),(1370,122060220457095),(1371,3121509),(1372,1013428127752904902),(1373,896317493198864519),(1374,101167217672229),(1375,13208332683068834390054),(1376,4259615217133407037068699517697311712884391967),(1377,108203214755541698256355366),(1378,8781695141208258961583),(1379,2393604140929220610521119093817382),(1380,123709354033309),(1382,101166278246535),(1383,98966516506676),(1384,828761849185173637),(1385,14093884498192089145375),(1386,13171484235866900856880),(1387,108203399286036679835312198),(1388,9445818456959444705440),(1389,9445746393866908729503),(1390,9445818456958974943392),(1391,9445818456958303469725),(1392,9445746396066401747101),(1393,576949881706115761722038304918),(1394,101165808402565),(1395,136904701681848),(1396,101167217803421),(1397,101167217582213),(1398,126451958226985),(1399,14228070517),(1400,8855473099851636269140),(1401,1044962122310688903),(1402,117112082825397),(1403,1153061708313157822),(1404,124806919266468),(1405,118211795779765),(1406,2576175539736601708340870654853168),(1407,1148541614467629206),(1408,1085494519158849702),(1409,8523224525002509566087),(1410,8449437547608159715461),(1411,1153045214563803169),(1412,100617462079638),(1413,108203214782563847118823462),(1414,1148541614467727510),(1416,131951059410985),(1417,9482639885311252005000),(1418,67102172214685994126139542),(1419,12080873597),(1420,8117310574342186369157),(1421,122060220211335),(1422,14093884496544566927422),(1423,1080943083728019497),(1424,11437553330685045162015),(1425,1071984270167023814),(1426,959382179284066437),(1427,14093884498194169970750),(1428,10604478494),(1429,100066028134454),(1430,12215091254),(1431,15436316774),(1432,10470006856),(1433,1278024),(1434,4686035992507624718367),(1435,131949516365865),(1436,819742001922236439),(1437,125352647761989),(1439,14093884496545103724606),(1440,14093884494345342246999),(1441,15301812341),(1442,2576128491667288936085707345477676),(1443,7859263343234412232836),(1445,100066161918015),(1446,1026919679208005684),(1447,824257697989820468),(1448,1720444882952609847),(1449,1396198901773951014),(1451,136347495702615),(1452,1657386792460812336),(1453,16711999657),(1454,968373436358566035),(1456,13909313432329279275016),(1457,1117018059497611305),(1458,77078171589914098054824056),(1459,126458065109089),(1460,9150589481488032718968),(1461,11437535333329435811878),(1462,1144034165945630846),(1463,125351037247573),(1464,125358553464929),(1465,71637304344289428509073540),(1466,107599010140684363347304516),(1467,1441205210763886623),(1468,1032479775865302696979031826468),(1469,136904567095465),(1470,68916889244808476659810461),(1471,1711436585663029340),(1472,968387732626989206),(1473,14093884496544902029359),(1474,968389381894627487),(1475,6789194545579406164113),(1476,13134604256868827963428),(1477,552159645380695914853813379110),(1478,111225344864159682557190192),(1479,1008926177124515936),(1480,299617157098871729127997325380),(1481,11437841578103627202598),(1482,77380661380308928101482672),(1483,107598678076773038438522948),(1484,1720444884563615838),(1485,108312969494662),(1486,77078245489489180878422206),(1487,7932955736241568268447),(1488,118207567093831),(1489,13134604256868827963460),(1490,14093884494345342009403),(1491,8265123246852728389780),(1492,299617157098880736327386284070),(1493,15053047628335000698926),(1494,8892375605650314944687),(1495,981902380337037398),(1496,108203214782563847118413862),(1497,122060220588179),(1498,93091568209844249846685716),(1499,7261652348470038079608838326902822),(1500,122060219670551),(1501,1026937827122905220),(1502,139653412757623),(1503,1144001175092994143),(1505,999917325514866823),(1506,628948804001783746175322800278),(1509,2941239),(1510,14093884496544365264951),(1511,1004420922859913246),(1512,140754200436967),(1513,140204444623079),(1514,140204444623080),(1516,111225787599528250737033264),(1517,9408965499558397796542),(1518,1040449725516660871),(1519,108202698242201285109932073),(1520,11843341154166113714198),(1521,122060220833975),(1522,70126220951332925597876358),(1523,31132127499066211769253910),(1524,257522660298858163390787092488),(1525,139654822863034),(1528,14093884498194169970782),(1530,8117490718327281189009),(1531,1148541614467629239),(1532,4685968442361504858143),(1533,1031424932129947781),(1535,7674638256168252850309),(1536,140202431144134),(1537,9408961004756541432034),(1538,131407076188294),(1539,131407277514886),(1540,101167217918109),(1541,120960574455955),(1542,1720497661725851703),(1543,123709488251039),(1544,4807505549463016331527576549130372),(1545,1067476821644779680),(1546,8892375604549394137252),(1548,122060220809399),(1549,14363033721),(1550,828750302903672965),(1551,968382783885336742),(1552,1148554810351878313),(1553,126458804101254),(1554,8486470663288355209350),(1555,1035946125889290374),(1557,101165741252743),(1558,14093884491596093440062),(1559,101165002055689),(1560,968375085693018247),(1562,101167217688709),(1563,8523395679379461947524),(1565,101165808386183),(1566,8892375604550803300525),(1567,756691059061342248),(1568,9187550532977523703905),(1569,1062977070912282788),(1571,1121526065091354820),(1572,14093884498192559169598),(1573,118211795796118),(1574,1121527164602982497),(1575,120960709206212),(1576,13245334269154263154750),(1577,8449437547608159789189),(1578,968391031162069127),(1579,107598678099293235598630948),(1580,1071983720075411495),(1581,1126026915805282482),(1582,136905372770487),(1583,71335183677961894102401192),(1584,120960574963845),(1585,11437553347727475515414),(1586,86871083065377),(1587,1396180210076278806),(1588,887310293809660038),(1589,2576158201926000357332444686770198),(1590,4503234731599910820776388678795406),(1591,17181909161),(1592,8302034746649542385821),(1593,8892344075504718553248),(1594,1080990362527146057),(1595,122060220711095),(1596,4464643552723396763715),(1598,89464348029142593159110664),(1599,123709488226439),(1600,136901480063124),(1601,117110337872032),(1602,1071984270166999175),(1603,125906229469332),(1604,9445881521099398504670),(1605,140202162692255),(1606,8117490718327281188997),(1607,140754199961781),(1608,886400735277397600363541504038),(1609,950360688592978068),(1610,9445881514501254799550),(1611,9445881516150522241214),(1612,13577312605488242302993),(1613,1720444885033271351),(1615,67103094659984316997820566),(1616,1148544913002610895),(1617,990879889489051781),(1618,17181909173),(1619,828761847977115781),(1620,9445746397715132317841),(1621,968375087236792486),(1622,118211594543254),(1623,140754200355045),(1624,990878239617548321),(1625,101165808377992),(1626,75264192600716641195188359),(1628,8892344050210917433480),(1629,117112082899092),(1630,8449563661043385147557),(1631,16711614569),(1632,93696104915640006664953897),(1633,136905372795105),(1634,140204444549345),(1635,314474553264290111771061502000),(1636,1013427027905642644),(1637,1153045214564941981),(1638,122060220809351),(1640,20771479616327491572077834781940203566),(1642,70126147164364328817426564),(1644,89464348038150891925479432),(1647,123709488275615),(1649,38387859407305048609513501),(1661,113945944440104512735600681),(1668,1693419988264484965),(1670,14020088509751603454037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750126,get4 s2750126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa335c6951191 0xa543eb46958b7e 0x6240c687ca8faf 0x1f9600987e491c3) (w 0x1ee2481c6131639 0x17aa48bc4c3099a 0x60c09149298b86 0x64c2a0493981f2)) (q (w 0x148c11b803e8327 0x3f407987688a47 0x254e2278906928f 0x9ac0e786e70659) (w 0x10c41b88a850476 0x16ec2fd885d1616 0xccc479890b0d66 0x23fc47d89050ca2))) (q (q (w 0x160c2bd858111fa 0x10bc20d89530cc6 0x113422582ad03da 0xb5416688aa839f) (w 0x14fa0e7c44f039e 0x12543ec423b8ba6 0xfec1ff87d885ab 0x8943778130865b)) (q (w 0x174e20085008263 0x2b5a4afc4cd0fb1 0x113448349638b76 0x2ab24b5c44f12cf) (w 0x28a453d49b98b06 0x28ae2c08a829453 0x1f6a516c71d0f29 0x97c13981c3170e)))) (q (q (q (w 0xc4c2fd89cd1616 0x2a0c2bd88ff0b76 0x26e448283331216 0x1dbc4ce8b1c9483) (w 0x15ec47f8c570626 0x2414199890b1506 0x1acc52081a11372 0x242c33489b911fa)) (q (w 0x18e432a8a2b0666 0x106c47988fb116a 0x73c226844b085e 0x2e0c49441cf92d6) (w 0x147401d884e8d67 0x185c342484f8a3e 0x28ae388899d0566 0x29062df81cd0a55))) (q (q (w 0x1e72527c5a719a1 0x127400b4aa781e2 0x28b419d4acb892a 0x2c3e226889895af) (w 0x177c34d41cf839e 0x113c4d981ce8bbf 0x27cc4d541cf83da 0xb5624e82d4967b)) (q (w 0x2d2626084cb0fb1 0x2d5649d833312e1 0x1d8e24a8acb0ec5 0x2172494c2671251) (w 0x31445854b5f86da 0x2f0655d8348970f 0x27520f5c24b03d5 0x1bf2243c48d090e))))) (q (q (q (q (w 0xff4280448d8dba 0x2f1e18c8c2c8dbb 0x17741f083e51465 0x2f260c78be49467) (w 0x20ca28cc6510a31 0x157c4b6465181da 0x16c2a04bd79296 0x22142b5895497db)) (q (w 0x1dfc100804697df 0x1c2438686150d5a 0xa1c0d285050c7a 0x34009875897e7) (w 0x2fcc6604bfd802e 0x305e189854f17e7 0x202a614c0070375 0x15c462143238646))) (q (q (w 0x2b5656a8c569017 0x29c050824f0501 0xb5c07c8126849f 0xbce35b82f29867) (w 0x30e6018802f0a3d 0x1e92621c1890a01 0x16f41e547a58312 0x296e0678a5a8797)) (q (w 0xbc405c847f0831 0x7e205cc293146e 0x1ac476429380ca 0x11fe1468bfa85e3) (w 0x2d0251bc54f14bd 0x1a842e54a5f8c9a 0x2d063218bf08b97 0x3a251cc62f1471)))) (q (q (q (w 0x15ac2cc40e98caa 0x2fee3278c628b33 0x33620cac62f0329 0x192c6634c458ab2) (w 0x17ee2a485fa98af 0x33024c6c64b1319 0x194c3394c638ca6 0x80631e82008ce7)) (q (w 0x29ea28ac6370a29 0x194c5204a7b8c6e 0x286e3278a1a9483 0x28ca2d2c4c90b49) (w 0x163c5274a338bb2 0x12262c78488949f 0x8f21e5c5910795 0x192c0ff423d839a))) (q (q (w 0x163e2a48ad483ff 0x80a023c1a5008d 0x18ac21342038aaa 0x194c11e4ad5854a) (w 0x1f2430d8a50847b 0x29462dd8c2d14ae 0x31ee2b6855b12a9 0x257a54fc44b153d)) (q (w 0x2f2c297495f8986 0x15540fa4c9d8562 0x9f613e85cc996f 0x5322e6c66f13a9) (w 0xca42ef4cc1877e 0x1bc090432989b6 0x15cc2ec8c0289b7 0xfec27e45df8a12)))))) (q (q (q (q (q (w 0x333e244850e998f 0x1d3c388877f0b09 0x156444545858ea6 0xed41b2474f8aa2) (w 0x253c2a5895a8ea7 0x158c2a588fe99a3 0x23f42ab894299a7 0x3dc5534cd399a6)) (q (w 0x24142a888fe954f 0x21cc2b388a099af 0x11602281d299b3 0x298c0e9c0390859) (w 0x3740a64cdb86c2 0x91404b40dd80f2 0x14240d98a62812f 0xbd417f86fc848b))) (q (q (w 0x2ed631f8bb499bb 0xe9c0098017068d 0x10aa670c36106b6 0x343a880170696) (w 0x13e2215c3a70026 0x15c2158a6907c6 0x10b41ae803706c2 0x53202bc427081e)) (q (w 0x9cc3e8442b806e 0x3cc3eb4ce584de 0xf9403047d785a6 0x1e6a030c37d0a8a) (w 0x200a673c0c701ae 0x1bfc5d54ce985f6 0x33ae207862c9757 0x33b610c821b0655)))) (q (q (q (w 0x3222677c45511f5 0x11544854cf18982 0x2afe0e58abe99e7 0x159c0d383530a25) (w 0xd4e1be8544834f 0x335a0efc5dd03be 0x155447f437d98ea 0x221263acc7b120a)) (q (w 0x31d4445887b0aa6 0x335e2298cee98f7 0xc3c677c2610675 0xc5c6774cdd99ba) (w 0x9de13b822499df 0x47a022c04503e9 0x16644ae4cf580d6 0x33e6037875899ef))) (q (q (w 0xee61dc83b50a35 0x242a67ec5631009 0x226267fc95b0aae 0x2262680c8a30aae) (w 0x115445a4d0388aa 0x341e22a887a9a0b 0x2642685c18d09f1 0x23f2687c4b901da)) (q (w 0xfb42584d1188aa 0x267448185189a27 0xa92481c5bb13e6 0x158c47d4d15850a) (w 0x2bcc0904d179266 0x6e41b085209a33 0x2d5e5ab893c9a37 0x34760ba81770f95))))) (q (q (q (q (w 0x23f268fc4511131 0xc4c43a4d2188a2 0xbf44b24d239122 0x240422e89369a4b) (w 0x34a60808b0d1a4f 0x103448a845b1201 0x1d52694cd291a57 0x165c50380c503c2)) (q (w 0x3494452828d1902 0x2544493810105ae 0x32062068b0c8b2f 0x2304694859712c1) (w 0xb222cbc969124e 0x214c34784450506 0x24545f1840d0cc2 0x149416b890108ae))) (q (q (w 0x11744804d258202 0x249c69289611a53 0x34962cb89691182 0x34b60c482fb1011) (w 0x1d545038ae5114a 0x131c5fb8bb31576 0x2ece0808b0d0c56 0x156432286330bad)) (q (w 0x2ecc16b89e312c2 0x2fdc5f18369122a 0x230426385930b22 0x1e8e3d186588baf) (w 0x249c69285d7126d 0x22922cbc59712d2 0x103422045d785fa 0x349645887549767)))) (q (q (q (w 0x164429585571201 0x129c3444d2f8b26 0x34c616489f90612 0x82c1ed85370705) (w 0x18ac54c8443088a 0x82e16b8101058a 0x18dc5d183511229 0x2b8c4a28901081a)) (q (w 0x151c52b895115ce 0x1a243e086150b26 0x2a0c2eb49458b22 0x70c16b8101128a) (w 0x259410582bf0612 0x192c628852c857f 0x2a642a3853712a2 0xafc253844706d2))) (q (q (w 0x4042c985910b2a 0x82e10583090386 0x82c163828d0bad 0x82e08082d712ca) (w 0x4045728d25024d 0x19642b78900857f 0x129c5cc87c313d6 0x2ea2296c6430886)) (q (w 0x14de2c985910ab2 0x229431a8d2b0a59 0x258408082cf13c6 0x24da2c9c8c10416) (w 0xafc48a84591a5a 0x18d42968415081a 0x14b610589610202 0xba423e8c350ea9))))))) (q (q (q (q (q (q (w 0x24dc2d283308baf 0x25440f085d71a52 0x1a143e1877d1a5e 0x25f416383090386) (w 0x165442f828d1612 0x190c08086810b22 0xafa198c20b12c2 0x28d22cac7d71a5a)) (q (w 0x40409382bf082a 0x221c69385951a5a 0x258419888a50a5a 0x82e46085930416) (w 0x165a15fc5d11645 0x2272105c9270416 0xc0c45643319a3e 0x164e16e852d8fea))) (q (q (w 0x25ba134c1c504d1 0x13e22cac93f0d46 0x164a2cbc4cd193e 0x140c28e45d78f7e) (w 0x1dfc0fa852b0342 0xa3416347558d5a 0xc740e68b868faf 0x17c0f1485f8c9e)) (q (w 0xd5a4a2c53f0a7a 0x18545cb4965945a 0x28d61a88b9693c7 0x180252bc1610d09) (w 0x189c2a24ae387ba 0x4c1c14b238882 0x13146544b8787a6 0x172630585c89733)))) (q (q (q (w 0x111c222847909b9 0x17641bc853c9747 0xc0417b8b449753 0x25765ac895c986b) (w 0x2d6628485730a79 0x18543be81ef0a21 0x16ec54287c10f86 0x168431b85050916)) (q (w 0x1f6c0788cf883df 0x4a40918c3b1046 0x16b402f8670950b 0xeac11589d4993f) (w 0xeae13785ef03ea 0x1102654c62b0881 0x168a67cc3490696 0x1a8c5e84d25894e))) (q (q (w 0x349e2b7875897a3 0x26244f58c670cb1 0xe82694c7150e32 0x1a8c64743a181f2) (w 0xc0c4e182a4991f 0xa3448e8d2b8536 0x114447b4d2d85ae 0x2472699c90f1a5f)) (q (w 0x34b444d8d3585fa 0x34de2b9851e9a5b 0x65a69ccae71221 0x9bc5fc4d3b8d46) (w 0x34f6353819697f3 0x150269fcd2f1219 0x1ee26a0c19b033e 0xd9a6a1c4d509a2))))) (q (q (q (q (w 0x1e741df8af30ae6 0x328c2168121029a 0x189c58b849b01a6 0x12541d34d458822) (w 0x1e7417e886c874f 0x2c00a82a31a8f 0xb746a342a38022 0x4400580150546)) (q (w 0x318c5e58abe8547 0xa8e1518868957f 0x1a121d3c49d074d 0x18bc3348643135a) (w 0x26b6670836690d3 0x67c0cd80110325 0x20fc4e182a88327 0x6640ce82fd0606))) (q (q (w 0x1ce639c84bc833b 0x11126a3c3ff09f1 0x10340808be31846 0x352e65d83669a93) (w 0x1d620cec19d10d9 0x2c00a8d4d88b6 0x46151819d0022 0xa1c05f80c10009)) (q (w 0x95c1ef8162800b 0x121453d40bf888e 0x58e1e983828183 0x2a420cec54f03dd) (w 0x2e320cfc19f0332 0x126c21641ef95ae 0x14fc66285e284af 0x13ea151c5731566)))) (q (q (q (w 0x19d409c4a91876e 0x353e24984fa95af 0x23b24f8c0fb13e1 0x4467c4d519a9a) (w 0x19642b48bfc9aa7 0x193c31989910f3e 0x355e2638cf89aab 0x15462a885bb10d1)) (q (w 0x7ec14281a10551 0x1cc3ab826f0566 0xb742a3812900c6 0x1d7c6aa87d91506) (w 0x2fec3ce8afb01a2 0x326c3e487110de6 0x39408087990c9e 0x5bc46f87ad088a))) (q (q (w 0x13243b6881702da 0x1da46a984a7098e 0xe741a483470746 0x5ac008834b072e) (w 0xd2c1a4844483f7 0x2e3c0b889a10022 0xe5c1ce83a303f6 0x205a0fdc42f0022)) (q (w 0xc4c18c8799170a 0x441a583490eda 0x136422441fb83f6 0x10bc0b888171342) (w 0x11246ab8b8e8893 0xe741a483a303f6 0x7ee008834b072e 0xcea224c0111aad)))))) (q (q (q (q (q (w 0x115c5fe4b8597c2 0xbf43ce8afb0ebe 0x1da42248b8f068e 0x441cb83a3073a) (w 0x15a42d187688893 0x2ff6224876d0eb2 0xc0c3ce80d111bd 0xb7c094876905fa)) (q (w 0x1eb43ab8073031a 0x1c5419d827304de 0xe5c1ce83a31322 0x1e645fe87d90022) (w 0x39407d810109ba 0x7ec1a58349088a 0xe741cb84490eda 0x33e425380110746))) (q (q (w 0x268422241fb8022 0x11243b681fb0632 0x10bc008834b0692 0x14f412a850a83f7) (w 0x126c21242558a82 0xd2c1a38af48893 0x11343af47ad8022 0xe740fd8baf0f5a)) (q (w 0x1d6400883a3072e 0x2ebc22687588f5b 0xe8c1cb839d03f6 0x11445d748df8022) (w 0xc143b449a183f6 0xd2c1a384490032 0x1d7c3d6879d0022 0x26845c7430591be)))) (q (q (q (w 0xe8c1cb839d060a 0x1462182c7590022 0x115447644498b76 0x237e25f8ccc8a33) (w 0x33aa4d0c16f1669 0x17045a04bfd8cea 0x3543c942238446 0x3f43c94b41818a)) (q (w 0x1c43c94ceb81e6 0x101c2144d5380da 0x355615584079976 0x355e46582870711) (w 0x24c46acc44d1215 0x35766aa86629ab7 0xb7438f8d5f8c56 0x358e22889409ac3))) (q (q (w 0x35826a5cd4b15e9 0x3586457891f13a6 0xc6a15fc379057d 0x25d218dc1cb0a0a) (w 0x72c15b4d619ac2 0x74e01e81d29acb 0x27e05383d9013d 0x15f41ecc5af0a35)) (q (w 0x32de1378cb69acf 0x7ba6b4c4d30685 0x74a6b5c26f0ada 0x35b606b802f1626) (w 0x10a26b0ca931ac1 0x35be206803d0072 0x22426b8ccf31261 0x33fc2b7850903b2))))) (q (q (q (q (w 0x25da67fc90b0a8e 0x1dd45b64d738c5e 0x103426284bf19c2 0x22440d9876c8eeb) (w 0x2db6485856f19fe 0x1dd432c8be30e41 0x33fe22e89411ae6 0x250407a877514fd)) (q (w 0x2db64858b6d08ba 0x247c5b68cff1215 0x11744a04b6d9ac2 0x2db267fcbe30eea) (w 0x232c4e487030f42 0x247c05e89d319fe 0x27264858d610342 0xf430f87750885))) (q (q (w 0x247c20689c90852 0x272622e890a8eeb 0x1dd63ba89411ac2 0x111423883db19c1) (w 0x11025b6c40d186e 0x2f9267fc53d07c2 0x125c0064bed97da 0xde455c4d73893e)) (q (w 0x1264249800c9573 0x274c5dd41d383a6 0x1dd420681c10536 0x70648f8d6f123e) (w 0x35be01e840d1775 0x274c16989fb0711 0x11141b4852f0386 0x7046b780bd081a)))) (q (q (q (w 0x1dbc4f98bbd123e 0x6844ad85050a26 0x1dd44a78631069e 0x274c6b741c19ac2) (w 0x355a1c4c91f0eea 0x6844ad81c10a0a 0x35bc05e834f129e 0x7061c4891f0eea)) (q (w 0x11141bf80c70ed9 0x33440e04389881a 0x1dd46b7803d0712 0xf430f891f1ac2) (w 0x10a417e89d28383 0x70648f81c1081a 0x25da1c4c4990db9 0x2cc0a441c18382))) (q (q (w 0x11dc09f45138156 0x35840e08d7088ef 0x1b765b086588383 0x18c0f883410241) (w 0xd06351865e83e3 0x13da32fc4bf0685 0x34da3bac3f90d46 0x115c48549fb8a12)) (q (w 0x22bc4e98d5496c3 0x24c4206866305fa 0x11443308a55123e 0x25d252ac5e51216) (w 0x27265b08a551392 0x27d252ac497084d 0x153c2828a370396 0x2d8654988ae93eb)))))))) (q (q (q (q (q (q (q (w 0x11744ba8bbd85ba 0x95a4e4c9c91216 0x2a345ac425781a6 0x132437b4a8d8a12) (w 0x260e4c181ba99a3 0x16143bf8ac30871 0x223c0e5855b0572 0xdb407684b90c9a)) (q (w 0x10a427980a88573 0xbec40840a998c2 0x1efa69bc1891587 0x1efc4e84d5781a6) (w 0x2d1a6b0c0d30836 0x30ec09484270062 0x2d1e0c4849b04ae 0x35864368d610f7e))) (q (q (w 0xd1c05a84070ff1 0x2bd427981231876 0x2a2071c0e3084e 0x2a60718d6d1926) (w 0x22b44e88ca50cc6 0x38e436841b1ac2 0x2e52203c16f028d 0x113444d49d18d42)) (q (w 0x358607a8444972b 0x35b61ca839f0945 0x1ee26b7c5691131 0xf5623883d5076e) (w 0x2c5a6b8c0d3162d 0x35c421683b51886 0x1a7c26587b90932 0x15c40a4d71881e)))) (q (q (q (w 0x270c4708257029a 0x218c1818b170fa6 0x226420d87c50f22 0x2a8440d48159142) (w 0x1a1c53c88930612 0x2a8632686691376 0x1f0440a87b30181 0x35c445786691542)) (q (w 0x227431584a71142 0xd6c66440c1881a 0xfe424987b89543 0xe2448b84ff09f6) (w 0x1afa664c6a30306 0x35c627d850107fa 0x1ee44568495162d 0x60c6b883fd07f2))) (q (q (w 0x2c3c44e4d71829e 0x226c6b88adb1aeb 0x13ea664c1831992 0x34c24d8aa1122e) (w 0x245e4568183162e 0x22ba6b8c49b162d 0x1b840d54d7795fa 0x7c115831505ee)) (q (w 0x1ecc0fc81f50b92 0x1e543c687110de6 0x15540e5826f06ae 0x290430d83148457) (w 0x7c0d586df0d6a 0x1bcc4f981f903ea 0x9bc3ca878b0e22 0x1ee218ac5550396))))) (q (q (q (q (w 0xaba2e4c3ff07f6 0x5bc19b80850092 0x26243658099012a 0x1dc0fa86e90de2) (w 0x324407740498356 0xac415784070c36 0x25a03bc1cb0ca6 0x1c6c03b8311066e)) (q (w 0x1ab44c489f30d96 0xc00086e90de2 0x1f4c034804903f2 0x1b1436f88990b92) (w 0x1bd435a86c70d9e 0xf2c2de85bf08c6 0x225417b831505b6 0x72c137850d114a))) (q (q (w 0x169c2d483e90aaa 0x143445283e90456 0xe65788a30282 0xc442658a51115d) (w 0x125425386bf0f72 0xc62184ff093a 0x228c32981cb0aaa 0x6240cb8893195e)) (q (w 0x1262c08a728007 0x1b7c33e86950d69 0xbdc58b81ab0006 0x7e40fa8301003e) (w 0x229438686ad0f22 0x65c44981cb0a1a 0x9bc2a38caf1146 0x15f4454804910e6)))) (q (q (q (w 0x301c1bd813880ef 0x110c2238623131e 0xabc44e80e5098e 0x72c18880771486) (w 0x65c449804910e6 0x1de2be8caf1146 0x1294042c39f15ad 0x13ec24283b70006)) (q (w 0x60c267891713fa 0x21cc65780771036 0x1de2be88a90092 0x129c27d84850005) (w 0x280c528816b162e 0x9bc03b88af0626 0x12443981cb0ca6 0x32bc45181971126))) (q (q (w 0xe2be88a90a8e 0x13dc08b83d3088d 0x512024c4c509d2 0xc456407780d2) (w 0x2ec44e340038cba 0x16ec32581cb0aaa 0x195c4d98662812b 0x1df404a88730b02)) (q (w 0x26343e487110f86 0x1a7c45788ad0626 0x25e00186a31152 0x5e423781510871) (w 0x293c36d8619186a 0x11241d683eb0cfa 0x326416d85eb0dea 0xc0c180874d0efa)))))) (q (q (q (q (q (w 0x1f043e1878b05ee 0x192c4c689031406 0x206a04cc26f0b76 0xc2418c82c901f2) (w 0x22540e181c70132 0xc345274099914a 0x263452f83eb062e 0x1e2c3e282db0bd6)) (q (w 0x26429889f30efe 0x192c29288951166 0x26613788990b76 0x206c0a8c62b181d) (w 0x4041848319058a 0x49c45881fa8357 0x6ac501816b15ca 0x26444e810110ca))) (q (q (w 0x151c2c0887304de 0x25c4498a171532 0x1a8c45484e10a4a 0xc456869f115e) (w 0x2665fa8074812f 0x6ae0fd80c30242 0x12740d580cf1919 0x6ae0c4865f0f72)) (q (w 0x10aa115c49d1919 0x8ac3dc8235092a 0x6ac07a811303f6 0x22a465a8be506f2) (w 0x2a642848b5b0d46 0x2b9c2c981890ae6 0x6ae00180971146 0xf742da82191289)))) (q (q (q (w 0x8d45cd83810a3a 0x242848bed00ba 0x8dc28943158456 0x1e7405989830a3a) (w 0x2fb4089805d062a 0x2a642848b5b0d46 0x2b9c2c981890ae6 0x6ac00180971146)) (q (w 0xe0454a83648167 0xd9218acaf317ca 0x8d418a812101a6 0x2a642848b5b0d46) (w 0x2b9c2c981890ae6 0x6ac00180971146 0x86415143158166 0xef41c08c5f00be))) (q (q (w 0xa8e1ca85090ae6 0x9541518c11188d 0x1a7c3518315072a 0x14242b98b5b0006) (w 0xe0d580971146 0xc0678c390241 0x2b9c2c981890166 0x25c45185730a12)) (q (w 0x22641fa8afc8007 0x328c03784850fa6 0xeaa04bc0cf0242 0x1f2453d8c9b08ca) (w 0x1c443d986ad0f22 0x19a415787090e1a 0x17042e182f70b42 0x193c189826f139a))))) (q (q (q (q (w 0xebc24840b38ac2 0x143c53d840908ce 0x1c2430a87b30e02 0x14fc14585030566) (w 0x39405981c304d2 0xc042dc85c1012e 0x19a431b85a105ee 0x22b40a08189139a)) (q (w 0xc4c327826f0ac2 0x22bc45488730b26 0x2f445ad86631126 0x229444a8a99198a) (w 0x6c00188a109c2 0x6ae2af8898812f 0xe4151c18d0251 0x97c13982150fa6))) (q (q (w 0x1cc41c8403980e2 0xcde1c08be4862b 0xf8c047c25b011d 0x1cfc0378cb90c06) (w 0x97c13687d30802 0x31444cc425b800e 0x46c01f437b8c96 0xef41e083c30a02)) (q (w 0x1cbc11885fd037a 0x22640b780768237 0x140203bc4010fa6 0x17f408d83c1023a) (w 0x206c12d80770e5e 0x16e42a782df1992 0x26cc50b831306f6 0x331445786690cae)))) (q (q (q (w 0xc45080971146 0xc4c1bd86fb0d46 0x228432b89b3142e 0x19a404b88a30006) (w 0x224a03bccc5115e 0x17ec58581cb1532 0x199435188a90a92 0x46e32580031142)) (q (w 0xe410981a10b1d 0x70c08d887300e2 0x16842a485fb1616 0x199435188a90df6) (w 0x3314457864b00ee 0x228c00188a10c6e 0x228a01cc8ad012e 0x1a41b483790ef2))) (q (q (w 0x45c3e9844704da 0x35da03bc4c5031a 0x2c44220898f0b42 0xfa41e983d71152) (w 0x1dc27f8add1732 0x22b431b8547098a 0x195c4d980031142 0x1de01c865b142e)) (q (w 0x22b42268d711135 0x1de2428077113a 0x22b404bc189162d 0x4765f488a28237) (w 0x6f64318a2d080d 0x5bc08e85771152 0x22642a3826d00d2 0x8ac3b1411d8622))))))) (q (q (q (q (q (q (w 0x46c12dcb17019e 0x1de44c88ad00ee 0x10040948033014d 0x9b43e9818d00de) (w 0xce12f848310e6 0x1f4c0c68539162d 0x22a4137827310e6 0x2c5a019c8ad0066)) (q (w 0xccc45743ab819e 0x1f4c1fa8afd075b 0xcc31b812900de 0x16841d5889900ee) (w 0x151c45684851142 0x22b404b80030072 0x13fc1fc825a8067 0x2c5a12dc6a3115a))) (q (q (w 0x1c7420387d3183a 0x96c25386870f92 0x22b433483190c96 0x332440d848310e6) (w 0x96e55788a30d46 0xeb21d5ca6d1135 0xcc454811b04b6 0x267c53d403380ee)) (q (w 0x53203bc6691302 0x100a12dc0cf0056 0x13a452d814d00fe 0x96c094865b0a02) (w 0x6242f280330072 0x31aa12dc52d019e 0x227418980ed1166 0x65c202840d1126)))) (q (q (q (w 0x332440d803318c2 0x15dc451864b0d46 0xeb601c825b1152 0xeb41decb0f1135) (w 0x310c56743ad894e 0x131425f87b907fa 0xcc45683ad113a 0xeb612d88a90d46)) (q (w 0x224c4d08c771139 0xe0c3e9811d04da 0x22841d687750e7e 0xcc45680070006) (w 0x120c43980390aee 0x22a43518cc91036 0x19d434943ad84b6 0x13dc1fe85f50f72))) (q (q (w 0x285c33043c39082 0x14040c687d3023a 0xf0c26087b907fa 0x206c1d688af1082) (w 0x120c3518cc910e6 0x22b4019825b1152 0xce00188a10072 0x1de401ccd3b1125)) (q (w 0x228c459889900d2 0x21cc00188a10aee 0x1f4c1368cc50906 0x21cc280818d023b) (w 0x96e34f848307fa 0xc4444c81bd1159 0x22a400188a1142e 0x1984457889d04b6))))) (q (q (q (q (w 0x140212dc8af0d3e 0x21ca1d6c18d0b92 0xeb43e98c6f04b6 0x226a12dc8af0d3e) (w 0x1ee412d84991aea 0x130426384cb1036 0x14b212dc8af099e 0x2c5a1d6c3bd0936)) (q (w 0x13143dc88ad093a 0xeb623883ad113a 0xd9c25f82570755 0x13a444c83fd0f72) (w 0xcc00186a30a02 0x30321d5c189075a 0x22a453d87b1133a 0x96c3348b170756))) (q (q (w 0x35d21d5c0031142 0x30c4e1879d1162 0x2d3c1dec589024e 0x6241d58893142e) (w 0xeae0198b170282 0x285c0a081890779 0x2c5c0198893169e 0x34c0608426877b)) (q (w 0x30658b83ad0006 0x170417b8301090d 0x98c18983c3939a 0x26cc131c56104de) (w 0x193c2d086690cae 0xc4c13783c28797 0x121a1e1c5610c9e 0x19a4131442b8b82)))) (q (q (q (w 0x30444d864f0b42 0x129c12d83ab077a 0x225445280031142 0x17a41f5889884c7) (w 0x24a417b84870b82 0x26043e287910602 0x73c44e84c91036 0x168425388a5112a)) (q (w 0x226c13188730356 0xc45083bd0182 0x174a060c3ab04b6 0x26f420341ab831a) (w 0x96c253831f1936 0x332440d848310e6 0x22a435181ab0fa6 0x22a401c83ad0182))) (q (q (w 0x13ea01cc8ad0182 0x21ca060c0390236 0x2694451857b04de 0xfa419988af15fa) (w 0x19942a3809709fe 0x121444d863d0072 0x228445685a10182 0x1a4a08dc8a90006)) (q (w 0x1ee433388af07ae 0xedc24a89a315fa 0x9bc27f8b1707d2 0x46c4d98561012e) (w 0xe432b88ad0b42 0x228444d863d1152 0x30606084850006 0x22b46b8809709f5)))))) (q (q (q (q (q (w 0x1e7204bc0c10072 0x1cfc08e40c181ea 0x25c24188730072 0x22bc4d088ac8237) (w 0x9b4664881b0236 0x21cc01c873f0fa6 0x2d4a08dc0970906 0xda437484471312)) (q (w 0x228c0e5877903f2 0x226466c806917a2 0x9b4188811b113a 0x206c3e98661142e) (w 0x120c664873f10e6 0xe400188a1012e 0x30607f80c0812f 0x228c08dc5fb10b9))) (q (q (w 0x3042238c3706d2 0x22cc4d5411d907e 0x228c37d85490bf6 0x22b408e889d0c9a) (w 0xcc01c86a31152 0x1a7c45780031142 0x205444d41ab812e 0x1dc2428899089a)) (q (w 0x224c40d8ad30972 0x47444e8b4f154e 0x22a434f88af115a 0xcc01c80970d46) (w 0x270a0e7c0031142 0x2c5c1818589089a 0x22bc456811d113a 0x25c35188a90d3e)))) (q (q (q (w 0xc45080330072 0xc0c4e141cf839e 0x73e0e7889884b7 0x226c4e18d45084d) (w 0x13e41f48afd0786 0x168431b88a5112a 0x175c0c481410356 0x285c18989cd0b86)) (q (w 0xe408e889d0c9a 0x22842b088ad0066 0x73c4d9826f0006 0x22a434f88af0cae) (w 0x2e52131c0970d46 0x227444c82630936 0x1a7c45788ad023a 0xcc01c86a31152))) (q (q (w 0x73c2eb80031142 0x109c44d4263812e 0x1dc1e58627090a 0x206c0e184b90a7e) (w 0x3940898aa70166 0xc4c4e685b904c6 0x285c32d856104de 0x19340d581cf1366)) (q (w 0x22bc456811d113a 0x25c351869f1152 0xc45080330072 0xe32b88a5112a) (w 0xcc2019c4970b25 0xe6001889f0182 0xde404bc4511139 0x44e04b889e8167))))) (q (q (q (q (w 0x8843e9411d9132 0xc444c88a690e2a 0x22bc25383d507c6 0x3ec4c284411036) (w 0x1ee444c80b3023a 0x10a465d8033006e 0x394001889f18c2 0x285c01c8b5b10e6)) (q (w 0x3102019c663022e 0x189c2068bed031e 0xc44f8a990066 0xce01c800716b6) (w 0x227c44c8a97012d 0xc08940b38006 0x12b403b41139132 0xa64173869b115e))) (q (q (w 0x1cf423a88ad0c5a 0x14cc1bc8535087e 0x47644984851142 0x261445780771159) (w 0x110425384710e7a 0x3ec449881b023a 0x2cc20f81130202 0x228401c8009090a)) (q (w 0xcc2bb88a90ae6 0x25a019c003113e 0x227c44c803313ba 0x2dac1bd40338006) (w 0x1e0438881cb0c9e 0x72c52840399332 0x2ce2aa864b0626 0x30dc083810319f1)))) (q (q (q (w 0x1c443be83b08207 0xfe41fe87b8820f 0x476001889e8227 0x280a0d5c1630881) (w 0x2bdc62041cf8632 0xb9e144826884c7 0x1a143e481070f85 0x120433d41078c9e)) (q (w 0x1ed2198c2ed0c5a 0x117444c437b82de 0x22721d6c89f0757 0xa5c05d43bd9a06) (w 0x110c23d862c8177 0x18b2057c0ab015e 0x10a423a8b6d016a 0x142420680af084e))) (q (q (w 0xa5e2d786e4816b 0x2d415f87b919c2 0x22a40ec82450f3a 0x15bc2b4850910e6) (w 0x151c41f88991a02 0x35bc45441d9969a 0x2600480b4848b 0xe0a1e5cd430885)) (q (w 0x28e221fcc01143a 0xf9404744498f46 0x16b464f8380811f 0x119622d889887cb) (w 0x44c12244679136 0x227a122c4670926 0x76444e824508a6 0x2ae43dc424588ce))))))))) (q (q (q (q (q (q (q (q (w 0x227c44d840d0926 0x115422e845b113a 0x26c2237c3b71132 0x1bec4344475895a) (w 0x224c40d88af063e 0x2f8c20689f1130a 0xf4c44c8455113a 0xf5424987b90226)) (q (w 0x11bc12288ad076e 0x44e23383ab113e 0x22aa122c98f1309 0x44e08983ab8006) (w 0x119e1eb83d30489 0x2f32089c113113d 0x3ec1a1446f8626 0x11ee68f81128687))) (q (q (w 0xe7c1e98bb30941 0x125c58b4481876e 0x12043dc8a0b115a 0xf5423d889d076e) (w 0x1672089c11309c2 0xf562dd89f3133a 0x233206ec0dd162d 0x15c415f447b872a)) (q (w 0x1de25c8076857f 0x120614a8105058d 0x168a248c0d71649 0xc642d144a1863e) (w 0x4440188a96899f 0x11c44d641118182 0x31c4ee8a971976 0x111465680550f3a)))) (q (q (q (w 0x4442068a7f0922 0x14b64f1878c8223 0x18dc2a688630b42 0x1a413687788a63) (w 0x22a434e86611366 0xfcc23a88af0a62 0x35b41ef8a810fa6 0x224c07f83690706)) (q (w 0xcc451834f0202 0x10346308113090a 0xc44f8171115a 0xd8445080fb1036) (w 0x35c4558a971132 0x2a0452640338182 0x128c45783e308ea 0x11042388d4309ba))) (q (q (w 0x44c0b888990066 0x318465d889f090a 0x103445588ad0006 0x3ec40d80c101ae) (w 0x372019c1011126 0x117444f818d0936 0x11b409640dd962e 0x1adc040815b02aa)) (q (w 0x99418086fd0daa 0x50406e87d302de 0xacc144828b162e 0x19643d587110db2) (w 0x229444a83111a52 0x18bc44986490036 0x206c08080c101ca 0x22b401981d901f6))))) (q (q (q (q (w 0x2c341d640339132 0x22b2040c033081a 0x326c45640c18c5e 0x1e7c4ce8893094e) (w 0x22bc32180c10cb2 0x103422181d90102 0x76426740c18066 0x277a06ec8af094e)) (q (w 0xc0c089c7f51386 0x44420d80dd1036 0x3045f18033115a 0x96c65d40818102) (w 0xcc20d88af0796 0x109a060c8ad081a 0x106c4e1811314c2 0x32b406086810606))) (q (q (w 0x22ac4568a7f0006 0x103408880330102 0x30b43e381fe8007 0x2060c584f88067) (w 0x2b1a060c3130441 0xc4c2dd81070c26 0x96428540dd8ca6 0x152429685ea8223)) (q (w 0x33c11541138b76 0xefc1b2412d8312 0x3443fe4155806e 0x3cc3af415b9132) (w 0x16e462c41d981fa 0x7fe13782db03f2 0x18ac1b48165173d 0x4260848443088e)))) (q (q (q (w 0x1b4a0b2c02106b1 0x96e06c829b0622 0x196430587fb0da5 0x1c5438c898913d6) (w 0xa3450342658c8e 0x99412d833a875b 0x223c13780d90536 0xf6c5ed425b92de)) (q (w 0xaf435d42658702 0xb2a15ec28d054a 0x9660ee8ac504b2 0x3c284818f0a81) (w 0xaec152418f882a 0x142405c42bb851a 0x2e620a84110c46 0x2e415d818f0a7d))) (q (q (w 0xe0205cc5090162 0xb2c1ee818f820a 0xbac00785410a7e 0x142414680b90c5a) (w 0x25f4150884e8577 0xaec15e80cd0156 0x2e431682ed05d6 0x1ffa05cc28d0a12)) (q (w 0x33442742bb8606 0x77411281b70552 0x2e400a828d0a12 0x14742d88110819b) (w 0x18b411282a10d22 0x2c412c82cb058e 0x2e400a828d0156 0x33429f854107ba)))))) (q (q (q (q (q (w 0x6dc15440ab8a12 0x24f4225892c8163 0x962088c97b1236 0x2ac0588225031e) (w 0x3342a0853f07ba 0x142400780150172 0x213c1544015851a 0x2e61a480ab8372)) (q (w 0x14fc29e819b03c2 0x33600a828d0a12 0x16d411a8cbd0a39 0x1bbc31684190732) (w 0x173c00a828d0a12 0x213c058418f819a 0x66e1468509036e 0x146c2f885f309ed))) (q (q (w 0x11e4239839906ca 0x444175862d0832 0x1742f182d10596 0x14240f085411576) (w 0x4460668015051a 0x17c4547844f11d9 0x1e4c1a382550a36 0x4441a4839d0ebe)) (q (w 0x89406680150a12 0x1424055819b031e 0x10dc2a040ab851a 0x2ac0ee85dd04b2) (w 0x44066828d0a12 0x33841ec80128157 0xb2c175862d081e 0xa3429d838100ba)))) (q (q (q (w 0x14245d68c3d044a 0x3362e880ab0326 0x44628f8a63068d 0x1d642f88a8f0a31) (w 0x78408881b90f26 0x142400a80cd0a82 0x2e6c28d80ab0326 0x3342a081e10222)) (q (w 0x2ac0c980150a12 0xd240dc8110819b 0x142429f853d03c2 0x63e0558193002a) (w 0x6e40cdc3050f0d 0x108428f42558222 0xc8431681b70162 0x96416585e30d22))) (q (q (w 0x9540f0854100ba 0x64c00a828d0a12 0x63c066818f0156 0x4445cd8afa80bb) (w 0x44284805d002a 0x2c61bf859a8157 0xd1c01d8b9b0551 0x17c45478d508077)) (q (w 0x6e40fd875f0f0e 0x350401d851f0a36 0x2ac00a828d0a7a 0xee284805d0162) (w 0x2ac00a828d0171 0x17401d85090162 0x6640cf8cd4802b 0x2c405580150016))))) (q (q (q (q (w 0x2412005c50900ba 0x306c48d401588b6 0x17625c868a8077 0x2ae2ec8bfd0025) (w 0xb3c058c0fd1605 0x11fc0cd40b9851a 0x2e00585710172 0x2a05cc45b10f5)) (q (w 0x66a005c3c9018a 0x20a2064c0c901b6 0x146a066c7e102de 0x1154484411199c2) (w 0x27ea0c9c92f031f 0x1424670811116e6 0x105c4e341998ae6 0x67e32186170c0e))) (q (q (w 0x33d212ac5731519 0xa44182425981ee 0xa8615581b9054a 0x1914425872d1355) (w 0x91e0c58246857b 0x2892165c4bf09fd 0x2fba175c287063e 0x335c5ab42ed8e9e)) (q (w 0xf2e0808cea8703 0x296a1a1c4d30685 0x104c46f43d9830e 0xf8e20a8d6087b7) (w 0x34321f9c4d508cd 0x18f451a44198c72 0x10de1bc8cfe8843 0x912233c65313e9)))) (q (q (q (w 0x16445d5424589aa 0x11e143804688db 0x14da239c6530b09 0x192469444798c8a) (w 0x12e606c8d4a8947 0x2fca1eac64b07a9 0x194c60b44cf8ca6 0xc6e2a7831a8a17)) (q (w 0x532002c0ad0009 0x8dc0a64035806a 0x14fc1258944846f 0x19d467845198bfe) (w 0x44190452d8d42 0x1bbc125853e8643 0xfe41f3424b8c42 0x14ce006819a87cf))) (q (q (w 0x223a097c133025e 0x1e62099c9090ade 0x14de1a4834b14a6 0x23ea29dc66914f5) (w 0x3fc3cd455f88b6 0x1254665457b81ea 0x4a401787ac8b0b 0x163e0c482ab1876)) (q (w 0xc0c59989d902b6 0x2414484889905ba 0xc4c08345938d46 0xb742c986608b37) (w 0x131c66645939132 0x13e41fc86a48b3b 0x32c60545a789d2 0x6c43a985188197))))))) (q (q (q (q (q (q (w 0x1b9440585090372 0x15f466145198ae2 0x51e0b981468b53 0x16b62648a9115b5) (w 0x2b94093805519a1 0x16c607d89f10306 0x133e26782fd1299 0x23fa1e1c3c30a75)) (q (w 0x131427c45c988b6 0x178405b45d387f6 0x1722eec623072a 0x192432c405d8632) (w 0x17d665288ac8be7 0x22b22fec4c31a9d 0x18b616e86198f7e 0x2b0a333c49b1585))) (q (q (w 0x109a33dc3b504ae 0x13a43b5840f1aae 0x34dc07182dd115a 0xb7445686670cf6) (w 0x1614561466781c6 0x13fc1db83f30ed6 0x19ee263869f09f6 0x19ec33ec1890f7d)) (q (w 0x1a1e1f984fe8cf7 0x19ee34f867b0be9 0x1a4627d83b709fd 0x242234ac7bf0be9) (w 0x38c47946bb889a 0x2f1c23584888d7f 0x232441a8a4108de 0x70c1b48c1f13e2)))) (q (q (q (w 0x2c2c42e836b041a 0x1e2c08989f3133a 0x192c4778c9904e6 0x18621b5c5050b76) (w 0x3fc0fd85390d86 0x63403981271966 0x2cec31e836b0fd6 0x25644a680e3123a)) (q (w 0x25bc48485470b02 0x26e433189a712ee 0x29c444786bf0cf6 0x12646218ac286d7) (w 0x17d4226891d0cce 0x1a7c26584c10ed6 0xda45ac836688d7 0x16e421c8079077e))) (q (q (w 0x1a24307814d0fd6 0x95c0c4849b080e 0x1efc38a87c901a6 0x229c35e8d0f0e22) (w 0xdac07182dd115a 0x256447383130caa 0x7b441a8b390572 0xc4c25382ad06d6)) (q (w 0x31f215cc46b12ee 0x330412b446b8ace 0x22b424c87bf01a6 0x113448e80e305ba) (w 0x60c26184cd0ed6 0x2afc4ac42b98572 0xf5c28e853d129a 0x196c3b5823707a6))))) (q (q (q (q (w 0xed4313840f0d46 0x109c01a84f909f6 0x624069849b04ae 0x7b416e88ad0c5a) (w 0x247418982b906d6 0xd6226891d01c6 0x132c26084990ed5 0x24ba11bc4ff0a02)) (q (w 0x247433d82b98d76 0x34dc333823687af 0x1daa11bc3d70bea 0xd0c2d68adb07a6) (w 0x23221ebc18313e2 0x242435f82d7006a 0x122611b8977125e 0xd448443d787ae))) (q (q (w 0x23604e808c8987 0x1efa04ec1890d29 0xb2c262876b093a 0x22b4244809d09fe) (w 0x1efa04ec66105ba 0xb74456809d1886 0x11ac4a6409d8cc2 0x1c6465786ed0597)) (q (w 0x5bc034833b12b2 0x25bc58f87eb0166 0x1dac48483fd07fe 0x19f427d84a7097e) (w 0xb74456836b0092 0x198416b88c9063e 0xf5c41a823712ee 0x2b0a024c09d0912)))) (q (q (q (w 0x3945c2453995c2 0x2c7c3f5844702de 0x1dac1fc83fb07a6 0x13941db84f10a72) (w 0xa1c244809d0092 0x2324456864f063e 0x20d433082d705ba 0xdac11b897707ae)) (q (w 0x101c4e08bfa8093 0x31dc41a80e51192 0xf4c3f589f1088e 0x101c3f5409d87f6) (w 0x26243df83d90e2a 0x3fc07a8bfb0ed2 0x311c165423781ca 0x51438c89590dda))) (q (q (w 0x1fac034816f080e 0x304c1ff83b50ada 0x8dc32f876b1212 0x13d4277859504de) (w 0x1a7c4bb84eb013a 0xb2e1b5804909c2 0x2cec2358a450721 0x1fac28d8069129a)) (q (w 0xffc1da856d0cb6 0x189c48485b11826 0xd0c4db83690ed6 0x9bc43680fb13e2) (w 0xfa41b584e10b2a 0xed602484f509d6 0x49c5728b1b0ded 0xb2c46482d70202)))))) (q (q (q (q (q (w 0x21b404e83b5106a 0x13ac34f897706d6 0x27615c804909ea 0x59c2cb8acd0119) (w 0xb5c6198b150592 0xc64464883501f2 0x1a7c4bb83090626 0x12427a84eb09de)) (q (w 0x1da458d88f2811b 0x49c0918ae5018a 0x24ba165c8ad05ba 0x3fc33583b58986) (w 0x1a7c4bb800f000e 0x35465343b78092 0x24bc382876907af 0x1a7c4bb8909006a))) (q (q (w 0xede16e83b70092 0x11ae4a3828d15a1 0xb7416583b71192 0x13d4046809d115a) (w 0x23620d804909d6 0x27645682dd08d5 0x22b404e83b71191 0x193c68a82b2813b)) (q (w 0x101c38a898905ba 0x12434f89770632 0xeb44a342cb86d6 0x20d43f582cb1192) (w 0x2740c1818d021e 0x27607288ad05ba 0x40415c42cb8cfa 0xae41da88c88573)))) (q (q (q (w 0xeb6024869f12ee 0x93c0a4821b027d 0x1fac24a806f00f2 0x1da42038237019e) (w 0x3ec07f80f5106a 0x26243df8715075a 0xae4464831317f6 0x7b4072809d0596)) (q (w 0x12434f89770d46 0x26204ec08d06d6 0x1dac27387bf0186 0x1da420a8cad0886) (w 0x12433e836b03da 0x7fa04cc09d0cbe 0x1c6c4ac86ed0f22 0x189c2b680b30e32))) (q (q (w 0x2424253840707ea 0x15458d87eb088a 0x2ce031831300d6 0x111c0ffc37912b1) (w 0x15b43b584e7028a 0x2424115814d02de 0xb401585d70fd6 0x2cc04c8ae500de)) (q (w 0x19f41b5826f00c6 0x1242ca869f12ee 0x20d404e865f09c2 0x32d43138bdc8057) (w 0x3742cf8754846f 0x16ec0e5864f04de 0x142c386894d0aaa 0x1da411b895918c6))))) (q (q (q (q (w 0x175c32d80c3019e 0x2741b581270242 0x1a7c4bb83130cfa 0x37627080490b2a) (w 0x31c409784cf03fd 0x175c32d80bf0a3e 0x1bc018802f0ada 0x189c04c890915ca)) (q (w 0x27c44db84c900aa 0x1a8c1b580dd0056 0xc4c33e809d011a 0x1242ca869f12ee) (w 0x1a7c4bb83b509c2 0x22c4479402b8092 0x23616b81270836 0x2343b480c30f7d))) (q (q (w 0x19f416b812315ca 0xae04e802b1192 0x2ad42dd805d125d 0x5ac2768959106a) (w 0x14c56681e11352 0xb1c06280d50ed2 0x1a7c4bb828d1412 0x1384024859504de)) (q (w 0x22b416e809d06d6 0xfd41c8405d8056 0xda44848b3b00d2 0x2a0c2238ae70a8e) (w 0x1cc404a892f12b2 0x1c644c489f31a1e 0xcec41a87eb0e2a 0x5ac2768183031a)))) (q (q (q (w 0x2741b5859504de 0xc4c01588ad05ba 0x25dc270805d1192 0x20d2046c0490d3e) (w 0xd449789f10166 0x3143b480551212 0x234093812315ca 0x22b416e805d1192)) (q (w 0x16541b5809d0056 0x12434f897709c2 0x126c4ee83b48057 0xb5c2eb88c901a6) (w 0x25dc015891d01c6 0xe2015c0490d3e 0xd8454b40358b76 0x18cc5a1891d0093))) (q (q (w 0x261a02ec02b12e6 0x1eac3cf871113e6 0x25622d8908811b 0x9943c14099923a) (w 0x19644f68220813b 0x2fe22e89088167 0x98a06ec26d13c9 0x2422097c69d0b9e)) (q (w 0x7fe49f81e188a2 0x63c4b942218056 0x2b42110c221046f 0x1da2127c4910c56) (w 0x1c7a131c0ff01ea 0x99657384b90c56 0x242422a8cdf125d 0x1a9215cc2dd12e6)))))))) (q (q (q (q (q (q (w 0x131407284ff1902 0x96c19d892f0946 0x20d418889730266 0x9bc16e80250572) (w 0x96e16c888f12de 0x140443587350d49 0x204424d805709f2 0x96c0b7816d0fd6)) (q (w 0xb7406c886d072a 0x26ba02bc2b9106a 0x64a12dc40f0926 0xac4b9849902ae) (w 0x8de01582368327 0x16da13fc24d04fd 0x9fc30086030a2e 0x1a644c78ced0852))) (q (q (w 0x1a8426585d50e7e 0x8dc49f427f87f2 0x182c3048c9c846f 0x72c3248cfb0cb2) (w 0xabc02e84168597 0xda422380e504c6 0x25cc32489770596 0x15a02ec1cb0056)) (q (w 0x261413f811702c6 0x18ec4ac805d1902 0x24bc2068ab9098a 0x4cc41a8311046e) (w 0x9416c82b9111e 0xac4b980d9059e 0x24fc12d81930ed6 0x131431d8c68804b)))) (q (q (q (w 0x94110892f15f6 0x24fc12d81930ed6 0x1144497402581b2 0x17605f802480af) (w 0x3552099c2dd12e6 0x11444978663081a 0x2424012805d12e6 0x324a012c0d90266)) (q (w 0x17606c8491005e 0xa3406a80c51781 0x64e0c082588267 0x24fa110c0250131) (w 0x25cc012802b1426 0x2c32110c221046f 0x101a12cc0f5082a 0xc44324865913da))) (q (q (w 0x152c2828b9084ff 0x2c49242b98c62 0x87610e87888597 0x119444d80030779) (w 0x2264001809686d7 0xdac44d83ab113e 0x226422b811c8007 0xe1b588ab0006)) (q (w 0x25e2df81c70a55 0x9da08ec35d0859 0x1c74060427784f6 0x15f45ea427b8f92) (w 0x9ee13d8a8686d7 0xeae1bc84c518ed 0x162a1d6c0cf09b5 0xed628d85210366))))) (q (q (q (q (w 0x1b72187c30f0d69 0xaba010c0210052 0x72c2ac8cfb1772 0xede3d587110626) (w 0x235a1dec49b0101 0x1196324831102de 0xb2a02cc3df00b1 0xb2e49687770c8a)) (q (w 0x2922235c4cb15b1 0x132c5d743af875e 0x67c08344898982 0x30f20cfc3130396) (w 0x29ba251c5090ae2 0x10445dd44c3892e 0x133e26a8b648823 0x472272c9631549))) (q (q (w 0x3d432f411d8932 0x13ae07f8bdc89cf 0x93a277c84d0005 0xa2c1734115822a) (w 0xa3416787f8849f 0x13c6078819a85cf 0x13d615280c50335 0x952042c4d10109)) (q (w 0x8f4124450b8b9e 0xc7412085c7039a 0x8f66348a96839b 0x90608581050335) (w 0x247a124c3c10b6d 0x16d218ec931089e 0x14244fd851d06b6 0xa28bc1bb0ae6)))) (q (q (q (w 0x1486464851f85fa 0x1486290829b142d 0x2fb45ee453995ce 0xbf4464453d86fe) (w 0x16b650c88ba8b2b 0x1bac1b083c1188d 0x16de2b9850919b6 0x14e629c85731531)) (q (w 0x24fa2fac35f0019 0xde412246018056 0xffc28042458bb2 0x180e22688b48a03) (w 0x123c3fb81890951 0x1d2429d44a9890a 0xc19988cb0952 0x18f443a856105fa))) (q (q (w 0x182645e88c90b42 0x1edc3b98abd0a29 0xccc46584a90a76 0x232445e88750ac2) (w 0x232428f8609017a 0x2d6c2908a47118a 0x12a620d85ad0a72 0x10346b98ca10d4d)) (q (w 0x355417d80028b5b 0x35c63085ad0fee 0x4407f80f50a6e 0x103429086610cc6) (w 0x14da2d6c4a9116e 0x18262068bbb018e 0x182442480d7152d 0x16b4206853917ba)))))) (q (q (q (q (q (w 0x148425488b70022 0x14e422888b88a73 0x2a229cc8b51176 0x232417e8003139e) (w 0x22dc29c86610cc6 0x12a600885210952 0x2d1a054c0d90151 0x113443d452181a6)) (q (w 0xa2d6c87f0a73 0xc0437f46099412 0x31405883048c1f 0x285c146860901aa) (w 0x186625482fd0006 0x1f92316c3031009 0x1864015466787fe 0x19ae226892a8c33))) (q (q (w 0x203233dc51f0055 0x3024015867d8606 0x186433d82d1051a 0x115c48246198952) (w 0x1a5616b84a88cf7 0x1af643d845110fd 0x1a9a35fc45710f5 0x198416286c58d1e)) (q (w 0x10ec22284470c56 0x27e436286608877 0x1864254843b0592 0x10ee25481010d2a) (w 0x28320bdc17b1001 0x1b1621d8a1f08a2 0x2434363c45711f1 0x1b2c54f8d2c8d97)))) (q (q (q (w 0x10ec3628003103e 0x10ee30c84a90d2a 0xa340588a5909e9 0x186617e86008163) (w 0x12a405886958006 0x11dc0a440b18876 0x12a416b80b08877 0x2c42bb8a988163)) (q (w 0x1b163bd80028953 0x1b2e24e84950019 0x1b3e31c86371221 0xbf4369ca830005) (w 0x2c436cc5770dab 0x35cc63040b19192 0x2c625480b08dc3 0x187a254c4571281))) (q (q (w 0x6242c4812915d6 0x204a372c2dd01a2 0x25dc37286eb8606 0x12a454980031ab6) (w 0x324c21344a99216 0x12a448f81c105ba 0x2d84254829b13a6 0x1bbe55c873c8dcb)) (q (w 0x1ecc51446f18926 0x1bde2d086370c2a 0x126c27985d70251 0x107c5dd80310d4e) (w 0x12a448f86e50846 0x3c16e82988847 0x29f405882ad17ca 0x86c2f18beb18b6))))) (q (q (q (q (w 0x2b9c28e85b50432 0x108c284857304aa 0x12a448f841f0382 0xa10cc6e50776) (w 0x107e17e825585ba 0x86610c8bbd0cc1 0x2f44211c9c91281 0x329400142198432)) (q (w 0x187c5ee876c8b6b 0x103454b80c701ae 0x178e254891f0432 0x10a4372ca9313a5) (w 0x1bee2548219123e 0x95c2eb87f916c1 0x12a448f81c10432 0x242c6b186fb0c56))) (q (q (w 0x2eea10cc5e31262 0x13c409144a98dc2 0xa74025800489e3 0x1c443608bfb1462) (w 0x190414383130c9e 0x3fc0cd40058f92 0x175e2598178853b 0xc4c4e685c30785)) (q (w 0x9bc156808b0c9e 0x93c15743c38ac2 0x93e156808b0566 0x19bc2e185c1199d) (w 0x26ec3448b510c26 0x1c544ce82ad0116 0x8622f1c7170c2a 0x3252320c0b10626)))) (q (q (q (w 0x329434a466f8bb2 0x13d237dc69f0dc3 0x179a27ac79b0522 0xa3c04e46ff8606) (w 0x70c0da86250c52 0x7e427a80fb054a 0x3443798c3b0246 0xc0c43188030f2a)) (q (w 0x220449d826f00d2 0x13d204ec8fb1266 0x2743f086c31856 0x2b9c2a386ff013b) (w 0x186400182dd1506 0x20a4370869d0c02 0xc2432086fb0622 0x19060088b5b0162))) (q (q (w 0x6d44ec8c3b0f35 0xc8c181880301a2 0xbf40018561013a 0x276440893b1266) (w 0x3440dac3031005 0x1f8436184f51876 0x23ec04e8829037a 0x2b9c49982fd0006)) (q (w 0x22045e9893b0c02 0x1f840c381b4813b 0x23ec04e86ff037a 0x24ec57389330c02) (w 0x4ec88117a6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1474612),(2,948300456660596871935522275358),(4,69823915677937124003561619),(5,127008962437301),(6,119860593524869),(8,163),(9,119860593524871),(10,131949516423253),(11,119860593524883),(12,702641815212294172),(14,10920940888539839766533),(16,299617157098853695484477120517),(18,14295670908),(21,16711950460),(25,63477898356985088577031112086896042078),(26,38387564200851425773150249),(28,38387453520386983515840553),(29,136353804877908),(34,49187399129987718660769329979488239625),(35,886454532439467932373360123908),(36,1031442526463230085),(43,117656066465865),(44,15436669071),(46,959367887847497861),(48,69823804943402543954854023),(59,314474553079768621790184005663),(64,8302034753246813462673),(66,9445881515601102069975),(69,1491011),(70,933442456770242035414397665302),(71,131402243891334),(73,370272078236985594391291418254612587675654),(74,8322490453),(75,886400735609443500039457857577),(76,14228095097),(78,5172631012894471130328006845530174),(79,7637744768020833730696),(84,77682081106405299622158498),(85,631421661876679606973020651655),(86,67),(87,8338914727846705537171),(88,16711999542),(89,299617157098853710878579433489),(90,571997517233660919837176782980),(91,8486502191235264528518),(92,92367097602088),(93,7748474768760792842387),(95,8322490465),(96,11806488217656794357777),(100,1080963426908545158),(101,120960574529683),(102,1008893187614048289),(110,31434358890913976117501960),(113,1121520016569073788),(116,1396163717401862163),(129,8523395679379462021252),(131,314473646274736963220564008998),(132,59487456038678643604649163526769541223),(134,963870386419851397),(136,71335183677961896652873934),(137,314471832996706020120186093616),(138,7859141737247642034309),(141,4686036006804967432262),(142,1013427027905249413),(150,123708816728197),(151,77078208564476386293039201),(152,77075699505508196780597405),(153,7342632904285299687573),(155,66196437058138960729112723),(156,77380661420845722727334094),(157,1693419987324936247),(158,1031445275242373253),(161,2576175538829464527169595507990557),(162,314468205850073573737623715848),(163,1441185968370720785),(168,123709487997087),(170,14228693133),(171,120960709206197),(173,81918448533532),(174,37480611379034499618013212),(176,108203399286036679835312166),(177,126457864577158),(178,11953868503918762827785),(180,113945944440104513876451369),(189,963858841614336028),(190,14295687349),(199,8322490455),(200,1396207697866973206),(201,828749752543879303),(202,13872514559911377379369),(203,17181909175),(204,41376907172466382389112919395623305348),(205,131951194325124),(206,314474553264290111771061764137),(207,38387859380283454536474665),(211,107598678045244540498288645),(212,10773132750418941878276),(213,8486502191235264553094),(218,123155772317792),(221,810742502202318980),(222,309519165702320281748706156561),(223,1026915284316102788),(224,139649050722388),(230,70622499146272975151635090492348579887),(231,38388006967746289648009247),(232,262474118076930293647676858374),(233,1013427027972497541),(236,954863736451006548),(239,1040455772629491847),(240,8322293847),(241,819750800968704134),(242,262463237744567271133242507268),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981732978822),(247,279807698175895001061283725344),(248,6287943162679198158179760584564745),(251,980486596373007170792585642030),(253,968354193227153521),(254,8412706206641659936900),(255,15033401431),(256,107598235323386772274356229),(257,7727890247903576009709022910128169),(259,959367885767114885),(261,7181353014),(262,1720444884563640379),(267,1720444882952634419),(268,139654688727166),(270,13540410107939457957927),(271,1616862088905768998),(272,1482876),(273,7748791630851859145610763730280496),(274,102266259734690),(275,262470492037476332793191866414),(277,8301958159064376705157),(280,9445818464106941382829),(282,8855482116403384385732),(283,12147720312),(285,8892375605650314879142),(286,7933059319582954782854),(288,1080982120351064196),(290,1153061707843297487),(291,77077913344508114605678737),(292,130307430523052),(293,631425288912419899384035377314),(295,6287839163020111044943508718927876),(298,16711622708),(299,123709353918621),(300,140202833797267),(301,123709756711093),(305,118207634505852),(306,9187518997331617161348),(308,2150098843603716459575852614696964),(312,1603406819253616707),(315,1085469776657268881),(317,38388006895679899986894865),(318,311994441502579288907440308268),(319,36574286156372233718849553),(321,126457663250599),(329,89464347903039054343880711),(331,1085494519158907076),(332,837769598330101906),(334,1080982118203539588),(336,8449437547606146334833),(337,1013411081161416840),(343,1396149973036613654),(347,11437512780696078565398),(348,4464643549974282149956),(349,116558702551124),(350,60819442221795472521859221434713882694),(351,1085494519158989007),(357,9150616502534497296470),(362,9150598491985956544632),(365,13577312605488242360361),(371,117110270763172),(373,38387896201687066527186975),(374,1080990365681393769),(375,120410818699412),(376,9150242665829321703544),(377,32038969428721473016610820),(386,80273342496881),(387,886415545467305669203459891301),(391,14352044305545041469484),(394,127243279797535159286792200),(397,287234733911821991750637264932),(398,1144031967324389497),(400,140200551833772),(402,1121496924476006559),(404,1148555357825917087),(406,9150598490336890331256),(407,139650796011678),(408,1144038564260364443),(409,140204444491960),(411,574474002033391397286920388742),(414,1117020816129425449),(415,16711983273),(416,1121528813736173752),(417,14698602655),(418,224307217989731),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,15436906723),(425,8781690634858375987335),(427,13577312604388730732585),(428,11953868503918762827780),(433,125358554316997),(434,116561924366468),(435,125358017388676),(437,140204444623077),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504854511622),(445,38387859407305048609513489),(446,131956831363177),(448,16644833367),(449,126457663250566),(450,959367886438375574),(452,9445818456958840709280),(457,15053020595190753755202),(459,923326993851793540),(461,13577312604388730732561),(462,932334193106534532),(464,104465887043743),(465,986377388634980484),(466,14905446623357811671084),(467,1013431426018992285),(468,37783433336941040001228877),(469,1040455223410811063),(470,720662262109577349),(471,14020088513050675093573),(472,7261870196599025378302320429162534),(473,107598678058756989990314020),(474,614090803742624650714901151877),(475,933473892936837314568285249577),(476,1044961022799651021),(478,8302034749398522765457),(481,7707630123940714552244691477651497),(483,12027736547755672788998),(484,12282405012),(485,100615448461398),(490,124826276857169123924820030),(491,101167217770629),(492,120956816334981),(493,123709756727431),(497,14430027923),(498,9408924972111030304974),(499,72846562295392469364818062),(505,1153061706769506511),(515,1441185968370737169),(517,14020088509751603486811),(520,1026937822962147460),(523,1400686012485501032),(524,1711436585126027349),(527,16711622781),(528,107598382910852910686052425),(529,139654151798910),(533,172884213875458018691234231915361341915180),(539,8560329705974398599375),(541,547225718318419920411813888140),(542,569517405619501529370367164550),(543,9408875427566655824078),(548,314474553374993101358751350876),(562,36574286196931569339588625),(563,31133566412668951580811305),(565,9445881516150522241184),(566,33854018585804027250196524),(567,1720444884832075831),(569,103669226418631032005124134),(570,314474552489432272435614580767),(571,995397782834733202),(572,4464634542225271103526),(573,1144037465621373086),(574,118209647952019),(575,125906363785349),(576,968375087236694163),(577,136905372737705),(579,2535563671855448907461402672087084),(580,9408852910117939150934),(581,14093884498193834369118),(582,1301598570319036460),(584,117112082342021),(592,38388007003775639509983263),(593,1085494519158710445),(596,8412674679794732081300),(600,122407650373614628820762655),(604,1026937827123175556),(609,8080633258977015341204),(615,9408956492909435781240),(621,720658413684662405),(623,9445881507354093740240),(626,7748766872050815147554488925798470),(627,123709756727443),(628,1153045214430617760),(629,127008023134343),(631,138001058529332),(632,72542338299360237084262532),(640,9445746396615486472337),(643,1121500773102297223),(645,9408961006405741748350),(649,720662262176702604),(650,107599010140684363212816420),(651,5050914272352038568991099184283780),(652,596759038729724023150413791413),(655,1474685),(656,1013427026496077981),(657,594281345004011761899538546821),(662,1148550411634614491),(664,37783101291044111924101137),(665,8855419053362740609158),(667,7932829615108083712054),(668,92364815900712),(669,14020097521898996146268),(670,574474002033395903085571014791),(680,4686036011203685048382),(687,123153423269973),(701,1008924524165496928),(706,1153045214564933789),(708,1013411081765437588),(710,12282405021),(711,68008866570379870342365297),(713,136904297742388),(714,12214255669),(715,68010194853064910488985750),(716,1657391190910001193),(717,38387896273771601955577894),(718,1148541614467727495),(721,4686036011203080994878),(722,8523409190179820552351),(723,76775940144021489246134432),(724,136905372770529),(726,117659019157544),(728,8302003220351229903007),(730,17181909044),(731,9187559539626888306821),(740,126451958202453),(741,1148550411231879313),(742,2576170584952838601561957374214188),(745,8302025743298712567953),(747,713091849565354556965020467216),(749,77077839584536372819968158),(750,1130529965207118029),(751,1148554809681158351),(752,138003609215111),(753,53337849484125658268399119221005991991),(755,88517128732700),(761,1693419988130267191),(762,1031444175261311109),(764,933444573054567718107344601165),(765,13245334270803194994789),(766,9445746396066267529375),(768,16711123040),(769,100061397295158),(770,1013428127954018461),(772,101167351889972),(775,1842040974185283630),(776,136347495702613),(778,3416421),(780,16710893621),(783,1144032512986611838),(790,125354795573348),(797,122060220784775),(800,136904700592191),(808,9150296695277598728215),(815,123709756727446),(819,68010121075104611535298600),(821,1080981565829980233),(822,7859209291242790887558),(823,9445881510652964102334),(824,1148550411634647206),(825,108202919607636518030991401),(828,1017933926738911410),(829,131948912320597),(830,131951865340016),(833,933445177517486532621052477519),(835,77380661308245835431665824),(836,1720444884026638398),(837,4685968442362444513312),(840,1153045214564819104),(842,16711581792),(853,14315123789751604518916),(854,3481897),(855,1769950938648330244),(856,1787965337157812228),(857,7748791630851748451635522859499567),(858,1751958533056086060),(859,1823994134176776196),(860,274848683283127074027672223748),(861,8322211925),(862,117659019255848),(863,92365486989352),(864,3547445),(865,828761847977091205),(866,136904768413748),(867,117654254436437),(868,3318031),(869,1013431426018943109),(870,3547409),(871,125358553669749),(872,3252503),(873,16712007732),(874,16712007805),(875,3383583),(876,136905372786813),(878,299617157098853683939135225864),(880,17181909088),(882,139647976980564),(883,3252519),(885,139648446742653),(886,3449129),(887,571997215223580456966214533268),(888,571997215223593967765096644756),(889,3547433),(890,1769972931565568044),(891,126035128889807458127282244),(892,1783483730447679532),(894,1819512527466643500),(896,126035018231867610875183154),(897,3416373),(898,968375087102427283),(899,2924855),(901,16712081577),(904,3547447),(905,136905372737720),(910,3547457),(911,117110337872050),(912,139650191532151),(913,3252569),(914,131956697145449),(916,3318087),(921,3514697),(923,3318105),(924,2150173131189928875084353894891550),(925,117659958976631),(931,3416405),(933,3383639),(936,1026940575633998021),(939,756685010740740136),(940,80273342496840),(941,125906363785385),(943,954843394345042004),(944,10773389486384832880644),(946,111225861386504545709457449),(947,3514721),(948,80273342496892),(949,119860593524860),(952,2353039321721917269672125079879748),(956,31133566412661804285370376),(958,3449191),(959,3481959),(962,963832449174519889),(968,3481969),(969,963850593599782998),(971,124826092412252981700476978),(973,1008886589873487968),(978,1153045214430208095),(982,815231805896556657),(983,38388006967746293204910118),(985,3416445),(986,38387859407305048609521695),(990,14130714927699797540944),(991,1278005),(999,125352446599209),(1003,828762948898177174),(1004,1117012568181407864),(1010,981897982156013608),(1016,887309742778802308),(1017,92369446740008),(1020,959367887847833764),(1021,1396163716932059167),(1029,1085497268072390820),(1035,711649014467035166),(1040,118207634505758),(1047,59243416400319521383055493),(1052,13872496543863466238055),(1053,13245334269153927553118),(1054,99515802632276),(1056,1148550411231920335),(1057,77380144857964065217847501),(1058,107598678058758090038738980),(1059,115466288296764196480933943),(1060,108314244595845),(1061,13208413748962578186278),(1063,8560320698774942154901),(1064,959367887847760019),(1065,1148536116775346326),(1067,14093884489946423025695),(1069,1153061707239112815),(1070,13208440776058035019846),(1071,314473646274736963223181254703),(1072,88512699531280),(1073,13577366650332836864017),(1074,126458266828947),(1075,9408924972660719100111),(1076,4686036011203483729982),(1077,8117526758669507674244),(1079,572017632325533727),(1080,14228070487),(1084,125358553636981),(1092,1008892638194090080),(1099,14362288225),(1112,968375087236456583),(1121,9445881521098123239623),(1127,1144039658134085701),(1129,139650191056927),(1133,287233222680611878381157646344),(1134,122060220711071),(1136,123705862881296),(1137,8855464076159304409142),(1138,1026907584580100126),(1140,125352446664809),(1142,1116972980930379896),(1144,1026920778719633462),(1145,14363033724),(1146,1026937271394050132),(1180,1013411083510341780),(1193,136345281011784),(1198,1657456611449176112),(1199,9150598493085333971064),(1202,11843318661460032880681),(1203,136347495620693),(1205,16643711061),(1212,14228070497),(1213,123159665344633),(1214,855785096552554646),(1215,14093884498194169839678),(1218,1148536116574019782),(1220,3383607),(1221,14093884498192760234015),(1222,14093884498193834369086),(1223,1153061708313116883),(1224,1860056471401062422),(1225,954855486489436200),(1226,138003474981012),(1227,11437512784544503603222),(1229,140202162667679),(1230,3383679),(1233,2535603292889062655211326757535792),(1236,1013411081899655304),(1237,108203214782563847118823494),(1239,120960574963893),(1241,101712879058984),(1242,14130642861308592652320),(1247,102763159193687218027266068),(1248,2629943),(1249,81919253839900),(1250,212945636062480596847296561156),(1251,1396185707164614694),(1252,139654150996065),(1253,756686656652083240),(1254,2576175540341064627155385100779568),(1256,77077913376038260135559344),(1258,262470492037476332793191841836),(1259,6789226075724801294471),(1260,101167217746067),(1261,117110337872019),(1262,120960709206164),(1264,107601666485341776270606372),(1266,31434358922440823179313160),(1267,210560637861920),(1268,88521222914078),(1269,3449209),(1271,8855464092651978825812),(1272,123709488152735),(1273,3383655),(1275,13208332683068297371689),(1276,8191322743814277611670),(1277,1121523316177797284),(1279,1008908029410410536),(1280,116559507628072),(1281,38388006967746290587664416),(1282,1121512867863625780),(1283,101167217918085),(1286,14362001461),(1287,136903560470614),(1288,14227873879),(1289,14228095073),(1290,14227873845),(1292,116560447152182),(1293,13909417040410885677094),(1295,589877),(1296,6004167716078464845957481334382630),(1297,1441221706256875551),(1299,9408852905719624155286),(1301,1072180900298019008480486547478),(1303,11437512784544503603238),(1304,1396185707164639270),(1305,72241841050081336164081814),(1307,13134545706772720951337),(1309,125358621237395),(1310,107598124629397786098835497),(1311,8855464076159572877366),(1313,1396163716931960863),(1317,101167352160420),(1319,309519165997544756919495245870),(1322,986405430476644500),(1323,7748766872050815134043690043424806),(1324,136901480063109),(1326,123709756727494),(1328,9371954918371362455710),(1329,8560320698775009263749),(1330,1031445275242299525),(1331,1126024165952250003),(1333,131951865233461),(1338,101165137297441),(1339,11437512780696078565407),(1340,1720444885033213983),(1342,16712007849),(1343,122060220833942),(1344,936835043887792261),(1345,16712007861),(1346,6789122476434186813456),(1347,14093884498192760496183),(1348,1445689568937689110),(1349,2287643989510319243286),(1353,17046683701),(1355,118211795779732),(1356,16712007863),(1357,9187523506974262820904),(1358,8265123246852728783044),(1359,15033098325),(1360,1031448024021835924),(1361,113260906135695),(1364,2576175540341064627155384631164976),(1365,126455112474729),(1366,1121528813937500344),(1368,139650795937950),(1369,1121523316177813670),(1370,122060220457095),(1371,3121509),(1372,1040455223410835663),(1374,101167217672229),(1375,255046176679795871702692831273),(1376,4259615217133407037068699517697311712884391967),(1380,123709354033309),(1381,1013431426018943123),(1382,101166278246535),(1384,828761849185173637),(1386,990909028359381140),(1390,9445818456958974943392),(1391,9445818456958303469725),(1392,9445746396066401747101),(1393,77380144848943670346965168),(1394,101165808402565),(1395,136904701681848),(1396,101167217803421),(1397,101167217582213),(1398,126451958226985),(1399,14228070517),(1400,8855473099851636269140),(1401,1044962122310688903),(1402,117112082825397),(1404,124806919266468),(1405,118211795779765),(1407,1148541614467629206),(1408,1085494519158849702),(1410,8449437547608159715461),(1411,1153045214563803169),(1412,100617462079638),(1414,1148541614467727510),(1416,131951059410985),(1417,9482639885311252005000),(1419,12080873597),(1420,8117310574342186369157),(1421,122060220211335),(1422,14093884496544566927422),(1424,11437553330685045162015),(1425,8781690632659889864870),(1427,14093884498194169970750),(1428,10604478494),(1429,100066028134454),(1430,12215091254),(1431,15436316774),(1432,10470006856),(1433,1278024),(1434,4686035992507624718367),(1435,131949516365865),(1438,124825944802264998271033414),(1439,14093884496545103724606),(1440,963869836059918422),(1441,15301812341),(1442,2576128491667288936085707345477676),(1443,8301994201055870820500),(1444,9408956494009484279928),(1445,100066161918015),(1448,1720444882952609847),(1449,1396198901773951014),(1450,9187559513781452013664),(1453,16711999657),(1454,968373436358566035),(1455,108203546837467422882717769),(1457,1117018059497611305),(1459,126458065109089),(1460,9150589481488032718968),(1463,125351037247573),(1464,125358553464929),(1466,107599010140684363347304516),(1467,1441205210763886623),(1468,1032479775865302696979031826468),(1469,136904567095465),(1470,68916889244808476659810461),(1471,1711436585663029340),(1472,968387732626989206),(1473,14093884496544902029359),(1475,1035947775090065607),(1476,13134604256868827963428),(1477,552159645380695914853813379110),(1478,111225344864159682557190192),(1479,1008926177124515936),(1481,11437841578103627202598),(1483,107598678076773038438522948),(1484,9445746393866841620625),(1485,108312969494662),(1486,77078245489489180878422206),(1487,7932955736241568268447),(1488,118207567093831),(1489,76775054655261157344133270),(1490,14093884494345342009403),(1491,8265123246852728389780),(1492,9408884439714182652111),(1497,122060220833990),(1498,11363649242107862130708),(1499,7261652348470038079608838326902822),(1501,1026937827122905220),(1503,1144001175092994143),(1504,60150848751903525773131908),(1505,999917325514866823),(1506,628948804001783746175322800278),(1507,14093884491596093440031),(1508,591805464999363113123472277638),(1509,2941239),(1511,1004420922859913246),(1512,136905372786913),(1513,140204444623079),(1514,140204444623080),(1515,9150666049822886010953),(1516,111225787599528250737033264),(1518,1040449725516660871),(1519,108202698242201285109932073),(1520,11843341154166113714198),(1521,122060220833975),(1522,70126220951332925597876358),(1523,31132127499066211769253910),(1526,70126220951332925597876375),(1528,14093884498194169970782),(1530,8117490718327281189009),(1531,1148541614467629239),(1532,38387564232372773464571935),(1533,1396185707164639254),(1535,7674638256168252850309),(1537,9408961004756541432034),(1538,131407076188294),(1540,101167217918109),(1546,8892375604549394137252),(1548,122060220809399),(1549,14363033721),(1551,968382783885336742),(1552,1148554810351878313),(1553,126458804101254),(1554,8486470663288355209350),(1555,1035946125889290374),(1556,810742502202318983),(1557,101165741252743),(1558,14093884491596093440062),(1559,101165002055689),(1560,968375085693018247),(1562,314474552821487180410968883246),(1563,8523395679379461947524),(1565,101165808386183),(1567,756691059061342248),(1568,9187550532977523703905),(1570,89464975227449398050234376),(1571,1121526065091354820),(1572,14093884498192559169598),(1573,118211795796118),(1574,1121527164602982497),(1575,120960709206212),(1577,8449437547608159789189),(1578,968391031162069127),(1579,38388006967746293205024816),(1582,136905372770487),(1585,11437445230550093045801),(1586,86871083065377),(1587,1396180210076278806),(1590,4503234731599910820776388678795406),(1591,17181909161),(1593,8892344075504718553248),(1594,131956831232041),(1595,122060220711095),(1596,4464643552723396763715),(1597,131956831748201),(1599,123709488226439),(1600,1148541614467752086),(1601,117110337872032),(1602,1071984270166999175),(1603,125906229469332),(1604,9445881521099398504670),(1605,140202162692255),(1607,1121528813467394229),(1611,9445881516150522241214),(1612,13577312605488242302993),(1613,1720444885033271351),(1615,1148550411634647175),(1616,1148544913002610895),(1617,990879889489051781),(1618,17181909173),(1620,122060220711091),(1621,968375087236792486),(1622,118211594543254),(1623,140754200355045),(1624,990878239617548321),(1627,10920981455021548027940),(1628,8892344050210917433480),(1629,117112082899092),(1631,16711614569),(1635,77379554490089513927573649),(1638,122060220809351),(1641,126459139006569),(1643,15033376855),(1645,8560320698775479427205),(1646,122113314174696520581120029),(1648,1031444175731146949),(1649,38387859407305048609513501),(1650,92368641335345),(1651,1008923424519667808),(1652,123155772080181),(1654,105015575683230),(1655,1441221702901375008),(1657,139646433435735),(1659,1657456612388724777),(1660,8191322731717166416004),(1661,113945944440104512735600681),(1662,8412417925680925843484),(1666,100063679012918),(1667,92367097618472),(1668,1693419988264484965),(1669,1013431976714698897),(1671,1860056470931300383),(1672,125352446558295),(1673,8214655695967844510660144619077663),(1675,1026943868463816800),(1676,70126220951312032729301127),(1677,8707894651364685815941),(1678,85771571437601),(1680,125351037247575),(1681,1144014372185038888),(1682,8227819882754733834302),(1683,5387052824449145184297),(1685,828761849184886868),(1686,136903426236500),(1687,116554742816852),(1688,945851176566060885467527635054),(1689,123159530102868),(1690,14227767349),(1692,9187518996781860683860),(1694,1144051210657726647),(1695,117661972045908),(1699,8302034753246612160657),(1700,1035946126090887302),(1702,657599221734514773),(1705,963863238788849750),(1706,8597142120530351399060),(1707,14295408693),(1708,139646433157205),(1710,9187437930889057050772),(1711,9187437916595204546708),(1714,93696104915636158239940630),(1715,9187564042126802657476),(1716,120410952949910),(1717,34156213124698790477242400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4404e82dd0d29 0x16d204ecb5b0c82 0x1794353832385fa 0x1b6449d409d813a) (w 0xddc1c8409d813a 0x18ac5038c3686ef 0x27604e86008723 0x24ac27ac44d1209)) (q (w 0x1b0c618819a8d2b 0x1c1441884070fce 0x1c74226892b0992 0x129c2768c9b0f92) (w 0xa7614e8c368df7 0xacc37fc9c1080d 0x1b0c07282850fce 0x20c414e8ae515a2))) (q (q (w 0x66a396c5a50e0a 0xf5e07880f707ae 0x19ae327872d0cd5 0x1bec33581890cf9) (w 0x2a444585931232 0x2a0c6528bd116aa 0x2c430c800305ba 0x44320809d0c02)) (q (w 0x175c4ea466b96b6 0xfb41fa833b1936 0x1ec44d1871d133a 0xf0c24386db0f76) (w 0x16442e185c10dea 0x16844e682f70602 0x19a432782ad0116 0x1f8a1e1c26f0606)))) (q (q (q (w 0x1bc159882b0dfe 0xa4407283d70f5a 0x162461d8129050a 0x20140c480d11812) (w 0x193c2f283030786 0x27644e1858e8787 0xa6c1e183030576 0x2bac3d643c38d9e)) (q (w 0x302461d81290522 0xf0c3f9818901a2 0x32942a380a90b26 0x19ac058829b1506) (w 0x2d6c00886410c02 0x180428f809d15ce 0xc8a054c601083e 0x180405482190d3e))) (q (q (w 0x8f4001409d813a 0x8f610d82988153 0xcdc54185b31851 0x177c62389fb046a) (w 0x2c415685090ae6 0x103406c8d54846b 0x3d461b42999506 0x3ec5c0429d853a)) (q (w 0x208c22b88248787 0x3384057834687af 0x277466d853d086e 0x2c4156840d189e) (w 0x2be2b9850916b6 0x2aa207c40f14a9 0x1a9c28b80ab847a 0xd94541865d0be2))))) (q (q (q (q (w 0x2c415689fb0a3a 0x15cc28484e116b6 0x8f6007809d189a 0x6ea2c7c1b70a3d) (w 0x2d6c11e858f1506 0x2f2460141bb8ae6 0x284211ec0b1055a 0xe541cc8b5b0332)) (q (w 0x1c0dd8a83013a 0x2d6c05882ad1792 0x27462685730a12 0x163e2b98a828377) (w 0x6ee04e81bb1a41 0x147c0dd858f1245 0x1e443c285ee8377 0x15842d0833b0e36))) (q (q (w 0x2d6c43f81bb04de 0x2740b880b10622 0x163e2bb8a828377 0x6ee0dd86d91255) (w 0xc24189812f0431 0x4be2bb809d0162 0x4a40bdc30302f5 0x243413280d900ba)) (q (w 0xc16e88f908ae 0x2740dd882705fa 0x30ac36184f080bb 0x2af45bc41bb8302) (w 0xc06c8d2e84cb 0x34aa278c2fd0896 0x114422588f71abe 0x27402e82dd09e2)))) (q (q (q (w 0x7ea02ec2fd0006 0x1c1406886c31876 0x13c628f81fb85ba 0x1a9c4cd84d90721) (w 0x27427082dd194a 0x147c02e80fb0022 0xb7414c83d68723 0x2741c882fd0006)) (q (w 0x3940c8439180ba 0xcea0c8c4450a86 0x23dc13783f112ca 0x17416e829887af) (w 0xb745738b6e80bb 0x56c1324299813a 0x9bc19d83030e2e 0x2a0c22b854710f6))) (q (q (w 0x2c41888b5b05ba 0xa6414d809d02e2 0x151c1eb887c84cb 0x1684541805d04ca) (w 0xe440b880b10622 0x9965ad851f013a 0xa6416e805d1a71 0x2462132c51f04ca)) (q (w 0xc02e82998cf6 0x163c04e826505fa 0x9964a6805d8a3e 0x1a3414e85b71425) (w 0x2f4c1328c4d195e 0xb7602e8011013a 0x145c1ad800f0155 0x23cc2db8235047a)))))) (q (q (q (q (q (w 0x2d6c05882ad1506 0x31342b9850900ba 0x2534340850b013a 0x20aa055c05d05ba) (w 0x70c0728ab31466 0x1a1430b82b10566 0x1e2c0b58711133a 0x15b45c68d6b0f2a)) (q (w 0xf74189864f055a 0x86404e826f10de 0x8d62dc80b10156 0x1a2c255810311f1) (w 0x2f94519800702d6 0x208c284857317da 0x9bc437823511fa 0xc4c5ad8011055a))) (q (q (w 0x27405582190162 0x8d61ee83e10b72 0x2fb4228844710fd 0x220c43d85090ae6) (w 0x2c45ad82ad046a 0x25bc1ee83e1013a 0x253211ac05d0ba2 0x27402e8235189a)) (q (w 0x10341e08a9c846b 0x13840578ce10222 0x15cc2848011013a 0x99411a805d123a) (w 0x44669f809c815f 0x4c0888a830331 0xab40578337000e 0x142411a8b5b0162)))) (q (q (q (w 0x23ca057c2650ae6 0x446057841b00ba 0x11ec344814f0009 0x98c0d08c37094e) (w 0xa5c2f8835f0a3a 0x17400884e10d4e 0x2ac10c80b10626 0x27462685b90a12)) (q (w 0x2a0c0018caf085e 0x2bc088876b0ae6 0x1602e823504ca 0x27402e81e1125d) (w 0x2e6c05a8364815f 0x17c428e8c47007a 0x104c657853d0d4e 0x14242b98c4d015e))) (q (q (w 0x2ac002839904ca 0x13845ad80b1055a 0x2eea002c011013a 0x39405e8a13075a) (w 0x1b040c38bfb176a 0x9b43e487eb0e22 0xd0c41a886f10ae 0x16e42e8876b0826)) (q (w 0x86417d88110a1a 0xc058828717a6 0x223c0028657046e 0x2ae02e809d16b6) (w 0x1da43b580c3026d 0x2d61318bdd195a 0xde451e87070321 0x284c54b84a9069e))))) (q (q (q (q (w 0x189c28180b5019e 0x14340558c410c52 0xbec40885771212 0x8dc00180b1025e) (w 0x2d6c44780050cae 0x12a2055c05d013a 0x20442868a13081a 0x17404e800505f6)) (q (w 0x4460698a12816b 0x44405583950169 0x8dc00182fb1022 0x15c04e805d0cae) (w 0x15e02e8909013a 0x20d45df85e31445 0x32b410c80fb0626 0x2a5c254834f1942))) (q (q (w 0x24242b3850d081a 0x2044088826f0c7e 0xc02b896f05f6 0x144478657046e) (w 0x2740588b5b00ba 0x17404e8a13015e 0x21ec1a8887c800b 0x61c0fd800280af)) (q (w 0x1b2c565834880bb 0x2ae3f9888e813b 0x14ca057c3031001 0x2b2c24a80b18026) (w 0x5c05840b5893a 0x4460c585008163 0x4445708b990161 0xffc04041118316)))) (q (q (q (w 0x4be388824e8103 0x271a09bc5c1149d 0xa6c58b419183a2 0x13fc0c484a48333) (w 0x7861cf839509ee 0x164c0fdc2fd0055 0x32e24d80ca8433 0xc3a11ac1cb196d)) (q (w 0x116444042378616 0x98e6418002847b 0x313a132c54916e9 0x117443d42dd99c2) (w 0xc3e31184288617 0x1e7a19bc1091031 0x193c18987ab1456 0x277424d80aa86bf))) (q (q (w 0xd9406987f286cb 0xe4617e89ca86cb 0x22321cac6050005 0x34428f43998172) (w 0x37e06f80028783 0x22321ebc69f1949 0x17c21e43e188b6 0x40460c89f9088e)) (q (w 0xa9615280028827 0xe42068c0d10005 0x136a1c8c88f0d7e 0x134421f44298302) (w 0x1a74652443d873e 0x26cc6ae443f8006 0x103432b82fd0006 0xe461c88a01111e))))))) (q (q (q (q (q (q (w 0x1af2148c2910005 0x26cc56a44a58722 0x104a255c0030cae 0x2674237887505ae) (w 0x2aa42f684a70f16 0x221432586690b76 0x5bc0e74413800a 0x136e52c8002839f)) (q (w 0xa08ec0d70239 0xa9c00141ad835a 0x14064be8002854f 0xa168c2d10005) (w 0xaa400140d981b2 0xaae15580028553 0xa06dc0db0005 0x35400140c5818a))) (q (q (w 0x386070800281ab 0xa16cc2d90005 0xb3400141af835e 0xb3e1678002859b) (w 0xa146c28d0005 0xa3c001429f853e 0x6c60d88002851f 0xa0dbc1b70005)) (q (w 0xa6c17041b98372 0xb864d780028537 0xa281ca4b0005 0x2bd4001450b95d6) (w 0x147657d80028a2f 0xa28fcad10005 0x2be40014533960a 0x150e5ae80028a7b)))) (q (q (q (w 0xa2b9c86b0005 0x28ec001457796fa 0x141e28380028b1f 0xa2c9cbc50005) (w 0x11f400145b3990e 0x16de629800288fb 0xa2ebc83d0005 0x55c00145df8ff2)) (q (w 0x178e382800282af 0xa2f8c6c30005 0x19b4001460590a2 0x18fe58480028c53) (w 0xa23fc47f0005 0x4c4001458d8b1a 0x19063ad80028263 0xa335cae90005))) (q (q (w 0x346c00143c98792 0x19ee69580028cdb 0xa1d0c3a10005 0x1c7c001468b991e) (w 0x12e625c80028d1b 0xa35fcd550005 0x5f400146c193b6 0x326064800282fb)) (q (w 0xa150c2a10005 0x96c001400b8016 0x146628c800284b7 0xa361c7d70005) (w 0x9400142218442 0x4ce0998002804b 0xa173c2e70005 0x2d0400142cb8596))))) (q (q (q (q (w 0x45608a80028d9f 0xa251c4a30005 0xf5c00141bb8376 0x246c00289128007) (w 0x1b662ac85a287af 0x1a144bf83d10e71 0x267411146db8cd2 0x88e3d387910f3e)) (q (w 0x2c237dc0cf105d 0x89a37fc497093e 0x17ac20582e51706 0x1e443d087b30d06) (w 0x26745f888690f4e 0x190c32c85f90f3e 0x79a113c6690c5e 0x49c1638acd040a))) (q (q (w 0xb9618889e4840b 0x121c4ea83550ded 0xd562d087b30832 0x582205c28f0551) (w 0xbdc30741618c1a 0x183626c88dc8833 0x9a613482930d6d 0x2992149c2cf0a01)) (q (w 0x4429b450181ae 0xdce1b98bde8a6f 0x2f7a307c6691581 0x1bde4f982b10c36) (w 0x1c163d5879f0e22 0xa9a0a8c151173d 0x1c1e6548447022e 0x1a1a38fc6a30b69)))) (q (q (q (w 0x194c3824687898e 0x216c33947058396 0x1e7c38289f30612 0x10ee21d814c8e5b) (w 0xb040ed81dd184d 0x3ac15a41db8c56 0x30c1cb41dd8392 0xc4c01a42b5819e)) (q (w 0xbf412a850a806b 0xa1415342c1925e 0x142e51889c704aa 0x33c36782fb1001) (w 0x2004181892e819f 0x283c09481890e5f 0x33e1608007019e 0x267458e8ba50b99))) (q (q (w 0x99c13583eb07da 0x108408987710ede 0x192c28283510c7a 0x2ba160c5bb0a9a) (w 0x215407180d9168e 0x168449743eb84aa 0x249c1f5890d0582 0x248c002892511aa)) (q (w 0x86412a83331262 0x24c418984831256 0x24aa1f5c2550666 0x249435180390b76) (w 0xfac43f8661000a 0xccc49889230626 0x17ec18343eb84aa 0x24bc16385471256)))))) (q (q (q (q (q (w 0xf2c14686c50d16 0x24c432583eb1172 0x249450682550666 0x248c49680cf000a) (w 0x185c10f8160819f 0x16ec10fc313020e 0xccc4958c751262 0x65c45c81cb0682)) (q (w 0x582183c005124a 0x16ec38681070efe 0xc1a083c3131462 0x166a183c87f141e) (w 0x34430443eb8396 0x22e416b82fd015e 0x19a42aa85bb07d6 0x1a8c49789311256))) (q (q (w 0x249443f83070d3e 0xcfc49680cf000a 0x24b2067c92d019e 0x1b1c49043078e16) (w 0xc1c353433f819e 0x24b46378681019e 0xfb61888826860f 0xd3c0dd85310fbd)) (q (w 0x249425c8517021a 0x36447c892b000a 0x18ac33d410d9246 0x16046a98125021a) (w 0x243406c8a7d0c0a 0x24b416f8c21067e 0xc1c49882fd055a 0xf2c4eb410d925e)))) (q (q (q (w 0x182414680d50d9e 0xb7c08688b9141a 0x12b45fc410d925a 0x24942dd810d10fe) (w 0x33c490892d000a 0xa240fb43079256 0xac411a83570ec2 0x1bb43c886e318c6)) (q (w 0x1c6c35886b71312 0x16fc2de87150e32 0xcec033806501ce 0xc444f28a8b03de) (w 0x9bc2aa86530396 0x182445c406587e2 0x249446a88f900ca 0x33c490892d000a))) (q (q (w 0x19606c810d10fe 0x2834032833f1219 0x24b420f868102d6 0x1a741914065925e) (w 0x24bc032892b125a 0x164c26d83ca80cb 0x53c08686d30afa 0xc1c4968a0d00ca)) (q (w 0x7be032893102d6 0x3043ef8187015d 0x22e44c587c90e3a 0x24bc032893103de) (w 0x43443f80cf1242 0x1940bd882680cb 0x9c0234065925e 0x9e1438bb5146e))))) (q (q (q (q (w 0x95403282631219 0x24845068457125a 0x15f43694047819e 0x11e02388f880cb) (w 0x18bc49740c1912e 0x15bc13680690dba 0x1e4c0c988f90fbe 0xaac36081a10372)) (q (w 0x11c06c86570596 0x16cc43f40cf904e 0x16ca067c0d9019e 0x18bc13f410d81b2) (w 0x11c0c3892f0fbe 0x22e447c856f0e5e 0x43443f82a5051a 0x11c06c80cf04c6))) (q (q (w 0x43614882a4819f 0x306a0bdc0d10251 0x3ba067c047019e 0x271c157804d0516) (w 0x1b440e585590e0a 0x1eac38886f908da 0x126c49f40ef8626 0x920c9c2fd0f7e)) (q (w 0x223a012c6350c5e 0x103456441ef86ca 0x98e3508c9683ef 0xb2e0f78d0710fd) (w 0x22020dbc1b70551 0x2fd2165c2cb0616 0x26d45e34307893e 0xe440f788808647)))) (q (q (q (w 0x12aa0f7c2cb111a 0x2ac17e849b01b2 0x223401582cb111a 0x7bc35e42cb8596) (w 0x20e20f7c2cb1102 0x30ec15042cb8c96 0xbf40c489b301a2 0x223425288810156)) (q (w 0x122c3e189eb0596 0x223c0f7887d0c72 0x9ac11785ea8597 0x12942d48880845f) (w 0x168a135c2cb1116 0xa0a165c88d1556 0x60c4f881510b2e 0x348c18c81011032))) (q (q (w 0x113c43f82cb0612 0x223434081ef10fa 0x7bc43e888d047a 0x546292826b111e) (w 0x8f62d483911101 0x9ae18584a51119 0xfcc09c85dd0fc9 0x131c2d4808509ee)) (q (w 0x7bc05c887c810b 0x149404283988173 0x1f9209cc1ef10fa 0xb2e0c6843d0ba6) (w 0xee4313859d0355 0x131c0c484f90b16 0x4e434f86a10156 0x544448826b1102)))))))) (q (q (q (q (q (q (q (w 0xdc1da41ab8a4a 0x30fc3ab8627029a 0x100c5c3863b130a 0xfa42f7859f087a) (w 0x62416584f919ca 0x1e4405581ab04b2 0xbb432286590f4e 0x1a7c350888d1116)) (q (w 0x223c31c85250272 0x224426381ef10fa 0x4e6135888102a2 0x5460f7844d10f9) (w 0x7bc43e81390b59 0x221400283988273 0x4e60f7887d0272 0x22320d5c285138d))) (q (q (w 0x264a165c0050172 0xf8443e42ed83de 0xf6c1c1430b83de 0x424691433f94ba) (w 0x1a044f983d50612 0x351a084c5bb0c96 0x1e2c64c87d1030a 0x206419f87e50212)) (q (w 0x129c1e283cd0976 0x42644285bb0aa6 0x118c27c85d30ccd 0x129c40c84bd030a) (w 0x223a1b2c881085e 0x1d741b284b3149e 0x17a43e882290dea 0x21dc4438c990bda)))) (q (q (q (w 0x26744c6888e8453 0xcdc69143658f16 0x27cc1b283090632 0x16ec32586810f16) (w 0x1f441f48d0a866f 0x42419b8c990452 0x4e425382ed1102 0xb2c44285bb0aa6)) (q (w 0x13e40c580aa8213 0xfec19f87e48453 0x32643e8822907fe 0x192c5d287c50f22) (w 0xc3444285bb0aa6 0xbb622b88808453 0x129c0f7887d0452 0xf541b488dc8453))) (q (q (w 0xc5c1338b8d0f16 0x12b440c85bb0aa6 0x1f42186c885094e 0x129c1f483f51a16) (w 0x8a4084830d1102 0x17b2186c1390596 0x424186833704ce 0x129c2a985bb0452)) (q (w 0x42616588850272 0x424445823d07c1 0xe4a084c1ef10fa 0x21ea09cc4b30976) (w 0x1a7c04241098212 0x220408488910596 0x21f443d83e104d6 0x16b443e408583de))))) (q (q (q (q (w 0x21f2042c1ef010a 0x42643f81ef0a72 0x8a6002839f067d 0x8f60f7845b10f9) (w 0x1f4467283f50825 0x16a463d888b09e2 0x21ec11e888d000a 0x8f60558189111e)) (q (w 0x1f94343869f0615 0x624042849d092a 0x54443f823d1122 0x265a042c87b0156) (w 0xbb2025ca2f0096 0x7bc43e887b010a 0x1f440c484f0810b 0x15c43d888f0a62))) (q (q (w 0x14442888303de 0xbb405c888d010a 0x15e0f7887b10fa 0x1a8c56e8adf0fc9) (w 0x220411480571116 0x116c446818904d6 0x21f443d826b1102 0x15e055810903de)) (q (w 0x1f62042c4cd198d 0x9a437e40ab897e 0xcea05cc2ad0116 0x4260b5818307da) (w 0x2d120a8c83b10b9 0x122c2fc820d062e 0x1e7c4ce85bb131a 0x2c720f7c6690602)))) (q (q (q (w 0x16ec4f9899d02c2 0x8f60168a9682c3 0x372133c64100ad 0x153421040dd80d2) (w 0x22dc22788b884d3 0x342fa8c1484d7 0xbb632b80468597 0xe6a185c7bd0d09)) (q (w 0x116c496430d87ea 0x12ec0418158866f 0x33c16788b88107 0x85610a805682b3) (w 0x2bb20d8c1b100ad 0xa9219fc7cf1602 0xa4415343658c56 0x33f43fe4391818a))) (q (q (w 0xe665e58bde8727 0x1fa2086c0c50219 0x40431f439b8be2 0x3d407f88ec873f) (w 0x1541b28444876b 0x1e2a1b2c0ff024a 0xc4c0e582db02c2 0x2dec02b43b98b76)) (q (w 0xf6e14285de879b 0x15a1f0cd2d1235 0x3d4432406d80da 0x117445a43ed800a) (w 0x84e109805687e7 0xdce28289f706e5 0x104e26b84d3171d 0x11bc210c3d108d9)))))) (q (q (q (q (q (w 0x85e30b821708c7 0x255a022c0450db9 0x10ea241c5530ad2 0x1ee10d807b0a26) (w 0x76210dc39b11d9 0x3f400c87f104ae 0x91c06441d981e6 0x113c3ee4247829a)) (q (w 0x621cdc7df0fd2 0x1fba21dc79b02ea 0x208a245c17502e2 0x12ae41284a588b6) (w 0x205a25cc0d10245 0x354062801902da 0x209422788268977 0x5cc03787cc897b))) (q (q (w 0x1f2a266c7ef102e 0x5b40b7801900de 0x30ec09480f3099a 0xb1a266c16b0246) (w 0x133425d80fd159a 0x12ee167816b051a 0x3e41468053058d 0x5ac09382cf0976)) (q (w 0x133625d80f9059e 0x1a2c367844f0fb1 0x66c1ce85370746 0x35406285d7072e) (w 0x133449c8011055a 0x24e21cbc2cf0976 0x12ee1cb80d1059e 0xe5c06882cf14e9)))) (q (q (q (w 0x20cc0b7821a899b 0x147c0cd421b82d6 0x134e167828d0d16 0x7661e5844f03b1) (w 0x4541cd816f0979 0x134c10d81d900de 0x133408080fd01e6 0x50400882cf02d6)) (q (w 0x34409484bb072e 0x766167816b072e 0x86e3cd8171102d 0x17c4066cc650199) (w 0x3e407e80f30436 0x86e0ec82cf02d6 0x34743f081731005 0x47c037802f0cd6))) (q (q (w 0x764167816b01aa 0xb3c091411f8436 0x10ea1cbc16b0436 0xe5c062839b9856) (w 0x163440181730fc2 0x47c0ec82cf1052 0x122c1cd8d1c82e7 0x76416780d1018a)) (q (w 0x86c0b98a75023e 0x12e4401411f859e 0x86c08f816d02e2 0x47e0b582cf03b2) (w 0x137a0b9c1870759 0x441a341d98d42 0xd1e26384888437 0x21921cbc4c90825))))) (q (q (q (q (w 0x19244cb439b800a 0x45608c8114875b 0x20204ec3a70139 0x1bc37d4081893a) (w 0xade32482b68233 0x672042c1850109 0x191415c41858c96 0x25e2aa8096833b)) (q (w 0xa72099c2cf0265 0x164413e429d8022 0x12e324804a84fb 0x2e7215cc33f166d) (w 0xbf433d433f800a 0xf2e2e3885e874f 0x1122046c6530119 0x5040cc44138c86))) (q (q (w 0x73e13981ce8333 0xaf209bc5c3026d 0x15640cf42bd8a96 0x10ee32584e4833f) (w 0x15a0e6c64b0399 0x112633282df85be 0x15a244c58300ad 0x6b402b427984f2)) (q (w 0x12e62c08056835b 0x15a25dc57f00ad 0x15e402b44bd8aea 0x9d613a8056899b) (w 0x15a039c07300ad 0x6bc02b407180e2 0xb4e1698056835f 0x15a166c2cd00ad)))) (q (q (q (w 0x6cc02b41d783ae 0x82610480568367 0x15a0eac1d500ad 0x83c02b42d985b2) (w 0x15e1088056841f 0x78a0f4c1ed03d1 0x7b40f341e383da 0x6fe0f681be83cf)) (q (w 0x162a108c1ed0501 0x7b42c3428183da 0x1d60f6807489a7 0x183a0f6c1ed0535) (w 0x192c0f7429b8c96 0x39c14481e483df 0x79618882af0562 0x1d7a26bc28901dd))) (q (q (w 0xc441d644db9a9a 0x139616f866289bf 0x147412b81990031 0x1e6c3c987690436) (w 0x663ac845d08aa 0x136a0ccc25103c5 0xc7c1d640198032 0xb7c2448aac84af)) (q (w 0x111407d84dc89b7 0xd2c0cd871f19f2 0x441ce83a30692 0x1e4a1a4c01911da) (w 0x1d7c21f8349089a 0x441a5821b0a2e 0x66c00c88ed0eb2 0x85a00cc76905fa))))))) (q (q (q (q (q (q (w 0xacc15782890486 0x19a4189846f0602 0xd261698caa8437 0xe8e4b0800512a1) (w 0x9d613c82750449 0x9bc63189c116ed 0x131405542798622 0xc4c32782b28157)) (q (w 0x4c006801889bb 0x154c495400d802e 0x10943138d6711f2 0x12644968005124a) (w 0x15a447c401786b6 0x189c28d85af1256 0x5c2a3835b084a 0x5e24c835b189e))) (q (q (w 0x13e053804f0145 0x23221adc06d0031 0x2400c442594f2 0x13de061801889e3) (w 0x10ea289c4930161 0x1ffa21dc4a706d2 0x49a28bc7fd08b6 0x22c427b451b80e6)) (q (w 0x2b9408081270246 0x40412b88ba89ef 0x18d4321841701ca 0x3f4079801884af) (w 0x3dc078801881e7 0x3f623287e081ef 0x196205dc1350175 0x34c207408d811a)))) (q (q (q (w 0x19142ab808c882f 0xda407289351176 0x26146568ca11832 0x70c20b8b8f09aa) (w 0x24fc317840d11f6 0x83c17e82d8811b 0x124401e827f04ea 0x216434d830f0cee)) (q (w 0x22ec3178c8b1052 0xf63f0840d1832 0xb64107c1af0555 0x196220bc2fd061f) (w 0xf418484170e0a 0x22ec54086450aae 0xf4c1ef857b126a 0x17546508c1906d2))) (q (q (w 0x23ec26a8985195a 0x24fc31780d3081a 0x2e3a01ec90f1242 0x34c046803d081e) (w 0xd2201ec90f1242 0x32ec01e408d83ae 0x243c49080d3081a 0x34c2068cba807b)) (q (w 0x116c4878cd71242 0x1bfc213434991f6 0x243c069840d1942 0x248447d845b007a) (w 0x2a0407e441799ae 0xf4c1ef857b1176 0x13544c28cad1832 0x103420b843d171e))))) (q (q (q (q (w 0x24fc3178c8b1052 0xd2449d8569121e 0x248447d845b007a 0x2f9c107403d99ae) (w 0x24fc17e827304aa 0x2a0418887e1019a 0x3942bd88bb1112 0x306466683d307be)) (q (w 0x24d426a8985195a 0x3f64cd8829000a 0xfc499834f0a61 0x1f8436981af0972) (w 0x1c4094818705fa 0x3fc2bd82b500fe 0xb7c002893510b2 0x1fe3478660807f))) (q (q (w 0xe0c03683c10249 0xb7c49f803f088a 0x10f447d80fd171e 0x1fc164403f800a) (w 0x306416b84450506 0x24fa03fc0050202 0x2792141c1250782 0x1743f080cd00d2)) (q (w 0x22ec18881cb0c32 0x3f401f826f00fe 0x1447d89350aa6 0x9a01fc99b1052) (w 0x1c0c30a86ad0efe 0x318c013c7090e1a 0x24d4188865d0912 0x32b403f40fd800a)))) (q (q (q (w 0x3f445d8101056b 0x10fc34e836b1266 0x266c414803f1276 0x119c1c688da807f) (w 0x65c24488bb034a 0x24d421f869d17aa 0x134c16f40fd800a 0x69600286610cba)) (q (w 0x14c43f082fd00b9 0xd4407e893b127e 0x1449a89330c7a 0xfc206890f11f6) (w 0x79a07ec03d127a 0xc9c3478349956a 0x2a6416382c50972 0x1408082d7032e))) (q (q (w 0x3341728828864f 0x18c02a806b0c1a 0x16dc53b89e885cb 0x2624172801915ca) (w 0xa0c03181f90dd2 0xdac49d826f0ca6 0x24f400289350396 0x15ec17e85b68507)) (q (w 0xfb420f893f0506 0x23ec1b5893b0aa6 0xfc31583271176 0x24f449f8005126a) (w 0xa0e25c84e4807f 0xf449e80fd007e 0xf4370893c807f 0xe9c31586be81fb)))))) (q (q (q (q (q (w 0x3f432d82fd05cb 0x2a7c487860101a6 0xf449e803f1242 0xf449e86010daa) (w 0xfe66b8920807b 0x24fa07ec06b0031 0xf440183838606 0xf062af890e807b)) (q (w 0x16e430d8b930d35 0x26244f9867317be 0x11221efc1cb0ca6 0x1c410344178d3a) (w 0x105e2448416840f 0x298a232cc251895 0x6ce25e85090366 0x34c425381c3176d))) (q (q (w 0x16ec4f9899d0066 0x111c02c81668067 0xe661cc8c6282cf 0x119e18c84070fc1) (w 0x147e40185e7030e 0xf44a0812705f6 0xf428f89408a6f 0x14e617e893e8a3f)) (q (w 0xf02069c0d319d1 0x15a6092855f81b2 0x34c2134575859e 0x10345f18cad14c2) (w 0x15d601e85750782 0x179a069c0d30781 0x34c65d457985f6 0x10345f1817d072e)))) (q (q (q (w 0x15d447d845b121e 0x109a069c03f0202 0xe0c28f41938326 0x129c61b89348707) (w 0x181c4e38b3f0396 0x26744f586590c16 0xe0c38a87191312 0x4841b082d90ade)) (q (w 0x14e406c851d024a 0x22ec189864310b2 0xfc01e894101a6 0x2e841ea439791f6) (w 0xf021eac99d185a 0xd8428e4397872e 0x250412b83c10aeb 0x3ec414857b007a))) (q (q (w 0x6cc49a4257807e 0x116c2b78557121e 0xe5c2bd825711f6 0xe5e68b8257807e) (w 0x48409381ed01a9 0x186c0d189e08783 0x2fec26e824f0a3a 0x11c43a841a38626)) (q (w 0x14e428e815706ba 0x68c0728443195a 0x1eac3888631126e 0x190c68487a10c2a) (w 0x6c01e89411266 0x23ec22d890f081a 0xbe412181d08347 0x286c3448b510096))))) (q (q (q (q (w 0x110c10384a705b2 0x26743d587110626 0xf6a0e8c40d0f3e 0x2fec26e81af05b2) (w 0x243c0d181d101ca 0x24dc29288fb08b6 0xe5c68487ab0e22 0x24cc32180d31176)) (q (w 0x68e01e894104ae 0xc3a0e8c2d90555 0x2224674420781aa 0xbce07382f285f3) (w 0x39417c81210af2 0xa1c5fd804b039a 0x1e9c189893711b2 0x1e7c4f987ab0e22))) (q (q (w 0x190c06988bb1a12 0xf44a082571266 0xedc2538a1a8097 0x24d402582070396) (w 0xc4c003801b0346 0x34c45d83971a12 0x250412b89330c86 0xe0c090404b807a)) (q (w 0x15ec3d5871d018a 0x190c1cb8d090096 0xf44a082571266 0xdcc0d381e48347) (w 0x2e8a0e6c5050396 0x271c31381c300c2 0x24d410b84eb06fe 0x1f840c08829039a)))) (q (q (q (w 0xbfc17a872904de 0x3374677833b028e 0x24dc46c816b0a3e 0x1c7421786310626) (w 0x1e8430a87ab0e22 0x34243cf899d13e6 0x190c06988bb072e 0xf44a082571266)) (q (w 0x106020804b0af6 0x1e6c020855f0241 0x106025857b0346 0x195c02081ed0a6d) (w 0xe5c68487ab0e3a 0x95c499864301a6 0x12c2bd803d1282 0x14e416c85688083))) (q (q (w 0x106025857b0082 0x2d142d583af0a1d 0xc0430d82890486 0x18543d984dd055e) (w 0x1eac3d084330e22 0x190c68485a310d2 0x12e33486310626 0x1e7c388899d0435)) (q (w 0x10401f40618f56 0x10465f893c8083 0x34e020893d083e 0x24fa0a3c0d50a65) (w 0x1ba40fc40d381a6 0x72c1dc8161071e 0x1dc20c0c26f0626 0x46c2d083870716))))))))) (q (q (q (q (q (q (q (q (w 0x23ec49985050c6e 0x16ec35384490972 0x250400289350bca 0x122454d41a3807a) (w 0x24f406981a31276 0x34f2069c93f0082 0x106c1d341a38afa 0x3440da41cd851a)) (q (w 0x11344908101024a 0x14e447d81cd121e 0x24fc020893d05ae 0x394544851e83cb) (w 0x200c06881250252 0x72c01e89410626 0x1449a81e51176 0x10449e825501a6))) (q (q (w 0x24fc17e893f0606 0x34e06a820e8083 0x11920f2c9e70d09 0x1546254207881a) (w 0xc6018823c841f 0xe6a028c051041d 0xc4028879b0af6 0x14e41e440518082)) (q (w 0x147c1c2420f99ce 0xeb417d80e51006 0x19643d5871d0e22 0xc4c321863503da) (w 0xf44a0820f1176 0x23ec028893d0ade 0xbbc6568ce0841f 0x1e6c2bd8bbb08fa)))) (q (q (q (w 0x104107851d0062 0xa9a107cce7081a 0xb642c782910362 0x104038879b0a72) (w 0x24fa107cce7041e 0x14c03682b90b46 0x14449e8b1b094e 0x15462a88bb0626)) (q (w 0xf44a0820f0082 0x267464d893e80a3 0x25040e581f90dd2 0x156c0208063007a) (w 0x14e47d8005126a 0x14c45d82d71161 0x1f8422d826d127a 0x129c036806b11f6))) (q (q (w 0x14448780411636 0xb240ed81e680a7 0x308c4fc4055858a 0xc244f281c3183e) (w 0xb5c091816b00aa 0x142a02ac0050202 0x72c0fc86e91312 0x156c13680551176)) (q (w 0xbc01680710fc2 0xfb449a801900de 0x23ec22d893d000a 0x104031803d1282) (w 0xb60298051121e 0x1204162825103cd 0x1b52029c295020a 0x25040c0893b0afa))))) (q (q (q (q (w 0x24d447d855b007a 0x24cc01f893d000a 0x68c54c4055805a 0x24f401e80551176) (w 0x24fc0168933007e 0x243c17e81cc80ab 0xb449082d7153e 0xb44908381127e)) (q (w 0x12e2b2804a820b 0x10c421a89910dd1 0x72c2a7877903f2 0x2afc2c7890e8303) (w 0x1ac47d8a9f0f36 0x60413687e100de 0x12c49e8005126a 0x24fc08288bb0626))) (q (q (w 0x24dc46c80550a1a 0x104031803d1282 0x1042025c02d1242 0x1e6c54f890f19ce) (w 0x2484020806d00e2 0x106286804b005a 0xfc1c089ff0799 0xb449080411266)) (q (w 0x1c4094402d8096 0x8540f58212807f 0x12e13e85f88083 0x1c410483910031) (w 0xa341d3405580da 0x12340bc4105859e 0x41a0bcc30305ee 0x2b8a083c5550396)))) (q (q (q (w 0x72c1d8418187a6 0x1e7c4f987ab0e22 0x1a41368c448347 0x76e09983c8839b) (w 0x2da0f0c3f903c1 0x60205bc4c70b3a 0x2a5c12683610492 0x43c00c8ced0656)) (q (w 0x10342ce825917c6 0x3204131815f1082 0xf7434986770d0e 0xaf20afc4c71766) (w 0x60642589ab043a 0x92a0f5c5711085 0x8262e789d10462 0x18a42138cbb0a25))) (q (q (w 0x3944c78a26841f 0x68c15783690b72 0x1c4426381cb0e5a 0x130427e41a38f56) (w 0xfe400642178926 0x87603880188437 0x25e401e423d80da 0x92606286088487)) (q (w 0x1b0a125c1af054d 0x42e16681d50216 0x188c2f08c050881 0x19aa126c6970d32) (w 0x287a128c1b105b2 0xb64067425788b6 0x2f0c10e8128819f 0xa5616c80d10312)))))) (q (q (q (q (q (w 0x29403e80870161 0xfec058404f809e 0x2cc2027c04f07fe 0x131c12c8221052a) (w 0x113c12b845b11f2 0xa5415d40878486 0x34d426382590442 0x21e60d80870486)) (q (w 0x7840c486910019 0x29626386a1087a 0x2cca14ac45b1169 0x188c22042b988b6) (w 0xb1622c803c857b 0x76e00881db17ed 0x1020bdc18902f5 0x22fa02fc21300be))) (q (q (w 0x23a164c6450c92 0x2a8c29f854106fe 0xbbe1888830811f 0x8245d483fd0019) (w 0x1a842638c890c42 0x3c411e42f58a5a 0xa3404640f18252 0x116c0ed88b4811b)) (q (w 0xbee181851685f3 0xf7a17fc979121d 0x110c223862306d2 0xcae6b280e5061f) (w 0x2fd21aec2fd12b1 0xbcc1d64373830e 0x77453b8311038a 0x77632482870e22)))) (q (q (q (w 0xaa2179cb37010d 0x1a4a06dc0db1632 0x1894147833f0bb6 0x8460448210867f) (w 0xbe612b82f90589 0x176433b82e90d35 0x91c0a486cb08ee 0x91e03c8007098e)) (q (w 0x188c33a8ab90019 0x35412c824686ff 0x111c1bc86ca848f 0xc0412780e51946) (w 0x2c444ae801b0622 0x2d4c1874383848e 0x23fc5a583858396 0xc0412743878ad6))) (q (q (w 0x394324831119ee 0x1eac3888386871f 0xe0c263814f0f3e 0x3445e1819b08b6) (w 0x1c440ed8259098e 0x19643d387910f56 0x21c2b582f90c92 0xb14110814f0c66)) (q (w 0xe14403438384ae 0xae21c2c3110606 0x62415c43838706 0xaa215cc2c50706) (w 0x2c34090862b005e 0x131c0688bc30336 0x3ec252402f84b2 0xb1412b82b9005e))))) (q (q (q (q (w 0x66e12b822105f6 0x66c0c181891651 0x213a0cdc2c50572 0x32415042b98a7a) (w 0xa8614786788193 0xb121c1c27f0fcd 0xaba1c3c25703b6 0xc3c07280fb05de)) (q (w 0x1e7c38881cb098e 0x25542ac86590f56 0xe0a177c6490c66 0xbc07d8831048e) (w 0xa7417986330312 0xe1c46282ef098e 0x21c12b819b058a 0x95e07d8428848f))) (q (q (w 0x66c4b782470cf9 0x10243cb419b9836 0xf3c16d42478516 0xbce0cd82fe85df) (w 0x66c45b8d3503b5 0x774412438385e6 0xa740f6801b0b4a 0x4432b832b1226)) (q (w 0x131c15688d1122a 0x1eac388879f05e6 0x24642b586350cb2 0xe0c32480870336) (w 0xcae0cd891c83db 0x60c07d802f0575 0x6c1c78172805f 0x1ffc4e18bc30032)))) (q (q (q (w 0x9fc3ee8303031a 0x15ac12c802f104a 0x18bc0f682f3098e 0x1e9c3c887ab0e22) (w 0xe0c324832b032a 0xbe043819b1232 0x66c01788711219 0xf1c1778374805f)) (q (w 0x12dc02584b08337 0x1bf4395819b0872 0x7140e581c90832 0x1fec52186170c3a) (w 0x1d2c3d5871101da 0xbdc3d387910f3e 0x66e08082928097 0x72600f82370d55))) (q (q (w 0x131c34c85cf0499 0xc2401782c50d42 0xbd457641ed9836 0x151c01780870022) (w 0x8de043856f11f2 0xa4e3388c9f0331 0xdfa177c2f91835 0x3224179c4c70d22)) (q (w 0x201a17cc4c70d42 0x25418182f9014a 0x5ac01786a10346 0x19643d5871d0676) (w 0xb1431982ef0c92 0x25660d81ed010e 0xb1404a844f046d 0xbc2e587da812b))))))) (q (q (q (q (q (q (w 0x254043826d08b6 0x34d404acc1b058a 0x7b40ed824283db 0xaf434b41ed9836) (w 0x68c396830906d2 0x21c2638aef0cb2 0x306c324802f0d42 0x2540f688b70486)) (q (w 0xbcc0c482ba8347 0x1a842638c89123a 0x2540d189130486 0x320d1cc1b005e) (w 0x173c350852d03d6 0x68c2b788f683d7 0x2a2043c095010e 0xeb204ac0d906ca))) (q (q (w 0x93422180e50612 0x20d20d1c087081a 0x2a20f6c8c909be 0x103406c82d9199a) (w 0x7b664581ec8153 0x21c64080e505fa 0x21141168180846f 0x6063178265033a)) (q (w 0x90414682cd0495 0x1c4435481a2845b 0x191445a86590f56 0x138422e88ff1a92) (w 0x1034666837d0cae 0x8da0d1c635010e 0x18d432c87ab0e22 0x68c01e82c906fa)))) (q (q (q (w 0x68c5f180868347 0x2a605480868347 0x117450f41a38346 0x1460438051046f) (w 0xfa42f6814d14d5 0x84c12f811709f2 0x1a6c2dc853500ae 0xeb415b83090386)) (q (w 0x1eac3d387110f22 0xdc2ca86490cb2 0xdfc0588493085a 0x8f408e80d703a6) (w 0x2ecc31a8259053a 0x3940d1840d1572 0x15e04380511902 0x5c0d984f10161))) (q (q (w 0x167455c80570e4a 0x68c206842f00a2 0x21c5f18011010e 0xcfc0d785de802f) (w 0x1aa464582d9053a 0x21c00b81a30cae 0x64070822c80a3 0xb3408584810d86)) (q (w 0x2ae4107405783ae 0x44206859d1766 0x68c00b805700a2 0x8dc01e4017810e) (w 0xbd202bc0a900a3 0x2da054c011099a 0x15c35080a902be 0x5e043840d002e))))) (q (q (q (q (w 0x1eaa02bc0e503d9 0x1f3c32c8301025e 0x3d400c801b0aea 0x110c666831101ca) (w 0x21c2068c8b1046 0x5c32489010c5e 0x117445a80bf00a2 0x14601e808717c6)) (q (w 0x21c02880571901 0x23242f987ab0e22 0x5c2b782fd0c6a 0x2a61ca8b2a80af) (w 0xbdc31681811059 0x96400c8575070a 0xe541b486811916 0x2ae41e28a97069e))) (q (q (w 0x1c442498cbb001a 0x1e7c4f986150f56 0x19643d087b316fe 0x109c242862f002e) (w 0x1445d9859d0c52 0x2a40088087081a 0x341108ab90592 0x18a421384931976)) (q (w 0x15c2068bb30b3a 0x21c00b80510ade 0x22c0ee40578022 0x6c64588231202) (w 0x1243e786590f56 0x167412c801901ae 0x15c45a8649081a 0x5c0288087004a)))) (q (q (q (w 0xb8437883848037 0x1e7c388801b072a 0x24243e786590f56 0x208c00c80d70092) (w 0x5c0128c8b04b2 0x22d4324840d0b3a 0x2f8c043805100ae 0x35c00c4017810e)) (q (w 0x131c22e803c8037 0x36465d4025802e 0x944844049881a 0x34043804905fa) (w 0x5e00b84d509a2 0x105407a80c30175 0x1461f88764804b 0x277202bc23f08d9))) (q (q (w 0x2a650a84851aae 0x25ca058c48909c9 0xb5c27b40bb85fa 0x4be22b83d6823b) (w 0x4720afcd2d116d 0x18ac15a411d8202 0x119a0c0c101064e 0xcc2f381870e2a)) (q (w 0x22ec08082d7023a 0x15540a0864b020e 0x1400780528067 0xfec1ff800c80a7) (w 0x68e18c881c823b 0x68a054c0a90c31 0x1e400c41a38626 0x13e0c5809f009e)))))) (q (q (q (q (q (w 0x146a04fc0a90175 0x14b421e40a9831a 0x76442083fd001a 0x1640b180a08367) (w 0x192c2dd830a8143 0x12fc26282dc82c7 0x75e2e1842a83a7 0x320ecc0710769)) (q (w 0x8920eec49f092e 0x441a541ed8022 0x896008839c841f 0x40a098c0110261) (w 0x4400441038022 0x8b60088bc08013 0x9da11bc0110b61 0x44099423f8022))) (q (q (w 0x90600885728267 0x9d2121c0110a41 0x44104424b8022 0x82639186f88023) (w 0x184c1cc838b09c5 0x12b42ad81cb05d6 0xc7c631870f0ece 0x5c4256832284eb)) (q (w 0x3ac07386b084ef 0xade308893c856b 0x2c8a15ecca10951 0x17641bc869b0332) (w 0x78a0ccc4c70756 0x94e1f38b2304a6 0x13140e984990019 0xb1622b891283a7)))) (q (q (q (w 0x115c48f42c9800a 0xa0c35381a4859b 0xd7216ec0bb034b 0x355c09242eb800a) (w 0xc445f08b7685df 0xbf43f5883504e6 0x35c5d38129030e 0xbbc07280ff060a)) (q (w 0xbac20682870ca6 0x1fa06bc2df047a 0x1fe206810110a6 0x10f41f680d70b29) (w 0x35e03f8c8b000a 0x35c11ec2fd12dd 0x115c15d891c81af 0xbbe22b8d34850f))) (q (q (w 0xbba0afc45702bd 0x2ec16e802d01ae 0x35e50f80bb03f6 0xb7617581071525) (w 0x2674625843b14fd 0x20743c580fb13e6 0x232c45f827700a2 0xb7469e83f1000a)) (q (w 0xb32028c00518ea 0x57c02882c9020e 0xcc674405180a2 0x1402889351282) (w 0x1460e98be28067 0x2ec06b81fb0065 0x20d2019c23d013e 0x14e4645827905fa))))) (q (q (q (q (w 0x2854016410785d6 0x1fc2ca4107820e 0x7ec29c810702be 0x35c05d8033047a) (w 0x29840fe4033943e 0x2f8c656800708f6 0x404002840d1a92 0x4c6ab8cba81af)) (q (w 0x142068207195a 0x4e50a834301f6 0x20d4484817104e9 0x41e1ae859505fa) (w 0x2a4a06bcc5d01ad 0x138400280d7020e 0x186450a80130162 0x25340138a768027))) (q (q (w 0xbf432981cb106a 0x12241ae8595004f 0xdac645807f17aa 0x2d9a03fc0050026) (w 0xe6206bc07f000a 0x183412683690612 0x14142a7802709b2 0x1fc34e800516e2)) (q (w 0x35c009841706d6 0x65c30c807f1432 0x2ec01980130d3a 0x12d40a84013813e) (w 0x83a013c66906de 0x6a019c06b00de 0x1bc178401b818e 0x1be226891a80d7)))) (q (q (q (w 0x23fa03fc451008d 0x7fc176409f88a2 0x2ec01580130176 0xb7c121401385fa) (w 0x31e27a89188177 0xc8206bc00511fd 0x41e13185d50462 0x8120a8c4110031)) (q (w 0x140c180f9064a 0x117401640f985ae 0x22e400b88ca83a7 0x256c00b892483f7) (w 0x7fe25f800c83fb 0x81e4138017106d 0x83e49080171281 0x25a210dc3fd0435))) (q (q (w 0xa4a118c927002e 0x15c41fc866f020e 0x248a083c6a107ca 0x25c211ec94f002e) (w 0x295a126c92b002e 0x19142e381c7062e 0x5c48541c78ab2 0x5c400426391f2)) (q (w 0x21c48f42759026 0xebc2d58b9684ef 0x23e42b1892284f3 0x460088c888527) (w 0xb2645a845b116d 0x461fc84cb0021 0x63e00982fd031d 0x46350801103d5)))))))) (q (q (q (q (q (q (w 0x320f5c45d04c5 0x60c2fe838908d6 0x63c50642cd8d42 0xb5e22c802c831f) (w 0x63c2068d570325 0xbf405f8012831f 0x4e0098099031e 0x4a05fc45b04c5)) (q (w 0x197c028401385fa 0x30c11240518202 0x48c57282371636 0x30e07d84c91352) (w 0x320c7c3790785 0x320c9c4c3060e 0x1a842358389042e 0x89622a87fc842f))) (q (q (w 0x8de0c68401042d 0x6216ec4a7076d 0xbae275837907c6 0xbbe00982550129) (w 0x882178c4e10701 0x4c15042f38026 0x4c60db81308543 0xf5217ac62b0652)) (q (w 0xc4c3cf835f01ca 0x16ec6b542f98b76 0x8fc2ff42fd8626 0x33e00980ce860b) (w 0x4c0d880d903a1 0x142421b81dc83a3 0x151c2b78aed0ffa 0xc1e0098157081a)))) (q (q (q (w 0x129c256882114fd 0x15d418183070b46 0x772183c01305e6 0x4c2068157195a) (w 0x15d41da8303101e 0xc4c183801305e6 0xc2e2dd83ea860f 0xc1e0e883070181)) (q (w 0xedc49a8395165d 0x2bb42d18659094e 0x4c31783130c9e 0x241758ce0862f) (w 0x147420684eb0032 0x203a004c0130aea 0x24f41ca831f8606 0x4c1798009062e))) (q (q (w 0xc8e1de80ae862f 0x2bc0c4849b0b4d 0x15bc00685a3094e 0x248447c825b1542) (w 0xbcc1898317008e 0xc1c06c81d10d02 0x68415443078026 0x7144e381f5050a)) (q (w 0xc0417b805708da 0x1eac0b487110de6 0xc4c32788690cb2 0x349a18bc0130c5e) (w 0x32c24d813d190a 0x2ccc57685090a8e 0xc5c2b78aed0ba2 0x96c00683c50bca))))) (q (q (q (q (w 0x4c17980d91542 0xbdc52785ee8197 0x1c743c8833b160e 0x170c3d587a704de) (w 0x196418b84a7095e 0x1a9459b85a310d2 0xab4045862f0196 0x341e2864f0d02)) (q (w 0xb406c8aa104b6 0x4c18982f305e2 0x257c32884388197 0xb8427c8405094e) (w 0xc7c00981890936 0x255c1b681cb08e6 0xfe448383130c9e 0xc9e009825b001a))) (q (q (w 0x126c09e8c850481 0x4f618f80130a12 0xbcc19385d10ae2 0x2a8412d800d0196) (w 0x4c178802d01b2 0x255c2e8813c864f 0xbcc19385470ab6 0x364550825b001a)) (q (w 0x32c48382f1005a 0x126c274413d8026 0x4f4352831f0312 0x3417986810196) (w 0xb406c8aa104b6 0x744183801305e2 0xe5410b89308197 0xc0c009827511c2)))) (q (q (q (w 0x4c12d800d07f2 0x241668930827b 0x73413f81fd040e 0x7ac1078aa1027a) (w 0x19643d586f301b2 0xbcc31782630ade 0x2e62183c0130c92 0x5c35287ed031a)) (q (w 0xc0404b80b8864f 0x7c430d82890516 0x311400f83270212 0x1c7411881cd046a) (w 0x27cc3d586f30e22 0x18bc2b786590f3e 0x7c6126826f0c92 0x70c33683530481))) (q (q (w 0x9d40fc859f0936 0xbcc1818069061a 0x142413782630ade 0x364550800d0bb2) (w 0x4c004893104b6 0x1f7c08e83228463 0x2449883470462 0x2a8400681f103fa)) (q (w 0x9340f5820f04b6 0x1e9c3798791060e 0x98c2b786590f56 0x1924179862f01b2) (w 0x74422980098026 0x9fc3ed411d8196 0x41c11b882315da 0x7c6179862f059a)))))) (q (q (q (q (q (w 0x48407b83610a45 0x68403188230306 0x8d462282811486 0x9bc06c85250396) (w 0x1eac3798711120a 0xbcc3178b370cb2 0x12a07bc0130c92 0x8c6156808b0602)) (q (w 0x90431581df0261 0x3424d82e10a02 0x142412d80d91542 0x8c44118b330026) (w 0x241432c80f711fe 0x242c48081f1166e 0x10bc32482f30c5e 0x47401684550012))) (q (q (w 0x2606581d10012 0x15d426783b50885 0x4c023840d0092 0xcb41de831e81ef) (w 0x4c12d84070fd2 0x10e468982da823b 0xc041b4827d0dfa 0x17644b685450ada)) (q (w 0x7144ab8509020e 0x187414481c30396 0x1d2c3c887fb1486 0x47438a871b1312) (w 0x195421782ad0116 0x25d45a4831101da 0x2a8412d87d9078a 0xbcc4b089070702)))) (q (q (q (w 0x1bda083c01301b2 0x265417a411d9312 0x4c06c849b05c2 0x96c55087d9063e) (w 0x3dc08388330702 0x3640e8800912ea 0x2600980cb05e6 0xabc15981c50749)) (q (w 0x3de18985508197 0x33bc17b84631935 0x5f445a41078cd2 0x14459541318026) (w 0x4c40e982f3072a 0x4c0ac40518026 0x5f2028c0510263 0x2402841598026))) (q (q (w 0x746527835680a3 0x56402880091a09 0x240be88c680a3 0x16d2004c01300a2) (w 0x5f600980518d4e 0x2a12032c01300c9 0x1144590825510c2 0x37c04f80130396)) (q (w 0x1c4413d80050282 0x27e0098a870f92 0x27e04f84511661 0x198a0a0c2430cf9) (w 0x106c06c825505ca 0x2600482f30026 0x10600c80710081 0x156432c82dd0b45))))) (q (q (q (q (w 0x2e2c1db41df8626 0x7c618985590396 0x25e2118c17701b9 0x155418542418012) (w 0x14bc35c852a84f7 0xac411a861b003e 0x39c4c489f30dda 0x279438a871901d6)) (q (w 0x5c41888b7717ce 0x15540e5865304de 0x904308891a81cf 0x112c02340eb8012) (w 0x19603280ea8483 0x61c61d85f10031 0xa6213ec01301a2 0xaaa032c00900ca))) (q (q (w 0xbf414142818572 0x23dc32b800907ae 0xa0c07542998012 0x1c541c6811c8563) (w 0x194c1888b7713ca 0x18ac1d3411d8396 0x243408e88251336 0x154c004891f08a2)) (q (w 0xa6447b82b104de 0x195c00483d7140a 0x4c075806505e6 0x1f740dd8824823b) (w 0x5d40bb81711386 0x3ac0048a05023a 0x47600980650bca 0x5d600980090501)))) (q (q (q (w 0x1794270868100a1 0x7240fc40518026 0x1c54374833b046a 0x208c5e780fb061e) (w 0x240447f80e70396 0x4c13785e518ea 0x195c485844b008e 0x143422b830100a2)) (q (w 0x22c17982b1000a 0x14608e806501d6 0x1384245805d0199 0x2c6c03a40cd8026) (w 0x266c0938ae50066 0x33435380fb09b2 0x1794270866107da 0x904009825502d6))) (q (w 0x19407586570562 0x2450c811d00a2 0x5a40ef890c8067 0x88457785590cb2) (w 0x2413b865304a2 0x518026 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,140204444491828),(2,2040039),(4,1876181),(5,127008962437172),(6,14631420108),(8,9408924972660920459489),(9,53),(10,131949516423253),(11,17114521721),(12,9798992004),(13,14295408774),(14,10920940888539839766533),(16,299617157098853695484477120517),(18,118210050629779),(19,38388006967746293205229647),(21,16711950460),(22,1835104),(23,140203840405625),(24,118211795296389),(25,15369420897),(26,4685981958111746252841),(28,38387453520386983515840553),(29,136353804877908),(30,17114595424),(31,828750302299594792),(32,574473698252265853157788139560),(34,3300910481552998296393927656567620767825862692),(35,14362280022),(36,118211795853364),(37,2311097571438685333137634575239077600473483175432129159199),(39,4868335443788174236634706569470088),(40,8449315917427838189623),(41,9187446923794593243177),(42,1049439877441421352),(43,33854018585804027250221100),(44,15436669071),(46,9187446908948635852852),(47,574473698805677192465142054952),(48,933445177628166996513150918678),(53,1116972981668618360),(54,9195020328),(55,1117009263874203721),(56,9195003944),(57,9731907624),(58,648593671881523241),(59,314474553079768621790184005663),(61,52291945368091361784529041),(63,117655798030409),(64,1013431975707648145),(65,708140088780875086135868735505),(66,9445746396615620681873),(67,17114497145),(69,1491011),(70,1040449723703918632),(71,70126220951342273057243279),(73,370272078236985594391291418254612587675654),(74,118211795681332),(75,108203214796074095909134377),(76,14228095097),(78,8302030241950000717958),(79,616558519550049853911117258793),(80,69520577152638178315796614),(82,77077913367027761674879133),(84,1013411081295634472),(85,9150598493086072537208),(86,67),(87,117658214178902),(88,16712081448),(89,299617157098853710878579433489),(90,1080987620459790493),(91,9408875429215654789326),(92,3300654586387551407578436753094382396029157380),(93,1121520016568852520),(95,69277353427029),(96,14362091606),(97,8302003208254991360157),(98,10000425012),(99,131955623329879),(100,72543998614412161549475892),(101,8194861038366854454673730475204630),(103,125908443381800),(104,10537312308),(105,101163995660328),(106,10000310324),(107,16710942792),(108,14295408692),(109,8117369121137342062644),(110,31434764813860839572635665),(111,117108525670452),(112,117107988668468),(113,1121520016569073788),(116,1396163717401862163),(119,282116494062754068381933173276087810645080288526671902),(120,6789122482486803333160),(121,12282159236),(123,4686036011203685048375),(124,9187528011127874535583),(126,80274080735364),(129,1040453574142976132),(130,100613703237684),(131,63477127484277454508572067147339341856),(132,96722367567862339989856304),(133,968374534258720808),(134,12349235252),(136,77380107905922524633079953),(137,314471832996706020120186093616),(138,959349742952816692),(140,882795697455374469),(141,4686036006804967432262),(143,12281348129),(150,123708816728197),(151,954829098546110537),(152,125908443381814),(153,109413689106484),(155,314474553079813667132507963450),(156,123315119551120690450546719),(157,1693419987324936247),(158,4888617851880557726878349862289424),(160,8855450582407080550512),(161,2576175538829464527169595507990557),(162,314468205850073573737623715848),(163,1031425481684066356),(168,1026937822962040964),(170,14228693133),(171,120960709206068),(172,1745079),(173,81918448533532),(174,37480611379034499618013212),(175,1121512861957955638),(176,124826276857169123924754470),(177,314473646385435442613838282814),(178,11953868503918762827785),(179,69521425950588288814538902),(185,86321730297989),(186,127558718259364),(188,309517049897546908324474372112),(189,1013411081765322804),(190,139654688800992),(192,1148554809546825911),(194,38388006967746293205286953),(199,127008023109791),(200,421971238626584755520611895132466763333638),(201,64382900673700733979361425),(202,13872514559911377379369),(203,17181909175),(204,631424986422679044703336316969),(205,118210252169268),(206,544994935452770372),(207,4686017990757190131753),(209,100066162368575),(210,1144051210657726504),(211,107598678045244540498288645),(212,10773132750418941878276),(213,1396214299298816038),(214,95118829191208),(215,90718635196456),(216,125905154768936),(217,1148550411231920343),(218,123155772317792),(219,1031422182813761588),(220,125905155432500),(222,309519165702320281748706156561),(223,1026915284114505769),(224,139649050722388),(227,115465624213977542265528361),(230,89464975227459294124646417),(231,4686036006804966858769),(232,500916415587225361473194432826106771259433),(233,15033376841),(234,100616522227752),(235,21104030014093996422269803700605632556),(236,9150553417502145052712),(237,1148541614467506228),(238,121510330744989),(239,4361032539338484134250017441898537),(240,9445818456959444746447),(241,819750800901324841),(242,38387896309803694757904416),(243,1035923583015108649),(244,1035927981061619753),(245,69277353517142),(246,12483674284),(247,62642445476903897112291241387849605186),(248,933471774069999008747316764713),(251,123709488275613),(253,819724409534857270),(254,1035897191648772182),(255,1013432526134952140),(256,107598235323386772274356229),(257,7727890247903576009709022910128169),(258,576949578330841125005674414230),(259,711638018477965342),(260,1553800149451784236),(261,7181353014),(262,1720444884563640379),(263,1008875593884500054),(264,72543186926155968013262889),(265,8560118003803140194344),(266,8560118009300698333224),(267,9408924968811421630624),(268,16711950408),(269,132506252427473),(270,80273543839784),(271,4685968447862754172966),(272,1015860),(273,933445177628180507861923258416),(274,85770027851804),(275,2576175541247758991868556340953154),(276,136904298946775),(277,8301958159064376705157),(278,7342632904285098229892),(279,1657386792662138925),(280,31435650307127518605656081),(283,1148550411231862929),(285,8892375605650314879142),(286,1026889992394014806),(287,132503634845841),(289,123709353820317),(290,1153061707843297487),(291,1022575349041176426090508771347),(292,101167351881780),(293,132503634845736),(294,1080933187922559062),(295,6287839163020111044943508718927876),(296,125904617898024),(297,328071750930453038590442319797388584206377),(298,16711622708),(299,968361340992364677),(300,140202833797267),(301,123709756710964),(305,69277353427016),(306,13134644792563942072388),(307,125906362728488),(308,13134568225872584286281),(309,963886880704634934),(312,1603406819253616707),(314,702630819223224348),(315,116556689252436),(316,7708197100479039342841568797958221),(317,4686022496006084943913),(318,101165607043217),(319,36574286156372233718849553),(321,16711983144),(323,116558702321737),(326,12282388532),(327,12550823988),(328,12013690932),(329,1026938370905677910),(330,100063678996534),(331,1085494519158907076),(333,63473212974265539158703144723340951583),(334,1080990919061856388),(335,101716839407668),(336,124259512541371),(337,1013411081161416840),(338,101167016345652),(339,828760198978109492),(340,97867541938228),(341,101166076821556),(343,1396149973036613654),(346,14647012062339440762884),(347,136354475212885),(349,116558702551124),(350,631419243914310373676915335316),(351,1085494519158989007),(352,21103786612797840941451959653362057278),(354,1035944469373657161),(356,116560447348790),(357,72846340952475784269037701),(358,1148550411231862943),(359,12416639028),(360,136901614297140),(361,12416639016),(362,9150598491985956544632),(363,15033376853),(364,12415565864),(367,16711622696),(371,117110270623796),(373,1040449725517127812),(374,16711860310),(375,16711868629),(376,16643792983),(377,124),(380,113949191170649776886439991),(381,116558702551161),(383,123159530381396),(386,72846562344937562891042961),(394,127243279797535159286792200),(395,24593294097562191370791777879592460329),(397,287234733911821991750637264932),(398,1144031967324389497),(399,136349911851128),(400,140200551833772),(402,1121496924476006559),(407,139650796011678),(408,1144038564260364443),(409,140204444491960),(411,1117010361104113737),(414,1117020816129425449),(416,1121528813736173752),(418,224307217989731),(420,8486502191232848289833),(422,15436906723),(426,4649875533854591027643909413584288548213080108),(427,13577312604388730732585),(428,11953868503918762827780),(429,80273543823400),(433,125358554316997),(435,125358017388676),(441,990904628500660369),(443,446504633550722663928413208842008329781254),(445,38387859407305048609513489),(446,131956831363177),(447,9408970008107035582668),(448,16644833367),(456,101166076813364),(457,1026906485068472348),(463,118209782341684),(464,104465886863412),(465,8053940326),(467,101167016157268),(468,37783433336941040001228877),(471,14020088513050675093573),(473,107598678058756989990314020),(474,1117010915222388856),(480,74960116151608251987828777),(484,12282134580),(485,38387896246749454301323311),(491,116556286443604),(492,120956816334981),(496,116560514449492),(497,14430027923),(501,38387896273771601955577897),(502,16711868563),(505,100063679094838),(515,1441185968370737169),(517,102815344263220),(519,120410818715796),(521,38388007003782237519675484),(524,224858517356590),(528,33854018585813373099032620),(529,139654151798910),(530,14094132197271106142239),(542,140203169374423),(543,140204444622900),(566,33854018585804027250196524),(567,1720444884832075831),(570,314474552489432272435614580767),(572,4464634542225271103526),(574,118207835955252),(575,125906363392052),(577,1117019159009239113),(579,2535563671855448907461402672087084),(584,117112082342021),(592,38388007003775639509983263),(593,1085494519158644788),(596,8412674679794732081300),(597,116558836736030),(605,132506789388328),(606,128108608659496),(617,1080992019110461481),(619,282116494062754068381933173276087699946601447759880222),(621,136905372737576),(627,123709756727443),(629,127008023134343),(631,138001058529332),(641,101167352021044),(643,1121500773101920308),(650,107599010140684363212816420),(651,116558702518300),(652,596759038729724023150413791284),(654,118211795779636),(664,37783101291044111924101137),(669,14020097521898996146268),(673,968361341596360756),(680,4686036011203685048382),(699,68916889244808475250499636),(706,1153045214564933789),(708,1013411081765437588),(711,125358620958772),(716,1657391190910001193),(721,4686036011203080994878),(724,136905372770529),(730,17181909044),(740,126451958202453),(745,8302025743298712567953),(753,968375085693034548),(755,88517128732700),(765,13245334270803194994789),(768,16711123040),(769,100061397295158),(772,101167351889972),(774,140202162569375),(776,136347495702613),(778,3416421),(783,1144032512986611838),(790,125354795573348),(815,123709756727446),(830,131951865340016),(833,933445177517486532621052477519),(838,117110337847348),(840,1153045214564819104),(842,131955757547605),(855,1769950938648330244),(856,1787965337157812228),(857,7748791630851748451635522859499567),(858,1751958533056086060),(861,8322211925),(868,3318031),(870,3547409),(873,16712007732),(875,3383583),(876,38388007003775089754226729),(877,4259615217133325877717608864581077478777798686),(882,139647976980564),(883,3252519),(885,139648446742653),(887,571997215223580456966214533268),(889,3547433),(892,1783483730447679532),(894,1819512527466643500),(896,126035018231867610875183154),(899,67103315980366511281963060),(904,3547447),(905,136905372737720),(910,3547457),(911,136905372737588),(912,139650191532151),(914,131956697145449),(921,3514697),(923,3318105),(925,117659958976631),(931,3416405),(956,31133566412661804285370376),(958,3449191),(968,3481969),(971,124826092412252981700476978),(978,1153045214430208095),(983,38388006967746293204910118),(985,3416445),(986,38387859407305048609521695),(999,125352446599209),(1021,1396163716932059167),(1029,1085497268072390820),(1059,115466288296764196480933943),(1060,108314244595845),(1063,8560320698774942154901),(1072,88512699531280),(1073,13577366650332836864017),(1075,9408924972660719100111),(1076,4686036011203483729982),(1084,125358553636981),(1121,9445881521098123239623),(1127,1144039658134085701),(1129,139650191056927),(1136,123705862881296),(1137,8855464076159304409142),(1138,1026907584580100126),(1140,125352446664809),(1144,1026920778719633462),(1145,14363033724),(1146,1026937271394050132),(1193,136345281011784),(1203,136347495620693),(1205,16643711061),(1212,14228070497),(1213,123159665344633),(1215,14093884498194169839678),(1218,1148536116574019782),(1220,3383607),(1223,1153061708313116883),(1229,140202162667679),(1230,3383679),(1233,2535603292889062655211326757535792),(1247,102763159193687218027266068),(1250,212945636062480596847296561156),(1251,1396185707164614694),(1252,139654150996065),(1254,2576175540341064627155385100779568),(1266,31434358922440823179313160),(1267,210560637861920),(1269,3449209),(1271,8855464092651978825812),(1272,123709488152735),(1273,3383655),(1281,38388006967746290587664416),(1282,1121512867863625780),(1288,14227873879),(1296,6004167716078464845957481334382630),(1311,8855464076159572877366),(1331,1126024165952250003),(1340,1720444885033213983),(1343,122060220833942),(1344,936835043887792261),(1349,2287643989510319243286),(1355,118211795779732),(1356,16712007863),(1359,15033098325),(1368,139650795937950),(1371,3121509),(1380,123709354033309),(1381,1013431426018943123),(1392,9445746396066401747101),(1394,101165808402565),(1398,126451958226985),(1400,8855473099851636269140),(1401,1044962122310688903),(1407,1148541614467629206),(1411,1153045214563803169),(1416,131951059410985),(1417,9482639885311252005000),(1427,14093884498194169970750),(1428,10604478494),(1429,100066028134454),(1430,12215091254),(1431,15436316774),(1433,1278024),(1434,4686035992507624718367),(1438,124825944802264998271033414),(1441,15301812341),(1442,2576128491667288936085707345477676),(1450,9187559513781452013664),(1455,108203546837467422882717769),(1457,1117018059497611305),(1460,9150589481488032718968),(1467,1441205210763886623),(1476,13134604256868827963428),(1484,9445746393866841620625),(1485,108312969494662),(1497,122060220833990),(1501,1026937827122905220),(1505,999917325514866823),(1515,9150666049822886010953),(1516,111225787599528250737033264),(1519,108202698242201285109932073),(1523,31132127499066211769253910),(1535,7674638256168252850309),(1549,14363033721),(1558,14093884491596093440062),(1559,101165002055689),(1562,314474552821487180410968883246),(1565,101165808386183),(1572,14093884498192559169598),(1579,38388006967746293205024816),(1587,1396180210076278806),(1590,4503234731599910820776388678795406),(1593,8892344075504718553248),(1594,131956831232041),(1595,122060220711095),(1596,4464643552723396763715),(1599,123709488226439),(1602,1071984270166999175),(1605,140202162692255),(1612,13577312605488242302993),(1613,1720444885033271351),(1616,1148544913002610895),(1620,122060220711091),(1622,118211594543254),(1624,990878239617548321),(1628,8892344050210917433480),(1641,126459139006569),(1643,15033376855),(1649,38387859407305048609513501),(1655,1441221702901375008),(1657,139646433435735),(1661,113945944440104512735600681),(1666,100063679012918),(1668,1693419988264484965),(1669,1013431976714698897),(1671,1860056470931300383),(1672,125352446558295),(1676,70126220951312032729301127),(1682,8227819882754733834302),(1687,116554742816852),(1689,123159530102868),(1708,139646433157205),(1716,120410952949910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2750126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144032c2bb0441 0xd02028c0130012 0x3360098009140a 0x4c004825100c9) (w 0x39e00488f680cb 0x1bcc0e281551441 0x1eac02b846d029a 0x19641e882f70602)) (q (w 0x39c2b788690b46 0x9dc18980870e42 0x246448985710a12 0xcc48781890c5e) (w 0x15e00980d10012 0x125400682bf1835 0xcc4878057093a 0xaec00489191226))) (q (q (w 0x246c028806505e6 0x2448c890f019a 0x4c15340518066 0x19600982a480af) (w 0xaaa066c0130551 0x4c06f40eb8026 0x31600980c481bf 0x38206ac01301a9)) (q (w 0x4c14840e18026 0x55600981a8823b 0xa7a0b4c0130519 0x4c14741a98026) (w 0x6e600981b88377 0x1b4a0e4c0130a05 0x4c28e42218026 0x9060098542846b)))) (q (q (q (w 0x15da128c01309dd 0x4c2c742818026 0x576009815c851b 0x11f2147c0130a0d) (w 0x4c2da42918026 0x55e00981568533 0x11fa14fc0130bc5 0x4c30442a58026)) (q (w 0xaa600983a0854f 0x56a155c0130d19 0x4c005415b8026 0xac600985188017) (w 0xb9a099c0130265 0x4c08a42b38026 0xae600984a2822b 0x17212dc01304b5))) (q (q (w 0x4c167405d8026 0xb4600982d0859f 0x952001c0130005 0x4c06842558026) (w 0x36600980d881a3 0x1c1a16dc0130815 0x4c38f42dd8026 0xb9600983c885c3)) (q (w 0xb620d8c0130361 0x4c08642d98026 0x6be00981ae821b 0x6b208fc013023d) (w 0x4c21f41ad8026 0xbd6009839e85cf 0x15217ec0130721 0x4c13340558026))))) (q (q (q (q (w 0x34e00980d284cf 0x4120bdc01302f5 0x4c12441058026 0x42e009810a8493) (w 0x3220a3c013028d 0x4c0db40c98026 0x36e00980da836f 0x12204ac0130129)) (q (w 0x4c0ed40498026 0x236009808c83b7 0x5d2009c0130335 0x544b6419b85b2) (w 0x15640f88658802b 0x11120f8c6530c66 0x17c004884f0c4e 0x104036821300b6))) (q (q (w 0x16e0d882d905fa 0x136c02d896b019d 0x92c0dd8057005a 0xbf4020806d042a) (w 0x6c4292803305b2 0xb2020c0510976 0x5cc07e405b8066 0x2fa02fc0d10242)) (q (w 0x372036c42f03e2 0x8fc05340dd82de 0xed40dc807905b6 0x1e6068806b00be) (w 0x26c0448acb0299 0x4840f6823f04ba 0x3d40f481b7026a 0x1e4007811d0522)))) (q (q (q (w 0xcbc06e87e90802 0xc4c3408907029e 0x3e068818905c2 0x1ba406689890355) (w 0x1fa40dc826d03f2 0x17c5e1806300ea 0x3ec26482410242 0x624068800f1066)) (q (w 0xfac2dc831f05c2 0x156c0e585250cd2 0x3e170806d120e 0x3c4ba80a5063d) (w 0x149400482e100da 0xebc00e89be801f 0x121c37c829b0d62 0x1874144804d01de))) (q (q (w 0x271c1578301048e 0x1d1c3d9899d0a4e 0x171c2e287110de6 0x1eac3d0879f19f6) (w 0x19643348313033e 0x156423c844f063a 0x72c31c8653010e 0x11c2d48966803b)) (q (w 0x24045801d009b 0xbcc020805b001e 0xa0c00a400f80a2 0x25c2020c00f00a2) (w 0x24043801d03e2 0x20c40b789e4803b 0x30c0318b110fce 0x19f40c4817b04fa)))))) (q (q (q (q (q (w 0xc4c49d83ed18ea 0x1a54019825516aa 0x1040e5801d12da 0x22c29282f3001e) (w 0x12ec0cd400f80a2 0xc04210401d8362 0x1062d1886905ee 0xefc28b815b1961)) (q (w 0xc0c0f282970776 0xa842b781f3001a 0x8ec2dc81ed10d2 0x19a400481c30a7e) (w 0x15c415c85090626 0x8e40f1406d857e 0x16e429f8c850082 0x139c006407590d2))) (q (q (w 0x2ffc579807d0032 0x10040c48cb90146 0x132412b810280f3 0x9b43ed8079011e) (w 0x3203ec0d104be 0x16e432f82b10b5e 0x1c8454581e501ca 0xafc1898009010e)) (q (w 0xa5c1dd83728113 0x1e411f82a1001a 0x23c411816f0fb6 0x34415f85710a12) (w 0x40c0dc82ca8137 0x15c407d84c91ad2 0x26c04440a3857e 0xafc2b8850900fa)))) (q (q (q (w 0x1d42b78b330146 0x1724284857100da 0x7439086690626 0x16c1798009010e) (w 0x17a036c051001e 0x2a0411f861f004a 0x1fb4470840100f2 0x15bc181827f04ea)) (q (w 0x28c1318207011e 0x7f42848571057e 0xbcc31c801d00da 0x113c0048087001e) (w 0x1d200ec05b00a2 0x15c418988f90ade 0x33c492831d0a12 0x24043844f003a))) (q (q (w 0x76028800f05e6 0x9600c83b51a31 0x2ac57085f709f1 0x6e4096880b0596) (w 0xafc16a81890ae2 0x1054198406d8b52 0x1b4012811d0522 0xc0c407818901a2)) (q (w 0x255c28485710022 0x144179804d0b52 0x4600e805b001e 0x6c416c84bd02e9) (w 0xdcc0ff829c803b 0x962e980d107b2 0x52026c2b5049d 0x3c0088955000a))))) (q (q (q (q (w 0x6e4066400f80a2 0x231c00482c88023 0x22ec46285a9002b 0x1f72007c00f0066) (w 0x319c64c80e50152 0x1f243e287110f22 0x23dc17c8659108e 0x1794489837d15e2)) (q (w 0x3c16c805b0c9e 0x24141891b0626 0xbe432c4051803a 0x193c00785e506fa) (w 0x1442e480510c66 0x3fc0a3801880a3 0x14a41b484471952 0x30b434284a70c26))) (q (q (w 0x1b64f9899d0b76 0x3264407827d0fd1 0x120c036878b0606 0x255c48383130b76) (w 0x193c16c828305fa 0xbcc00780510362 0x864483401d803a 0x1b6300897280a3)) (q (w 0x23fc0ad80110539 0x46253800f0bca 0x4033802106ed 0xa1414580110172) (w 0xd5c09b84690f2e 0x1064583872b068a 0xc0419d830305ee 0x1c7437987330f22)))) (q (q (q (w 0x88c2c885c3094e 0x1eac3cf87a90f4e 0x18bc43486a50b46 0x143432b856b032a) (w 0x193c34085e50116 0x9bc189805b085e 0xbcc334801d04f6 0x9ec47f4011801e)) (q (w 0x7400782f30cd2 0x8400289068043 0x30ec06440218022 0x179406882550312) (w 0x9ec4ab8303100e 0x3c1798669003a 0x30a033c05b0022 0x268a03ac17f04aa))) (q (q (w 0x13ec09b83e9090a 0x326c25384b309fe 0xc4c334864f164e 0x2e6416a811080f3) (w 0xbdc03c407d8312 0x1fa42038715133a 0x18e4189818900fa 0x179434086a50ada)) (q (w 0x1f61378303101e 0x63c27d8bc30139 0x5fc26480d113e2 0x203c03ec07d1066) (w 0x8403380050d4a 0x9ec00883d70606 0x1a042f2808b0012 0xbcc334805b003a))))))) (q (q (q (q (q (q (w 0x113c0674011801e 0x16c028801101ce 0x39c22788f8803b 0x35c48340218022) (w 0x74479866904f6 0x3c00480110042 0x440048c1a803b 0x24067802180de)) (q (w 0x19e141801d0022 0x4400483371219 0x740048021003a 0x2400888f28043) (w 0x195c13d83d680df 0x7422682ec8113 0x8433480890022 0x1bc004800f00ce))) (q (q (w 0x7613b891a8023 0x241a010c20f1279 0x24c2033c01104c6 0x72037c92d010e) (w 0x19c004801112a6 0x4400e845b0113 0x764091408f8012 0xb64068818902f6)) (q (w 0x16602c8c6c8137 0x26c04ec31f05e5 0x24b401980a38042 0x222047c011011e) (w 0x740478089889a 0x23e14180110012 0x72012c18d0049 0x2400880a588b6)))) (q (q (q (w 0x1ec10840a780ce 0x1ac02f8a81009e 0x37400687e907f6 0x3440a783110456) (w 0x18ac066404f8312 0x6e402788331336 0x3440c48bc30032 0x10f40e58259098e)) (q (w 0xb42f2809d0a4a 0x23c007856d0066 0x100a027c01112ea 0x66405a84f9004a) (w 0x131c14e800706fe 0x131c14e812d0312 0x13c4ab82f3063e 0x179403380a712ea))) (q (q (w 0xcc008802d001e 0x24008806f011e 0x24008801d0112 0x1fb418880dc800f) (w 0x72c03a805d106e 0x1bac002895b0aaa 0x3c01982190c02 0x1c02d808f0022)) (q (w 0x13e003805b0006 0x440048d59123d 0x13c0038657008e 0x13e22680508023) (w 0xcc01680030021 0xa544634007800e 0x1c00488b70506 0x8bc0e3815c8023))))) (q (q (q (q (w 0x9bc18c8ce30aa2 0x16ec10685bb0ad6 0x2d43528b9880b7 0x1e4402d88bf004a) (w 0x1fdc3ea89f3133a 0xdec3cf87a702d6 0x18cc32c87b519c6 0x22ec46088c70e42)) (q (w 0x9646585e504de 0x73c596805d0fa9 0x9400288bf1192 0x1c00a40259196) (w 0x1d402c8166802b 0x54002822907da 0x13244f880fb0306 0x2445b8025103a))) (q (q (w 0x22d42b680331176 0x46008800f000e 0x440178003118d 0x22ec00785e50012) (w 0x22e2007c033000e 0x2400788b70c06 0x3e1338007800e 0x246a008c0091239)) (q (w 0x414008401585fe 0x2404c4011800e 0x8b463b402592e6 0x1c0b482a5059e) (w 0x3c0058aec805f 0x34940174033800e 0xb3c00982490612 0x9d2019c033000e)))) (q (q (q (w 0xa9c06880598606 0x1c2178033059e 0x34418f4033804a 0xcc01282cf054e) (w 0x15f44824025800e 0x1c0168a9908ae 0x812019c0250022 0x3cc17a802f09da)) (q (w 0x1c0058169054a 0x14c005c6611532 0xcc00382d1001e 0x6040be402f804a) (w 0x1c012802f0bca 0x9416880530016 0xf82005c007001e 0x4c4004844b12f6))) (q (q (w 0x2c0168007055a 0x4c2007c657009e 0x1e00382ad0016 0x113422580510059) (w 0x2401d4025889e 0x3c00380250016 0x2eea003c0070022 0x1c06c840d01a6)) (q (w 0x190c32788c68013 0x2584104845e8017 0x1f2438e8cef0db2 0x12b44bf830105ee) (w 0x2c340817111a6 0x20cc31b81de801f 0x1c005882b103a 0x14141c58bde8023)))))) (q (q (q (q (q (w 0x231c4a5877d08ea 0x25fc36c855b0f86 0x5c446984ad001e 0x1c00586810022) (w 0x159425684a0801f 0x250c45f8957105a 0x522007c007001e 0xdc08b82db027e)) (q (w 0xde465683e31736 0xbcc00784eb05d6 0x364206840f03ba 0x55c24282d9046a) (w 0x2ccc22e880e801f 0x25400782f30606 0x3e00a802d0182 0x2cc01888610781))) (q (q (w 0x12407d87cf06ce 0x2d0c18182d9046a 0xc4c0a7800b05e6 0x21245dd4011800e) (w 0x103406c823501f6 0xfcc0088015800e 0x2da453f401192f2 0x4448d804901f6)) (q (w 0x3e016800f0182 0x15a008c15912f1 0x246a012c0e1035e 0xb4007801102b2) (w 0x2616c8008801f 0xcec489826f0119 0x1eac3cf871d02c2 0x17944f789111a12)))) (q (q (q (w 0x4c1848643023e 0xb3c08082c70386 0x3a008c00702d2 0x1844007402f85ae) (w 0x7b2007c02f127a 0xa4407582e9035a 0xbe0698019018a 0x6a018c0b1001d)) (q (w 0x692019c2c703aa 0xc600786810062 0xba01dc0d30031 0xbe085801305ea) (w 0x3a027c255001d 0x30bc0a2405385de 0x22d202bc31317ce 0x9b40bb8057054e))) (q (q (w 0x153c068827d0fb6 0xfb4599800711fa 0xc400288ff04aa 0x115c3ee4057801e) (w 0x9f42a381cb0462 0xb14189822107da 0x3c018815f000a 0xa1c0298057009e)) (q (w 0xc6016805300ae 0x14027c4d30441 0x16ec0e5821e80a7 0x195c018804680af) (w 0xc61c0800f801e 0x5f202dc2a70fed 0x17601886810162 0xe9a033ca11001d))))) (q (q (q (q (w 0x95404f88b502d2 0x174007841b08a2 0x3e03382f30062 0xb2018c62b1775) (w 0xcc153400f801e 0x1c4a6403382d2 0x1c0fb862c80bb 0x19c22d891080cf)) (q (w 0xb844a5805d11fa 0x1c00789231292 0x36412d86ee80cf 0x872035c007081a) (w 0x1d60bd829f1876 0x18b203dc0f10245 0x1c00782d90486 0xc5c25a85a28113))) (q (q (w 0x22406c83130f9e 0x174033844f1222 0x41445e408f800e 0x19c227805d011e) (w 0xb84007405d800e 0x1c4a4805d1296 0x152c318827880bb 0x168c20c813880cf)) (q (w 0x1fba047c8690b22 0x19204cc82703ee 0x5204fc0df05b2 0xa1404f880105b2) (w 0x1b6c04c84690e02 0x2674033808f0606 0x1e7c2c886150f66 0x196443485a30f42)))) (q (q (q (w 0x1384282854b0796 0x18c432180ad001e 0x90a00ac6690626 0x1ac400409985b2) (w 0x54181809f900e 0x3c02e82f30132 0x271c04784d6802b 0x2b40e583cb00ce)) (q (w 0x168c43483d10b22 0x18543d587110626 0x19643d087b30602 0x19a432186310aca) (w 0xa14066406780ba 0x27c4e381a101be 0xce418181c503ea 0xc0403381070082))) (q (q (w 0x1c7438886f3133a 0x159432c87ab0f3e 0x3c18982f3002a 0x5602e86310c86) (w 0x2caa033c00711e1 0x564047c8b903ee 0x56007801505e6 0x27e0938ae506b5)) (q (w 0xb640c180fb053e 0x2f0c14f821c814f 0xb64068818902f6 0x168c25382fb0153) (w 0x1d2058c00f0626 0xc0c0ad83930312 0xb6402e80b10ac6 0xb9203ac007001e)))))))) (q (q (q (q (q (q (q (w 0x2a43fb8c770266 0xc6418185a3094e 0x3c05384ab001e 0x19c0468cd28163) (w 0x5403a80b1000e 0x19e00a8c1b05e6 0x271c00f80431389 0x7140a981f903ea)) (q (w 0x104083806104c2 0x2b418981df1936 0x1eac37987110e3a 0x1e7c4ce82f30602) (w 0x17431885650cb2 0x14941a4401f8c86 0xc242d18041094e 0x33bc00982f5058e))) (q (q (w 0x5a408f8101059e 0x159432c87ab0e3a 0xb24321805d0c62 0x19c1798015003e) (w 0x111a00ac0151836 0x14200fc2dd021e 0x26c18f40418ace 0x5ec33e4043801e)) (q (w 0x10c389822100aa 0x186179800f05b2 0x3c033c1f7063d 0xdcc0558d0a80eb) (w 0x23606882e10802 0x71423686d70105 0x3740f28715028a 0x1fa4136840700d2)))) (q (q (q (w 0x193c0a5812b011a 0x62406882e10626 0x2adc1344083801e 0x279a058c6370cfe) (w 0x16ac2ff829b04be 0xcf42dc80b10b3e 0xc0418985250072 0x94a059c0070cd2)) (q (w 0x255c05cc5d106f2 0x2ac1fc8c7f0166 0x20c242849d05aa 0x19a418082ad05ee) (w 0xc0c407890700ba 0x3c17080751236 0x236046800e8107 0x1c4430a82010099))) (q (q (w 0x16ac14d87c90f82 0x14141e580b10df2 0xc12026c64f0cd2 0x1342dc859f05c6) (w 0x255c19e80390162 0xc040558c7f0172 0x234242849d05aa 0x5bc3f48401120e)) (q (w 0xab4334805d0106 0xc0c40789610626 0x3c17080751236 0x31cc0064039800e) (w 0x1de44ab818f05aa 0x17c03187e904da 0x34432f82410242 0x3ec0c184c905c2))))) (q (q (q (q (w 0x20cc18f89f106d2 0x2b417080410072 0x18402e82f3001e 0x106029896c8073) (w 0xe600380610072 0xc7c026c0d10b11 0x3c4638101059e 0x14170804e80c7)) (q (w 0xbcc030803900c6 0x540238007001e 0x3645898156802b 0x10bc1218c1a8073) (w 0x13e00a82d9001e 0x19643cf8d0f1651 0x54326805d0c62 0x1d6212881c80c3))) (q (q (w 0x5644128a7911e5 0x113c217806100ea 0x18c432c879f133a 0x18600a864d00ba) (w 0x1ee0c180d900f5 0x10bc02780611836 0x13e00a82d9001e 0x20e003824311e9)) (q (w 0xe9a046c00711c9 0x1f2438887fb050a 0x113c179808d14f2 0xbcc181805a811b) (w 0x3c227808301b2 0x1c227808d11ea 0x16c03d88f480b7 0x13c003800f089e)))) (q (q (q (w 0xbca027c01505b2 0x90c04e405b8606 0x52041c2d9001e 0x13c041891b12d6) (w 0x19406f880e809f 0xc2415440838606 0x326c25a8316811b 0x159432c879f133a)) (q (w 0x54326805d0c62 0xb3c00a80d91a0a 0x182055c04f05e6 0x542030c00f0486) (w 0x4a461d8123022a 0x18400380d90306 0x13c2b2800f0156 0x542178c1b00ba))) (q (q (w 0x33411981be80c3 0x1c06f814d01b6 0x1cdc0d384608157 0x1fec12780cb0c36) (w 0x1f243b787110602 0x138453c8d0f01da 0x18dc00a864d001e 0x2aa02ec31300ba)) (q (w 0x2c656480ab8c56 0xc7c00781830936 0x258420d805d1066 0x13e030804f05e6) (w 0x13c02ec96b1235 0x13e0308015118e 0x20e16781690105 0x54179804f00ba)))))) (q (q (q (q (q (w 0x2ac140404f80c2 0x3c170804e80c3 0x9540a080e28157 0x31c007804f0156) (w 0x15c00ac0150156 0x1c43c8658809f 0x2bc24287a480af 0x2cba055c4130b46)) (q (w 0xb6405480d3053a 0x2a600780150bca 0x20ac4a1818f0805 0xd5c0bc85a10122) (w 0x2c1c27f869100f2 0x2a4137833b02d6 0x129c38e899d0f22 0x1e7c3d382f70602))) (q (q (w 0x168c2c885c30f56 0x2d0c47488690cb2 0x542f284e101ee 0x1c0078313015a) (w 0x203c03e891a80f3 0x13c4ab830300d6 0x1e40288bd70086 0x179435280ad001e)) (q (w 0x10e0038681002a 0xa4c31885a10155 0xc4c0218923008e 0xbcc352800b001e) (w 0x1c34080150bca 0xc0424388b68017 0x23c2e185c105ee 0x23c43188413044e)))) (q (q (q (w 0x82c45e88c7147e 0x2b400a85e5001e 0x2e005800705e6 0x17043d083551009) (w 0xc0c17b83010b86 0x44392886900ae 0x13418480630c86 0x3c0ac81010026)) (q (w 0xb3c15680150bca 0xc040eb4011800e 0x2434209822705ee 0x56431885a10aba) (w 0x2b400a8923008e 0xbcc00582ad0416 0x82c1798011000e 0x2e056800b055a))) (q (q (w 0x1c45e804f1285 0x10e0278b2e8023 0xb02026c0070c59 0xc0c15d8b2f1012) (w 0x1340d180150b42 0x29c02a817b0072 0xa64110805109a6 0x542f2825505e6)) (q (w 0x195c0238005015a 0xe6003800f0016 0x2ac427681bf003d 0x81406a8133005e) (w 0x4c17a82a701f2 0x5a400286810202 0x3c54c819705a2 0x195c0238039000e))))) (q (q (q (q (w 0x35401f400b8016 0x4e14f809f076a 0xc0429d82f703ad 0x1c5c4ce87b3164e) (w 0xf5a00fc0150e2a 0x55201cc8b7009e 0x244201fc6b50dbe 0xbcc005844f0112)) (q (w 0x40c8404f800e 0xecc287803f0c36 0x1c4430a87b3075e 0x1e842c885c3168a) (w 0x168c17b83010f56 0x1574209865910d2 0x19a4005864d0b42 0xbcc00a80f70c5e))) (q (q (w 0x74201fc04f0626 0x1e4419d82f7160e 0x170c25384af0e3a 0x168c3d587a70446) (w 0x15ac0ca826f10d2 0x19340078313007e 0x542f286a50016 0xfe340865705e6)) (q (w 0x218c3ea80850325 0x37c03a817f116a 0x1214596899d0f22 0x1964209879f0f4e) (w 0x22f44718a3f04d6 0x10bc007808b007e 0x1a94317800b0c9a 0x195c17980150bca)))) (q (q (q (w 0x24a01fc0070d02 0xd640b280010046 0xcd42f7845507ee 0x1c9c3a186c91892) (w 0xecc20c86fd186a 0x113c27085151712 0xc0417b862f001e 0x168433486b314f2)) (q (w 0x1574005864d05e6 0x6840e44001802a 0x18544ce87910002 0x1e7c3d386830d9a) (w 0x31e432c87ab0f42 0x13c2d0855d0826 0x2c326801505a6 0x47c179862f0cd2))) (q (q (w 0xb3c0e44001807e 0x1be437380450342 0x33bc138859903de 0x1bcc30a879105ee) (w 0x1e843d383010e3a 0x15ac0ca826f0f56 0xfc156811f0002 0x18bc005864d002a)) (q (w 0x42000c00705e6 0x144a180150aaa 0x4600380011296 0x3c01580bb0c59) (w 0x4400380011296 0x1d0401486ae8047 0xfdc07482650a22 0x9cc1d487110c2a))))))) (q (q (q (q (q (q (w 0x315c0b187c90f82 0x3c270831308de 0x9c2d086370cd2 0x17ec5af85050b76) (w 0x2c00a811b06e2 0x17ec5af8050804f 0x1b4011800b002a 0xa6000800f09c2)) (q (w 0x3c00280bb165d 0x5b40a188c68057 0x1ec1218833101e 0x1b4011800b002a) (w 0x416c800f09c2 0xfc014802a807f 0xae121800e8053 0x2c2013c549004d))) (q (q (w 0xc0c407849b0312 0x3c00084e100da 0x10c596403f8052 0xfc00282550056) (w 0x8c00a80290ac2 0x25c1d78c348047 0x17ec08981850406 0x230445f85bb0a0a)) (q (w 0x3c270806c8053 0x25ac005402b8002 0xfe01180011236 0x30ec038810d0031) (w 0x3c068818902f6 0x9c00a404385b2 0x2cb4002802b165e 0xac01f8043009a)))) (q (q (q (w 0x193401440278116 0x19a431e826f0116 0x158401c86bb0b42 0x5400580010046) (w 0xfc00280270022 0x30d41f781788053 0x268c19d87c11936 0x75c00f835500ee)) (q (w 0xe8c18085c30b82 0xa41898035139a 0x18f433485a105ee 0x442b080390d76) (w 0x1384011802704de 0x2c3268015001e 0x564008c08b0002 0x400586bb1236))) (q (q (w 0x9407980328047 0x44013c2d302d2 0x4005805d0053 0x4400080828067) (w 0x9bc59a40358046 0x440058015023e 0xcea01cc0330046 0x2584005864d003e)) (q (w 0x246c011894b11d6 0x4408f8001006a 0x1c00a803304de 0xe44198011011a) (w 0x144007401f8002 0x2c1f0844d0002 0x601480110002 0x5a400780f91531))))) (q (q (q (q (w 0x20aa007c01f0022 0x70c0f387af064a 0x280c184828f0586 0x7c168800502d2) (w 0x400a826f166a 0x4408f802b0016 0x3c4164023800e 0x2cd400f80050046)) (q (w 0x2c000801504de 0x6008811f0056 0x40038d110479 0x7aa005c0071296) (w 0x7ac016400f8002 0xaac06980308023 0x16200ac00705b2 0x98c05280010486))) (q (q (w 0xb64179800f041e 0x115c00e400f8002 0x3c49689070012 0x13cc461401f8002) (w 0x55c5d98251001a 0x8e26380d90092 0x2bfc3a283691679 0x16e405e810f083a)) (q (w 0x18ac202898f00ca 0x25b435081e1016e 0x741a8848f0a62 0x241c21e854d0046) (w 0x203c009818d0fd2 0x7c010809b098e 0x25d4463892d0ca6 0x18dc29282d9001e)))) (q (q (q (w 0x2e000800b05e6 0x7416c824319ad 0x4e000800b089e 0x2c00984551665) (w 0x7e178800a8027 0x404c89670039 0x2c00f802d063e 0x1ba005c2f30026)) (q (w 0x41698027005e 0x641288a668027 0x9c227801c8033 0x4e000800b0026) (w 0x72200cc01b0031 0x7541618321035a 0xb4c0b480250032 0x740ed82b68033))) (q (q (w 0x25d4292834d0032 0x1c00080130016 0x2c4ba801900de 0x40098525069a) (w 0x6400e8967000e 0xd34005801312ea 0x2e00380010a4a 0x46000806b0021)) (q (w 0x256c00880bf0039 0x4600089310016 0x46008800119e5 0x892009c453001d) (w 0x3c009802d0132 0x3e02d8011010e 0x4bc008c0d90029 0x28c007800b120e)))))) (q (q (q (q (q (w 0x4e000800f125a 0x4a00ac0730545 0x441eb8907089a 0x108a005c00b001e) (w 0x3e000800b09b6 0x344409830312ed 0xb7c1108055024a 0x1fb2009c0010016)) (q (w 0x250400a89770a62 0x25448f88cf08ae 0x242c009861f01aa 0x256c16f8657008e) (w 0x25c44a7800b000a 0x3aa009c0070002 0x2c16f81c10dca 0x3c0098d590002))) (q (q (w 0x154110400f8002 0x2406882ba8027 0x195c023812505e6 0x492004c00b05be) (w 0x240168d2f01b2 0x2c00782df0666 0xfb407f803a8013 0x2432b8047002b)) (q (w 0x2cca00cc00b05be 0x115c0da401b81a2 0xccc17980d10036 0x49400582df001e) (w 0x26004800b05be 0xb7c1998d330031 0x46008800b001e 0x2400582df0029)))) (q (q (q (w 0x2454f80468013 0xb7c19986570022 0xb7c009800b001e 0x448540098016) (w 0x25044e489708017 0x114c483400f8002 0x4e00082628023 0x440164015920e)) (q (w 0xb9c4824011802a 0x85a007c00f0022 0x96c0c489050436 0x23dc005800f1666) (w 0x3e00084228017 0x8c2008c1d30015 0x255c2b383110396 0x252c46388330fd2))) (q (q (w 0x1c004803d05ce 0x11c20682bc802b 0x37c17380150702 0x32840504015800e) (w 0x124401b80ff130a 0xa3402f8bbb0952 0xe04023840d046a 0x5406f82e7030e)) (q (w 0xb9c04e4015800e 0x1c0304015802a 0x1fc01640198012 0x2c00880151916) (w 0x72007c159001e 0x3c000891f05ce 0x1c1268040801f 0x2c22880010012))))) (q (q (q (q (w 0x732007c00f1276 0x196409e87ab0de6 0xbcc4ad87210c62 0xb84035804912ea) (w 0x253c2b388cb1262 0x4600380010012 0x4422a82e112e9 0x4007800b123e)) (q (w 0x1f7c13f82068023 0x8f411b82cd0c62 0x2400b87cf03f6 0xcf200ac0070002) (w 0x3412288670532 0x11c0d984990926 0x1c00486a1002a 0x4001801c801b))) (q (q (w 0x3622a800c802b 0x85c4b98189063d 0x3412d80030436 0x3c0058011002a) (w 0x247c0e082b28007 0x56400a400d8002 0xe0078003001a 0x1972006c49b0031)) (q (w 0x1c002869f09a6 0x115412640118012 0xc4b8801112da 0xe000800f0016) (w 0x2e01684530025 0x240038053120d 0x2e00185e50016 0x15842aa80051285)))) (q (q (q (w 0x16003800916c6 0x22d402585e70019 0x41418083031666 0x18c432382f3032a) (w 0x1447e890104c6 0x2c27080ad0006 0x14400380010012 0x5448f400f8016)) (q (w 0x2e000800b001e 0x4003823d1295 0x232c09d8974801f 0x322c41940118002) (w 0x74c463892d16ee 0x1e3c38e89eb0022 0x140078bd90f2a 0x2401683f104de))) (q (q (w 0xc01682f308a2 0x179402981590016 0x4600380090006 0x179400880530039) (w 0x400380090006 0xd3c0ce895a8023 0x25d44988a9700d6 0x4007801d0dca)) (q (w 0x42400680ae8027 0x1cec32c87ab0e3a 0x9bc0028017011e 0x24b2002c0090c6e) (w 0x1684009800500ce 0x4400e82f3001e 0x62002c0010006 0x115418f849b0312))))))))) (q (q (q (q (w 0x4400582f3000a 0xbca002c001003a 0x22002c005020a 0xc2f2800700a6) (w 0x1620d8003800a 0x44ba844f04c5 0x44ba845b0006 0x21c483400b8006)) (q (w 0xada006c0050016 0x14001800b010e 0x460438972801f 0x6242c2821b09fd) (w 0x2c00786a1098e 0x4600280108027 0x440438013063d 0x662008c0050016))) (q (q (w 0x36c4ab80b506fe 0x4640d081a90636 0x17c5e18363076a 0x964068827d0102) (w 0x1b42d084c70c7a 0x21c4a5896d09c2 0x1400380090316 0x6f43f480138006)) (q (w 0x25b4137894b0622 0x2404384e100da 0x1e3a00ac007000a 0x1a443183f5062a) (w 0x4c30687e906d2 0x9bc4a5856706a2 0x21c270806d12da 0xc00380050012)))) (q (q (w 0x3446380151066 0x2c0438011001e 0x2c00781db000a 0x140058087013a) (w 0x2c226806e8017 0x40028003001a 0x1600089c88007 0x400282e11281)) (w 0x1c004800300a6 0x417380028003 0x402980028003 0x70012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h64 h76 h100 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,Z2057,Z2909⟩,⟨⟨Z305,Z4025,Z305,Z305⟩,(R Z1230 u96 96),(R u101 Z2322 101),Z3211⟩,⟨⟨(R u76 Z548 76),(R Z4108 u100 100),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u32 (R u30 Z1515 30) 32),(R Z2487 u108 108),Z3540⟩,⟨(R u76 Z808 76),(R Z1813 u100 100),Z2688,Z3792⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),Z2152,(R u121 Z2939 121)⟩,⟨⟨Z401,Z4042,Z401,Z401⟩,Z1328,(R Z2376 u126 126),Z3298⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4124,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1592,(R Z2592 u122 122),Z3632⟩,⟨Z883,(R u101 Z1896 101),Z2764,Z3859⟩⟩,⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u21 Z1141 21),(R (R Z2217 u108 108) u123 123),(R u57 Z2956 57)⟩,⟨⟨Z479,Z4059,Z479,Z479⟩,Z1381,Z2411,Z3339⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3690⟩,⟨Z933,(R u101 Z1939 101),Z2814,Z3882⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,(R u32 Z1187 32),(R u44 (R Z2249 u12 12) 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z505,Z4092,Z505,Z505⟩,(R Z1442 u96 96),Z2435,Z3491⟩,⟨⟨Z760,Z4156,Z760,Z760⟩,Z1758,Z2660,Z3758⟩,⟨Z982,(R u101 Z1998 101),Z2855,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1031,(R u57 Z2074 57),(R u57 Z2916 57)⟩,⟨⟨Z336,Z4029,Z336,Z336⟩,(R u57 Z1248 57),Z2341,(R Z3235 u64 64)⟩,⟨⟨Z557,(R (R Z4112 u100 100) u126 126),Z557,Z557⟩,Z1553,(R u121 Z2516 121),Z3574⟩,⟨(R u76 Z816 76),Z1822,(R Z2697 u100 100),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R (R Z2167 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1339 u94 94) u122 122),Z2385,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4128,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1599,Z2615,Z3649⟩,⟨Z904,(R u37 Z1906 37),Z2768,Z3863⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3992,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1154,(R Z2222 u123 123),(R u57 Z3003 57)⟩,⟨⟨Z491,(R Z4063 u126 126),Z491,Z491⟩,(R Z1392 u123 123),Z2415,Z3388⟩,⟨⟨(R Z718 u94 94),Z4144,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3710⟩,⟨Z944,(R u37 Z1960 37),Z2829,Z3886⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,(R u32 Z1193 32),(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,(R u85 Z1487 85),Z2465,Z3508⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1765,Z2664,Z3763⟩,⟨Z986,Z2011,(R Z2880 u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,(R u121 Z1271 121),Z2351,Z3252⟩,⟨⟨(R u76 Z593 76),Z4116,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u32 Z1559 32),Z2563,Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),Z1841,(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3977,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),(R u44 Z2175 44),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1363 u28 28),Z2395,Z3321⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,(R Z1603 u96 96),Z2619,Z3654⟩,⟨Z924,(R u37 Z1911 37),Z2792,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u44 Z2228 44),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z497 76),Z4081,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1424,Z2420,Z3425⟩,⟨⟨Z725,Z4148,Z725,Z725⟩,Z1726,Z2652,Z3722⟩,⟨Z959,(R u37 Z1972 37),Z2838,Z3900⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4016,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1201,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z539 76),(R Z4100 u126 126),(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1496 u94 94),Z2476,Z3514⟩,⟨⟨(R u32 Z787 32),Z4164,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1785,Z2674,Z3776⟩,⟨Z992,Z2028,Z2887,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),Z2112,(R u57 Z2926 57)⟩,⟨⟨Z379,(R Z4038 u100 100),Z379,Z379⟩,Z1282,Z2366,(R Z3262 u123 123)⟩,⟨⟨(R u76 Z599 76),Z4120,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u32 Z1563 32),Z2583,Z3616⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2196,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1367,Z2401,Z3327⟩,⟨⟨(R Z665 u69 69),Z4136,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 (R u30 Z1620 30) 32),Z2636,Z3663⟩,⟨Z929,(R u101 Z1934 101),Z2806,Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u44 Z2235 44),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4085,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u76 Z1434 76),Z2427,Z3467⟩,⟨⟨Z748,(R Z4152 u126 126),Z748,Z748⟩,Z1734,Z2656,Z3735⟩,⟨Z972,(R u101 Z1988 101),Z2849,Z3905⟩⟩,⟨⟨⟨Z284,Z4021,Z284,Z284⟩,Z1221,(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z544 76),(R Z4104 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,(R u32 (R u30 Z1511 30) 32),(R Z2483 u108 108),Z3521⟩,⟨(R Z799 u12 12),Z1808,Z2680,Z3784⟩,⟨(R Z1014 u28 28),Z2045,Z2903,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,(R Z2060 u100 100),Z2910⟩,⟨⟨Z309,Z4026,Z309,Z309⟩,(R Z1232 u96 96),Z2325,(R Z3232 u64 64)⟩,⟨⟨Z551,(R Z4109 u100 100),Z551,Z551⟩,(R u32 (R u30 Z1516 30) 32),Z2488,Z3564⟩,⟨(R u76 Z810 76),(R Z1814 u100 100),Z2691,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3969 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1073 85),Z2161,(R u121 Z2940 121)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R (R Z1336 u94 94) u122 122),(R Z2379 u126 126),Z3307⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4125,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,Z1595,(R Z2593 u122 122),Z3635⟩,⟨Z896,(R u101 Z1898 101),Z2765,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3986,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R (R Z2219 u108 108) u123 123),(R u57 Z3000 57)⟩,⟨⟨(R u76 Z486 76),Z4060,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1389 u123 123),Z2412,Z3341⟩,⟨⟨(R u30 Z681 30),Z4141,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3696⟩,⟨Z936,(R u101 Z1941 101),Z2815,Z3883⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,Z1189,Z2276,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z510,Z4093,Z510,Z510⟩,Z1447,(R Z2459 u64 64),Z3495⟩,⟨⟨Z772,Z4157,Z772,Z772⟩,(R Z1759 u100 100),Z2661,Z3759⟩,⟨Z983,(R u101 Z1999 101),Z2856,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1033,(R u57 Z2083 57),(R u57 Z2918 57)⟩,⟨⟨Z344,Z4030,Z344,Z344⟩,(R u57 Z1251 57),Z2345,(R Z3236 u64 64)⟩,⟨⟨Z558,(R Z4113 u100 100),Z558,Z558⟩,(R u32 Z1554 32),Z2537,Z3575⟩,⟨Z818,(R u44 Z1823 44),(R Z2698 u100 100),Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3973,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u30 (R u21 Z1081 21) 30),(R Z2168 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1340 u94 94) u122 122),Z2388,Z3317⟩,⟨⟨Z618,Z4129,Z618,Z618⟩,(R Z1600 u96 96),Z2616,Z3651⟩,⟨Z908,(R u37 Z1907 37),Z2770,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3993 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u44 Z2224 44),(R u57 Z3010 57)⟩,⟨⟨Z492,Z4064,Z492,Z492⟩,(R Z1393 u123 123),Z2416,Z3397⟩,⟨⟨(R Z720 u94 94),Z4145,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),Z2649,Z3716⟩,⟨Z945,(R u37 Z1961 37),Z2830,Z3896⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4013 u126 126),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u32 Z1197 32),(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,(R u85 Z1488 85),Z2469,Z3509⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1771,Z2665,Z3764⟩,⟨Z988,Z2017,(R Z2881 u64 64),(R Z3916 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z374,Z4034,Z374,Z374⟩,(R u121 Z1274 121),Z2356,(R Z3258 u123 123)⟩,⟨⟨(R u76 Z594 76),Z4117,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u32 Z1560 32),Z2565,Z3602⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u44 Z2177 44),(R u57 Z2949 57)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1364 u28 28),Z2398,Z3322⟩,⟨⟨Z648,Z4133,Z648,Z648⟩,(R Z1604 u96 96),Z2623,Z3658⟩,⟨Z925,(R u37 Z1913 37),Z2798,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u44 Z2229 44),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z498 76),Z4082,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u76 Z1428 76),Z2421,Z3427⟩,⟨⟨Z731,Z4149,Z731,Z731⟩,Z1728,Z2653,Z3724⟩,⟨Z962,(R u101 Z1985 101),Z2839,Z3901⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4017,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 Z1202 32),(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z541 76),Z4101,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 (R u30 Z1501 30) 32),Z2477,Z3515⟩,⟨⟨(R u32 Z791 32),(R Z4165 u126 126),(R u32 Z791 32),(R u32 Z791 32)⟩,Z1787,Z2675,Z3778⟩,⟨Z996,Z2029,Z2888,Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,(R u85 Z1062 85),Z2117,(R u57 Z2927 57)⟩,⟨⟨Z380,Z4039,Z380,Z380⟩,Z1288,Z2368,(R Z3263 u123 123)⟩,⟨⟨(R u76 Z603 76),Z4121,(R u76 Z603 76),(R u76 Z603 76)⟩,Z1566,(R Z2588 u122 122),Z3617⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),Z2207,(R u57 Z2953 57)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,Z1372,Z2402,Z3328⟩,⟨⟨(R Z666 u69 69),Z4137,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2639,Z3665⟩,⟨Z930,(R u101 Z1936 101),Z2811,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4001,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),(R u44 Z2237 44),Z3096⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,Z1435,Z2428,Z3470⟩,⟨⟨Z749,Z4153,Z749,Z749⟩,Z1755,Z2657,Z3742⟩,⟨Z979,(R u101 Z1995 101),Z2850,(R Z3906 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4022 u100 100),Z287,Z287⟩,Z1224,(R u101 Z2316 101),(R Z3155 u126 126)⟩,⟨⟨(R u76 Z545 76),(R Z4105 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,(R u32 (R u30 Z1512 30) 32),(R Z2484 u108 108),Z3522⟩,⟨(R u76 Z804 76),Z1809,Z2682,Z3786⟩,⟨(R Z1015 u28 28),Z2046,Z2904,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1025,Z2064,(R u57 Z2914 57)⟩,⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1235,Z2329,(R Z3233 u64 64)⟩,⟨⟨Z554,(R Z4110 u100 100),Z554,Z554⟩,(R u30 Z1519 30),(R u57 Z2490 57),Z3570⟩,⟨Z812,Z1819,(R Z2694 u100 100),Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2164 u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R (R Z1337 u94 94) u122 122),(R Z2380 u126 126),(R (R Z3312 u96 96) u126 126)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4126,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1596,Z2594,Z3639⟩,⟨Z898,(R u101 Z1901 101),Z2766,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),(R (R Z2220 u108 108) u123 123),(R u57 Z3001 57)⟩,⟨⟨(R u76 Z488 76),Z4061,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1390 u123 123),Z2413,Z3372⟩,⟨⟨(R u30 Z687 30),Z4142,(R u30 Z687 30),(R u30 Z687 30)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z3707⟩,⟨Z941,Z1958,Z2823,Z3884⟩⟩,⟨⟨⟨Z151,Z4010,Z151,Z151⟩,(R u32 Z1190 32),(R u37 Z2278 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,(R u30 (R u21 Z1449 21) 30),Z2463,Z3500⟩,⟨⟨Z773,(R Z4158 u126 126),Z773,Z773⟩,(R Z1760 u100 100),Z2662,Z3761⟩,⟨Z984,(R u101 Z2000 101),Z2859,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u121 Z2093 121),(R u57 Z2919 57)⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1265 121),Z2346,Z3245⟩,⟨⟨Z564,Z4114,Z564,Z564⟩,(R u32 Z1557 32),Z2541,Z3577⟩,⟨(R u76 Z821 76),(R u44 Z1827 44),Z2700,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R (R Z2169 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z437 65),(R Z4048 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,Z2392,Z3318⟩,⟨⟨(R Z643 u5 5),Z4130,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1601 u96 96),Z2617,Z3652⟩,⟨Z920,(R u37 Z1908 37),Z2777,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3994 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u44 Z2225 44),(R u57 Z3011 57)⟩,⟨⟨Z495,(R Z4079 u100 100),Z495,Z495⟩,Z1422,Z2417,Z3399⟩,⟨⟨(R Z723 u94 94),(R Z4146 u126 126),(R Z723 u94 94),(R Z723 u94 94)⟩,(R u101 (R u65 Z1704 65) 101),Z2650,Z3719⟩,⟨Z954,(R u37 Z1969 37),Z2832,Z3897⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4014 u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 Z1199 32),(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨⟨Z531,Z4098,Z531,Z531⟩,(R u85 Z1490 85),Z2471,Z3510⟩,⟨⟨(R u32 Z780 32),Z4162,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1773,Z2666,Z3774⟩,⟨Z989,Z2023,(R Z2884 u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z376,Z4036,Z376,Z376⟩,(R u121 Z1277 121),Z2359,(R Z3259 u123 123)⟩,⟨⟨(R u76 Z596 76),Z4118,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u32 Z1561 32),Z2567,Z3614⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u44 Z2179 44),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z446 65),(R Z4053 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1365 u28 28),Z2399,Z3323⟩,⟨⟨Z650,Z4134,Z650,Z650⟩,(R u32 (R u30 Z1608 30) 32),Z2626,Z3660⟩,⟨Z926,(R u101 Z1932 101),(R Z2803 u126 126),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u44 Z2231 44),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z499 76),Z4083,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1429,Z2425,Z3447⟩,⟨⟨Z745,Z4150,Z745,Z745⟩,Z1729,Z2654,Z3727⟩,⟨Z970,(R u101 Z1986 101),Z2840,Z3902⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4018,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1215,(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z542 76),Z4102,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 (R u30 Z1503 30) 32),Z2481,Z3517⟩,⟨⟨(R u32 Z793 32),Z4166,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1788,Z2677,Z3780⟩,⟨(R Z1011 u28 28),Z2030,Z2891,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),Z2142,(R u57 Z2928 57)⟩,⟨⟨Z386,Z4040,Z386,Z386⟩,(R Z1312 u28 28),Z2370,Z3295⟩,⟨⟨(R u76 Z608 76),(R Z4122 u126 126),(R u76 Z608 76),(R u76 Z608 76)⟩,Z1571,(R Z2589 u122 122),Z3619⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2211,(R u57 Z2954 57)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,Z1375,Z2404,Z3333⟩,⟨⟨(R Z669 u69 69),Z4138,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1659,(R Z2641 u123 123),Z3668⟩,⟨Z931,(R u101 Z1937 101),Z2812,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R u44 Z2240 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,(R u76 Z1436 76),Z2432,Z3473⟩,⟨⟨Z753,Z4154,Z753,Z753⟩,Z1756,Z2658,Z3752⟩,⟨Z980,(R u101 Z1996 101),Z2851,Z3907⟩⟩,⟨⟨⟨Z288,Z4023,Z288,Z288⟩,Z1227,(R u101 Z2317 101),(R u30 Z3178 30)⟩,⟨⟨(R u76 Z546 76),(R Z4106 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u32 (R u30 Z1513 30) 32),Z2485,Z3524⟩,⟨Z805,Z1810,Z2684,Z3787⟩,⟨Z1016,Z2051,Z2906,(R Z3949 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1028,(R u57 Z2070 57),(R u57 Z2915 57)⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,(R u57 Z1239 57),Z2335,(R Z3234 u64 64)⟩,⟨⟨Z556,(R Z4111 u100 100),Z556,Z556⟩,(R u30 Z1525 30),Z2511,Z3572⟩,⟨(R u76 Z814 76),(R u44 Z1820 44),(R Z2696 u100 100),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u30 (R u21 Z1078 21) 30),(R (R Z2166 u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R Z1338 u122 122),Z2382,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4127,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1597,Z2606,Z3641⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z2767,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3991,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),(R (R Z2221 u108 108) u123 123),(R u57 Z3002 57)⟩,⟨⟨(R u76 Z489 76),Z4062,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1391 u123 123),Z2414,Z3384⟩,⟨⟨Z701,Z4143,Z701,Z701⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3708⟩,⟨Z943,(R u37 Z1959 37),Z2824,Z3885⟩⟩,⟨⟨⟨Z157,Z4011,Z157,Z157⟩,(R u32 Z1191 32),(R u37 Z2281 37),Z3105⟩,⟨⟨Z524,Z4095,Z524,Z524⟩,(R u85 Z1484 85),Z2464,Z3501⟩,⟨⟨Z775,(R Z4159 u126 126),Z775,Z775⟩,(R Z1761 u100 100),Z2663,Z3762⟩,⟨Z985,Z2009,Z2863,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1036,(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨(R Z352 u69 69),(R Z4032 u126 126),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1268 121),Z2348,Z3247⟩,⟨⟨(R u76 Z592 76),Z4115,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u32 Z1558 32),Z2562,Z3578⟩,⟨Z830,(R u44 Z1836 44),(R u37 (R u21 Z2710 21) 37),Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2170,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z440 65),Z4049,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1362 u28 28),Z2394,Z3319⟩,⟨⟨Z645,(R Z4131 u126 126),Z645,Z645⟩,(R Z1602 u96 96),Z2618,Z3653⟩,⟨Z923,(R u37 Z1910 37),Z2791,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3995,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1158 85),(R u44 Z2226 44),(R u57 Z3012 57)⟩,⟨⟨(R u76 Z496 76),(R Z4080 u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u76 Z1423 76),Z2418,Z3424⟩,⟨⟨Z724,Z4147,Z724,Z724⟩,Z1712,Z2651,Z3721⟩,⟨Z957,(R u37 Z1970 37),Z2837,Z3899⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4015,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1200 32),Z2299,(R u57 Z3117 57)⟩,⟨⟨(R Z534 u12 12),(R Z4099 u126 126),(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1493 85),Z2475,Z3512⟩,⟨⟨(R u32 Z785 32),(R Z4163 u126 126),(R u32 Z785 32),(R u32 Z785 32)⟩,Z1782,Z2667,Z3775⟩,⟨Z990,Z2027,(R Z2885 u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z378,Z4037,Z378,Z378⟩,(R u121 Z1280 121),Z2362,(R Z3260 u123 123)⟩,⟨⟨(R u76 Z597 76),Z4119,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u32 Z1562 32),Z2579,Z3615⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2188,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1366 u28 28),Z2400,Z3325⟩,⟨⟨Z651,Z4135,Z651,Z651⟩,(R u32 (R u30 Z1609 30) 32),Z2630,Z3661⟩,⟨Z927,(R u101 Z1933 101),(R Z2804 u126 126),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u44 Z2234 44),Z3052⟩,⟨⟨(R u76 Z500 76),Z4084,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u76 Z1430 76),Z2426,Z3460⟩,⟨⟨Z747,Z4151,Z747,Z747⟩,Z1732,Z2655,Z3730⟩,⟨Z971,(R u101 Z1987 101),Z2841,Z3904⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4020,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1218,(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z543 76),(R Z4103 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u32 (R u30 Z1504 30) 32),(R Z2482 u108 108),Z3519⟩,⟨⟨(R u32 Z797 32),(R Z4167 u126 126),(R u32 Z797 32),(R u32 Z797 32)⟩,Z1791,Z2678,Z3783⟩,⟨(R Z1013 u28 28),Z2033,Z2899,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z2148,(R u57 Z2929 57)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,Z1316,Z2373,Z3296⟩,⟨⟨(R u76 Z612 76),Z4123,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1572,(R Z2591 u122 122),Z3620⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2753,Z3858⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,(R u21 Z1133 21),Z2214,(R u57 Z2955 57)⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,Z1378,Z2409,Z3337⟩,⟨⟨(R Z670 u69 69),(R Z4139 u126 126),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3670⟩,⟨Z932,(R u101 Z1938 101),Z2813,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u44 (R Z2247 u12 12) 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,(R u76 Z1440 76),Z2434,Z3488⟩,⟨⟨Z756,Z4155,Z756,Z756⟩,Z1757,Z2659,Z3756⟩,⟨Z981,(R u101 Z1997 101),Z2852,Z3908⟩⟩,⟨⟨⟨Z291,Z4024,Z291,Z291⟩,(R Z1229 u96 96),(R u101 Z2320 101),(R Z3179 u64 64)⟩,⟨⟨(R u76 Z547 76),(R Z4107 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u32 (R u30 Z1514 30) 32),(R Z2486 u108 108),Z3525⟩,⟨Z807,Z1811,Z2686,Z3789⟩,⟨Z1020,Z2052,Z2908,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
