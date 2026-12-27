import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116558836432926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 7315628109) (lf 8389566549)) (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 102762974726248130400518164) (lf 3178761)) (node (node (lf 47830836387863) (lf 1032299) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 123710025162911) (lf 3375433)) (node (lf 103914654638229) (lf 125907840344261) (lf 15638241449) (lf 3383707))) (node (node (node (lf 4630683653) (lf 13422362659) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 16040730831) (lf 16577781943)) (node (node (lf 82814444134824463330082835) (lf 15302418532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 797232803100295312) (lf 1108007568553951430) (lf 3440927)) (node (lf 118207768879239) (lf 103916399665309) (lf 15101198496) (lf 3473749)) (node (lf 2214846481) (lf 56630687948871) (lf 13429788191944845393964) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 1032227) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 14027448465) (lf 1135045110511911098)) (node (node (lf 46731190542357) (lf 13422805064) (lf 46731190542357) (lf 46731190542357)) (lf 11363716796102272647188) (lf 6376104027) (lf 3326251)) (node (lf 10330573015638421454856) (lf 69823216672815) (lf 1062977070778040484) (lf 3473761)) (node (lf 123705863905425) (lf 40136939708425) (lf 15906709713) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 12080144436) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 14430150867) (lf 1024097)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503578646) (lf 105181121531399715726983196) (lf 3350935)) (node (lf 87421711769747) (lf 811075) (lf 9076870068535266164902) (lf 3244397)) (node (lf 55528088969221) (lf 876621) (lf 811091) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 126454441230366) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 15906480325) (lf 7852433461)) (node (node (lf 918828892453707908) (lf 12214689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189333009) (lf 117112082825364) (lf 3211543)) (node (lf 30238650327059) (lf 12685107355) (lf 1008928926708908190) (lf 3539273)) (node (lf 846764701413179532) (lf 125908377247941) (lf 15638012073) (lf 3178881))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 16040845519) (lf 16510681272)) (node (node (lf 14161191059) (lf 1597547) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 1108007568553853078) (lf 3309861)) (node (lf 100615985488007) (lf 139100905971885) (lf 15504023779) (lf 3408215)) (node (lf 2214830097) (lf 98531217821735768159698950) (lf 16980484269) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 11274838056) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 123709085556881) (lf 16980590828)) (node (node (lf 29139004465157) (lf 126458065109076) (lf 29139004465157) (lf 29139004465157)) (lf 103916265447573) (lf 14698569883) (lf 3424565)) (node (lf 101715631349909) (lf 105015844126878) (lf 1892455) (lf 3391845)) (node (lf 319523) (lf 99135754527523827993837576) (lf 130857723101360) (lf 125354526933016))) (node (node (node (lf 84122371432583) (lf 117659824472116) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 14430134419) (lf 3195139)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 9076653869361651925158) (lf 53332690034775) (lf 3506497)) (node (lf 981886983952629915) (lf 1859779) (lf 57731273269289) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 2056439) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 11274616867) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 1695823) (lf 8523800631)) (node (node (lf 927837191354310790) (lf 13423370312) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288702993) (lf 52232641372183) (lf 3473689)) (node (lf 84022336846697872777953286) (lf 4094124085) (lf 6510321745) (lf 3260747)) (node (lf 122606352326811) (lf 8412670170696942895236) (lf 876643) (lf 86871082516496))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 101716705222821) (lf 53331750412361) (lf 2056315)) (node (node (lf 1220629) (lf 1597566) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 48934106603545) (lf 3424553)) (node (lf 6715326495144419672198) (lf 1135011022429847708) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 88521357631641) (lf 127008023109831) (lf 9298226494919463764140) (lf 86871619387416))) (node (node (node (lf 40133852209159) (lf 117659019165736) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 14027399313) (lf 16980476092)) (node (node (lf 83417800140907063963435012) (lf 14228111444) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163571348) (lf 68725718605909) (lf 3359031)) (node (lf 828750302635278484) (lf 516145) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 1368227) (lf 128106595147913) (lf 958547) (lf 138548666662936))) (node (node (node (lf 110512261111943) (lf 12080472116) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 48933972254741) (lf 3293443)) (node (node (lf 117110136283269) (lf 15772450916) (lf 117110136283269) (lf 117110136283269)) (lf 101717107974297) (lf 69825498701855) (lf 3227973)) (node (lf 51129237069845) (lf 55531042054213) (lf 1908967) (lf 3473779)) (node (lf 125905424130181) (lf 1695939) (lf 2056419) (lf 10469859356)))) (node (node (node (node (lf 1409359877) (lf 12214255651) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 6375989319) (lf 2023655)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702673) (lf 103367511405016791359471638) (lf 3277083)) (node (lf 87421443301511) (lf 8389107765) (lf 123709957996704) (lf 3342673)) (node (lf 1318945) (lf 56630151028807) (lf 1925347) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 1335403) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123428) (lf 123709085573321) (lf 8523833403)) (node (node (lf 46731190509587) (lf 125357748158536) (lf 46731190509587) (lf 46731190509587)) (lf 29140480991253) (lf 53332287332425) (lf 3162411)) (node (lf 18143619768329) (lf 4228309023) (lf 130307766132933) (lf 3342685)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 16040911055) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 11275165736) (lf 40134925950981) (lf 40134925950981)) (lf 7315267629) (lf 6107603027) (lf 69827243532351)) (node (node (lf 99516339626131) (lf 14362173526) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 53332555767837) (lf 3522871)) (node (lf 1269787) (lf 1597507) (lf 9076870068535266394310) (lf 3506535)) (node (lf 29140078370853) (lf 1044949476249747592) (lf 974899) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 102762089264516544363790356) (lf 3482023)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 12416622761) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 55531042021381) (lf 1908965) (lf 3187075)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 1859763) (lf 98966650126366))))) (node (node (node (node (node (lf 1106053) (lf 117658348077086) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 14027432133) (lf 8389566517)) (node (node (lf 86321394720901) (lf 123157516910646) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 14295908548) (lf 3326217)) (node (node (lf 30238247673863) (lf 1925246) (lf 30238247673863) (lf 30238247673863)) (lf 4228358203) (lf 123710025097375) (lf 3408201)) (node (lf 103914654638221) (lf 125908377215173) (lf 128108474212521) (lf 3441023))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 14966972615) (lf 16577650871)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 999917328870719638) (lf 3490079)) (node (lf 118209782161559) (lf 139100906021045) (lf 1859683) (lf 3490133)) (node (lf 6509830175) (lf 56630687883271) (lf 16980484325) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 1335422) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 123709085556937) (lf 2072701)) (node (node (lf 29138736029701) (lf 117661971955796) (lf 29138736029701) (lf 29138736029701)) (lf 11363716799950764670996) (lf 6376087635) (lf 3211569)) (node (lf 10330573015638421438472) (lf 69823216672799) (lf 1044961022799544484) (lf 3514795)) (node (lf 725166411895472272) (lf 57729259986953) (lf 15906709681) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 13087703092) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 14698586323) (lf 211114689265760)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 11437512780695877238806) (lf 105181121531399715726917660) (lf 3375425)) (node (lf 120407194837147) (lf 1614019) (lf 1908841) (lf 3342701)) (node (lf 55528894341157) (lf 745551) (lf 811059) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 10604077086) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 13758931085) (lf 2023543)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 14295793812) (lf 3375385)) (node (lf 47832446984211) (lf 12550824091) (lf 1004422578034032798) (lf 3162443)) (node (lf 1302559) (lf 125908377182341) (lf 15638012073) (lf 3342721))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 14966972559) (lf 2015416)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 9076798001593970114710) (lf 3309863)) (node (lf 118208171532423) (lf 139100905971869) (lf 8634112179769926238370) (lf 3424599)) (node (lf 6509830173) (lf 118211393167559) (lf 15906480301) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 13087604776) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 14027432081) (lf 139105000063164)) (node (node (lf 46731190509573) (lf 14227955796) (lf 46731190509573) (lf 46731190509573)) (lf 101716973625493) (lf 16846119067) (lf 3473717)) (node (lf 101715094446217) (lf 4228358193) (lf 57731273252903) (lf 3457381)) (node (lf 417827) (lf 99135754527527676485877768) (lf 130857454665904) (lf 126454038577176))) (node (node (node (lf 92918464454791) (lf 123157382692916) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 99516339626117) (lf 15033417824) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925142) (lf 53332690001999) (lf 3522881)) (node (lf 981886983818403986) (lf 1613893) (lf 57731139051561) (lf 3482023)) (node (lf 125905692598437) (lf 1695949) (lf 2023651) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 5436465223) (lf 7986798679)) (node (node (lf 6493974569610265067656) (lf 14227767363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 103367511432038939215151174) (lf 3490073)) (node (lf 87421443301523) (lf 4094124061) (lf 106389051217826615441096736) (lf 3293515)) (node (lf 122606352326807) (lf 8412670172895966150788) (lf 1007723) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 15302156388) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 53331750395977) (lf 8389615707)) (node (node (lf 15944596496403) (lf 116561655005256) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 53332287348809) (lf 3457321)) (node (lf 7896026205551422750854) (lf 1564735) (lf 107598678076773038304280612) (lf 3178845)) (node (lf 88521357631633) (lf 118211393151111) (lf 1957999) (lf 10200834072))) (node (node (node (lf 40134925950983) (lf 123156577386536) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 15101206673) (lf 8523833455)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 828761849185206420) (lf 51133398294557) (lf 3408183)) (node (lf 828746454143238280) (lf 516129) (lf 108203214755541699262988326) (lf 3408231)) (node (lf 1466531) (lf 1044949476249747652) (lf 958515) (lf 10201579544))) (node (node (node (lf 92919001325701) (lf 15772057652) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 64327403610133) (lf 3326211)) (node (node (lf 6641530511650192507012) (lf 138553766936676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416639157) (lf 69825364451415) (lf 3260741)) (node (lf 51131384569883) (lf 46734143692805) (lf 15638257833) (lf 3539315)) (node (lf 125906229436549) (lf 1794255) (lf 2056403) (lf 138548935098396)))) (node (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 7449731143) (lf 2023639)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 103367511432038939215052822) (lf 3440925)) (node (lf 100615985504407) (lf 4094009373) (lf 15101313184) (lf 3375445)) (node (lf 2214846493) (lf 56630687899719) (lf 2056427) (lf 9664225296))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 14027448521) (lf 8255135803)) (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 48933972287513) (lf 3195179)) (node (lf 10330320810210796666888) (lf 8523341879) (lf 130307766132901) (lf 3211615)) (node (lf 123705863954577) (lf 8486466154191170060422) (lf 16040911023) (lf 100065759117336))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 5704933395) (lf 115457101795695841518534718)) (node (node (lf 117108525670547) (lf 15772336214) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 68725718556749) (lf 3359035)) (node (lf 17044376608787) (lf 565315) (lf 9076870068535266394278) (lf 3539303)) (node (lf 55528357437477) (lf 1044949476249731208) (lf 1007715) (lf 92369446043676))) (node (node (node (lf 110512261243017) (lf 13087719478) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 102762974726248130400632852) (lf 3514795)) (node (node (lf 30238247673875) (lf 15436071014) (lf 30238247673875) (lf 30238247673875)) (lf 12416622745) (lf 123710025195735) (lf 3227975)) (node (lf 88521223397525) (lf 97926090784102505085681668) (lf 15638241481) (lf 3219847)) (node (lf 8412526037914533249156) (lf 7315529805) (lf 1728691) (lf 100066161770526))))) (node (node (node (node (node (lf 1204357) (lf 123155906297886) (lf 1204357) (lf 1204357)) (lf 30239321546759) (lf 15906513101) (lf 7852564565)) (node (node (lf 112710479126669) (lf 125356540198966) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 14295908500) (lf 3490067)) (node (node (lf 47830433718279) (lf 16912466044) (lf 47830433718279) (lf 47830433718279)) (lf 94905178124558541550665754) (lf 122610245099679) (lf 3457353)) (node (lf 720662262378037388) (lf 117111478853765) (lf 1908937) (lf 3506559))) (node (node (node (lf 10000343173) (lf 14227767331) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 16040714439) (lf 16577798329)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 1108007568553951382) (lf 3522847)) (node (lf 100615985488019) (lf 139100906021021) (lf 6913040483) (lf 3539285)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 15906676941) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 14027432137) (lf 8389501021)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 101716973740197) (lf 16846151899) (lf 3375413)) (node (lf 101715094462613) (lf 105015911309471) (lf 1062975421309026468) (lf 3342691)) (node (lf 1335331) (lf 57729259970569) (lf 130857723298000) (lf 117657945423896))) (node (node (node (lf 79791760533807327459983364) (lf 109963242962996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 14295916691) (lf 3162371)) (node (node (lf 99516071190661) (lf 15033262176) (lf 99516071190661) (lf 99516071190661)) (lf 11437512784544503480342) (lf 105181121531399715324264476) (lf 3408193)) (node (lf 837756402579759250) (lf 1630403) (lf 57731273498697) (lf 3211631)) (node (lf 55528894275589) (lf 876623) (lf 679987) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 15906480269) (lf 8523800679)) (node (node (lf 96217938927759) (lf 12214845494) (lf 96217938927759) (lf 96217938927759)) (lf 3288703017) (lf 1761367) (lf 3408153)) (node (lf 47832447049751) (lf 16845856923) (lf 1843297) (lf 3195211)) (node (lf 86441664369572614550798358) (lf 7822338331541218279556) (lf 893035) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 101716168335525) (lf 8781650092566125265038) (lf 16510681272)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 53332287348821) (lf 3375401)) (node (lf 118209782210711) (lf 139100905906333) (lf 1876069) (lf 3473751)) (node (lf 2214797329) (lf 127008023060679) (lf 139104127590605) (lf 9664708624))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 15101206729) (lf 16980590780)) (node (node (lf 46732801187861) (lf 15772319828) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 1126021967331868826) (lf 3506485)) (node (lf 101715631349897) (lf 4228358177) (lf 61029808365607) (lf 3506533)) (node (lf 811043) (lf 99135754527527676485861384) (lf 129757943038128) (lf 10201423896))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 1744981) (lf 3252619)) (node (node (lf 117108525670533) (lf 126459138850916) (lf 117108525670533) (lf 117108525670533)) (lf 9076626847213796245654) (lf 69825498701911) (lf 3547567)) (node (lf 981886983952621714) (lf 46734412161093) (lf 15638257893) (lf 3359091)) (node (lf 99517145063557) (lf 1679555) (lf 2023635) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 12080021539) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360903) (lf 6376005711) (lf 7986798647)) (node (node (lf 7674566190327676371080) (lf 14228676692) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 103366625961301253300994070) (lf 3522841)) (node (lf 100615582834835) (lf 4094074925) (lf 123710025113761) (lf 3342667)) (node (lf 122606218076311) (lf 1630279) (lf 1941739) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 15435874339) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521160357) (lf 44535388905489) (lf 8389615675)) (node (node (lf 29138736029715) (lf 117661166649416) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3506473)) (node (lf 1253401) (lf 4228341815) (lf 107598678058756990325784612) (lf 3277149)) (node (lf 123705863954589) (lf 127008023044231) (lf 69826438291535) (lf 10939990040))) (node (node (node (lf 22541666164741) (lf 125355600674856) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 1728595) (lf 8523735135)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 846776247694688404) (lf 53332555767885) (lf 3473719)) (node (lf 828750302635278472) (lf 401441) (lf 108203214782563847118569510) (lf 3424615)) (node (lf 1859747) (lf 8560226109437932765320) (lf 974947) (lf 86871887822876))) (node (node (node (lf 110511187370117) (lf 138550545711156) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 51132995510293) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 15301853284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416639145) (lf 69825364418639) (lf 3293509)) (node (lf 85835946946058649289785356) (lf 55530236715013) (lf 15638257865) (lf 3252619)) (node (lf 6641602578041397330052) (lf 1794243) (lf 2056371) (lf 10470015004)))) (node (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 14027448519) (lf 2023607)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 103367511432038389123694614) (lf 3490077)) (node (lf 118208171548823) (lf 33538661785629) (lf 123709957996704) (lf 3391829)) (node (lf 2214846489) (lf 47833655336967) (lf 1941613) (lf 109960827043856))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 8560118005452542083208) (lf 15101206735) (lf 16980599003)) (node (node (lf 15944596496389) (lf 13422649416) (lf 15944596496389) (lf 15944596496389)) (lf 11363716799950764785700) (lf 53332287234073) (lf 3244331)) (node (lf 10330573015638421454868) (lf 8523341855) (lf 128108474179749) (lf 3318163)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 16040714415) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 11275321384) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 5839151123) (lf 1040509)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579116744491030) (lf 51132995575837) (lf 3391803)) (node (lf 32437673631771) (lf 581699) (lf 8781695141208057757862) (lf 3178861)) (node (lf 29139809902597) (lf 647245) (lf 1007699) (lf 98966515908636))) (node (node (node (lf 7379454313395251101828) (lf 109963377180726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 102762974708232082422267924) (lf 3547567)) (node (node (lf 47830433718291) (lf 16912449643) (lf 47830433718291) (lf 47830433718291)) (lf 12416524441) (lf 123710025195679) (lf 3293511)) (node (lf 103914654638235) (lf 97926681079912863791333380) (lf 15638241449) (lf 3416479)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 1126035161941164210) (lf 10603749406))))) (node (node (node (node (node (lf 1335429) (lf 125354929586206) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 14027432077) (lf 7852564533)) (node (node (lf 774704907479523460) (lf 126456051843126) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288719401) (lf 117112082825364) (lf 3178773)) (node (lf 47832447000599) (lf 12819341499) (lf 122609976598687) (lf 3490121)) (node (lf 846763051944411276) (lf 125907571875973) (lf 1908905) (lf 3539327))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 13893165199) (lf 2015464)) (node (node (lf 12013707411) (lf 1925187) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 1108003719927611542) (lf 3178789)) (node (lf 118209782145171) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 16980484301) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 15101206733) (lf 139105067180221)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447589) (lf 14967070875) (lf 3391797)) (node (lf 101715631349911) (lf 105015642808479) (lf 1062977070777794724) (lf 3375461)) (node (lf 303139) (lf 99135754527527676485877828) (lf 130857723297968) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 14698602707) (lf 3187075)) (node (node (lf 117108257235077) (lf 15772418144) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730988573316399126) (lf 1826911) (lf 3440961)) (node (lf 981871590655615122) (lf 1728707) (lf 57731273498665) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 876635) (lf 111830139851395718072385586) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 10604232734) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 1062963875027648652) (lf 8523800663)) (node (node (lf 113810124972175) (lf 13422362691) (lf 113810124972175) (lf 113810124972175)) (lf 26941055115281) (lf 48934106488855) (lf 3424537)) (node (lf 47832446984199) (lf 1548349) (lf 6510338129) (lf 3244363)) (node (lf 88521357615255) (lf 8412634141899923931268) (lf 909419) (lf 85771570872336))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 1712209) (lf 1900728)) (node (node (lf 14161240211) (lf 1032259) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 48934106603593) (lf 3408169)) (node (lf 118209782145159) (lf 851282596235411612) (lf 57731139018789) (lf 3490135)) (node (lf 6509830169) (lf 118210990497927) (lf 139104127590573) (lf 85772107743256))) (node (node (node (lf 22541666164743) (lf 116559507521576) (lf 22541666164743) (lf 22541666164743)) (lf 1532067) (lf 123709085524113) (lf 139105000063164)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 846777897163571364) (lf 53332555817045) (lf 3522869)) (node (lf 720660063086346376) (lf 516157) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 1351843) (lf 114912455614661) (lf 974965) (lf 15771828248))) (node (node (node (lf 110511187370119) (lf 126455917625396) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 51133264076869) (lf 3260675)) (node (node (lf 117110136348821) (lf 15301697636) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 53332690001951) (lf 3178821)) (node (lf 1286173) (lf 55530505183301) (lf 15638257893) (lf 3391859)) (node (lf 125906229469349) (lf 1794253) (lf 2023603) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 7449747535) (lf 7986667575)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702697) (lf 103367511432038939215151126) (lf 3244315)) (node (lf 118207768879251) (lf 4094074909) (lf 15101313232) (lf 3211601)) (node (lf 8191075032088930599054) (lf 47834058006599) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 101716705222793) (lf 12396644407632502292496) (lf 8523833435)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 48934106505241) (lf 3522857)) (node (lf 18143619768341) (lf 4228309039) (lf 107598678076773038304034852) (lf 3293533)) (node (lf 88521357598865) (lf 7896134315035445444742) (lf 13503584176538449985582) (lf 92369177608216))) (node (node (node (lf 40133852209157) (lf 126455112319016) (lf 40133852209157) (lf 40133852209157)) (lf 3288702989) (lf 5839167571) (lf 8523735103)) (node (node (lf 117108257235091) (lf 126458199326806) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163456660) (lf 68725987057749) (lf 3506487)) (node (lf 828750302635262088) (lf 1441185969645944864) (lf 128108608413863) (lf 3457383)) (node (lf 1351717) (lf 1044945627757707400) (lf 974931) (lf 10469269532))) (node (node (node (lf 110512261111941) (lf 12080627764) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 102762974726248130400632900) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 15435915366) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416639129) (lf 69825364418591) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 55531042086981) (lf 15638257833) (lf 3449251)) (node (lf 8412526040113757855906) (lf 1053962173398220994) (lf 1859795) (lf 92369580261406)))) (node (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 14966989007) (lf 16577781975)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 135804653068439) (lf 3522845)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 123709957996704) (lf 3424597)) (node (lf 53328528793625) (lf 56629748359175) (lf 68726792429645) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 123709085573265) (lf 16980598971)) (node (node (lf 29139004497941) (lf 138551887888456) (lf 29139004497941) (lf 29139004497941)) (lf 11363716799950764785684) (lf 1794139) (lf 3309867)) (node (lf 10330573011789929414664) (lf 69823216705591) (lf 1062977070778040516) (lf 3440993)) (node (lf 123705863938193) (lf 1646665) (lf 1076488969238724782) (lf 13087473688))) (node (node (node (lf 40134926016521) (lf 100067638165556) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 6107586579) (lf 1040481)) (node (node (lf 86321931657349) (lf 14362329174) (lf 86321931657349) (lf 86321931657349)) (lf 11437512784544503578662) (lf 68725718556701) (lf 3244349)) (node (lf 10404369013426501148690) (lf 680003) (lf 9076843046387410583718) (lf 3195245)) (node (lf 55528894308389) (lf 745549) (lf 1007667) (lf 100066027552796))) (node (node (node (lf 7379454317793297612932) (lf 116560447045686) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040468655) (lf 102762974726246480931749908) (lf 3383707)) (node (node (lf 30238650343447) (lf 16913358972) (lf 30238650343447) (lf 30238650343447)) (lf 833265998702641304) (lf 123710025162959) (lf 3342663)) (node (lf 103914386186389) (lf 117111747322053) (lf 15638241481) (lf 3359103)) (node (lf 1368103) (lf 7315497029) (lf 8389566565) (lf 109961766567966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e1cd84b30925 0x125a484c2af05d5 0x1df43a4490b88ae 0x126c2eb8494921b) (w 0x1a2c33f8727092b 0x13bc25a849b8282 0x182406382be921f 0x1e043934911854a)) (q (w 0xb8a48ac7011227 0x1d5c36b85530bc6 0x1cb439786790cf6 0xe6c2b48207092a) (w 0x1e0436846798c2e 0xb8448cc68b122f 0x246e06382a5027a 0x90c1a0820105bd))) (q (q (w 0x19b435386bd03d2 0x4332866b0cce 0x12c409e41e98c22 0xc41c746a7820e) (w 0x192424184850b46 0x59248ec4630c7a 0x5b248fc17b014a 0x24860c281890612)) (q (w 0x125c491c9130d15 0x17425b8141124b 0x140c27e83f6924f 0x17642f284969253) (w 0x24b62f984849257 0xa94170492f8c92 0x1e043bf4931821a 0x24ce08684988eff)))) (q (q (q (w 0x24d622b8617095e 0x128e25185ed0951 0x4ea254c4ff0756 0xafa49bc1a50182) (w 0x17942e88317017e 0x21d42d1886c9273 0x233c2d188c69277 0x24fe17c862c927b)) (q (w 0x5524a0c5e90c91 0x14942a749438372 0x251e0748484928b 0x18ba4a4c2fb0c5d) (w 0x253617e894b8b16 0x1c6a4a7c865108a 0x1b924a8c7270f02 0x161446049538efa))) (q (q (w 0x145a4abc62f12ab 0x1db42f34959889a 0x15d4313476d8cfe 0x1b224adc6190aeb) (w 0x1dac39646c98eee 0x245c362495d8eae 0x25864a5887c92bf 0x1c724b1c5e10a69)) (q (w 0x15fc3e449658efa 0x168c29f49678f82 0x25ae2c1853e92d3 0xd5c4a9c9530d8d) (w 0x1c7a4b7c2bb12db 0x5e423f869b0eee 0x11fe28084a482f3 0x211234dc37f0905))))) (q (q (q (q (w 0x252a38fc2fb05fa 0x1a24088497185f2 0x1a2648b86e28223 0x174c37386c90585) (w 0x18ba364c96f06ae 0xbf43ed496f8b0a 0x1f7407487e692e7 0x25de2f782d092eb)) (q (w 0xb7a0cbc1b1032d 0x113429049798da2 0x25f615282c092f7 0xaee16185d30575) (w 0x18b2161c61b11bd 0x19424bfc58b0c3a 0x19ec34e49818b46 0x21dc07488d08cf7))) (q (q (w 0x1afc39e87128d3b 0x18aa4c1c24307d2 0x261e45a89858c36 0x12024c4c61d0c55) (w 0x1b0223cc4790ba2 0x1212240c2430cea 0x12c11e46c188c2 0x262e2f18534847b)) (q (w 0x53a4c6c32b0c99 0x38c433498f8362 0x1b1a4bac97501c2 0x169c32849918efa) (w 0x26563a186cc9327 0x266616089978e46 0x1824152899b88fa 0x1d2c3b58720933b)))) (q (q (q (w 0x268629a847d133f 0x1f4a4d1c32b05a1 0x1d0c39149a58cbe 0x26a6304899a934f) (w 0x6c60de81b11009 0x1d424d5c59d0ca1 0x26be3a389ad8f02 0x26c62f685fb05d9)) (q (w 0x13324d9c9af0aa5 0x179423e49b58c7a 0x1afe35f8242936f 0x16fa4dcc2fd10a5) (w 0x10242e249bb884a 0x206c31182ec937b 0x268a4dfc1d103a6 0x254c15f49a3855e))) (q (q (w 0x270630c862692a7 0xbec43345578aae 0xbcc3dd49c38f86 0xbec42f49c58f72) (w 0xb7a4e2c9c505ee 0x37c0ab49c78676 0x1ac43bb86e69393 0x127433e87308d63)) (q (w 0xe0c2a149cb8db2 0x273e2f282be939b 0x1e324e8c1a30f61 0x1dd433549d380be) (w 0x275e00086bd13ab 0x2766191832904a1 0xfa400089d50e1d 0x276e15282bc93ab)))))) (q (q (q (q (q (w 0xb4a4eec7750e1d 0x13b424949df855e 0x1df438149e18c1e 0x58c26649e38e3a) (w 0x279e15282de93cb 0xcb412849e98c22 0x77c29a49eb864a 0x19ce33a867293db)) (q (w 0x1d2423b85e10a61 0x19d638186770e3a 0xb441a2826504a1 0x19de157890905a6) (w 0x1b5c3a4c7430e5d 0x27c60ef822493df 0x11f24f4c33b13d1 0x15ac29a49f38bc2))) (q (q (w 0x185c24949f583be 0x98c2e249f788ae 0x185c49842638b96 0x171413185b09263) (w 0x27e64f782e284c7 0x1c1a487c101121d 0x27f635a89fb8e86 0x50234ac67d0d29)) (q (w 0xdc423b49ff81f2 0x280e06087dc9403 0x19ae336866b0001 0x50a336c67f12f1) (w 0x15ac1e449798d1a 0xdc44364a0580c2 0xdc443e4a0790ca 0xabc1674a09910a)))) (q (q (q (w 0x1ade33e86b69417 0x1b62506c7090452 0x84c12846d98cfa 0x25f6063897c941f) (w 0x90a33ec67d0d9d 0xbcc4ef46cf93ae 0x1af635e824293af 0xfa24efc0610791)) (q (w 0xc84128470f8e1e 0x17d416a4321864e 0x1a32193c32b131a 0x50c363c6c70efa) (w 0x284e48687029423 0x7de163826503ed 0x1aba50ac0c10fc9 0xbc1684a17921a))) (q (q (w 0x286e13282d09433 0x287630480c70581 0x1c124e3c611138d 0x287e34887058ed6) (w 0xad2501c0c71405 0x278c23e42b5815a 0x28861798a0a93c7 0x11f2511c5af0a81)) (q (w 0x3fc1724a2586d6 0x18643144a278c22 0x28ae48c81409453 0x2516c9650d19) (w 0x289a332c6670cca 0xbcc31446678686 0x1ace3b586b2945f 0x248c24c4a318d22))))) (q (q (q (q (w 0x115c30b81070d4e 0x28d64fc84989467 0x287251bc65f1209 0x28b409e4a398cfa) (w 0x72c50e4a3b88f6 0x40c0a04a1d838e 0x67e0cf890e947b 0xb92347c7770d1d)) (q (w 0x2782487c6170672 0x176416e4a3f88ae 0x197c46842dd85ca 0x2906136832e85cb) (w 0x89a521c65f10b9 0xb8a522c1df0ad6 0xafa33fc67f0da2 0x173c4cac693132a))) (q (q (w 0x287e50f8140948f 0x29263a1874d0a6d 0x1b44525c7810d59 0x28d630b8a348da3) (w 0x254e30480cd12a5 0x279a526c2fd0c5d 0x11842524a4f8672 0xc3418585fc94a3)) (q (w 0xbf403d815694a7 0x295e4f7849894ab 0x18b252cc61705ce 0x12c44344a5b85f6) (w 0xafa52ec7b910ce 0x27f41e44a5f92be 0x1841b884bb0452 0x29861b5848a93fb)))) (q (q (q (w 0x298e06081a51465 0x298a532c461090d 0x17542984a638962 0x299e3c087468bab) (w 0x29a616085e30a65 0xcec07f8a2b144d 0x28ae2588a32944f 0x196a519c0610451)) (q (w 0x1252535c54f0bb6 0x29b625b839b09ee 0x29be24c85e10a9d 0x120a538c0c10fbd) (w 0x11ea539c62b0bda 0x1ddc3c14a7589be 0x18642b8862894ef 0x914124834894f3))) (q (q (w 0x15bc294855e8493 0x28645104a7b8c32 0x13ec2504a19855e 0x11a42534a2188ce) (w 0x1e7253ec623024e 0x1d6253fc06100b6 0x181423e4a818e86 0x1c1e54087069507)) (q (w 0xbb2540c77d0ea5 0xf22542c0490096 0x17842a94a879426 0x2a2e01981f89513) (w 0xb4a48ac9150791 0x2a360728157004e 0x1cb417385e50939 0x177c1734a8f8daa))))))) (q (q (q (q (q (q (w 0x1dac3c186d50cb6 0xb9e3aa87570eee 0x178c3a187590aa5 0x184c24c8a590e5e) (w 0x43427b8a8e8e5f 0x110c29047838686 0xb9e173855094b3 0x14c2547c7430e99)) (q (w 0x16743254a91933e 0x1d5653b87549527 0x218c43989290ff1 0x1d5e3b5875690e7) (w 0x11f238eca810e39 0xefc22b8a07095e 0x29de21e851e9253 0x147a540c5010a3d))) (q (q (w 0x146a54ac43d09fe 0x292c3a84a9789f6 0x292e2c288b28ea3 0x1c8a4e4c0751391) (w 0x3e417647239492 0x1dac3a54a4983fe 0x55401281508e97 0x19342fa82d0804b)) (q (w 0x14da3b5c47d0162 0xb440eb85f51526 0x168c32542d785ae 0x14d453387269533) (w 0x14941cd83710932 0x2a6e022855e94cf 0x148254ec0e9090d 0x19cc0004a9f880a)))) (q (q (q (w 0x2a8627d84a28ce7 0xd22551c39b0e5d 0x7cc1694307860e 0x11dc0b8818c954b) (w 0x1ddc38d86a108fa 0x125c393872b0f02 0x181422b84af06e2 0x242414082ec82e3)) (q (w 0x14942a846a1855e 0x242435083068e4f 0x1dde50d82d28e57 0x4ce00280030265) (w 0x18ac484c5e90c99 0x278e4f183c89437 0x154a375c6ed0dd5 0x1caa553c39b0a4a))) (q (q (w 0xabc16886a10cee 0x1cae3098aa68cef 0x1f4a547ca8f0d25 0x12bc4854aa78cba) (w 0x2aae273851a9553 0x29d630480cd14e9 0x1a92556c39b0925 0x1c8c23b46a58dda)) (q (w 0xfa44ee86f08e47 0x2a2c16949dd86fa 0x24bc2fd85a90b46 0x17ee07489470916) (w 0x251e406810d1115 0x2a2e32485f10a89 0x2abe404810d110d 0x2ac645f837111e5))))) (q (q (q (q (w 0x73c015826703f1 0x19062cd864084cf 0xef22dfc5970b7d 0xd941dc43bd86ca) (w 0x14ae1b4852a8773 0x11aa1dbc365076d 0xd8c1c9446b86ce 0xe361b1838c8727)) (q (w 0xe421c7c363071d 0x74410c439186c6 0x86e0e8821a8433 0x16c21ddc3650775) (w 0x73c0fc45b18b2a 0x7d60e781f483f3 0x7f20fdc1cf03f5 0x165c4dd41fd839e))) (q (q (w 0x7de0e781f69377 0xad2559c61b0c4d 0x187451742b58616 0x16862c685a08617) (w 0x842107c1c9041d 0xd6c1be42118392 0xe961ae83a486fb 0xe9a1d4c35d0751)) (q (w 0x71c0f343a786ba 0x16de2c785b683cf 0x149a1bdc35b06f5 0x18244be45278b22) (w 0x28661798a1892fb 0x1caa517c4ad147d 0x184c483472b8aca 0x25fe17a897e920f)))) (q (q (q (w 0x29b24fac60713e9 0x4344874a3f8202 0x1e0e3088782921f 0x2472536c19d144d) (w 0x15ac4fe491d87ea 0x29ae3068a6a93fb 0x299a173c61505cd 0x71c0f44a678c26)) (q (w 0x19c6338800083d3 0x2334c6690001 0x1a1405040018cde 0x19be35c82428143) (w 0xc12121c6bb0485 0x1b7418246858db6 0x1ae638583e8860b 0xfa235dc70d07d1))) (q (q (w 0x1c4c1f446db8e22 0xfa638a83e88dbb 0x179a293c7450a4d 0x1dcc2f3470b8ede) (w 0x179e3b885e68e1b 0xc12342c7810d09 0x1df438543058efa 0x1a4e3a186928e17)) (q (w 0x282351c7430d45 0x1bb434f40a18e86 0x19be3bc866e8d3f 0x1d7a35cc7790d71) (w 0x1dec33446ed8ef6 0x90e3bd82428cd3 0x1bc235dc77b0d75 0x1dd437d46f18eea)))))) (q (q (q (q (q (w 0x1bce3b386f28df7 0x1b6a000c7670001 0x1cf437a46db8ece 0x1bf639e86fc8deb) (w 0x19c2388c73d0e6d 0x1cf436e46718e7a 0x1a0e37086828dbb 0x521f8c3f10029)) (q (w 0xd8c00a436786ce 0x1b86454801486c7 0x521acc3590029 0xda400a436586ca) (w 0xfb61f6801486d3 0x521fac3f50029 0x228400a47139096 0x1cde44880148e2b))) (q (q (w 0x5239ec8950029 0x22c400a4743915a 0x1d7e44c80148e8b 0x523b3c87b0029) (w 0x1efc00a476f914a 0x1dce44e80148ee3 0x523bac8630029 0x4c1fb40158fc6)) (q (w 0x1de640f83f68027 0xfda004c00907ed 0x20ec3bc400f801e 0x14ae0ea852a87ef) (w 0x1b8215ac1d30569 0x20741ac46e19072 0xda60ea836886b3 0x1c4a293c1cd0a4d)))) (q (q (q (w 0x20cc38a47139026 0x1cde41187368e2b 0x1d0a39ec8270e79 0x210c3a24743907e) (w 0x1d7e415875e8e8b 0x1dba3b3c81b0ecd 0x1ed43b8476f906e 0x1dce41787728ee3)) (q (w 0x523bac8170ee9 0xfbc48e40158fb2 0x1dee2b28a668ef3 0xd5a3bec1df14d1) (w 0x1a2619c89310d12 0xaf23c0c1df0a6d 0xd9a3dfc1df1316 0x12142458465070a))) (q (q (w 0xc5c18c87f28fc7 0xaa415386ce903f 0xaec15f81dd1073 0x15ec1c183da83bb) (w 0x7e2425c44d1077 0x218e1698777004e 0x181c4c8890d0f7d 0xce408682e08f7f)) (q (w 0x224636c82e090f7 0xf6244ac36b090d 0x260a44cc44d0b12 0x14d42c6825907fe) (w 0xe6c437489d8a66 0xe7433548a190ca 0x117624b849508ba 0x229647a83711181))))) (q (q (q (q (w 0x22a619e83391119 0x145a0f6c1ed05a5 0xc5c34448ad887a 0xa9452f89308d13) (w 0x4543ba48b18672 0x1d2c299491d823e 0x3e4253498b8d96 0x29a6377837a94cf)) (q (w 0x275622d845913a9 0x11e255ac0c108f1 0x30455bc143145a 0x26dc15f4ab989b2) (w 0x1b3a4dbc99112ca 0x7e255dc2030412 0xb3c168802f04d2 0x2af6328864d0bea))) (q (q (w 0x129a55fc0fb0cd5 0x81c3934ac18be6 0x50416d82289587 0x78415586ce958b) (w 0x892563c22705be 0x2792564c1c9038e 0x2b2e31e850508ce 0x2b12566c4cf07d1)) (q (w 0x19ca562c6b70d2a 0x50406280b70206 0xab41704acf8286 0x11da569c0fb15a3) (w 0x18fc3264ad5899e 0x2b66205808895af 0x149456dc2070aa5 0x2b7e077848495bb)))) (q (q (q (w 0x19c2570c0f10909 0xdc41e64ae38166 0x3c3a24ae580c2 0x20c2573c9030012) (w 0x2ba60e381cd0a66 0x63255fc103157d 0x2c42424aeb8d4a 0xd7c1ad847695db)) (q (w 0x2bc63ae85a095df 0x964579c58d0d72 0x2bde19f82de95eb 0x2bda57cc2590b41) (w 0xd6c5024af78556 0x16442994afb86ba 0x165c14189d895fb 0x178c2a9459783a2))) (q (q (w 0x7240e3822695ff 0x2c0e01e85529603 0x9ce13b82730e4d 0x15602a80c50285) (w 0x2be201dc03b1605 0x1494298427787f6 0x2c1603082269607 0x2c1e1fe84010a6d)) (q (w 0x2c2616a85f50c99 0x14da585c4010a61 0x16743244b0d95f2 0x2c4603083ca961f) (w 0x28f257ec58d15f9 0x7c1134a3d809e 0x4c00787149627 0x1acc1144b158012)))))))) (q (q (q (q (q (q (q (w 0x28c41154b178d22 0x16442984b198286 0x4c1b24b1b8b1a 0xa1c14686be963b) (w 0x24007875e963f 0x25a46dc8db0026 0x4bc2534b218122 0x11da591c623075e)) (q (w 0x18fc3274b2588b2 0x2ca630a8ac2964f 0x89a595c7510451 0x14941038535142e) (w 0x2cbe1038226965b 0x159c561841b0aa5 0x106e10386150a4a 0x942561c3950945))) (q (q (w 0x18fc2af85590506 0x194432685a90be2 0x2cce2d9865a9663 0x230259ac2f31309) (w 0x2ce60308b378cbe 0x2b4a59dc0dd0909 0x28640fc4b3d9232 0x1582505c2f31416)) (q (w 0xd441144b3f8b76 0x23d25a0c6910d66 0x1240984b438cbe 0x118459d84a50942) (w 0x197c4464b458c36 0xf2259acb35168f 0x3c4382848706d6 0xe540a083650d22)))) (q (q (q (w 0x129425080f90256 0x2d2630d84611676 0x2d225a5c009071d 0x23d446088430ad6) (w 0xb6409a8b450cbe 0x2d2636c875a968b 0x24660a0891905b9 0x2afc3358b3d0281)) (q (w 0x2ce45a282e4967b 0x116456a4b45966a 0x2c7c21884330dba 0x1acc382822915ca) (w 0x1814346869112ca 0x2b9236ec3710ad6 0x2cb438483a90862 0xd440ed89fd158a))) (q (q (w 0x2b3c55f86ff0d7a 0x1b740a08a3d00aa 0xdc42b586050dbb 0x2b125a6c337066a) (w 0x2d3e58d874f06a2 0x2d3c42088af1699 0xdc42b586050676 0x14c413b8ae4969b)) (q (w 0x1b4c36a890d0e0a 0x1d8435e82ab05be 0x185459681e1167a 0xdc42b586050a4a) (w 0x1ab213bc9190206 0x8a4155866d8cda 0x2cf40ed82770d7a 0xdc42b58b2d03c2))))) (q (q (q (q (w 0x185448c81030c0a 0x1ac6358835684ef 0xa1c18f87618452 0x2cf436f82770482) (w 0x185459681e103b6 0x40c1b8856b0c0a 0x15c431342419232 0x198412088fb04ef)) (q (w 0xdc455c861b056e 0x22aa18fcb4d0cbe 0x2c40eb84d7064e 0x25940a1822715de) (w 0x1c2438186950d6e 0x15ac3028afb0fc2 0x1c9a193c3711572 0xf2437f83a90c2a))) (q (q (w 0x1a544d689fb159e 0x2c6c3a787470e9a 0x181418f83e50b1e 0x246408183710ad6) (w 0x14d218fc327169a 0x71c0e68b01142e 0x2c7c0ed822a864f 0xea437c86fd0486)) (q (w 0x1c1457283c90862 0xb6c0a086910d66 0x15ac1b88327066a 0x81410082070c0a) (w 0xb6e0098ae68487 0x2cc44c683b10c7a 0xcac4c989031086 0xb6e48182da8763)))) (q (q (q (w 0x1fd447d85710761 0x186c330865f120a 0xc9c18f82071572 0x181459b856b06e2) (w 0xec607f8918863f 0x2ce45a2831f1685 0x1184241431f966a 0x135e1b582e507cb)) (q (w 0x28140a0839514cd 0x2b1435a87090d26 0x23442b584610452 0x1ad630d83511182) (w 0x1a540a180b10d81 0xe544608a050e12 0x3e44688461094e 0x135c32f86b51232))) (q (q (w 0x23ea26bcb430c36 0x81c32f8ab30ae2 0x135e59a8b3909ae 0x2be426786751409) (w 0x1bfc3b183e90752 0x19d62b583710c0a 0x1b721d8c3390761 0x15ac1938335066e)) (q (w 0x2b1a35ac60506e2 0x8a41468af90baa 0x1c0c36c86b7121a 0xf742188ae50e12) (w 0x18141b8856b064e 0x10cc3a085128bab 0x281433a870509aa 0x1bfc1b883a913fa)))))) (q (q (q (q (q (w 0x2b941438a0c8ceb 0x1d8c33a84310baa 0x246408180fb0ad6 0x78435982268bab) (w 0x175456786730d22 0x90448c80fb0206 0xc9c55c86610d6a 0x90630283710ad6)) (q (w 0x2c2210fc21f1619 0x8ac1ab81d7061e 0x1bac35b890d043e 0x10c457287090e06) (w 0xdc4302866107ba 0x10cc289421f8ad6 0x275456a451389aa 0x25943a0851307d2))) (q (q (w 0xea450287030e0a 0x2c437f8763043e 0xc9c0a18055159e 0x81c30283710ad6) (w 0xadc1208243040a 0x11dc06289d480ab 0x144c2888431156e 0x2594382873f079a)) (q (w 0x15434686910d1e 0x15ac1938241040a 0x2404457890506e2 0x198427382b71182) (w 0x15632f88f50c0a 0x135a10fc32b1325 0x2ce459a831f00aa 0x81c595855280ab)))) (q (q (q (w 0x9062b385250c2a 0x1b5c121c6930275 0x15425e8b36863f 0x8a4518814080ab) (w 0x1560d78054864f 0x2c7226bc90d0a61 0x2b6a288c3ab075e 0xa0c10c45138c2a)) (q (w 0xf6210cc55f0ab2 0x166429545d588a2 0xf6401483d28b33 0x1ad61c983d28ceb) (w 0xb7236ec91705b9 0xc3c54946df81f2 0x1c9e2c286268dfb 0x26202ac61b00aa))) (q (q (w 0x237a04cc299011a 0x15602a873f8cbe 0x1d0632682c90909 0xea2368c6d1044d) (w 0x167c29843a98dfe 0xb8237fc5ff06de 0xe3a4fec0ff0672 0x269c23b4a0d8812)) (q (w 0x82c16f4a178e9a 0xb8a518c615066e 0x19c455f8a67841a 0x153a549c6bf0d7a) (w 0xf1a20bc4170826 0xce416e4ac5872a 0x18545494ac781fe 0x155e2ab855a9527))))) (q (q (q (q (w 0x2b3e28184390a3d 0x217256ac4230779 0x168c3244ae78cba 0x2c06573885a95df) (w 0x11fa586c30902d5 0x2403e4b1d823a 0x1f62298447001e 0x129a54dc0431535)) (q (w 0x12824d8c1231362 0x2b16273850f158a 0xee2595c06f06cd 0x2ce62528b358846) (w 0x11a630d8469094e 0x1a40db811902a9 0x6de521885280d3 0x14f6019853d03f1))) (q (q (w 0x2cf60a8804102ad 0x1bbe33286ef06f9 0x1562391c3710e45 0x181450045578aae) (w 0x2d1629485409403 0x129a5a6c5790c51 0x184c4854b4f88c2 0x2d4e4d6872a96a3)) (q (w 0x2ad25aac42f0b91 0xe6c24a4ab586e2 0x2d6612d8af296af 0x117407e81050ce5) (w 0x153a22ec70f07d2 0x2d325adc49512ba 0x154a5aec5a31282 0x16cc5aa4b5f92ba)))) (q (q (q (w 0x2d861b5848296ab 0x268229ec7770a79 0x14942b28b6386e2 0xac0494b658c0a) (w 0x24e1c184828057 0x29be48989ad14dd 0x11f25b3c44d0b99 0x12ec55a4a919522)) (q (w 0x2da60978b4e956b 0x64e0c981950309 0x11ea0cac44d0a3d 0xb7a261c4c10986) (w 0x12625b5c1c90396 0x1743cd4b6d820e 0x2dbe0cc81bf0282 0x6325b8c5290bf9))) (q (q (w 0x1d3435289fb158a 0x227c4fa856b0e9e 0x128442483b916e2 0xd841ad861b05fa) (w 0x2b1644783390346 0x12e45b9c4851125 0x22ba562c88f158a 0x1b5c351818d09e2)) (q (w 0x3e40d1833905c2 0x120a5bac8790c2a 0x24444498b77870a 0x2dee19d88ae96f3) (w 0x2de4362891705c2 0x4743f087bd062e 0x5645ba87fd02c6 0x1294055835901f2))))))) (q (q (q (q (q (q (w 0x12841d688a30c2a 0xa9426384c90c36 0x146c44d4b7590f2 0x131c5bacb7516f3) (w 0x1b04018848296fb 0x1a4c09e84bb1126 0x227c30382bf0d9a 0x2df444783b916e2)) (q (w 0x1f8418b80bf034a 0x1ef4098818f02c6 0x21e415284cb07e6 0x12841ac82b7056a) (w 0x132426384a501f2 0x2b145bc4b7d8c36 0x1ff40a3814501f2 0x2dd430d84a5023a))) (q (q (w 0x5642528b7d028e 0x131c26484cb07e6 0xadc15a88790c36 0x131c26484a50156) (w 0x2ac25241458c36 0x2b1630d84c70992 0x2dd624180310909 0x14ac5bec57f0c4d)) (q (w 0x2bea5bfc61b075a 0x24dc44f86910e0a 0xee403084bb16e2 0x229c2fe8b7f111e) (w 0xbec3de861b07e6 0x224c3f082f91092 0x159c2a1889e926f 0x1b543ab85530ac6)))) (q (q (q (w 0xd7430a820705c6 0x2ae45bc4afb86c2 0x2ae61ad80610976 0xf3c02a85191135) (w 0xeb44518afb070e 0x17e41628ab9111e 0x2b8444989370546 0x63c0b187e1034a)) (q (w 0x129425080f90262 0x131c26484cb10f2 0x2b141ac861b091a 0xbec3de82f91092) (w 0x22ba0a2c14510c2 0x5144c242c58cba 0xe1e05f813c828b 0x21221d6c1af0279))) (q (q (w 0xf3e17c814100c2 0xd62265c42f0a39 0x13245ba8485014a 0x228c56d88488a33) (w 0xd742b185710b0e 0x146a49bc75706c2 0x12c45b64ab98372 0x2b1630b835f06ba)) (q (w 0x226c5628ab90f79 0x1a9a517c35d145e 0x2ae43de81a50182 0x1cc434a865f1136) (w 0x131c0b187e1145e 0x6640d18b78945f 0x127439886a5031a 0x28bc3fe810d09ee))))) (q (q (q (q (w 0x131c0ac835f06ba 0x224a0d1c33b0c2e 0x225c45781a30a32 0xafa0a2c879028a) (w 0xe1424541a3932e 0x3fc3fe451981da 0x28be229851c8d4b 0x24ce1af835d1265)) (q (w 0x2d2a570caeb0e61 0x140428d4aeb8716 0xd74570849c95f7 0x241ac4ae186be) (w 0x2dfe21e8b718026 0x7d25c0c0cd057d 0xd7456d4b8384d2 0x111c5bf4adb86c2))) (q (q (w 0x2e161c1848696ff 0xd6235ac6750d69 0x1cc25c3c0a501da 0x197c45748919122) (w 0x140c2028aea9713 0x146c29087e30916 0x5b40b581b5170e 0x17cc32686490612)) (q (w 0xd64453881d16ea 0x20765c4889a8fc7 0xd6c4f647e38fc6 0x184445749ed86c2) (w 0xd7c318876d15d7 0x225c3c64d06c2 0x2e2e2908503080a 0x244c5628afb112d)))) (q (q (q (w 0x225c6c9110d8a 0x2ae42908503088e 0xcac4308b8d0f7a 0xc240b6816b036a) (w 0x146a5c6c8a7061e 0x18fc0b681b51716 0x2e3445386510c9a 0x5ac186864c9717)) (q (w 0x2e2444d8b8d1716 0x51443c87e31126 0x10fc28f430d86b2 0x147e33e874e86b3) (w 0x108c25347e38582 0x186c2524b8b894a 0x2e3e17d82d0971b 0xafa5c8c0c11455))) (q (q (w 0x3345c9c76d0d8a 0xd7c15283170c12 0x298c3de4b9586c2 0xd745ca8861171e) (w 0x114c2904b8f96e6 0x6640d0879b172f 0x1ff408684f715c2 0x5645c787e102c2)) (q (w 0x2940568611015e 0x264c00940ad8676 0x2b444b84a509fe 0x2b605580af114e) (w 0x22bc056865f1135 0xa9407f82e0815b 0x17a431880ac8343 0x6e440e40ad8c9a)))))) (q (q (q (q (q (w 0x2e3e05580a502a2 0x2e6605780a50909 0x224c5ca86310c91 0xbec43086171732) (w 0x2e3c17d832f04da 0x2e3e18481610fc2 0x127427384ef16f1 0xa9443d86d70e92)) (q (w 0x434195817d10c2 0x185c5c787fd02d2 0x2de6184835f06ba 0x189c1e8857108d1) (w 0x129c052817d029e 0xf4605580af0c36 0x186c0b4847f1039 0xf4405580af02d3))) (q (q (w 0x2b41848b79112e 0x63435186cc87a3 0xce407f819d1222 0x58419587fd10c2) (w 0x139c360889302d2 0x2bc0528159094a 0x186c184830f0156 0x5a653187e082c3)) (q (w 0x19f448888610656 0xc3c1ae8ac50e62 0x2940b0889716e6 0x2b41e887bd015e) (w 0x2b60a28879061a 0x8ea0a2c9370bcd 0x15a456d4161850a 0x1974455418d8c2a)))) (q (q (q (w 0x21841038a4e861b 0x185417e82fb1092 0x179e4538b7e87a3 0x2b645780ad0619) (w 0x2b82351c61904ed 0x270249bc34309ee 0x41c24e4a638ade 0x682570c35f06ba)) (q (w 0x77c3f141a18686 0x12425247e393da 0xc3445740498942 0x17f4318814496e7) (w 0x218415a82a50c0e 0x14ac529816b15be 0x21e41b0835f113e 0x186c02484c70016))) (q (q (w 0x15e445380ad08c2 0xc2432541458ae2 0x5ac195864e8a57 0x16742f984670a56) (w 0x27b4298804910c2 0xd841ad889f0c0a 0x21242b1861b0016 0xf443de452b8af2)) (q (w 0x18ac45787fd0cce 0x2074103861b0a02 0x1d4c36c890d0a56 0x158c4248adb0eb6) (w 0x14ae17e862a87a3 0x15c4451858707a1 0x21e45b981451126 0x11840244145815a))))) (q (q (q (q (w 0x51455943d18c36 0x199e2d18540828b 0x51643c8aeb0289 0xaf44f6c30f0c99) (w 0x2bae0da851a95bf 0x11f25bcc33b05c1 0xd6c1af8609018e 0x17a42f6874096ff)) (q (w 0x2e56313862f171f 0x192c5ccc2c70a81 0x18bc2f485eb1737 0x15e45cec5a30c4e) (w 0x26340b487bc973f 0x189c31785e905f6 0x139c28b416986ba 0x27dc5d1c42f1743))) (q (q (w 0x1d644fd8749078e 0x5a42c3884915b6 0x185c1ad835d095e 0x5a65cf889f0aca) (w 0x24bc32880ef1619 0x140c0bd8166961b 0x3c28b85210916 0x2c342d385c1071e)) (q (w 0x2e54001800b0ef2 0x229c5cf81691126 0x19220b3c89b077e 0x29cc2f4838f0812) (w 0x169c1c741698c56 0x24bc245817b8b46 0x17a40bf864c961b 0x161c17e862701e6)))) (q (q (q (w 0x159430387e31092 0x2c4430889f02d2 0x5aa0b4c3bf161a 0x5a44c0830902fe) (w 0xc0058779161a 0x59c43082a5077e 0x2e1c38d41699146 0x2c407b847d02fe)) (q (w 0x1824152835b06be 0x1ff20b5c8611126 0x24d427387bd1572 0x12bc1ae89f7158a) (w 0x1b40de815682ff 0x33442487e105fa 0x2dfc23e818d0f7a 0x1ca439689650eae))) (q (q (w 0xd6c1af816b02fe 0x12bc44d80030016 0x59c43088930c12 0x5020b3c8a302d2) (w 0x107c285416980ba 0x5ae28d8521098e 0x59e44b816716e5 0x5ac0cc8937115d)) (q (w 0x43444d861702b2 0x145a0acc8970ffa 0x56422685210322 0x1a8c44d8167111e) (w 0x2e2443c80ad028a 0xa9430182be815b 0x56605882be828b 0x12aa0b3c4610d35))))))))) (q (q (q (q (q (q (q (q (w 0x38c242416b8766 0x19321d9c46102ff 0x17cc02444ab8be6 0x5f432647e38bd2) (w 0x2a7e54f8650926f 0x2dba263c4c70a35 0x1712352c1b50d4a 0x3c2f34ac584fe)) (q (w 0x3a41c1848a8bcf 0x1ef40dc87fc961b 0xd7c1ae8b6d1266 0x2dbe23284849267) (w 0x2c9a5b8c00f16e1 0x229c2f34b278b46 0x229c5b845e7887a 0x2dc62328b84914f))) (q (q (w 0x26d25b9c1a50279 0x1340a749b589f6 0x68c23e4b7f81f2 0x13ec27f88a68347) (w 0x120c2f98648970f 0x145a5c4c403080a 0x6e42854b9f8872 0xfbc1f58521130a)) (q (w 0xd5a5d2c51705f6 0x1b04149889312a6 0x261417e81491092 0x1f8419c83170a16) (w 0x7040de87fd0f36 0xa9429081990372 0xfac28b8ba510c2 0x161c313495387de)))) (q (q (q (w 0x41c4484ba58c36 0x2ea61528ba795c2 0x26145d5cba505fd 0x184419d8ba9112e) (w 0x21e43de82b7115e 0x21e44a9851709ce 0x2b6c2b888a29753 0x212436a8757175b)) (q (w 0x1ff417c856313fa 0x186c28089850c4e 0x184419d8ba7112e 0x254c3de88af09ce) (w 0x25c402d8848974f 0x1a940df888f0f36 0x12c45c8849b0fc2 0x1a960cc810706ba))) (q (q (w 0x17b444783cf0c55 0x2c4245848506fe 0x2b6c45147e1827a 0x17b4313895b0ac6) (w 0x25c41bf88490906 0x224c3f084b7111e 0x1d5c29081990d4a 0x41c398872d0d2a)) (q (w 0xdfe4a987bd15c2 0x120c20486510619 0xc3636084610592 0x1a962b189ad1759) (w 0x224a1e7c4bb079d 0x161444783cf061a 0x67442486a50d16 0x1ff445782f901fe))))) (q (q (q (q (w 0x186c28089850c4e 0x2e9c2ec837f112e 0xc3627389530f7a 0x15c4447818d1145) (w 0xc3428b437f8b0a 0xc3643c8ba910c2 0xd0c08689cb1261 0x1a9645787fd079f)) (q (w 0x139c1af835d09fa 0x229c28186a48fc3 0x139c1af835d0fc2 0xb72352cb87112e) (w 0x2b8439886d916f6 0x21243de8207020e 0x1a9443082f905f6 0x18542738b87112e))) (q (q (w 0xc3435188a30a2e 0x12dc3de430d90f2 0x1ff429089330372 0x261444b88af0f06) (w 0x81c3ac87570e92 0x161c4478849031a 0x1854186862f12de 0x21e41ae86a31146)) (q (w 0x18f42e08648831b 0x22ac0c686270bce 0x13342f342c5858a 0xb142f485ed015a) (w 0xdfc31340ad831a 0xb7410388a30c32 0x1cc439686d90eae 0x1ff40868343093a)))) (q (q (q (w 0x229c30b84fd115e 0x139c5c3841f112e 0x21e41af835d015a 0x1f84430430d831a) (w 0x18ba1bfc61705f2 0x229c1bf85e78b0e 0x186c44b80ad083e 0x21e41868849058a)) (q (w 0x2b60c68447031a 0xaf20c6c2fd1309 0x26b42a942c58632 0xdfe2c28ab2861b) (w 0x272056c0ad1039 0x4fa352c44b010a 0xcac4c047e1945a 0x173421085c68ffb))) (q (q (w 0x21e61c183d2903b 0x1282451c5bd0b8d 0x3e417148a78772 0x254e1c183e49267) (w 0x12924e5c2f70c59 0x2e0c29f4adb88ce 0x2dee2fb8ae18a86 0x2dc25c1c44d07b5)) (q (w 0x1bc0aa4b7181ae 0x2e1e0de815080df 0xbba265c4e70995 0x2c3c2984ba78c46) (w 0x2eb615c870a9753 0x8aa5d7c5850c59 0x3a41694bb18526 0x10c02289b09767)))))) (q (q (q (q (q (w 0xfbc28440438c46 0x26c617b898887df 0x18744e54bb5815a 0x2ee63118a50976f) (w 0x272a5ddc2f70c55 0xd5a5dec61d0afe 0x12bc4674bbf8526 0xe4a5e0c8bf11ba)) (q (w 0x2f0e1e986750812 0x1cf25e2c0c70d4d 0x233400780090026 0x354072873c919b) (w 0xcd404f86ce978f 0x2f2616f8a3105c6 0x272e31185791395 0x27ac2dd82970b8d))) (q (q (w 0x1141de4bcb8ca2 0x10961e983db084a 0x1cac1cd82210791 0x100426083e8979b) (w 0x99401981f48803 0x17c45e7c5410a7e 0x2f462d189810c92 0x153c2a98279041d)) (q (w 0x9e60d789d0841f 0x173e2e985cf05c1 0x274605d80cf0ce5 0x2400780130ee1) (w 0x119c4da47cf8f9e 0x185c49582e0936b 0x2f4e4898917020e 0x263a41cc839057d)))) (q (q (q (w 0x15d441a498f8232 0xbcc40c860b0c2a 0x2f564e388408aeb 0x1e4a5ebc6ad122e) (w 0xa4c02683950baa 0x1d5c56482270aa6 0x271c2b386d50d66 0x189c30c8841106a)) (q (w 0x72c0e485750b0a 0xbcc40c81cd038e 0x21022bac2f91022 0xb122eac90b09da) (w 0x2aa2162c1c70396 0x24c408686d70e92 0x180c1624aa98c2e 0x1dee22b877a858b))) (q (q (w 0x67a4c4c2f31311 0x21020cfc0610736 0x154a5ecc83d0cba 0x7340e486130736) (w 0x2f7609184a697b7 0x14d20f6c0f103d9 0x7340e38bdf86e2 0x2f8e02d814297c3)) (q (w 0x2d125f2c2fb1309 0x7245ea4be78b46 0x16144104be98396 0x2f825f5c56317b6) (w 0x20c441088250c0a 0x161c2bc85850bf6 0x1d4c4868563038a 0x18bc30c883517d6))))) (q (q (q (q (w 0x7165f288290c56 0x7122fdc1c1172d 0x270441a41c585f6 0xbe440888210ad2) (w 0x2a625f5c5630c5e 0x189c4188bed8bd2 0x158c3178beb0aea 0x20c42f5866697d7)) (q (w 0x2fac16385750c4e 0x20c25f7c5630c5e 0x15a42b5883517ce 0x2fac1638bef1042) (w 0x158c31782f91022 0x2f5e5eb822697cf 0x2f9c0e381cb0392 0x206431782f91022))) (q (q (w 0x2e443eb4beb9312 0x14844c688290332 0x20942f4861b072a 0x113c5ca862707b2) (w 0x18402d88210f26 0xbe44088beb009a 0x1ecc4c488190c5e 0x1f5e2c28793838a)) (q (w 0x245c5cac1cb17a9 0x208403082270d5a 0x71c0e48be70fae 0x262440c81c50f66) (w 0x2f5608382e28faf 0x14d4412836b14e5 0x1d245b685d108ae 0x12dc3a98759121a)))) (q (q (q (w 0x20a430a872b0736 0x26144108831106a 0xbe42c585810aee 0x2f9c3c987d71022) (w 0x71c0e481c50f66 0x7164c48819039a 0x179a3c9c9851051 0x18542ea47d785f2)) (q (w 0x71441684b5106a 0x17564c48819020e 0x209431385ed1709 0x1d2409e80b10baa) (w 0x41c17186d70d26 0x6bc0e581c9096a 0x20d430a82fb0f66 0x20b431785751062))) (q (q (w 0x15d64c48819038a 0x15d62ba8ab31051 0x20842b4806117ad 0x72c0e488350aea) (w 0x18bc17d87b3038e 0x262440c87d71022 0x2f6c41045759382 0x1d5c2b88585106a)) (q (w 0x2fa42ba85630daa 0x1e4c2eac9891032 0x1ecc2bc80548f27 0x15d42ea879305f6) (w 0x71441687d71022 0x15d62c38628838b 0x2f622eac4090719 0x17bc5d941c5838a))))))) (q (q (q (q (q (q (w 0x84c59f47938c5a 0x20544c882c48427 0x72458242c5838a 0x1614410882d838e) (w 0x187440886270ac6 0x29ce16286af05ea 0x7245398bd51031 0x29ce16286d30396)) (q (w 0x2062582c9e91081 0x72416286d3172a 0x29ce53987b305ee 0x20845ed8a791069) (w 0x29cc162875312de 0x18745828818967f 0x29cc59f85630c5a 0x20540e482c50da6))) (q (q (w 0x26bc5f042c5838a 0x208441888350e56 0x7242c285790ae2 0xbd43164a738ac6) (w 0xc3c4d54b3f8c3a 0x20845f08830972b 0x2b241a582bc97ab 0x1b6435b867d16d6)) (q (w 0x210436989e896d7 0x72c0e486310e16 0x2f5e0e28815039a 0x18240e381cb15bd) (w 0x2c1256fc1c5102a 0x2b7c582c6c5122e 0x205430481c917ae 0xb1441e8457038a)))) (q (q (q (w 0x20543048a7295bf 0x206430e8627038a 0x245c4f44a7395be 0x2c415d8adf8d8a) (w 0x121440c8841061e 0x17a42f6861d0c9a 0x20540e381c90c4e 0x20f45398825038a)) (q (w 0x17cc2444bd7858a 0x2c4530464f8c9e 0x2f662bc8bd694c3 0x20d441687510e55) (w 0x20c42c285711042 0x2f5c2b181c917b2 0x193a5edc9b10f66 0x2c4187859d06d6))) (q (q (w 0xb0415e8ae90a6a 0x1d6c3a9867d121a 0x20c441a86070e56 0x162c2c085771042) (w 0x7340e381cb0392 0x29cc41281c5102a 0x2f5c2b182c5107a 0x193c5ed88108c9f)) (q (w 0x71c0e58b6a95d3 0x20642b181c5102a 0x193c4088bd715d2 0xc3c58282bc8c9f) (w 0x72c0e485f30c96 0xb1441e8ae91032 0x193c3a785330b3a 0x2f5c2b181c7039a))))) (q (q (q (q (w 0xb160e288150c0e 0xb04362891717d1 0xdac16284870162 0x72c327874f0a6a) (w 0x29cc41281cd038e 0x2f5c2b18ae91032 0xb160e288150c0e 0xb161628bd91061)) (q (w 0x1482327c4ab0909 0x18dc385441f883e 0xb143078840907b 0x21062b58be0858b) (w 0xbd450e8b051031 0x161c0c686290f66 0x186c0e288150392 0x2f52539c2c51052))) (q (q (w 0x189c2b185790b0a 0x20a430d86cb0e96 0x71440a8609058a 0x279c1a58ac895d3) (w 0x18543a786d90d6e 0x20c441088351082 0x15e42c285711032 0x261431382f70ac6)) (q (w 0x2ba415e8a1d0f66 0x186c0e381cb0392 0x204430482c51052 0xd2e0e2881514e6) (w 0xbdc2a986151031 0x20b429a87b30782 0x26b4359874b044e 0x71c0e486c50d96)))) (q (q (q (w 0x71440a8607039a 0x72457682c08393 0x20c441088350c0e 0x158c2bc85850ae2) (w 0x71c0e589851566 0x209423081c5102a 0x71616288290696 0x20a40e28ba51021)) (q (w 0x10842df41c5858a 0xe320e3c5c70b9a 0x111c2e641c98066 0x2b0c2a941cb8b4e) (w 0xb160e08a2e839b 0xad40b186410bf9 0x2ed43de416394a6 0xd2e1b08526856b))) (q (q (w 0x2f1a1b0c4611719 0x18642ab452781d2 0x11fe30d847e8aaf 0x10023d9c62316d1) (w 0xbec3c944018b1a 0x84e2b982128f27 0x1e023dec61710f5 0x66c34447818c0e)) (q (w 0x11a600584688d13 0x1dea408c61716d9 0x18244db477b895e 0x20662b58ae4902b) (w 0x29ba03ec43d00f9 0x181c3be48218c26 0x20962b38b2c8efb 0x15822b9c5731795)))))) (q (q (q (q (q (w 0x2ca22aec55d0bd6 0x119459d45618ace 0x1dee302877a88cb 0x1f240cc4bb1031) (w 0x15e45e8407d889a 0x274456684769053 0x10cc218805313aa 0x71406783c70792)) (q (w 0x133c26a83e88867 0x77c3038534905b 0x2f457148318a4a 0x24b44c640bd838a) (w 0x274c3e0483581de 0x2eb423e484194fe 0x27c01d86ce90f7 0xb0415e82750606))) (q (q (w 0x19f44f382e3044a 0x185415286d90d6e 0xaf213ac1c5040e 0x19f413a822504aa) (w 0x95610382a50d6e 0x9cc13d866d0449 0x158410386150ace 0xec04f867084e7)) (q (w 0xb0429a82e30042 0x1ab44c8890d122e 0x2b415286070d5e 0x77c30a852505b2) (w 0x9d60e282070ace 0x19f412a80190581 0x95616c80ad054a 0xdec319845b0e19)))) (q (q (q (w 0xf041ff8af90ce2 0x14d4299889d003a 0x89401c82550e9e 0x1bd43ae8275044e) (w 0x2b430386bf0cde 0x159c2a9841b05b2 0x9cc2928615040e 0x15842c781df054a)) (q (w 0x117c386427b838a 0x275438643038c76 0x2bcc378863506f6 0x117e0e283ff0e1e) (w 0x1c34332845914d1 0x9ec22f863b0606 0x14cc1e083ff04b2 0x181c12a874f0a6a))) (q (q (w 0x163c20d82d9015a 0x89c01c82250ac2 0x185410385670aa6 0x1db212cc1c50a4a) (w 0x71437743038696 0x140da816c88bf 0x99c0fc81870312 0x5b631e898c800b)) (q (w 0x14d2133c71d0e55 0x1c143a58633979a 0x280438d8721135a 0x181429284af08ae) (w 0x18ee20486508c6b 0x17bc54e853d1765 0xbec074862b0bda 0x19b649188108a7b))))) (q (q (q (q (w 0x280423e89d11059 0x2cfa337c1c50c12 0x147c29a46cf8b0e 0x242a377c6070582) (w 0x153a378c13d1246 0x1bd6292854f8736 0x2c5238ec107027d 0xca4328475d91e2)) (q (w 0x45c3a2489d8b52 0xc07b48f18242 0x1cec27c40f78016 0x13e645789010d76) (w 0x1cee309839b0931 0x185c3958b4905c5 0x42c15682e29247 0x199434380d0925b))) (q (q (w 0x13bc46f40d1838a 0x13b440744ef89e2 0x146a277c4ef1006 0x43c068441f883e) (w 0x1472278c1070216 0x43416e4687888e 0x10fc00449b78686 0x6740a049d38892)) (q (w 0x7140ee4a1d8202 0x294e0e28aba83bb 0x2332c1c50cc9 0x7143344001838a) (w 0x27560e289d48cd3 0x19aa339c1c50ce5 0x714338466b838a 0x1afe0e286be8ce3)))) (q (q (q (w 0x1af2240c1c50901 0x7144c146bd838a 0x29a60e28b1e9307 0x2a4a537c1c5157d) (w 0x71422e4a73838a 0x29fe0e28bc888bb 0x274241cc1c51071 0x1aac10841c5838a)) (q (w 0x19c435f42118ce2 0x23540ef885093a3 0x14cc1ff85a09527 0x77c30385251062) (w 0x2aee3328680953b 0x2232354c6710d51 0x14945b14abf967e 0x2b2630c88fa9587))) (q (q (w 0x2b3630b81070de1 0x4c004800f0ee5 0x11142e248e791ce 0x19cc1f44ae38b4e) (w 0x10c41cb83c695cb 0xb8c2f185508863 0x6440c44551935a 0x77c1604187830e)) (q (w 0x2ba62fa86488323 0x2c1642784bb1099 0x2c5606380bf0fcd 0x626137826d0311) (w 0x14c2137c1d1141d 0x48c5dc4a0f950e 0x2c7e258890a950f 0x1bc2088c6690221)))))))) (q (q (q (q (q (q (q (w 0xcba378c19d0202 0x2a92126c245049a 0x2e02072c0e505e2 0x2b92552c609062e) (w 0x39c2454b2986da 0x41c1704385870a 0x8aa596c2a50c2e 0x1bec1d34b3b83be)) (q (w 0x43439743a78e1e 0x55405181568df7 0x279e10389e696c7 0x2da610380ff05b9) (w 0x229a5b5c695027d 0x229e30d83d108c2 0x153a5b6c57f0c5d 0x97413d454f8bc6))) (q (q (w 0xa944f382bd067e 0x26b448b89910c1a 0x1abc48685330d5a 0x2e062b3852503be) (w 0x166c3244b8d844a 0x114c2e245958b2a 0xc405283648b37 0x134c26e870e814b)) (q (w 0x2dd2068c66b01a2 0x165447f4bad88c2 0x38419845958cba 0x240a167c2cf05a6) (w 0x181c5c643318b2a 0x16562b3820703be 0x19247fc3711061 0x2bfc16f40659576)))) (q (q (q (w 0x2aee36c89ad1207 0x2bfe0ce81010935 0xaea5c6c5690c69 0xe3c2414bb383ae) (w 0x12ec0638814976b 0x14c450983c6902b 0x77c30382bc9773 0x11e02383b8978f)) (q (w 0x1af205ac0b514e5 0x13445924a6f94de 0x19c45344b2586e2 0x76c146822a9793) (w 0x7841bc85349797 0x14433486c2979b 0xf3214ac29500ae 0x81433543cd80c2))) (q (q (w 0x41433946c38d7a 0x9541134bd181fa 0x258a12ac1df0a4a 0x76c35f496386e2) (w 0x19cc1d1849897ab 0x2c2c23b4bd797a2 0x6b40334b0b86ee 0x1b6c39a84e280cf)) (q (w 0xf8e1f184e28db7 0x1584496858f15c9 0xcac3fa4bd9840e 0xf044ee4bdb9302) (w 0x126409f8419003a 0x11f41fe8b1f0986 0xaea4eec45708f6 0x138a5f0c1df062e))))) (q (q (q (q (w 0x78c15d43e787ce 0xe40334be7862a 0x2fa60dc897a80cf 0x2fae2d1857b0b99) (w 0xbc607082f11345 0x268e1b9839715c9 0x32c26984dd15c9 0x2c4e00c8b128197)) (q (w 0xaea144c2890d79 0x16825f7c1d9062a 0x77c3be82bb04ba 0x1bcc1cb837c84bb) (w 0x138c39987350d72 0x25ec45f437d87fa 0x1ae60de897a8b43 0x1c3a1f0c3e107cd))) (q (q (w 0xa221f3c4db09a2 0xf741f14289851e 0x11f41fe845e851f 0x13f416d43e388f6) (w 0xc3c5d98a8a88bf 0x268a268c5a31302 0xb6a1b6c36d073a 0x6e43ea46f38c7a)) (q (w 0x74c0e882e88e6b 0x76418e82ba9347 0x2a2e08580a0863b 0xb8410386590605) (w 0x1304271430385c6 0x14c1e44b07960e 0x81c2aa4053873a 0x2ece2f8853e8aab)))) (q (q (q (w 0x32a5f8c5eb0a7d 0xa4c3c640b98172 0x196632c876c8197 0x2b425f9c56d0a7d) (w 0xab432c8ad18216 0x24ec2948bf28cb3 0x9425f9c86d10de 0xcc44f542518662)) (q (w 0xc86198832093d7 0x2762131c33104c5 0xcc433b49d98662 0x2619880088cef) (w 0x4a007c331001d 0xcc459840138662 0x2d2e1988b4a9663 0x144203ec33100f9))) (q (q (w 0xcc42b945118662 0x274e19889d28ae7 0xa22137c33104dd 0x19ac032822315ee) (w 0x27c0884065856a 0x243ba409f856a 0x2400987668223 0xa2651787988447)) (q (w 0x2f52198c0130e85 0x3c3b74af78ce2 0x172a5eac0090026 0x2fd622685890b66) (w 0x105620c8415078d 0x4424a8c9510e75 0x1c4a088c013001e 0x14ca5fbc0090026)))))) (q (q (q (q (q (w 0x31c3dd4bf98a4a 0x31c3fc4bfb90be 0xec1074bfd8f62 0x2ffe01c8498841f) (w 0xcc6004800f0661 0x300618883150d7d 0x300e3e380c710d5 0x1e3a602c07b1131)) (q (w 0xe7424c4c07835a 0x74c0e782d29813 0x303629285349817 0x280c3d780cd0f71) (w 0x21b406387c8981f 0x30260878c089823 0x6c60d887350fd5 0x94239ac58916cd))) (q (q (w 0x94214dc2970536 0xd5a1a2c347068a 0x33c04f4c13850a 0x305613f89d8813f) (w 0x1114571864b0b9a 0x99432844458b4e 0x29c653887ba982f 0x306622685890b95)) (q (w 0x306e18a81e30579 0x1e3a60ec3e708ed 0x2fda3c7c1bd0382 0x307e52c8bf7801e) (w 0x1fd2111c00f0445 0x15f42e34c2189b2 0x2ca2611c86d1276 0x3143394b2986e6)))) (q (q (q (w 0x14945854c25816e 0x442585c90d12ca 0x124a613c4fd0a06 0x2eca614c39b122a) (w 0x2ece577857d0b46 0x1f3a615c7d10f92 0x149441e4c2d89fa 0x1cec4ae872a985f)) (q (w 0x25144ae873a9863 0xefc43788a10c26 0x1fd406087d292bb 0x1fac06087c69867) (w 0x1f5406087b0986b 0x30e61fe86da986f 0x30ee460858b157d 0x24a261ec74916a1))) (q (q (w 0x28a2494c86d04ce 0x7ac5114c3f8aee 0x31062dd855a83d7 0x1a9a3f0c7e108f9) (w 0x28b622b847d145a 0x1b6a5afcb5f1021 0x140c53b4c4386ee 0x311e0d28a3a988b)) (q (w 0x254622b89511401 0x2594349874913b9 0x1502624c6d30dae 0x942625c5a30afa) (w 0x162411e4c4d8b5e 0x127211ec07b180a 0xe6c5154c4f872a 0x44e089876698a3))))) (q (q (q (q (w 0x30a2629c587157d 0x7c2784c5589ce 0x244c23e85350e76 0x1c0c3808965121a) (w 0x115c292839b078e 0xb5c4cf876a803f 0x6406842d78c0a 0x27dc1e48a01082a)) (q (w 0x1d3448989fb134e 0x14d4085810f0e8e 0x14941cd8ac30ef6 0x3461b8860508ae) (w 0x10563028a170a69 0xfa2380c6051521 0x1b4c170476b984a 0x4fc0338810933f))) (q (q (w 0x41c3498749027a 0x285e5b5873080cf 0x28b2548c32b05ad 0x19ca5b5c0c1034a) (w 0xe8c1f489170cb2 0x28ec26084f50d16 0x69456686a71456 0x1966083861708ae)) (q (w 0x150c2a080310ba9 0xc62f585ef05a6 0x150e1d1820d0e5d 0x19cc03386d715a5) (w 0x315e1ca88108bab 0x21bc45089150e75 0x18145d4491590ca 0xfc36b82dc9753)))) (q (q (q (w 0x6945c880670baa 0x11d41f486db0d06 0x12c422b837706f2 0xfc16e4067820e) (w 0x17560d6892688eb 0x150420181f10719 0x160432485f10a7e 0xe5453d88a08d07)) (q (w 0x244c16e881103fe 0x41c392871b0db2 0x1d5c3c28a6a924f 0x16d4249872d0e92) (w 0x24fa2dac3a109ea 0xc62c081ef0062 0x2bba26bc64509ad 0x2a4262ccc4b0be2))) (q (q (w 0xbe43174a9181c2 0x1916322853098b7 0x19a26bc4d70e51 0x2dac5668a3b09e6) (w 0x7bc6254067834a 0x31460d28c5083df 0x1f4a018c2f90061 0x19844824c5d8962)) (q (w 0x254426b873a98bf 0x197443b44d78a4a 0x31863eb887512a3 0x10bc2e5829f0f2d) (w 0x245400f85b300ba 0x218422b886f12ba 0x12342368a5d0b0e 0x181443287b9020e))))))) (q (q (q (q (q (q (w 0x10bc2918bb8803f 0x84c2e58c41072a 0x27ac14d826f0b76 0x257630c8587064a) (w 0x18fc128826f1881 0x16a44ae864d0be2 0x7c30c85730b3a 0x281c3028b6b0fba)) (q (w 0x217c2c3881710da 0x11b452e87b90d9e 0x1e5a00fc865091a 0x1954611829f0baa) (w 0x153c170426f8b66 0x1cc439686d90eae 0xe322a7c6170e76 0x312c11881f10396))) (q (q (w 0x153c4378bf30a52 0x219400f852d04de 0x185c2c3864308ae 0x41c246846d14ba) (w 0x8742f3871f0f72 0x7e367885f0676 0xa6c1ca8bf516b5 0x145c1928bc309ce)) (q (w 0x17a4226864d0c92 0x19a0f8c5870c4e 0x14940f887dd1406 0x205c430886d0c0a) (w 0x14343dc81070c86 0x186443785b5077e 0x29742c3801f0c4e 0x11b410e85e70e3e)))) (q (q (q (w 0x217c19d8617091a 0x115c3eb8c610d9e 0x312c1188b6680cf 0x189c2f580670b46) (w 0x31842f38587003e 0x7e3eb88770fae 0x21ac033c65f10ed 0x21ea00fc7d7003e)) (q (w 0x1cec3bd872912ca 0xdc4257860908ae 0xae429a41f18a4a 0x2594486870b08fa) (w 0x7944ce42318c12 0x29540de87f484df 0x2ca215cc0b1019a 0x269c4ee453589ea))) (q (q (w 0x1b1436689130d26 0x44e08c81128a9f 0xd922eac65d11d5 0x265c552487b950a) (w 0x277636c8b2c932f 0x265e152899714e9 0x14820d1c6090345 0xbf42f34a03888e)) (q (w 0x106426184f894ab 0x244c4d38811163e 0x1b14366854f06ee 0xa9408389110346) (w 0x223406383190c2e 0x1b3c056865d0fa6 0x7c30484570316 0x22c2261ca550a1a))))) (q (q (q (q (w 0x223440780c70632 0x130c367865d0fa6 0x130e52a801f0c12 0x24440d183710a9d) (w 0x185c063860908ae 0x4f227cc107054a 0x139c0ca4a75833a 0x2d6e32e888c950b)) (q (w 0xf525dcc65d0fe9 0xdac558804d072a 0x11f409f881108a6 0x1a4c3a4852d0f56) (w 0x1b5c62481ad12ca 0xcec596891b0da6 0x183c367888b020e 0x161c3048457120a))) (q (q (w 0x29543e880c71156 0x2cfa1eac4c3003e 0x185c44344c38b02 0x27bc3de4bf38c26) (w 0xd344ee4935926a 0x13e423e8a2d0e4a 0x31c304845706e2 0x67419c891a89f3)) (q (w 0xf5433085d493bb 0x308e32f8c5e97eb 0x2fd41ea8c6191d2 0x2fd652a87c887ab) (w 0x2b961d183a115c9 0x179c25882fd154d 0x25343e84c6387aa 0xf542588c631782)))) (q (q (q (w 0xf221eac48d08da 0x1b6438281e90036 0x1c9439083150622 0x18244ce847d0346) (w 0x8c23e41e9854a 0x26444b282c107c6 0x27bc48543e38c12 0x11f4621847a933b)) (q (w 0x18244c88965154a 0x1264011837c9887 0x2a94160847d08f6 0x1b5c4c889650e92) (w 0x182422b82e10da6 0xde4137437d854a 0x2246448890a84df 0x1a343948bff027d))) (q (q (w 0x30e423d4bff820a 0x310c4cf4c3988fa 0x115c27a84f30676 0xe8c51a499f854a) (w 0xa945bc4c63841a 0x13cc19d837c96f3 0xdac5d9437d8c2e 0x27ac14d88a298cb)) (q (w 0xa6c40e4c67864a 0x15f42d18c67164e 0x183c27b86f0903b 0x2c9e0dd851a8de3) (w 0x17e41588c4104a1 0x17e6310834505de 0x2442633c4e715d5 0x22441a687310cfa)))))) (q (q (q (q (q (w 0x185c0638acd163e 0x2f121a6c107054a 0xa940d28aa50d8e 0x120418a8910978b) (w 0x20b419a83371322 0x13ac48d8a3b0d1a 0x28ea48dc1af075a 0xdf226cc4d9034e)) (q (w 0x267e083837d933e 0x2cc2634ca550f75 0x6c40a84c6b93d6 0x31b606680b105fa) (w 0x300c3d78aeb0f61 0x33406382b714aa 0x13dc27684e7003e 0x31be4d8888689db))) (q (q (w 0x2574638c63d0c99 0x168c2d38bf50f9e 0x1ed42b9859d0312 0x153441e86da8313) (w 0x11dc1e38a6b07f2 0x1c143ab878513d2 0x1cb43a486d912ca 0x16d44fb87310e52)) (q (w 0x115c0c487cb0736 0xad405886430c12 0x300c3d881b5188a 0x43463687af056e) (w 0x13b419d889101f2 0x1b3c634860f054a 0x7c06380cd07aa 0xdac1b88c2a8313)))) (q (q (q (w 0x43463686430312 0x13b419d889101f2 0x1b3c634860f054a 0x62600f83d5018e) (w 0x6d40c4897b0f81 0x31b460187af0f62 0xcec44880f9021a 0xadc3678c69054a)) (q (w 0x7c06680c70c1e 0x2cfc443418989da 0x197c0c444ed8b0e 0xf1c21a80628313) (w 0x1c0c34083e90792 0x9bc62186650ce6 0xa9415a8b2903d2 0x43c085849100c7))) (q (q (w 0x115c27a84f306fa 0xf54321801f043a 0x7a615a81890c1e 0x1c2c32d854d13d1) (w 0x1d2431b86d90f0a 0x27dc03187310e52 0x31a22a6c39b0b6a 0xa220f4c6cf03d2)) (q (w 0x4fc09e805d0332 0xdac2688a088513 0x18244c8896508fa 0x174593879889a3) (w 0x3f42488b290792 0x1a343818bff0512 0x2b444187fb09a2 0xf5422b8587167e))))) (q (q (q (q (w 0x13dc27381890c1e 0x7a41df84f309ea 0x1b3c0564289803e 0x7a44cf82888ae7) (w 0x6243078643003e 0x2cc20f4c3d50ae6 0xe54144c1a3061e 0x1ed432180631652)) (q (w 0x19cc1a54063854a 0x68c5c9837306e2 0x31143e7434b8c12 0xc5c3d781b51326) (w 0x12fc31b834b061e 0x8c33287328697 0xb0423e847b09c6 0x1ca433e8965154a))) (q (q (w 0xf741cb89f70e62 0x1f2c30c834b00c6 0x190c304821d08ae 0x161c3e3818907aa) (w 0xa94448810b021e 0xcec55487b10c1e 0x43c085854d003e 0x31a4152833b1122)) (q (w 0x182410e84570d9e 0x6243078643003e 0x7a452a83d50ae6 0x18e40d82888047) (w 0x117426e815f02ed 0x1c9434f8063054e 0xe54304836d08fa 0x1a6418b8493072e)))) (q (q (q (w 0x6940a180570002 0x242c07e8bff0d1a 0xefc1a684d10e52 0x2040bc400188ae) (w 0x27400084d30782 0x1e640dd829f08a6 0x6940a1804d00ba 0x84c63587df062e)) (q (w 0x1a343948493072a 0x220c40d87fb09a2 0x161c2768b3f0c32 0xefc2b9860908ae) (w 0x1b3c2684001869a 0x41cd84930e52 0x7a4011834d0de2 0xf5400f8457077e))) (q (q (w 0x2e82000c1890c1e 0x72c1c94023889a 0xf4c11982371896 0x18e22688990cea) (w 0x1ca41f18c2f1885 0x42c031839513ee 0x16d40118891021e 0xcec2f586190f96)) (q (w 0x161c2f38627054a 0x1b3c3e387c118d2 0x7c304845708da 0x15cc0c4860f0c86) (w 0x2060008a5507aa 0x2762c389c109d9 0xf6c21282370b95 0x1ca44b2847d06d6)))))))))) (q (w 0x18c1ca80230926 0x161c22686270bd6 0x1524441896110fa 0x115c246846d013a) (w 0x276367860f0c12 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3428041691827482363185863139696713),(2,37887561961829607508515083702670434452),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,6235476935654773530676),(17,15101141087),(18,828750302635278469),(21,53198824209243672341971077),(24,1031440876323643561),(29,108203214755541699262603271),(33,7932928714642126086279),(35,1035941177416278159),(36,1108007568553951367),(41,812120101089538250969568321543),(42,8412530502476195242009),(49,5132024102214711831639560648335529),(50,28318010481237241652862665720112780572112468361220),(51,12080390196),(52,828749752879423623),(55,7416419867933875028103),(62,1013429776952918153),(64,3428041691827482363185863139696664),(73,125908377288905),(76,7674633752569565028492),(78,344393837841504412123633280335401072369684),(79,210466129132569437224426446854),(80,129660319644891343849947155),(82,7342691439533838475398),(86,1491011),(90,28317776302989068642130713966038496449290116964356),(92,262471398990104467994314973190),(94,14942159953224739758086),(101,684626311486185496),(104,9683608126280673885443675764451143734680990547992),(114,8449433044008532385925),(123,954862087519248519),(136,981897982156111924),(137,6715330999293802741814),(153,963870386419851397),(162,11363757332347545362452),(172,11363865449525263376434),(176,8560050449808729636913),(177,5111776354931606614421562975297691),(179,118211795853513),(180,84628054328761381772509201),(181,74357129229057803783684231),(182,139102919237789),(184,160630060596891669320068071977207424327702),(189,1139541011276013700),(191,117112082505881),(195,8228094621026117386380),(196,418462120584409463764223172629),(198,14429790361),(200,93091568209844249846685716),(201,8227964015537009361036),(202,123709957939360),(203,67101249760377172994998414),(207,31133418915280303409061913),(208,93696437024583479422345241),(209,217903139613466045104142041108),(216,725163659088871452),(219,15033761832),(226,15089819494550180372486),(227,1062977070844739758),(228,954875284611965093),(229,1139538264174731440),(230,7261652348470038079605539724869670),(238,419247152002633912475140212974033521770502),(243,10773132750418941878276),(245,9335097462319832473769),(246,7859141737249454235781),(247,1139536614974202025),(248,2474746156628341630705933153116182),(250,810742502202318980),(251,1026924631305814181),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(263,59488916131983744046680402108340305943),(264,252559716987521837668862312452),(268,609136625549358428175966994566),(269,1035923583082487942),(271,139101979713693),(273,981897982156128310),(280,567611261144642932312032000848149011267637),(286,68009493773195773492797575),(288,31133566412661804285370376),(289,15827450544176243048456),(292,12819210398),(294,103915929854108),(296,102266259734690),(298,4828598669015099560052797649971023293461110822),(300,59488956659663841706005026728650768388),(302,60487095108641116949374121985440030740),(305,9298230997419579539660),(307,12581143384562709635110),(311,250090487439994155311661481989),(313,886396201694677381888801579044),(314,1002839641639843438053548269609),(315,2015463),(316,86871619936289),(317,886396201694690895436865437737),(327,12839492374438441771036),(330,12130544221903226470881691335905116169),(333,102266461036706),(346,548888),(348,557133772436545375752388255765),(349,1387141674136010772),(353,16576921686),(354,123709957546129),(359,623978001639660807331530440857),(363,344396995914302216648169711273231369519172),(365,119860593524862),(366,1396149973036613654),(370,14227873876),(371,21103725755664602793293956060455157782),(376,1139511323186667673),(385,37729560787595670693261833811745596177786312400918),(386,126035017979635242799349786),(387,105016045453470),(389,15570755765),(390,124825944775242850415198246),(398,11363433064927097757716),(399,11474018942780788867080),(400,851279847053607069),(403,2109588490735310590562870363340808),(408,1135026966690889852),(418,860288145685758111),(422,28413003779760659003514905),(428,1013431975841890449),(432,122060220833942),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(438,2150158273491421285300415744196626),(445,11953868503918762827780),(446,95044010419382208240436720614194557766580714915151892),(447,1761481),(450,117111478493317),(451,84628054238689389493559318),(454,954875284611965060),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(466,12027664488512367419398),(467,2150187984958800258232302042628102),(468,15053002578593220976646),(470,10330613578821393367060),(472,26598397344524330000916488),(473,118211795460249),(475,963883583378350214),(476,1035941177416278150),(477,1035945575462789254),(478,1035945575865442438),(486,812120101089506725772176728089),(487,2576158201926000357332444216991775),(488,122060220833927),(490,9297920179767735935061),(496,12839492380485957165084),(497,4649841501463635461889897146382433668370153478),(498,14430150852),(499,119688268305299409180672066),(500,15053020595190753755202),(502,923326993851793540),(503,1008928925903593630),(504,932334193106534532),(506,986377388634980484),(507,119860593524899),(512,15053034108739421585474),(522,2109620692289786548737523050905636),(523,108203214755541699263078479),(525,13208332683068297371689),(527,15101190304),(530,72241878047169870420320452),(536,812120101421584155593287475268),(537,2084439384913644601597975004565513860915542125198881136661),(546,76473782507609977058140322),(559,8302039249149591019646),(562,14295670931),(564,1035946125218201747),(565,981902380739747986),(570,11437301115362016935943),(572,12544200349672429617172),(575,1013428127752511638),(576,1842030525603495980),(586,12617996333166656798742),(589,232759326963731751916120752136),(593,122060220711062),(596,1013428127551529110),(597,16980271292),(609,15369429161),(611,123709756276891),(613,123705796321361),(616,69291141225149488833682585283595771924),(619,1393954483208468545276599381456186535232176150),(620,2352999700990719480276698087473172),(631,117658348167263),(632,215421516141055859897210675204),(636,17614319685423848321767100378887135257),(648,65894390187793823386845316),(649,108202698242201285109932073),(652,117111478526085),(655,2924853),(659,815235655193903188),(661,16510165145),(666,172881056593832657425963186654783232688134),(670,1049455823313764505),(673,2109625641027444646747068654862343),(679,3445625765726124080235897855332908330989568020),(680,8377402724799867251619418779992086),(682,886400735498763035595321565225),(683,130857454854370),(686,1071984270166769830),(688,13208364209366676987945),(697,1384515),(698,16510288041),(714,38387195256937462955900969),(715,1139542110049312935),(716,15436906723),(717,1071986469257355409),(720,1135030811893923912),(728,1135037413527748780),(730,2576158204948905229210321284620350),(731,1648386740299874350),(735,131407076245678),(743,1396180210076278806),(746,15033409632),(755,1507497),(764,574474000446782233771974582422),(765,15100747921),(793,32705069114394032561562431790843370025581464289321),(794,2109625644956638050465994297081897),(797,139101979844796),(800,138555311210682),(802,881451091183166767883663155268),(807,139102516641940),(812,778594545948712866132425508974762905640259405720991203332),(818,1751936540138848260),(819,1139538264443338916),(820,1769950938648330244),(821,1787965337157812228),(822,84930285846742924660236313),(823,31058091870267404045425355146334599523536998932486),(824,1823994134176776196),(825,1842008532686258180),(827,74355727132377067843403924),(828,255044061096568090691153240086),(829,3514653),(830,3547445),(831,15237542059880044871702),(833,76473265985268963136307369),(834,124826092160020613624643610),(835,123709957972128),(836,3209981195945246973981),(839,3449113),(841,3514649),(842,3547417),(845,117112082899145),(846,689132665060360244),(848,9076626847213997645974),(849,231),(850,7563957791726800871560),(851,84628017489329074735357972),(852,1319590975911280644),(856,1337603178216423456),(857,3481897),(858,70126110207823587592184006),(859,3547433),(860,123708548292761),(861,14499618272979467206722),(862,1783483730447679532),(863,1819512527466643500),(864,14430150804),(865,17613609726801645310645872814238875652),(867,2531609),(868,18740564052032768300023828),(871,1499305),(872,11474343210751126437896),(876,3547447),(877,2515281263158786803703400460992540),(878,1860020734655774742),(879,1396198901773951014),(880,80273342496875),(885,3547457),(886,3219821),(887,257522057164172478927826354196),(888,38386641791581348083998740),(889,1139548708260118654),(890,886400735498763035597402202185),(893,17282053251296826546188019068156821535),(894,139104999022653),(895,107599010100150317097787465),(896,2190757759251544668354817846444052),(898,3481929),(899,2941257),(902,130568490055422470280331314),(903,14610298737421724516418),(904,3318109),(905,756685010740740136),(906,1026900988382969956),(910,84628054391824420939399176),(911,101715093651496),(913,19275996696640531480412628307396861988),(915,2015433),(917,13208332683068834390054),(919,17282053251296826546188019068156821526),(922,1062973220607885481),(923,900800198816596040),(925,103366958002694580072947734),(926,954843394345042004),(927,14362091606),(928,9335178518315958476981),(929,1134987379439861884),(930,80273342496894),(932,3514711),(933,3481957),(936,2941225),(938,3137895),(939,3481959),(942,1026940575633997924),(943,963850593599782998),(944,257510268735388608101024530440),(947,819735405523927094),(949,2150158272886700134584116373004294),(950,124826092412252981700476978),(951,1035908187637710950),(952,684627416702812184),(953,1008886589873487968),(954,810728206269186100),(955,828761849185280148),(956,139102919499976),(957,31133566489239492302766102),(958,881506399244266231986032812052),(959,3383679),(960,107598382910851808959569961),(961,128150822743997068924469279),(967,1013398437112283152),(969,1044952223686361241),(985,968391031162069127),(990,1396163716932059167),(991,126034354072493372836585513),(999,981897982155882520),(1003,1482921),(1008,2352977417163207235203741757112328),(1009,138003609215111),(1022,139103590326429),(1032,103366404595866019574505497),(1034,126033652970117782307250201),(1036,99135643833552435346219033),(1038,9335083939422497161373),(1039,138548934582325),(1040,1022571721747150195846537592854),(1042,287233222680611878381157646344),(1044,139103590318248),(1046,123314344747336099095494722),(1048,107598235332395619655786537),(1050,139102516584605),(1052,419247152002633912475140212974032112369668),(1053,1031441426616492168),(1056,900803498021822473),(1061,1031448024021803144),(1073,68915560935102388437680265),(1081,8302039248048467902494),(1084,8560320691627848442054),(1085,609126650177158998776142250116),(1096,2393557092557860909348180870971414),(1098,117112082432069),(1100,1013420430365892744),(1102,16980025517),(1104,8486403092793753395252),(1105,1062977069301235887),(1106,1026930674659663941),(1107,8486502191235465855176),(1108,12214329375),(1110,15101313231),(1112,35062058772539289297477652),(1126,981901280825409620),(1133,981902380337037398),(1139,1008926177124515936),(1144,968358042658701438),(1151,881444743842984925567394422825),(1153,7261870196598804012851694345314342),(1155,103366958043230825345597513),(1156,16980566204),(1157,103367511432038939215175702),(1158,3416421),(1159,1396163716931960863),(1160,11363577188362450542617),(1161,3383639),(1162,313093011918249256068177403744641647558664),(1163,3383607),(1164,217896187293743957622208512008),(1165,723424706477473960912541021076667419703400998194546655252),(1166,6752319063033396625460),(1167,837758051981418645),(1168,65892360838755939798630540),(1169,255046176679795867854066466838),(1170,84931392682915844300881942),(1171,464183201688467013124959792022371608985625),(1172,37886649000831981842614427130519666708),(1173,12617996333166656643094),(1174,11437512798288398827539),(1175,139104060350612),(1176,11437373172956055117855),(1177,11437661434118532382758),(1178,26297272851911974570049567),(1179,1139548155484020891),(1180,1387154318519672857),(1181,1067452076055625780),(1182,1067469668241670228),(1183,135255500955817),(1184,16980566252),(1185,8301863582922177691784),(1186,108203214782563847118823494),(1187,9297978755151536250903),(1188,15570739353),(1189,13490389161),(1190,13490266265),(1191,810732050398478376),(1192,12080619572),(1193,125908511531209),(1194,15637397576),(1195,12349063240),(1196,15101313225),(1197,1892553),(1199,2548021),(1200,828762398336286774),(1201,881448370657337257603008897060),(1202,3416405),(1203,1049422282772512792),(1204,1139538264443338948),(1205,8707894651363880632489),(1206,1391646373744869408),(1207,1646776),(1208,13490364585),(1209,833251703238492188),(1210,689132662241525788),(1211,1112492474403037332),(1212,15348087403687419478024),(1213,15101141152),(1214,11363577185613537116185),(1215,13490380969),(1216,16980418748),(1217,262470492037476332793191841836),(1218,1761464),(1219,109963511513160),(1220,1499317),(1221,93393799696301145501483044),(1222,139104999612573),(1223,5866771764703707332743),(1224,3416373),(1225,16980222140),(1226,10367592619970448998420),(1227,37782178872765186585305117),(1228,12581201904967103053844),(1229,2352977417163207235219136799080468),(1230,93998336330025563111202838),(1231,95044010419382208240436720614194557766580714915176468),(1232,19275915559573569796066474858350149652),(1233,1107989974287311011),(1234,10201341976),(1235,3514709),(1236,217903139613466041255649902612),(1237,16980082797),(1238,3383655),(1239,2941285),(1240,1499289),(1241,107900983300638041969311782),(1242,1139534415481462938),(1243,11437553330685045162015),(1244,1008908031625003048),(1245,131407076188334),(1246,1071984268623323333),(1247,968375085894385718),(1248,1900775),(1249,954864831465685016),(1250,101708449873944),(1251,1396185707164614694),(1252,7416419867934143488133),(1253,125908511285401),(1254,8560320698775009566884),(1255,11363716812595618291732),(1256,262463237744553761983627837444),(1257,1013429776952729733),(1258,262468981064678267941168398340),(1259,100617461989524),(1260,1139514621721690274),(1261,11363716799950899028004),(1262,292180448775575486367304720406),(1263,812120101089475198925517692953),(1264,103367843486943064869191750),(1265,19275915527383199544317861489042161672),(1266,9224371956382669463709),(1267,93696104915640006664953897),(1268,1396185707164639270),(1269,1139514621251829917),(1270,16980590653),(1271,2810167),(1272,89464348029142593159110694),(1273,102762974757773327792111636),(1274,107598124629397786098835497),(1275,103366625961301253502320695),(1276,12654997889560707645462),(1277,3514697),(1278,11437512780695877181465),(1279,10330856773201741160456),(1280,102762421323925919114084425),(1281,15101173920),(1282,812119194395110487953636663321),(1283,8412616116498780954676),(1284,8412616117598292582454),(1285,8412562074958963245224),(1286,1067478469435760772),(1287,19275996696640531701773550594036367368),(1288,11400484171913575432200),(1289,2924873),(1290,7379400237759766667285),(1291,12654862765077332918280),(1292,103366375415941),(1293,16980082872),(1294,10330573045875393896456),(1295,12138353934861957513224),(1296,1108009218089869510),(1297,9335097462319832473764),(1298,102765963206874462404886548),(1299,314463368375831114154378469384),(1300,15571148984),(1301,26297272838392927807021076),(1302,2352977417767780825491991947321364),(1303,123709957603473),(1304,1396172513025081391),(1305,89464347903039054343880729),(1306,217903744076384856869003640854),(1307,16912449633),(1308,15975263202941212065817),(1309,2352987321590326626475598363672596),(1310,84628054247701536751951879),(1311,103367843513964111937658905),(1312,1067457028019355804),(1313,11275083816),(1314,89464237222577360865640456),(1315,10367606130769331109908),(1316,9076626847213795205143),(1317,128107332403272),(1318,15570641049),(1319,11437512780696078565407),(1320,1108007568553975958),(1321,2150190453584585897409895756611588),(1322,1384601),(1323,93998336303003415255498774),(1324,123708817088672),(1325,135255500955801),(1326,7896161325634938413108),(1327,11474397264393022095380),(1328,14294753301),(1329,1892581),(1330,118211795779732),(1331,93696104915636158038458375),(1332,1819512527466668073),(1334,38386641647440321484890120),(1335,2150098843603716468584700197396484),(1336,6715317487940734992405),(1337,3456759802610970293228846808983953707041439748),(1338,10330573015088665640980),(1339,123709957988512),(1340,1892536),(1341,127008962560166),(1342,118210789040275),(1343,3456776136663793465656812243666798028146130948),(1344,1013428127618302111),(1345,102762421305909871135719444),(1346,123708548317279),(1347,999917329071923353),(1348,108203214755541698256355366),(1349,1062178850868946647605405974547),(1350,6789217068524942598277),(1351,2924825),(1352,344396331239397675768549824362950785908804),(1353,8412679160296561352741),(1354,123709488226464),(1355,123709756727456),(1356,139105000005820),(1357,9076843046387410083975),(1358,7383678546517717019819654160678953),(1359,1139534414541717664),(1360,1013430327111630998),(1361,17282053251296826546201529867038933014),(1362,1387155418031472669),(1363,10201571352),(1365,15100805215),(1366,846786653983331405525146026057),(1367,8486322015906839584791),(1368,9298185943824139460677),(1369,1900759),(1370,102762421323924269040902169),(1371,227807566732794247322431291400),(1372,123709957595289),(1373,8783305932520772082984367411355686),(1374,9335079425378516115624),(1375,127554691252278),(1376,1130538760830238870),(1377,19275915564526236647572706930163220500),(1378,1062977069368352943),(1379,1396146123605008409),(1380,16576921702),(1381,1139531116677685405),(1382,232759326963799318555384815636),(1383,1013423729102028959),(1384,11437512798288868728851),(1385,11437512784544503373843),(1386,1035950524204638342),(1387,16980082875),(1388,887303695062114436),(1389,1108007568822427798),(1390,886400735277397602011667947561),(1391,1391682107537268774),(1392,70126147164355531113824388),(1393,1139541563179376841),(1394,2150190460839210870385628521054212),(1395,11275313192),(1396,16980476083),(1397,123709957595293),(1398,14295908373),(1399,16980590821),(1400,1747464832456163372),(1401,37480722203628425615786028),(1402,37480722203628425615786033),(1403,17614319630945720442027993338986151940),(1404,1639378441399271473),(1405,123709487841439),(1406,13134604256868827963428),(1407,28413003779752411055464456),(1408,16912810024),(1409,107598678076773038438522948),(1410,7822320299543273734169),(1411,484619914428539040190036082064241027481628),(1412,1139514071965794452),(1413,8458052038247732569181269674049613),(1414,1031441426146566297),(1415,16980590701),(1416,812120101089506725772310945817),(1417,10920940888539839766533),(1418,954848886466486293),(1419,10367538570177045381128),(1420,2109588490735310581555671108583432),(1421,13134604256868827963460),(1422,9076811512392851906713),(1423,103367511432038389324652566),(1424,4219251282054889266484086431613062),(1425,968389382095954055),(1426,841837009926021082789779775561),(1427,123709957595281),(1428,2150158272886700121074969509773318),(1429,63778253305456582278062212),(1430,11437373172956055117849),(1431,89464348038150891455676424),(1432,76473634933671680831619234),(1433,115461233888888550155075646),(1434,1035950523265114246),(1435,13422567496),(1436,609136020496080754009288392838),(1437,89464348029142593159110664),(1438,828750302635262087),(1439,15570755753),(1440,10367538578423382589448),(1441,15301640289),(1442,1062977070912282788),(1443,12214607926),(1444,2941239),(1445,8412697195593711812805),(1446,16510656696),(1447,1108003720128938134),(1448,103366958029716727928627222),(1449,15237474531176885067814),(1450,129754184147025),(1451,103366958029716727928528918),(1452,37480722203628425615786021),(1453,12214837302),(1454,16980418744),(1455,160630559239959010684460686724348699263001),(1456,14295908421),(1457,828750302635253896),(1458,255046176716743414041964478484),(1459,1062977070509400240),(1460,93695551328666361425813529),(1461,287228688692356057799315398681),(1462,15369576632),(1463,14295400595),(1464,1031441426146336915),(1465,10330573013989154013204),(1466,14295908485),(1467,117112082866309),(1468,11437553347727475515414),(1469,70126147096801536703266948),(1470,16510656713),(1471,720660062951104521),(1472,735374771010397199157640470569),(1473,1044958822098567304),(1474,1031441426750709908),(1475,8301863581822666064020),(1476,139102516814029),(1477,1108003719927685270),(1478,255046176864326375480163336233),(1479,1139546509706469557),(1480,26297272838392927807053849),(1481,2474746160557239841457292339200020),(1482,16979435581),(1483,15100805265),(1484,71335183677961894706487477),(1485,626473226450036497236083810485),(1486,139103792046261),(1487,123709957988553),(1489,15100272721),(1490,1761449),(1491,7932955736241568268438),(1492,881489781753121847771413520452),(1493,968375636925513880),(1494,14430150789),(1495,16510427320),(1496,10920940888539705516040),(1497,139103590449321),(1498,8412674679794598215812),(1499,15570755737),(1500,10470006812),(1501,16510279833),(1502,125907571761305),(1503,11806195463339110563857),(1504,9298122900031526633561),(1505,71637415128354257066598598),(1506,3210116305033915244569),(1507,11363649245956354228265),(1508,262463237744567271133242507268),(1509,10920940921525658525704),(1510,881448370657337264749968433157),(1511,71335183677961894706446504),(1512,15089828501747556081668),(1513,124825059259460919809728537),(1514,1035947774888738918),(1515,556758779173054506858215528194726961496068),(1516,267915722026312647370910082562787217868614371035365380),(1517,1139536611953852444),(1518,9076766473646994022553),(1519,881448370657337264749968695332),(1520,11363649242107258052628),(1521,84628054184646193696636945),(1522,14429888665),(1523,1387164214124453908),(1524,123708548309145),(1525,1139536613766406320),(1526,139104798679228),(1527,1387137825308483604),(1528,1112518865903722692),(1529,126456051982423),(1531,981897982156013608),(1532,107598678076773038438522916),(1533,6715425574331791884309),(1534,6641539518845151330325),(1535,1030001779244133835498842128391),(1536,1819512527668027438),(1537,8264952076524132671509),(1538,1013420430365892761),(1539,702640708921819161),(1540,846786653429897554816993255431),(1541,101167217795220),(1542,107598678058758090038738980),(1543,810733705034899477),(1544,8412526029114077519893),(1545,1441249191698858016),(1546,9335128965523971645602),(1547,139104060022949),(1548,1071980419862626473),(1549,11363716822490753155117),(1550,539063763928175819635938030784865318240322),(1551,68010121061591063874240552),(1552,702630817612669013),(1553,2064481),(1554,15089819494548301324294),(1555,8302039248048468779060),(1556,19608222563470349995623340293432573960),(1558,68010305529033449633153048),(1560,255046176716752421241219235862),(1561,702645113209921557),(1562,8264843990133075779605),(1563,5829873772402676318229),(1564,31058292597392628380056852849211788158836362412052),(1565,92917188853814),(1566,129661094606334912478486550),(1567,15503655081),(1568,9076843046387410395302),(1570,123708950970527),(1571,2352987321590326626473949096230932),(1572,3467926510924654703377433573605556692495548436),(1573,1139536614974103716),(1574,9335119980315284979874),(1575,103370499912668569754288150),(1576,255041945365640240355707396116),(1577,11342430262),(1578,37054623964360422112536636686571438088),(1579,103370499777556732306710553),(1580,139103590228132),(1581,15570739369),(1582,684616418566266965),(1583,16912466017),(1584,16913268860),(1585,255042247670922652705894875143),(1586,139103590228037),(1587,123705729720415),(1591,126454105686070),(1592,16980336828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20404e899f0699 0x183c321801f0002 0x197c1ea85730312 0x1f2c4a688ba8003) (w 0x18c44868ba88103 0x115c39d81f10e52 0x5de29283710c26 0x243411886311751)) (q (w 0x1d4c355820e82f3 0x5e407e81050ce2 0xdc4292817703ca 0x31c30484571586) (w 0x29d207ec39b0c26 0x462941898202 0x2b2429587d283d3 0x83e06687f483e3))) (q (q (w 0x1f02109ca550fa5 0x18ac31382fd0b16 0x84e00082128463 0x2f143fa8c670699) (w 0x41c30b89dd101e 0x182422b891a8513 0x31c16c80ad0c2e 0x23aa1a5c107069a)) (q (w 0x84c144c34b0512 0x600f800103d2 0x5e6292837102f1 0x9620f4c1cf1895) (w 0x1b141bc8213935a 0x14945c082c10dde 0xd2e152860903be 0x1921cbc9f9092d)))) (q (q (q (w 0x2e0411382591692 0x81c15281df0b2a 0xf060878c6280cb 0x18240ef83711335) (w 0xf764cc847a87ab 0xe76102839d1469 0x18a4514861d110d 0x221c4ad887c88bb)) (q (w 0x15c42bc88ec89db 0x18de2bc88848a9b 0x1d3c3a386b70425 0xa9429281df0a66) (w 0xb5e1b882d68427 0x243438287570c65 0x181429287290e5a 0x21ac4368a0713c2))) (q (q (w 0xe6c1df8457108a 0x21b450386348c67 0x18144944675877e 0x28c176468190da) (w 0x178c4d046998436 0x77c4be43d587aa 0x1a7e3698c491322 0x31c3048107165a)) (q (w 0x1a54110813e8d57 0x153c1cb873112fa 0x115c08382a51216 0x242a1cbc0c70c12) (w 0xc0c345470b942e 0x7641108481027e 0xcfc1a082e312fa 0xa943558c490a9e))))) (q (q (q (q (w 0x18243078457020e 0xdc41ea413f818e 0xe5a0ecc60903be 0x1cea09fc60f027e) (w 0xd6c5944303942e 0x81c0838c308683 0xe5e437885f10ca 0x2242111c4fd0445)) (q (w 0x7721eac4f70686 0x1a7c171431d863a 0x153e0838609054a 0x19f4486859d0ef9) (w 0x125c39887290ca2 0xaea34fc60f08ae 0xc3c39887338cfa 0x77c307869f1216))) (q (q (w 0xaec5ca877c8d3f 0x153e063854e8f0b 0x131e27e84c70999 0x23bc380c3710e01) (w 0x14be297847c907b 0xf5248dc96f10c9 0x2a2a1eac2a5021a 0x11ec1f182bf02e6)) (q (w 0x25941528457019a 0x1d5c5e6825882e7 0x1b4c36a890d0d66 0xa940ef85250c0a) (w 0x24344d5877c9253 0x81c2a7477d9322 0x11345f5454f8c26 0x24007873692bb)))) (q (q (q (w 0x1b1c15d497d8026 0x266e2b581d89333 0x17324cfc29f0b99 0xe545e149e18b4e) (w 0x285e32f87c693f3 0x16ec2dc83f704a1 0x17c431e863f0aae 0xb6a535c5a70b52)) (q (w 0x16a41284a758b72 0x17e409483b69517 0x6d410b8c450aba 0x9f42e3421793d6) (w 0x17e6484862684fb 0x17e2554c61d0c4d 0x1d8c12e4ac392aa 0xaa433e874b17ae))) (q (q (w 0x11ec1ee87250e42 0x14944d0837706f2 0x31c22b860903be 0xa9c4e8425d8ace) (w 0x19f43b68bef0552 0x9443a7874704e2 0x16a4318863f0a66 0x19345ff83790b3a)) (q (w 0x31c3be89a10ca2 0x77c29289b10f82 0x208c44788b91176 0x2aa42b18585117a) (w 0x2b0c30786a308ae 0x24a44f343dd8c12 0x1df619d85670edb 0x1db2447c7bb0f96)))))) (q (q (q (q (q (w 0x1df443e49d18676 0x220a594c8b91176 0x17e25cac7df0d72 0xf745948ba18b0a) (w 0xf76561860f0d46 0x2aa2561c65f10d5 0x2e844324ba98b0a 0x159c5fc43dd87ba)) (q (w 0x1b2c2ce874b1743 0x18240ef82bb0c92 0x2fae4aa8626978b 0xa0c13e4bf58c3a) (w 0xbbc19986c884fb 0x2c1c34f80f90272 0x94c0ff832f02de 0x29a454e822b044a))) (q (q (w 0x2bf433887390ec6 0xaa4153825d17ae 0x244c359874b17fe 0x26441ad83791726) (w 0x18c431f86c50d96 0x2f1415d89a10bea 0x115c0ef85670a4a 0x183c304830f0c86)) (q (w 0x22e445d87c1018e 0x189c315858505ee 0x1a8c30e8bf50cbe 0x1acc112413987ba) (w 0xaf453f86cb051a 0x81c49480cf0782 0x24044468bc5054a 0x182422b86270bd2)))) (q (q (q (w 0xc3c2b381df015a 0x25545f988fb11ea 0x20245f4888e844b 0x238c19d83d50d56) (w 0x2fcc05688f7110e 0x223c4e88b9484a7 0x159c5e280c7019a 0x5ca129cbf304a6)) (q (w 0x1b4c36b87ed1322 0x1f241e089e70d72 0x23842a782a50676 0x94c47688ef110a) (w 0x161432f86270bd2 0x2b45f982251652 0x1a8c22b86090272 0x219209cc3dd061e))) (q (q (w 0x30f436b41739752 0x1fe427b89b7021a 0x21ac48d82ff17d2 0x217c10388770cbe) (w 0x4e4432886f02e6 0xa4c36441398d46 0x17ac5e78a9882e7 0x8962bc85a30bd2)) (q (w 0x4e2129c1a50fd5 0x2fa43fb41399052 0x217442382ff07aa 0x25bc313860b0c3a) (w 0x21340db8585108a 0x266c47a41398272 0x10ca141c45704bb 0xe6c3a68703134e))))) (q (q (q (q (w 0x229430988ff02f2 0x115c47a88fb1202 0x31c15a8609077e 0x15c42b182830667) (w 0x77c391435b9552 0x197c1ad43dd8c12 0x21bc319887686b7 0x2aa42b1857106b6)) (q (w 0xf721adc50d0272 0x29ac32643dd8ad6 0x264c53a85568867 0x10cc32585f10c7a) (w 0x23d42b583328867 0x2222219c2830866 0x14c15e866f054a 0x1c0c33e89a70862))) (q (q (w 0x14dc3df874f0e9a 0x115c2b581df06e2 0xaf22a7c609015a 0x20b433e84150bc6) (w 0x14c33786730e4a 0x1efc2c687030862 0x15ac0ef83710a9e 0x33c30480ad08ae)) (q (w 0xa0c18788f50176 0x158c2b88332882b 0x197c14184150866 0xa0e09c835b00ce) (w 0x97406389b10fa5 0x31bc3e5425d88ae 0x124c27b809e8667 0x5e4381872900a6)))) (q (q (q (w 0x15c4199839b02ee 0x7641b880c71552 0x183c16c84570ad6 0xd6e2818516813f) (w 0x169c3ae8415887a 0x201c32686510c7a 0x26c43e48c110de2 0x27e12e809f11c2)) (q (w 0xa3c02f83f9086d 0xe6c31a83c9078e 0x2aa42b8833304bb 0x14c0e287190e72) (w 0x31c0668703056a 0x15ac0ec83710f7e 0xc3c16c864308ae 0x1fb413889ea851f))) (q (q (w 0x50c5f781a503ba 0x259434a867d17fe 0x20cc477830f0e4a 0x16ec10b41dd913e) (w 0x14d210bc9eb065a 0x115c24c8493020a 0xafc154836d0c1e 0x1a3434589911226)) (q (w 0x18240d284d30286 0x72c2238ac4865b 0x138c25f875d0b4e 0x23b41818bd10e72) (w 0xefc321848d042e 0x311441989eb113e 0x72e47087ed036a 0x138c25f8a030eb9))))))) (q (q (q (q (q (q (w 0x15341818bd10e72 0x1fb40da8c450396 0x11f41fe8373065a 0x18440381dd08f6) (w 0x1f24608860f0de2 0x227c47089b111ea 0x27c187828f11de 0x27e304864308ae)) (q (w 0x19344c9841f0de5 0x1f4c47587f5037a 0x77635188e28397 0x183c441833b0eda) (w 0x76406380cd0396 0x223a10bc4570ad6 0x1f7a147c2ff1452 0x14840d881bd07aa))) (q (q (w 0x15c444786510b82 0x72c30782170bf2 0x76406680c7013e 0x198a0d8c4570ad6) (w 0x14c0e2878b0c86 0x6c418787bf0e06 0xa0c04f80ad06e2 0x115c09c856b03b2)) (q (w 0x27d42918c408397 0x238c3a586190ae2 0xaf412c81ff0d96 0x1fac15289e913d6) (w 0x1b4c0ef882f1106 0xc3c3df87530d5e 0x6f45bf42178ad6 0x221c3ef822b02ee)))) (q (q (q (w 0xaf415382a514d2 0x1e041f0874f0cfa 0x17a4324859d07ba 0x190c14789c10c4e) (w 0x31c05881df0c12 0x2ec33886af019a 0x14c0e28739019e 0x2b41b887bf0e06)) (q (w 0x183c22b856b03b2 0x53c27e807c82ef 0x202407c85210a36 0x1fbc1ea8b79037a) (w 0x223c12e860f110e 0x183c10b81770ae2 0x71438c87390396 0x1efc369870300a6))) (q (q (w 0x33406781b1061e 0x7641b880b1018e 0x182432184570ad6 0x4e4141809f015a) (w 0x1d24555849280a7 0x1f61cd89e70dae 0xcec30b84570a9a 0x23b20bbc8e111ea)) (q (w 0x6e40bb89c100fa 0xcec1ea87c9100e 0x238430b88f5027e 0x2b402988ef110a) (w 0xa0c09c8457013e 0x13d4612840080a7 0x30a44f18a0f020a 0x228448a86750a4a))))) (q (q (q (q (w 0x21dc30786a310de 0x115c4d887b900c2 0x18141df8a0710c2 0x14c203ec86d0ad6) (w 0x1374486866515e2 0x13c43a9810f0216 0x784340872b1862 0x344292820703b6)) (q (w 0x1a8c43783970cea 0x18142b5807d10be 0x21c4430886d140e 0xefc321845700a6) (w 0x18ec0e440538272 0x2a642f8853f0a82 0x23ea03ec5790b46 0x15e4313409f8cbe))) (q (q (w 0x14e414805281a3 0x215a07ec56501f9 0x26c43db80fd0d46 0x132a07ec84905b2) (w 0x1fdc1e384930372 0x5e449a87030e52 0x1a8c42b85650736 0x13e43db8a4310a6)) (q (w 0x3f44238617054a 0x2164422845706e2 0x20a442a40fd9092 0x14e09c805301fa) (w 0x230207ec56d1689 0x256c45b413992b6 0x5de1878732827f 0xaf20bcc5670695)))) (q (q (q (w 0x6c6187859d1316 0x23820e2cb0f0a65 0x6d429041c98cbe 0x107c27e8bf68397) (w 0x7660da8aeb14b2 0x2c6210bc43906b5 0x300212ec05b035a 0x18fc62642838ce2)) (q (w 0x2db430e82fe851f 0x6bc566432d96fa 0xd6e4f784968697 0xdce28d8a59184d) (w 0x19421cbc1bd0a41 0xa3e4f5864d051e 0x2ab2141c10b0505 0x305c51143dd8c26))) (q (q (w 0xa9455243e18b5e 0x2bc264846a87f3 0xe76087839c815f 0x392200c02d15b1) (w 0x46c08940e5855e 0x10c62b388308227 0x2b42219c6171259 0x6d454044398c2e)) (q (w 0x124e3088b7888d7 0x27520f4c1d503d1 0x184c37a435f86be 0x13262b588fe897f) (w 0x1552271c61513cd 0x18145e644f98c2a 0x153e3028b248a6b 0x30222aac6071835)))))) (q (q (q (q (q (w 0x12c456645578c2e 0xe9e1ae83a68b5f 0x2b921b6c35d06d9 0x3fc4ee435d86ba) (w 0x150e08785428c67 0xf522dac60d0b69 0x302c33b43d58c1e 0x19be30289a08c6b)) (q (w 0x84a33ac4b11459 0x12dc18142138ace 0x19de30b88908607 0x2f6212cc1df04b1) (w 0x25bc1c746818836 0x1024317853916ea 0x17a432485ed0906 0x159425f45398c56))) (q (q (w 0x1a7e1b88b8c897f 0x24a2355c6071701 0x181c10946c98ace 0x18e2c480628427) (w 0x29e2340c6150d01 0x1c6602986f585e6 0x18aa38ec0610e39 0x1c743e9872385f6)) (q (w 0x181423e87250d2a 0x186422b88f5114a 0x1cce4468139077e 0x29ec2ac859700f9) (w 0x1a2c4898811072a 0x15bc1df86190e3a 0x296c3e945978a52 0x2234399856f0b2e)))) (q (q (q (w 0x4e430c845708da 0x165e1b88a828273 0x14c38c813910b9 0x1c6607c86a08273) (w 0x278c38d822116a5 0x2294302859716ca 0xe6c1df845711ea 0x262402947338ad2)) (q (w 0xe8c1bc86808e73 0x19d45858917135a 0x13a4346868b1456 0x115c1a583ad035e) (w 0xd2e08385670c0a 0x28ac1b5839507a5 0x26343fa81a516d6 0x161422686270bd2))) (q (q (w 0x1814460834b11d6 0x1f4c17d89568697 0x2f6a1a5c8f50696 0x245c17185d309b2) (w 0x192a26cc3ad0d16 0x11342f485c5182a 0x13644758b7d12ba 0x41c2bf88430b46)) (q (w 0xd2c460820708ae 0xcac070897689b3 0x1f4c17d8b6c8ba7 0xd2e460834b09b2) (w 0x136603081070605 0x1f4c340c2fb16b9 0xd2c399845709b2 0x2b447d885d111a))))) (q (q (q (q (w 0x99c2cb434b97e6 0xce437d426788ae 0x4e439c834a8df7 0xcac55e413980a6) (w 0x91400586988697 0x28641688a0b01ea 0x3d6157861d05e6 0x111410b82230a2d)) (q (w 0x161422686270bd2 0x88e37887fb1036 0x25ba168c5a31735 0x197c4418223138a) (w 0xe9a111c2b710fa 0x1a2c279891708ea 0x1a9c2d7841906ee 0xcec0d28b9116d6))) (q (q (w 0x1b6a1bbc605020e 0x14d432c8b510982 0x2434585874908f6 0x16d436986d712ca) (w 0x1814292856705ba 0x238c47288e1040e 0x41c32f833b08ae 0x23b41bb87ee88eb)) (q (w 0x664542437791ee 0x1a4c3a486a716a2 0xddc10382dd0dae 0x161431385e9131a) (w 0x190c23a81070676 0x17a42f582d086ef 0x15fc23acb7d16da 0x2b44ad83770983)))) (q (q (q (w 0x31144be43778446 0x1f940da816d043e 0x197c45b86f10ffe 0x8141fe83a68cb3) (w 0xb745b58a3b040e 0x1a2c27989170b9e 0x2e4435385af0832 0xddc45e8659034a)) (q (w 0x88c19d8457020e 0xe9e32f88e286ef 0x1f3a1fec4fd0a2d 0x16be1fe8419842e) (w 0xf4a32cc10d0f62 0x1b4c1ca8965144a 0x111432c82dd0e5e 0x1f1c313844d0bd2))) (q (q (w 0x1f2430285670cbe 0x81c3da833b08ae 0x256c2c289490f96 0x4e439c822306ee) (w 0x14c2c28b9d00a6 0x6a414987608cb3 0x250c3ce804d0d33 0x35439b811900d2)) (q (w 0x6e454681f905a6 0x13dc4ce890e8233 0xca408c87ff021a 0x17bc48487e5061e) (w 0x197c45b862b0696 0x22ec45c82070ace 0xcec3078a7916ba 0x19643e082fb0446)))))))) (q (q (q (q (q (q (q (w 0x14c09c873906ee 0xb441ca86b48447 0x17ac0d28b91088a 0x76431387db0bd2) (w 0x197c429896f089a 0x11b42c2830b108e 0x76637887f71026 0x25221bbc65f10a5)) (q (w 0x7643db86598b0a 0x4e40298223109a 0x88e4e0888683b3 0x18144ec87190fc1) (w 0x18742a6883706e2 0x1c661798a790616 0x1a8417681d113b1 0x3d438c830301f2))) (q (q (w 0xabc53c8b5d0696 0x115c23682f30c3a 0xcac5984719826a 0x1a540a181a50fbe) (w 0x165c4f18725072a 0x2214504856b0c0a 0x1cce40d8061077e 0x168c03e82c701f9)) (q (w 0x29e42b887330ec3 0x1cce1df846d0c32 0x2214504860513c5 0x17c43244763877e) (w 0x1f42bc82c70a82 0x1d8c3c5cb5d0b46 0x1ccc443839b0ad2 0xefc22b846d0e32)))) (q (q (q (w 0x29ec47b471980c2 0x11f41ca836d11de 0x10e42e7881103fe 0x245c489859705ba) (w 0x1a3434584f312ca 0x41c38e84d90e16 0x115c03087190676 0x884133436d8c1e)) (q (w 0x278a26cc45716ca 0xdc430284d90736 0x2d7453c87c90666 0x26c4185856308ae) (w 0x1c2e1b682b7138a 0x2d7431b84d90ec5 0x221c1cd856308ae 0x1c2c31586190c5e))) (q (q (w 0x13661b682b7138a 0x18a42b182d70391 0x115c19580e10ba6 0x72216bc2fb16ba) (w 0x29e41d3820704ce 0xdb450b82fb16ba 0x80457b41c989b2 0x18e44e385350cde)) (q (w 0x21021d3c5df0bb6 0x1c04114859d0b36 0x15642ae852303fe 0x27dc32d83950b66) (w 0x1adc2b583bf0c1e 0x1c6c3bf89130e4a 0x271a291c4570b2e 0x1c0429b85e30442))))) (q (q (q (q (w 0x16433983e907f6 0x15ac1b889e3078e 0x1c1439286d90c0a 0x8862cb87210e96) (w 0x17c42ce89d90c95 0x15742af87010b76 0xb7417081ff0bc6 0x13d411083950922)) (q (w 0x10e42b5860f09e6 0x155c19d87250db2 0x115c2cb871b1226 0x172c229878c87d3) (w 0x148c2d982850526 0x155c1d383e90cb6 0x244c3bf874b0872 0x1c9438d87210db2))) (q (q (w 0x115c1b8856b0b2e 0x1ed419d82b50c1e 0x15c430c8a5b0f9a 0xe9c3b087c8874f) (w 0x186453c857114b6 0x99a1d3c3bf08da 0xfa63e587c9040e 0x1dbc0d480690f4d)) (q (w 0xf7424b8aaf0fde 0x7e416980d51556 0x115c1ab8199151a 0x2e5a1fdc34b0c1e) (w 0x125c55787a70372 0x1e9a248c60f07ba 0x13d416282210736 0xa4c24884e709e6)))) (q (q (q (w 0x10e42ab8b1b07f6 0x1bac36c89130e96 0x165c392871b0e42 0xb6422b83710c0a) (w 0x886194830f0676 0x1c5403486990f49 0x544546804d01aa 0x201c07c81b91286)) (q (w 0x81c1cd86fb0e5e 0x158c110854d0fda 0x17bc484862f061e 0xfa417d862b0696) (w 0xe9c19d82b508ae 0x1e2c1b684d90392 0x211a06ac3bf08da 0xba20e4c0d50dea))) (q (q (w 0x3d40ff8329068a 0x11b442a834b04ce 0xabc30e82f31026 0x1fdc5ae89b110ae) (w 0x7244d887b70de2 0x72606a884705e6 0x2fda110c0d506ed 0x1f6c10f816d188a)) (q (w 0x181433a8b6b0332 0x1d8442a426786e2 0x1edc37887f704ce 0xefc2368a7905f6) (w 0x88611081c901aa 0x165c32885a310a9 0x1ca43ed89650656 0x115c5158811034a)))))) (q (q (q (q (q (w 0x88442b839b0392 0x1aa40f3426781aa 0x1c0436c825b0872 0x14944f187250036) (w 0xdc4302859716ca 0x6e22b85430736 0x158c00d8b5d10a9 0x99c3db82fb0c5e)) (q (w 0x72419d822110ae 0x4e40ec80d51092 0x200dc053056e 0x30ec00d40d5917a) (w 0x240414488768273 0xbf43e981390393 0x162c06a41398036 0x252c46040d58ac6))) (q (q (w 0x2a2a09cc01b0272 0x27ac32686510c7e 0x10ec2de85ca83b3 0x217c32f809c83cf) (w 0x2cfc4b0409d85ea 0x4e400d80d5013a 0x164c2c8870c813b 0xd34596837d0db2)) (q (w 0x183c22b82a50c12 0x197c16c80ad0676 0x152c36e4221820e 0x6643538a2b0d16) (w 0x256c00f886f06e6 0x21ac43888650ff2 0x41c32f86f10442 0xb0212dc33b0c86)))) (q (q (q (w 0x19f44b283e30a5e 0x99e30487310e52 0x99c4fb839500c5 0x2b423686770216) (w 0x1f3400087c105b2 0x8c22b82a50782 0x256c04082310bd6 0xcec17e87c10f8e)) (q (w 0x96c06a862f0cbe 0x8e00d8139013a 0x96c0118a550f71 0x316c00d8139013a) (w 0x20f2011c01b01aa 0x206000858d0b22 0x223455f84c30ac6 0x2c6c000409d88ae))) (q (q (w 0x1d2c40883c301ab 0x1f8438d87211226 0x115c1b886050b2e 0x72404e4139820e) (w 0xbf417a87ba813b 0x7c42b280008393 0x6c011809d1202 0x8c617e87d283e3)) (q (w 0x2741188b5d11e9 0x2760f8801b0046 0x7c60d6805d0285 0x42b282f50445) (w 0x88e000856508ba 0x8c634182970b99 0x1e6412dc453133d 0x13442d1868d03e2))))) (q (q (q (q (w 0x221432f8883077e 0x88c22b82f510be 0x2cfc5ae888484cf 0x2222111c22304ce) (w 0x202111c223167e 0x20622b85630b02 0xf1436c85cf08f9 0x115c39d83030e62)) (q (w 0x27044374267820e 0x7c436892704ce 0x88409c833b10e2 0xefc22b86430446) (w 0x159422e42218102 0x7242f342238102 0x197c47242678442 0x1ebc13881d88513))) (q (q (w 0x9bc0858aa50422 0x124c4f48557054a 0x19f448987b90f6a 0x1c9438d8a4d0db2) (w 0x87422b85970aca 0x99c11082b50102 0xc3c63281a28423 0x1ee43e482a500fa)) (q (w 0x8441df845708da 0x99c52687cd0002 0x8c040809d0442 0x4e43e5409d8036) (w 0x1d2c06a82230aca 0xdc430285970e42 0x31443f640d588ae 0x35444287c911da)))) (q (q (q (w 0x293461f85e9131a 0xbe4018893f0616 0x8c1df8081013a 0x1b1200dc46d0036) (w 0xb8c160848f061a 0x77c10382a50d92 0x21dc44685250ace 0x189c3058ac910ba)) (q (w 0x31744d889550c0a 0x89447a4023895e 0x15fc47a40818c4e 0x12bc01180811182) (w 0x270447140238036 0x183c5db88830efa 0x161425884ad0f8e 0x20625684af116e))) (q (q (w 0x17e204ec57f1381 0x1b4c4c882bf061e 0xa9404e88e309c6 0x2ef42bf88830676) (w 0x1f1c304808111c2 0x12bc42988b710d6 0x30b2040c4ad0962 0x6d4575841f14b2)) (q (w 0x256c5d4888e813b 0x11b452e87b70f82 0x183c25884af091a 0x29642638bd481ab) (w 0x124c55781b9159e 0xa9416086c5122e 0x26c442b84ed03be 0x4e62f685e912b6))))))) (q (q (q (q (q (q (w 0xdac2ce84250b89 0x1b2c3a584311742 0x2e5422683170576 0x26c4246884703be) (w 0x1814313813912b6 0xff45678c1e8347 0xc5c45887f70372 0x84635c844d12e6)) (q (w 0x12bc09c81a30efa 0x18bc302860f095a 0x154a09cc01b0c4e 0x16cc3ab85c513f2) (w 0x13dc48782e70daa 0x2fa422687f9021a 0x14940d1c33b0c1e 0x27144378567040e))) (q (q (w 0x11b43178139108a 0x256c06a852d0962 0x161400d80230102 0x21943518b288273) (w 0x3544d88139109a 0x8c30784af0a5a 0xcb43e440d58036 0x89447641398f82)) (q (w 0x88e4af84e28443 0xc5c19d82a5057e 0x1ae411287ed110a 0x189c11086091362) (w 0x211a110c13912b6 0x26c430482210422 0x12bc25880d50272 0x6c01180810c5e)))) (q (q (q (w 0x844112886c8423 0x8462c280d50c4e 0x193454f863d12f9 0x1f9418781bd083e) (w 0x1b4c4c88aa5057e 0xcec53188bb09c6 0x21f445c8609054a 0x26c4108884d10ca)) (q (w 0x8c04080d50272 0x8e00d84b1095e 0x2064d686b304b1 0x1d4c16e848f0aa5) (w 0x16ba06ac6130da6 0x304c2e54139889a 0xb9c48b85b30dc6 0x43427b890f0336))) (q (q (w 0x193418781390f62 0x81c3da844d088a 0x1ebc19d85670a4a 0x161431385e9131a) (w 0x1f044ad87cb0fa6 0x1f1c4c487bb095e 0x11d2108c4b1095a 0x8443e4822192ce)) (q (w 0x6c25884af0f82 0x8c00d84b10f6e 0x12bc32c88b68423 0xe8c5e44267895a) (w 0x154c1ab82ab055a 0x194c3ab86e30e1a 0xb9c36a89170db2 0x43427b819b121e))))) (q (q (q (q (w 0x46448687ff0a6a 0x1494187832901aa 0x115c45c89090c0a 0x182c2f784b1056a) (w 0xcec2e987e5117a 0x2d74257884d040e 0x1964460887d1176 0x18ac30c89b1095e)) (q (w 0xbec133862f0ac6 0x8e00d80230422 0x9344dd8ae30831 0x22c43d8809d07fa) (w 0x1134031864d061e 0x17a44ad860908da 0x7242c586270bd6 0x29743e087c71296))) (q (q (w 0x12c4257848d08da 0x2954011801b095a 0x252c3e0401b8046 0x8c3eb801a8233) (w 0x17a42fa82ee8037 0x17142dd89d88047 0x7cc1c684470c76 0x15b429480fd0a7e)) (q (w 0x2aec38d41f38b46 0x2d242a942118e4a 0xba633f868a84df 0x1eba181c34108f9) (w 0x2eba0d5c1ab035e 0xc36029861d05e6 0x2d1a196c65f05b5 0x30406280ad09e2)))) (q (q (q (w 0x30432f87f4869b 0xd74279849686db 0x1b4c36b8b0b0e92 0x81c2b3872f05ba) (w 0x256c30288e306bb 0x185c472845711c2 0x178c51a43738676 0xdde083861716be)) (q (w 0xdf625884ad0f8d 0x7e4013803307b5 0x2a6432582d50b52 0xcb42f485ef0876) (w 0x161410f816d0c4e 0x26941b6832b0162 0xdcc5f68626804f 0x41c19588830b0a))) (q (q (w 0x23ac44180c5016e 0x9c3e38c3510a6 0xdf400d8053061a 0xb561038c30804f) (w 0x217446088f511f6 0x1a8c1a68b470cbe 0xcac22b846d00fa 0xdf44d282b706da)) (q (w 0xb54471430d9312 0x11b403e86a311c2 0xcac08388b708ae 0x1f1c61a88531106) (w 0x9c0298989061a 0x26c4013c01b06fa 0x9c32c805285ab 0x8943be88e0861b)))))) (q (q (q (q (q (w 0x161409f862711c6 0x183c4358853077e 0x12b413388eb1106 0x99e01382d5061a) (w 0x230447d877b11e9 0x75c53c8b4d0cbe 0x187431a80f913ae 0x238216ac2f70162)) (q (w 0x39427b833d02e2 0x1dcc402860f0336 0xb5445b88eb0fd6 0x3e408a811f0236) (w 0x2c402982f10c6a 0xbdc30e82670036 0x12bc45b40e5804e 0x2a446104115895a))) (q (q (w 0x229447a85690d3e 0x115c53c8b5d11f6 0x45442e88c105f6 0x16d405c411b8cbe) (w 0x1fac2b4869f0a86 0x2d7416b88e311c2 0x4d415a845714f2 0xcec47288b705f6)) (q (w 0x214c4758883022a 0x45402980e50236 0x9e00d802704ce 0x3963da80c10fb1) (w 0x2c2431f82690009 0x2634195816d0ca2 0x1439c8a70800b 0x6c058802700a6)))) (q (q (q (w 0x7e40dc8132822b 0xb4c3bb815702a6 0x26c431585ef10c6 0x28543e0411b85f6) (w 0x1edc06087da823f 0x1fbc302835c8267 0x2dc08387f10fda 0x185c22b80c50182)) (q (w 0x17a4222813882a7 0x26da09cc5850c4e 0x185c27b810d06b6 0x5c409c8c3682e3) (w 0x16d405c869f0f82 0x1f2c2b382070a86 0x54c3e687c90f5e 0x30cc19d81330d46))) (q (q (w 0x39408a82d9015a 0x115c24680050236 0x14c013801b0162 0x1ff44c48a708173) (w 0x54e0da851c822b 0x189a0b8c6d105b9 0x14ec4c682678bd2 0xb561958b090ca2)) (q (w 0xb5e10385691545 0x47c16b81f30fdd 0x11b406081070982 0x7ce19d80e508ae) (w 0x88629682210f81 0x7cc11083bf0f15 0x45416a8c330266 0x9c00d80b108da))))) (q (q (q (q (w 0x2e434080b900a6 0x2ea43e0405380a6 0x2fec1a1876c8173 0x1f2c5fe85670172) (w 0x303c307895b013a 0x1edc3e087c90f72 0x25ec43e40b98fa6 0x43c1714115837a)) (q (w 0xa94364820700ca 0x22ec2b380bb019e 0x230445e88b910ca 0x11cc25784b10d72) (w 0x1944bd884c80cb 0x6f43518bf3022a 0x12c425780b91362 0x217c06687de80cb))) (q (q (w 0x1f9406688648177 0x4561078876821f 0x7ce43780cd0fdd 0x159c292877d0345) (w 0x68e103861708da 0xb5643680cd0fd9 0x26c405d85850345 0x43c16a895b03e6)) (q (w 0x3344a740bb895e 0x19408a80bb0fb6 0x12c4013801b0172 0xb9a032c053095e) (w 0x13dc08685c50b66 0x4e42988c370b3a 0x354486844d0b0a 0x39423884730676)))) (q (q (q (w 0x26243dd82070a4a 0x47c4ad87cb0ace 0x1f243e984b1095e 0x194002811b0266) (w 0x12c401380b1091a 0x20a4013c01b00a6 0x194340822080cb 0x14c25884af004e)) (q (w 0x14e18d8356804f 0x1cb436c87571205 0x1a8c43740658e62 0x21c400f85650173) (w 0x31c03340bb804e 0x39600d8c03134a 0xef421280030725 0xa6c28b84231832))) (q (q (w 0x11b422680630b4e 0x14b449d410f8ac6 0x19343248325021e 0x252c31385e90bd6) (w 0x303c321848d12b6 0x21c400f8563102e 0x394013801b018e 0x219405d8c10821f)) (q (w 0x2ee00d80c7021e 0x11b4321893b0461 0x303c40b828f0a5a 0x7c2b1810f0176) (w 0x6c01380c710e2 0x1f4c1ea8bfc803f 0x2ee3dc8c0f013a 0x1f042b286a30f95))))))))) (q (q (q (q (q (q (q (q (w 0x158c59f8bfb0176 0x39401387cd0002 0x8c2087c01f0036 0x43c3e4828f0b46) (w 0x158c59f8bfb0176 0x7c3da87cd0002 0x303c013846d01ca 0x313c03140018036)) (q (w 0x4343de86d70e92 0x2ff42f587d309ee 0x2743138617054a 0x4643e081c90b16) (w 0x12c4257837d14ba 0x11b42468c0f0002 0x2954013801b08ae 0x601387d7004e))) (q (q (w 0x94200dc4fd0a35 0x249200fc9d915ae 0x189a013c1890202 0x24343c2409d8c42) (w 0x20e205dc1df1322 0x181c5f382bb03ca 0x8ac05d86ae81cb 0x77c4598061021f)) (q (w 0x2e2400d875c822b 0x674290841f100e 0x2e2461341198332 0x674290851b0ff2) (w 0xbc24541398332 0x68e06d8b6e8313 0xbb20e4c5bb0b95 0x7220f9c1d303a2)))) (q (q (q (w 0x7260ec829f08a6 0x886189831b0d7d 0x23aa0c8c6070321 0x41c34589170926) (w 0xa3e0df8a2e8463 0xfdc007801306c5 0x122216ac38b0712 0x245a5801306ce)) (q (w 0x2792173c3f7001e 0x5a2178c63d08c6 0x1e7c3498169835a 0xbfc24981c90dae) (w 0x256c459882705b2 0x27f20e4c7e7118a 0xac4520430d854a 0x8c177864d0c92))) (q (q (w 0xd9c1b184828563 0x3c004801307ee 0x148420f8779088e 0x2c444a431392f6) (w 0x14ca18dc0bb0f7e 0x16742d188e103be 0x1efc53082ba864b 0x2a7c20f88cc865b)) (q (w 0xa945e3434d861e 0x3541a889f086b7 0x81c36589910d66 0x253442e40d58a4a) (w 0x2f1a1aec9a50cbe 0x159c06a87f5062e 0x223447a817f054a 0x89432f82ff11f6))))) (q (q (q (q (w 0x17b430e835d043a 0x12d44b785850c4e 0x12cc59b86a3056e 0xd7632c806681ab) (w 0x179c1b6c53d0c5d 0xd74432837385f6 0x12d425980d5134a 0xd76231848281ab)) (q (w 0x1d5c0c880c904b1 0x1b4c36a89910d66 0x174415f40c9854a 0x264448984971256) (w 0xdf609e868d0d16 0x244c18e85d1120d 0x50c346868b1322 0xc760d380bf00c2))) (q (q (w 0xe362d482610b91 0x291a1d3c3170fbd 0xdf61be813d0bb2 0x19245ba8a0d0905) (w 0x19f458981908783 0x84c5d0874f0d6e 0xa94303856703be 0x1bf45e343c3840e)) (q (w 0x2f1a1e2c2a50786 0x1b6433e84e3069e 0x2be44f8434f854a 0x1d943b486ed04ea) (w 0x106c13983ff0b6e 0x1d3c3ad84310ac2 0x77c10382a5069e 0x197c139c3c30ace)))) (q (q (q (w 0x9d64d88b470c86 0x27c13a88291685 0x2d3213aca430d46 0x197c1398b43044a) (w 0xb6417f8a79013e 0x9ce13a8a430c86 0x203c3e9819f1181 0xa1c58c419f8cbe)) (q (w 0x77c18b80bf063a 0xe6c24d81050ace 0x1932082c061035e 0x8c1518ae90362) (w 0x2912011c60705de 0x8a0d8c72b0ea2 0x3e43fa81d9068e 0x14940ef849b020a))) (q (q (w 0x22bc48088430ace 0x6c40ff839b035e 0xdbc57a410580c2 0x243411584311742) (w 0x2c4438487030d6e 0x41428784eb09d2 0x1f4c460839b00c2 0x181c06a8643115e)) (q (w 0x1c9c0cf856703be 0x2d0a082c65f0c3a 0x1874521810501a2 0x41613a8273168e) (w 0xc5c05f89990285 0x27e351809e833f 0x248a082c067020a 0x1f4c46082a5020e)))))) (q (q (q (q (q (w 0xcd405a4273911a 0x19f459683ad0aaa 0x1cc402b86d90d2a 0x6bc15284950936) (w 0xeb205ac39b020e 0xc5c05f80e50d8e 0x17a42f683c084eb 0xc7650f83ca8547)) (q (w 0x7f40d9808d0055 0x13402e823b0f5a 0x7641228297063a 0x143c27782750fea) (w 0x7fc106820b016a 0x230413985650736 0x2d0c2b98587091a 0x41c0d789011086))) (q (q (w 0x3545a38a550fa6 0xdf2015c1050d9e 0x121432680b1061e 0xeb205ac107035e) (w 0xa9418b80bf132a 0xa5c0f382da8417 0x82c3fa81d905e2 0x1a6c05a84e709de)) (q (w 0xac39385e90bda 0x123442187d3020e 0x29543678b470b0e 0x3540828b430c0e) (w 0x1bcc577402b8cbe 0x171c2e6844b0842 0x126c02e87ad053e 0x2d608381af0b46)))) (q (q (q (w 0x82c1d685d10cd9 0x2eca0f3c107017e 0x1fd440e82f105aa 0x2d427384ef03ce) (w 0x2d60f4848d0736 0x79e1c18bf10e4d 0x2d63e980b51181 0x2bbc5d9863d05a9)) (q (w 0x79c32f80b48417 0x2d1c2c3802b0b46 0x41452a86cf01aa 0x9ba015c067013e) (w 0x2d651a82e30bc2 0x1f4c082c2fb06d9 0x19e4287831c841b 0x9be083839b00c2))) (q (q (w 0x9ce0a08b411231 0x9d61bb85e50169 0x1eb422883d9072a 0x1614139804d00b6) (w 0x41c30b826f1182 0x168c0f3426f840e 0x159c2b488f51182 0x69c06a826f0ac6)) (q (w 0x35601588350fea 0x3540d3c6a311f5 0x22344c4802a81ab 0xac106885d01aa) (w 0x1f5c01540d58cbe 0xdac3c0402b81aa 0x3562f9859d0912 0x107c3bc844717ed))))) (q (q (q (q (w 0x7120f3c97b0a42 0xc6c5e385f30bc6 0x19320e2c1df121a 0x714187865101aa) (w 0x2ee48680bb0162 0xaea06ac5f30905 0x52424241c58a3e 0x2ea137c313041b)) (q (w 0x1caa05dc6071322 0x228c1284335840e 0x17c431f81eb0536 0xb9a0f5c57d0b46) (w 0xb9e3bc892f0b4e 0x145a1b6caed1161 0x8f41b2436f888e 0x118c24280d70292))) (q (q (w 0x30141c2850b03fa 0xeec216423d8372 0xdf65ba8bb486ef 0x2c14f80791641) (w 0x8f412680f30386 0x251211ec181089a 0x15941cd83dd0caa 0x1a2c32a8820875b)) (q (w 0x82a1ddc1410936 0x7a60f48aef03d6 0xe6c0f5c10704e9 0xb3411c4275840e) (w 0xf0605180f2859b 0x14aa1e5ca5f1659 0x1a2c50e43e38546 0x1d6c19a43e997a6)))) (q (q (q (w 0x21ac471834f869e 0xac42981050d46 0x5c410388e287f7 0x21ac17f81df14f2) (w 0x315a0b8c85305b2 0x16ec170855d0bca 0x238c48b89130ae2 0x5040ff82070d16)) (q (w 0x7c3f581a504e6 0x1840b88835113a 0xfec3e384b7020e 0x20bc42988eb0676) (w 0x5c630b802b11c2 0x1252139c02b11d5 0x1d5c1cd84bf0caa 0xff636b87490daa))) (q (q (w 0x12dc4358b2d03ba 0xcec01587c7020e 0x7fc166848887ff 0x7b41cd81eb071e) (w 0x17bc14b88e30c9a 0x7c53c85e90bda 0xffc17c889d127e 0x2384417858704e6)) (q (w 0xf8c3e384b70c2e 0x5c601588b702e2 0x26b45e385e50759 0x1d3c3a3867d1226) (w 0x19243268325061e 0x1494303860f0056 0x12fc1428b5483d7 0x1c0c3a9822b1622))))))) (q (q (q (q (q (q (w 0xc3c323831b0d5e 0xe6c0ef8061096e 0x17940c841ed8be6 0x26b424483ad0162) (w 0x1d1c1b5867d1226 0x16741928a0f0e9e 0x7ac2f981ed0ca2 0x12dc01585250736)) (q (w 0x7ae303860f00c2 0x7ac47185710139 0x26c404ec7c710d6 0x23ac3678853116e) (w 0xac47081711106 0x3e41cd83ba83d7 0x15c435081a511c6 0xc2c179801f0fd6))) (q (q (w 0x7ac0f6c835113a 0x1f1c25b806111d6 0x1b3c30e88531362 0x22dc41781711106) (w 0xfec44141718056 0x7ae015852b1362 0x81c47185711881 0x1fac0d2891903fe)) (q (w 0x41c41a889d003e 0x12dc417833b07fe 0xac0f587c700c2 0x220c0f5809c859b) (w 0x17a42f88853059a 0x5c447585a70c92 0x7b401588b711c2 0x214c03082cd1106)))) (q (q (q (w 0x12dc2f888eb105e 0x19242f481eb0f8e 0x22dc47081710b4e 0x24fc1ff409d8056) (w 0x27436785871106 0x192447585e903d6 0xac47088b70b4e 0x8c409e409d82e2)) (q (w 0x5c608381a5017e 0x67e0d281df033d 0x260441485f11731 0x15e42d18aef16ba) (w 0x24fa0f6c09d03d7 0x5c443581ef0bd6 0x1f1c3f584b702e3 0x82c52a8883103a))) (q (q (w 0x20bc2bc81ed0d9e 0x27604e802b116e 0x17a44758adf0789 0x220c43582070e4e) (w 0x25344d8810510a6 0xb6417f896e83db 0x25bc5c7872683df 0x256c47181ed03de)) (q (w 0x7be015809d11c2 0x2740f78ba91105 0xc3c0ac41ef8056 0x26440acc64d090a) (w 0x181c15284930da6 0x17b44758231820e 0x189c441886b0bd2 0x7bc2c5897f12e2))))) (q (q (q (q (w 0x238c47081ed0f8e 0x7b6015809d12b6 0x15fc31385eb12d1 0x27604e81ed0706) (w 0xbe444183ff04e5 0x214c3678a7914aa 0xac2b2856b11c6 0x15a40ee41ed813a)) (q (w 0x207410541dd90a6 0x1faa0f7c1dd105e 0x1f1c25b81ef02e2 0x7742618883149a) (w 0x158c01581ed11c2 0x8c44354171813a 0x214c4dc89710f8e 0x23ac2f685e90ace))) (q (q (w 0x189c30e88830c5e 0xe0c4b441dd8ac6 0x238c2f581dd11c2 0x5c445b813f0c4e) (w 0xae015809d0ac6 0x35204ec5f306f9 0x3c4328864d141a 0xf3c3fb413f8592)) (q (w 0x5c630b821310ba 0x81c19a87570f05 0x5c442287f910ee 0xf0c43241718736) (w 0x1a220b8c171109a 0x1e9c3f781dd8526 0x5c442b886f1012 0x283428b801709ce)))) (q (q (q (w 0x122c22a843d0b3a 0x52424282e7125e 0xc4c0dc81c1037a 0x1a8c29c82d905fe) (w 0xa4c372835682e3 0x1e6405d88a903db 0x6f442383a70ff6 0x26c40cc81b90382)) (q (w 0x25c06541ef8626 0xb432b83570856 0x27b428b81990052 0x107c2e18a0d0fa6) (w 0x24bc24585f3087a 0xa8c313848505ce 0x19f44f682ba8197 0x2e841be874f0be6))) (q (q (w 0x77c303859d0b4e 0xdac3a584308417 0x394109c4830d96 0x1944324830f0be6) (w 0x82406580b10416 0x1d4c39584bf0406 0x1f343e080bb0dca 0x271419981ef0f6e)) (q (w 0xac29c86a302e2 0x25c3ca40cb856a 0xa4016842b00ba 0xdac5068517141e) (w 0x122c21e859d0b86 0x39642682e7125e 0x139c28180270fed 0xdf45fb851708aa)))))) (q (q (q (q (q (w 0x12dc3bc85a70b82 0x16fc2e44027909a 0xcbc1f58b8904c2 0x17cc31f824d06fa) (w 0x9c32886490302 0x12dc1cd80e50162 0x149430981e7109a 0x1e6c3d48a52804f)) (q (w 0x89c15382a90526 0x210415e8bcb0456 0x10ac3a780970cfa 0x5c014802d061e) (w 0x283432685171742 0x17cc21e859d0b86 0x1214173892f0916 0x77c30382a30c4e))) (q (q (w 0xaea016c0bb0d5e 0x192418785f30426 0xb4058820b0ca2 0xa8c313802703be) (w 0x9e30386a3026a 0xa4c0da8b970f4d 0x1fbc50e822b1012 0x2ec0cf868d0d5e)) (q (w 0x215c25b806103be 0x9e35180271176 0x10f41b58c550a2d 0x1214173848b08aa) (w 0x11545b0402d8c26 0x26b438283ad140a 0x50c34586911226 0x184c43b802d0162)))) (q (q (q (w 0x21bc45084b700c2 0x9c42288650272 0x9e01580cb0d46 0xa405dc42b012d) (w 0x283420085170386 0x10f420f84150b86 0x2274173892f0916 0x32e41a8105027e)) (q (w 0x14e41518627004e 0x7743f640278056 0x6f444288070f4a 0xc4c4d881b90382) (w 0x139c22a83dc81cb 0x10bc1b585170906 0x244c3828b110792 0x2c40a1868b0d22))) (q (q (w 0x46425b8061005a 0xe6c43680e50f92 0x22e415186270a9a 0x14e415186270196) (w 0x161c015802710aa 0x2bba013c2a30c4e 0x32e2bc802d84ce 0x9a072c3f706cd)) (q (w 0x2bbc15140278196 0x9c2b186270bd2 0x25ec0a482fe804f 0x17b430e84850e82) (w 0x70a08cc5390bd2 0x1c9a09cc42b012e 0x46601580270232 0x8f414f80790175))))) (q (q (q (q (w 0x3cc008844d0386 0x13f400940bb8302 0x3cc04480bb042e 0x9b44bd89590302) (w 0x1924242869b16ea 0x189c2f485ed0c9a 0x4644a6858b12e2 0xae013802b091a)) (q (w 0x22604985ed16f9 0x2312013c0270056 0xae000802705ca 0x2ee25b861704e9) (w 0xd3c08cc6a31191 0x4fe0138001109e 0x1e7c18781a9177d 0x20044ba80691212))) (q (q (w 0x1e0c08d85270c56 0x1d5c3e189c30dd6 0xcd410380bb0eb6 0x213c2b5848d0736) (w 0x231c09f88670676 0x7a034c001004e 0x1a408c401f913a 0x9c00088b311a2)) (q (w 0x13dc57f40698056 0x126c265831c8237 0x20c0c9413f896e 0x4543cf80b1051e) (w 0x1cf409f8355035a 0x8c07c81250252 0x46c4008345036a 0xe6c29281b103fe)))) (q (q (q (w 0x23440ef861d0ad6 0x67c3f381d9048a 0x1f0c25b884f00c2 0xac034887f1362) (w 0x9c41388c71166 0x9dc46440238002 0x1a443f861d0046 0xeea011c001004e)) (q (w 0xe6c4ec86a101f2 0x69453c88c901ea 0xbcc1a588d10fce 0x12dc030802310ce) (w 0x21fc4d8861d0f86 0x209c427856b00d2 0x401388c71166 0x231c1fe84928047))) (q (q (w 0x9c00086cf10fe 0x2fc52f849280d3 0x232453c81c9062e 0xa9408388d100d2) (w 0x1b3c52a887f0f86 0x181c15b850d0b0e 0x1a60008027118e 0x1a425b8a550f85)) (q (w 0x219a034c001004e 0x401380690fae 0x9c459802b0046 0x15a405d40238002) (w 0x20e0f5802280d3 0x174415e81d718b1 0x3f41168a7a81eb 0x1cec24c88c9072a)))))))) (q (q (q (q (q (w 0x26443a4830f01ea 0x1b4c36b807d16ba 0x41c4688493127a 0xa943e18617096e) (w 0x130c4338a4d10fe 0x14b404180310b02 0x432188b30046 0x81c12a4023804e)) (q (w 0x88c1e240838d6e 0xe545e185c481eb 0x1d5c2b085530b66 0x270c08382dd0daa) (w 0x25bc31385e901ea 0x234419d8a4b089a 0x23242b38525040e 0x8c1df861712b6))) (q (q (w 0x9c463802b109e 0x292c31340fd8002 0xefc07e887f0c3a 0x3f601380010046) (w 0x17a42f582d10449 0x3f42bf8b7d16da 0x12c0b040fd8046 0xef41ab81d700e2)) (q (w 0xc3c2118199057a 0x1b8c32685170a42 0x18c36989171322 0xcec3038b2d089a) (w 0x17a443f8867054a 0x189c59f897111a2 0x162c4a585990f86 0x1234463895b129a)))) (q (q (q (w 0xac01180270002 0x17ac031404b81fa 0x256c5be8b6d1376 0x168c4ae85c5052e) (w 0x3f40258583089a 0x8e01380230056 0x942013c05f1761 0x354326402b8532)) (q (w 0x35613582508097 0x277a07ec107070d 0x39c5bd41158736 0x49608384928237) (w 0xf4a05ec0bd0441 0x1f4a094c3db008a 0x1794337413f8d3a 0x77c2b583710dde))) (q (q (w 0x222417b898482c3 0x2c40bb863a82e3 0x12141f2837d0e9e 0x77c4658afd08c2) (w 0x22f447784bb0c0e 0x2acc2c285790ac6 0x2164438865d11fa 0x188c31582f505e6)) (q (w 0x1ea4273828e82ef 0x8ac1a882930cb6 0x1d3c3a386b70efe 0x77c0cf8afd0fe2) (w 0x23bc30680610c0e 0x16142bc88f7117a 0x216443885630d46 0x261417a82f30c4e))))) (q (q (q (w 0x5dc311858f0b26 0x2c6a0bbc7cd0512 0x273c23d419386e2 0x24040b881768353) (w 0x1b0a0b8c88911b2 0x46c24141778402 0x212c45f411b8916 0x72647488cf11e6)) (q (w 0x129425385070771 0x68630881a083cf 0x2ac184817d02c9 0x7be326818f831e) (w 0x15945818a8f03e1 0x12ec060860506e2 0x1e843e288d711aa 0x170455987e9116a))) (w 0x19242ce86a315de 0x2018c7a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,76472970819332340091953300),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,123709756276895),(15,139100369043618),(17,2072663),(18,828750302635278469),(19,10920940906132227260433),(21,837766849014022289),(22,16980443365),(24,1031440876323643561),(29,108203214755541699262603271),(33,7932928714642126086279),(35,1035941177416278159),(36,1108007568553951367),(37,139102516707516),(41,11806195456742309232669),(42,8412530502476195242009),(49,626465972489200352451836190889),(50,849262534098836176721727119398),(51,12080390196),(52,3800421132487614603289),(55,7416419867933875028103),(62,1139536614034833596),(64,8621046651157975999391358970568708),(65,71951726661730808404745035325595099177),(68,15369674953),(73,125908377288905),(76,7674633752569565028492),(78,1130528865091420360),(79,835681),(80,129660319644891343849947155),(82,7342691439533838475398),(86,1491011),(87,117661972979867),(90,19608222563468536569923854163635388438),(92,12080431156),(93,31435871731112846156963865),(94,262463237855234218180017823750),(100,93997782959210404992327709),(101,2072805),(104,2015461),(106,851282595832676493),(114,65894242622850078675615876),(122,626473221542612510257459929129),(123,954862087519248519),(126,693273021577825671729526317081),(130,117110136438937),(135,5131707151779376492692357985239048),(136,981897982156111924),(137,716156463525953590),(138,6652887872659006132038855888805913),(140,14227914836),(141,70126147105808735958007961),(143,7379400274594278998037),(146,11437553330685045284889),(148,1044949476249731207),(153,6198808653876867432469),(156,37056449636262464445415526573215416456),(159,671105619348324376),(162,11363757332347545362452),(169,1013431975908991133),(172,762647537982216293665072390194),(176,250093509865237177021342490644),(177,5111776354931606614421562975297691),(179,118211795853513),(180,10330573038178409824273),(181,74357129229057803783684231),(182,139102919237789),(184,7181353014),(185,153522700714220912716403605521),(187,2150098843603716459575852614696964),(188,314467903544966805623409025044),(189,1139541011276013700),(191,117112082505881),(195,8228094621026117386380),(196,117111143047301),(198,14429790361),(199,103914654621847),(200,11363649242107862130708),(201,107598678072269438676803657),(202,123709957939360),(203,67101249760377172994998414),(207,30528623810939681727782920),(208,11437553313092724842521),(209,14295474323),(211,1032294),(212,6896781871368011104488712401494036),(213,85772108308513),(216,255046176679795866753950859272),(219,15033761832),(226,1607818055877165076),(227,1062977070844739758),(228,76167344708611022822998088),(229,123709018071197),(230,7261652348470038079605539724869670),(236,139099899183261),(238,26296165957179614920155153),(243,609136020496080754006604038278),(244,139103590588585),(245,16980418728),(246,15347970325491344474129),(247,1139548155484004503),(248,10330573038178409807889),(249,1107986675685154966),(250,810742502202318980),(251,1026924631305814181),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(256,5131991910634833088958033008705621),(262,959382181767291033),(263,702630816807034901),(264,844310773941694655622130622502),(268,609136625549358428175966994566),(269,1035923583082487942),(271,139101979713693),(273,11400551742402673942569),(274,1139546510780170408),(288,31133566412661804285370376),(289,15827450544176243048456),(292,12819210398),(294,103915929854108),(296,102266259734690),(297,1008892084880678937),(300,7261835529744121302002566739337220),(301,1062977070509138065),(302,257518126310462717474587705361),(305,9298230997419579539660),(311,9335065928325274214553),(316,86871619936289),(317,886396201694690895436865437737),(318,129757942767783),(321,17614035677212176345102210519787421700),(330,12130544221903226470881691335905116169),(333,102266461036706),(337,1139546510713331912),(344,626472015826895724501827551382),(346,548888),(348,557133772436545375752388255765),(349,1387141674136010772),(353,16576921686),(354,123709957546129),(359,623978001639660807331530440857),(362,1031444175731146949),(363,2089306092920198452038083394478102),(365,119860593524862),(366,1396149973036613654),(372,10367601624420723245078),(376,9335052420825128099997),(385,3791284592382553828425722691992756842823565318),(386,126035017979635242799349786),(387,105016045453470),(390,11437512780696078508057),(393,139103322153120),(398,2109588500407897883215809248149512),(399,11474018942780788867080),(400,851279847053607069),(403,2109588490735310590562870363340808),(406,8458527440166083633178228056989732),(408,1135026966690889852),(410,108202661339699891323461673),(416,262470492295739760873408970758),(422,76472860107359742335811645),(423,31133566489232894025179177),(428,1013431975841890449),(429,11363649245956488470569),(430,14698586308),(431,32039670540121858879045636),(432,122060220833942),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(438,527425929621138236395936456735),(439,15101313229),(441,14295670937),(443,4827783005190447967763901656973446),(445,11953868503918762827780),(446,1026937827123364040),(447,1761481),(450,117111478493317),(454,1139541561568633005),(455,1026932878649892996),(456,1026937276696404100),(457,1026937276964839556),(459,123709018054809),(462,217903744076398367667885776903),(466,12027664488512367419398),(468,15053002578593220976646),(472,26598397344524330000916488),(473,118211795460249),(475,963883583378350214),(476,1035941177416278150),(478,1035945575865442438),(480,6641530511650326749316),(481,3984960646211910934569),(485,2352974934330993486388430870093844),(486,812120101089506725772176728089),(488,122060220833927),(490,38386641791581349694840863),(494,103366958029716727928602697),(496,1139538264443338925),(498,14430150852),(499,119688268305299409180672066),(500,232759326963695735763888185352),(502,923326993851793540),(503,1008928925903593630),(504,932334193106534532),(506,986377388634980484),(507,119860593524899),(508,1387155418165714973),(512,108313439338637),(522,15101190303),(523,108203214755541699263078479),(525,13208332683068297371689),(527,15101190304),(530,72241878047169870420320452),(536,13134545706772720951337),(537,1396163716931960851),(559,8302039249149591019646),(562,14295670931),(564,1035946125218201747),(565,1013428127618293917),(572,12544200349672429617172),(575,1013428127752511638),(576,1842030525603495980),(585,1396185707164639254),(586,12617996333166656798742),(589,232759326963731751916120752136),(593,122060220711062),(596,1013428127551529110),(597,16980271292),(612,107598198429891477224464425),(619,1393954483208468545276599381456186535232176150),(625,11437445230550093045801),(632,215421516141055859897210675204),(636,108202919607636518030991401),(648,65894390187793823386845316),(649,108202698242201285109932073),(652,117111478526085),(659,815235655193903188),(666,107598235323386772274356229),(668,16980287672),(678,15637200996),(679,102763306808175503287689289),(680,8377402724799867251619418779992086),(682,1387164214124494893),(688,13208364209366676987945),(698,16510288041),(714,38387195256937462955900969),(715,102762421305909871135760404),(716,15436906723),(720,1135030811893923912),(728,1135037413527748780),(730,314468205850222213968555532350),(735,131407076245678),(746,15033409632),(755,1507497),(765,15100747921),(793,35666558688424741988196377),(797,139101979844796),(800,138555311210682),(802,881451091183166767883663155268),(807,139102516641940),(818,1751936540138848260),(819,1139538264443338916),(820,1769950938648330244),(821,1787965337157812228),(823,2109620692289638961272484285153300),(824,1823994134176776196),(829,3514653),(830,3547445),(834,124826092160020613624643610),(835,123709957972128),(836,3209981195945246973981),(839,3449113),(841,3514649),(842,3547417),(845,117112082899145),(846,689132665060360244),(847,31133566511758590756855849),(849,231),(850,7563957791726800871560),(853,89767428043307229095829545),(856,1337603178216423456),(857,3481897),(858,70126110207823587592184006),(859,3547433),(860,123708548292761),(861,14499618272979467206722),(862,1783483730447679532),(863,1819512527466643500),(864,14430150804),(867,2531609),(868,93997782959226897801060393),(871,1499305),(876,3547447),(877,2515281263158786803703400460992540),(879,1396198901773951014),(880,80273342496875),(885,3547457),(887,257522057164172478927826354196),(895,107599010100150317097787465),(898,3481929),(899,2941257),(903,14610298737421724516418),(904,3318109),(905,756685010740740136),(906,1026900988382969956),(910,693273021577906737622934560788),(911,101715093651496),(913,16510263449),(915,2015433),(917,13208332683068834390054),(922,1062973220607885481),(923,900800198816596040),(925,103366958002694580072947734),(926,954843394345042004),(927,14362091606),(929,1134987379439861884),(930,80273342496894),(932,3514711),(933,3481957),(938,3137895),(939,3481959),(942,1026940575633997924),(943,963850593599782998),(947,819735405523927094),(949,2150158272886700134584116373004294),(950,2393581855892634949342602126073897),(951,1035908187637710950),(952,684627416702812184),(953,1008886589873487968),(954,810728206269186100),(956,139102919499976),(958,314472437090649410864499040297),(959,3383679),(961,128150822743997068924469279),(967,1013398437112283152),(969,1044952223686361241),(985,968391031162069127),(999,981897982155882520),(1003,1482921),(1009,138003609215111),(1034,126033652970117782307250201),(1036,99135643833552435346219033),(1039,138548934582325),(1042,287233222680611878381157646344),(1050,139102516584605),(1053,1031441426616492168),(1056,900803498021822473),(1061,1031448024021803144),(1081,8302039248048467902494),(1084,8560320691627848442054),(1085,609126650177158998776142250116),(1100,1013420430365892744),(1104,8486403092793753395252),(1106,1026930674659663941),(1107,8486502191235465855176),(1108,12214329375),(1110,15101313231),(1112,35062058772539289297477652),(1126,981901280825409620),(1133,981902380337037398),(1139,1008926177124515936),(1144,968358042658701438),(1156,16980566204),(1157,103367511432038939215175702),(1158,3416421),(1160,11363577188362450542617),(1161,3383639),(1163,3383607),(1164,217896187293743957622208512008),(1166,6752319063033396625460),(1167,837758051981418645),(1168,65892360838755939798630540),(1169,255046176679795867854066466838),(1175,139104060350612),(1176,11437373172956055117855),(1177,11437661434118532382758),(1179,1139548155484020891),(1180,1387154318519672857),(1184,16980566252),(1186,108203214782563847118823494),(1187,9297978755151536250903),(1192,12080619572),(1193,125908511531209),(1195,12349063240),(1196,15101313225),(1197,1892553),(1199,2548021),(1201,881448370657337257603008897060),(1202,3416405),(1204,1139538264443338948),(1205,8707894651363880632489),(1206,1391646373744869408),(1207,1646776),(1208,13490364585),(1211,1112492474403037332),(1212,15348087403687419478024),(1213,15101141152),(1214,981897982156275784),(1215,13490380969),(1217,262470492037476332793191841836),(1218,1761464),(1219,109963511513160),(1220,1499317),(1222,139104999612573),(1223,5866771764703707332743),(1224,3416373),(1225,16980222140),(1226,10367592619970448998420),(1227,37782178872765186585305117),(1233,1107989974287311011),(1234,10201341976),(1235,3514709),(1236,217903139613466041255649902612),(1237,16980082797),(1238,3383655),(1239,2941285),(1240,1499289),(1241,107900983300638041969311782),(1242,1139534415481462938),(1244,1008908031625003048),(1245,131407076188334),(1246,1071984268623323333),(1247,968375085894385718),(1248,1900775),(1249,954864831465685016),(1250,101708449873944),(1251,1396185707164614694),(1252,7416419867934143488133),(1253,125908511285401),(1254,8560320698775009566884),(1257,1013429776952729733),(1259,100617461989524),(1260,1139514621721690274),(1261,11363716799950899028004),(1264,1139538263033880752),(1268,1396185707164639270),(1273,102762974757773327792111636),(1274,107598124629397786098835497),(1277,3514697),(1278,11437512780695877181465),(1279,10330856773201741160456),(1280,102762421323925919114084425),(1281,15101173920),(1282,812119194395110487953636663321),(1284,8412616117598292582454),(1286,1067478469435760772),(1288,11400484171913575432200),(1289,2924873),(1293,16980082872),(1296,1108009218089869510),(1299,314463368375831114154378469384),(1304,1396172513025081391),(1305,89464347903039054343880729),(1307,16912449633),(1308,15975263202941212065817),(1310,84628054247701536751951879),(1311,103367843513964111937658905),(1314,89464237222577360865640456),(1316,9076626847213795205143),(1318,15570641049),(1319,11437512780696078565407),(1320,1108007568553975958),(1322,1384601),(1323,93998336303003415255498774),(1329,1892581),(1330,118211795779732),(1331,93696104915636158038458375),(1332,1819512527466668073),(1334,38386641647440321484890120),(1335,2150098843603716468584700197396484),(1336,6715317487940734992405),(1337,3456759802610970293228846808983953707041439748),(1339,123709957988512),(1340,1892536),(1342,118210789040275),(1344,1013428127618302111),(1347,999917329071923353),(1348,108203214755541698256355366),(1353,8412679160296561352741),(1354,123709488226464),(1355,123709756727456),(1357,9076843046387410083975),(1360,1013430327111630998),(1362,1387155418031472669),(1363,10201571352),(1364,1900727),(1368,9298185943824139460677),(1369,1900759),(1370,102762421323924269040902169),(1371,227807566732794247322431291400),(1372,123709957595289),(1376,1130538760830238870),(1377,123157382946868),(1379,1396146123605008409),(1380,16576921702),(1381,1139531116677685405),(1383,1013423729102028959),(1385,11437512784544503373843),(1386,1035950524204638342),(1389,1108007568822427798),(1390,886400735277397602011667947561),(1392,70126147164355531113824388),(1395,11275313192),(1396,16980476083),(1397,123709957595293),(1398,14295908373),(1399,16980590821),(1401,37480722203628425615786028),(1405,123709487841439),(1408,16912810024),(1409,107598678076773038438522948),(1410,7822320299543273734169),(1412,1139514071965794452),(1414,1031441426146566297),(1415,16980590701),(1417,10920940888539839766533),(1418,954848886466486293),(1419,10367538570177045381128),(1420,2109588490735310581555671108583432),(1422,9076811512392851906713),(1423,103367511432038389324652566),(1425,968389382095954055),(1427,123709957595281),(1429,63778253305456582278062212),(1431,89464348038150891455676424),(1433,115461233888888550155075646),(1434,1035950523265114246),(1436,609136020496080754009288392838),(1437,89464348029142593159110664),(1438,828750302635262087),(1441,15301640289),(1444,2941239),(1446,16510656696),(1447,1108003720128938134),(1451,103366958029716727928528918),(1452,37480722203628425615786021),(1453,12214837302),(1454,16980418744),(1457,828750302635253896),(1459,1062977070509400240),(1460,93695551328666361425813529),(1464,1031441426146336915),(1465,10330573013989154013204),(1466,14295908485),(1467,117112082866309),(1470,16510656713),(1473,1044958822098567304),(1474,1031441426750709908),(1475,8301863581822666064020),(1476,139102516814029),(1477,1108003719927685270),(1483,15100805265),(1487,123709957988553),(1489,15100272721),(1490,1761449),(1491,7932955736241568268438),(1492,1646775),(1493,968375636925513880),(1494,14430150789),(1495,16510427320),(1498,8412674679794598215812),(1499,15570755737),(1500,10470006812),(1501,16510279833),(1503,11806195463339110563857),(1504,9298122900031526633561),(1505,71637415128354257066598598),(1507,11363649245956354228265),(1513,124825059259460919809728537),(1514,1035947774888738918),(1518,9076766473646994022553),(1519,881448370657337264749968695332),(1520,11363649242107258052628),(1521,84628054184646193696636945),(1522,14429888665),(1524,123708548309145),(1525,16509812808),(1529,126456051982423),(1531,981897982156013608),(1536,1819512527668027438),(1539,702640708921819161),(1542,107598678058758090038738980),(1543,810733705034899477),(1548,1071980419862626473),(1550,539063763928175819635938030784865318240322),(1552,702630817612669013),(1553,2064481),(1554,15089819494548301324294),(1562,8264843990133075779605),(1563,5829873772402676318229),(1564,31058292597392628380056852849211788158836362412052),(1570,123708950970527),(1571,2352987321590326626473949096230932),(1572,3467926510924654703377433573605556692495548436),(1583,16912466017),(1584,16913268860),(1592,16980336828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170455987791185 0x18f4324844d0402 0x6d428b80230403 0x80e28d81bb0372) (w 0x146a104c24f02c9 0x82e28b844f0386 0x594251800b0771 0x5963268309031e)) (q (w 0x18f428d89371369 0x187c0f78ada831f 0x7be4da816582ca 0x146c31e83f302c9) (w 0x5960c789b50406 0x13342e085ed0c4d 0x5f628b851b02fa 0x19240be84530401))) (q (q (w 0x428b863d0c9a 0x63e4af891082fb 0xf0c31782fb10d1 0x214446b859d0b82) (w 0x295435186491102 0x7bc57788d51362 0x40be81bd12b2 0x145c28d863d07e6)) (q (w 0x8c461417d8406 0x1334184891e83df 0x7bc31e8463090a 0x146c31e81650c9a) (w 0x145c226817d0406 0x74c0ea85fc82cb 0x6b40ce879082fb 0x80e00882088403)))) (q (q (q (w 0x826433800110d1 0x1282109c0231055 0x3cc24242178756 0x2e7a110c461175a) (w 0xdc4581422d89fe 0x85e27f82168463 0x233211ec62317b9 0x5e212ac8db0002)) (q (w 0x1dbc4788715019a 0x1c4c3b38775002a 0xee2133c1170242 0xf92136c41d001e) (w 0x3c00983f706c6 0x9ce22489d3119a 0x59213ac4ff06b1 0x1404098427789f6))) (q (q (w 0x17a45604289894e 0xa9e07786c0851f 0x8aa154c65d0e85 0x8ae149805f0d62) (w 0x1cea15ec2a50795 0x1a2c4c889131272 0x12dc05f8b730d1a 0x5842f08596859b)) (q (w 0xb96011886885a3 0x652173c57915c1 0x91c16741958332 0x91e12781cf03a6) (w 0x210a167c57f1565 0xbdc4df43098cba 0x3400380110ece 0xcec11189da8617))))) (q (q (q (q (w 0x1d9c091830a8447 0xc2e00680070022 0x1f6218dc1df0445 0x1cf406485f302fe) (w 0x1c543be84e301ea 0x2acc35185790ede 0x1dd44c282fd0e26 0xcec184883f17ca)) (q (w 0x44421830b0c22 0xcd207ac00d000e 0x204a185c4e31692 0xc9619d830b14aa) (w 0x268c0f981130691 0x443b3861d05ee 0x93c125800d000e 0x7ce4b788228227))) (q (q (w 0xa34188875704f5 0x138c2ca82230daa 0x7cc17e871303be 0x1c0088607064a) (w 0x149a0f9c33b001a 0xbec16982470002 0x20ac0e7800d03a6 0x7cc08941d381ea)) (q (w 0x1dd407a882b1086 0x44003800d03a6 0xedc4ad88368227 0x15c42af855b0b72) (w 0x74408988370c32 0x3d600680f503aa 0x15042d18309107d 0x73c07a88330af2)))) (q (q (q (w 0x44e3da80f583aa 0x48c5438b35094d 0xf1a0e8c4610c46 0x15120e9c4170732) (w 0x7ce0ea81cf0b46 0x7540e7857b1399 0x5f41f98640839f 0x1184127861b114e)) (q (w 0x88e06382d083ab 0xa9436280810d95 0x88e25d82228103 0x93c0ea84fb0c81) (w 0x5f630d846102fa 0x75631d81810a41 0x3e42f185010399 0x91e0d68be2839b))) (q (q (w 0x1282125c9ab0a61 0x13fc024424f8c36 0x12627d804885a3 0xc2621f844905b5) (w 0x2594486896308ed 0x17b431543258c0a 0x234434e82fb090a 0x1f5c43b433390ee)) (q (w 0xd260118c5e868b 0x2ec460434b91d6 0x158c351872711f6 0x9a40e340bb8c4e) (w 0x255a0e3c24504be 0x261446f425f80d2 0x2b2412f888c84d3 0x2614315898911be)))))) (q (q (q (q (q (w 0x2ec46f425f90ba 0x1894446848508c2 0x217412f82f30596 0x97e2f684848177) (w 0x2ec31782cb0c4e 0x1a444640bb8fa6 0xccc1a280ba86a3 0x34205dc8d110ee)) (q (w 0xcc0c443338c3a 0x298c2bc81c68313 0x7ee15b81f503f6 0x185c103839b0169) (w 0x6260c481fa816b 0x174439d41fb94aa 0x1a2c4c889130582 0xb0625b813d0d1a))) (q (q (w 0xadc1c181c703f9 0x237c08382c0838f 0x162c11a88c1130a 0x7f615281d70c4e) (w 0x7f447d85770c4d 0x6b43d641fd8fa6 0x146c29084fd0612 0x6be0d788eb0332)) (q (w 0x23045c18033038d 0xd2430c84b711d6 0x223446f81fd01fa 0x8d417a82331566) (w 0xaec36686930bce 0x6bc0eb80bf062e 0x111c22f40fd8fa6 0x6d428d8521083e)))) (q (q (q (w 0x2acc46f834911d6 0x3f43fa85e7046a 0xcc017848681fb 0x3f40c4402f88c2) (w 0x3f646880bb03f6 0x6be4c282351565 0x6240d7802311bd 0x276c4af8930838f)) (q (w 0x1b3c46f888d1152 0x24143018319035e 0x203c0c481d7038e 0x2ee46880bb01fa) (w 0x1bba07ec061165d 0x15e431741898a4a 0x6260ef8188835f 0x25c177822f00fd))) (q (q (w 0x984124800b0122 0xcbc110824d0386 0x2ba4290863f0302 0x283424286490ca2) (w 0x102c20183eb175a 0x129428083e506fa 0x1fe2308bab0c46 0x11f418785e10495)) (q (w 0x18244b2890d102a 0x71e27d8ada8123 0x7ee4ab84b304d1 0x23040fec37f11bd) (w 0x26ca117c4b9095a 0x159c2928431040e 0x7f61a481fc8467 0x8d618b817f0fe9))))) (q (q (q (q (w 0x202124c5891565 0xa945e3823306ea 0x15e455942338c2a 0x23ec1da87448497) (w 0x23d4242823301ae 0x23c425383950496 0x217417b888d1182 0xbec43b823505fa)) (q (w 0x69a130c8d108c2 0xe2c47a8bc70102 0x98400b80e7090e 0x217443b82a5046a) (w 0xbdc17e82fb111a 0x237c3e984610586 0x7f446084b3097a 0x5e0fd822f11a2))) (q (q (w 0x2412073c3391261 0x12720fdc8d10a72 0x1e0c03287571512 0x183c42d82070ad2) (w 0x7f61cd810d09ee 0x2372117c9b11115 0x23cc47c885b0616 0x1a8c2f38985117e)) (q (w 0xcec29c896f035e 0x14e4117846d03f6 0x7ec1b9887483f7 0x12dc08a41fb8a72) (w 0x8be2bf8878822b 0x8d628883ab0011 0x146c290844710e5 0x2932130c18b0372)))) (q (q (q (w 0x7ec10442698b02 0x128a160c875130a 0x107c28b8147083a 0x8c43a42ef89fe) (w 0x21a41a2c9510613 0xd562bc86270c36 0x82201ac1490069 0x189c2f6861b16ea)) (q (w 0xd21acc95110ea 0x10342028521029a 0x193432481f70812 0x129c2b883b8806b) (w 0x18940018521028e 0x44401a85f306b2 0xbf417282ef04ee 0x111c43a83550582))) (q (q (w 0xb9417782770222 0xd642c288750582 0x26c442f403592a2 0x2284432805f0482) (w 0x21b42b8858510de 0x53652a884506aa 0x1614437869f10c9 0x9ac04341f78ae2)) (q (w 0x169c20783970ca2 0xdfc0888391088e 0xd54104827709fe 0x254443a85fb006a) (w 0x17b40a68626810f 0x524360848510d2 0x1e5c14980870626 0x21d4160871f0bf6))))))) (q (q (q (q (q (q (w 0x2474133408792a2 0x7dc434861b038e 0x21d41ae886709be 0x1f74088838f02ca) (w 0x145c45681bd088e 0xd41aa886d0a36 0x29e452a8845010e 0x1b7a01ac62f12de)) (q (w 0xe5435684a3122e 0x17c0a6c2410452 0x21bc2b18865040e 0x21a43518ab306fe) (w 0x27141498339068a 0x21143fc8797006a 0x4d452a8261058a 0xd6043835510da))) (q (q (w 0x21d4236837f0411 0x2ea417f408790ca 0xd4561416590ca 0x986184886883ef) (w 0x14e40b281f710ed 0x924043886710ea 0x21e43a82e510ca 0x3ca0b2c44b13c1)) (q (w 0xee424281f78006 0x186c2538b8b08d2 0xf04242424988c2 0x154c3838a0484cf) (w 0x442135c5250ad2 0xb0613b8a951406 0xc2621e84470221 0xe321a2c5010a2d)))) (q (q (q (w 0xcbe126832f0b7e 0xee434789ff051d 0xe441ab80030dce 0x60c3cb840f0526) (w 0x18fc187832f037e 0x4442d386490ca2 0x1fe419e851709fe 0xb040cc8309068a)) (q (w 0x11b425d820904ee 0x152443a83bf10ee 0x1ee404380610a5a 0x446033886b006a) (w 0xbfc09781270ee9 0x14e4434807f175a 0x87408888670046 0x21ac01a8087077e))) (q (q (w 0xd6296887500ce 0xb9401a8ba51089 0x92c130403590ea 0x148201ac03510da) (w 0xd405c4067837e 0x188c0968a50806b 0x21e1cf83c880ff 0x4ea05cc2ab02ed)) (q (w 0x81417441118162 0x175c2f28a3d0206 0x2c41b58a648207 0x2be0578162825b) (w 0x29c25284c50bf9 0x14433540a78146 0x197401a405180ae 0x47456d416390ee))))) (q (q (q (q (w 0x118425041778c36 0x13ec45342058c36 0xec533420987e6 0x1d603a8b2a8077) (w 0xbb2130c3eb07dd 0xb0631182b3024e 0xd92172c2930481 0x8141e883610146)) (q (w 0x7de00581f685d3 0x29624180a50999 0x11845ba82e90d81 0x216c17e87d085db) (w 0x1f1405f87e88613 0xd1600e837a865f 0x1bba1aac4fd0661 0xf7c27043578bc2))) (q (q (w 0x1974460435989ca 0x1f521b9c8bf06bb 0x43e24375833a 0x295c16e437b8f86) (w 0xe1e22b81070962 0x1fa1a4c65f0691 0x14140bb407f8a02 0x64e302819282ef)) (q (w 0x8c2024c4670091 0x10fc13942318c0a 0xe2e3028bde84e7 0x96208ac5690229) (w 0x18540324259854a 0x84630a821080cb 0xc9207ec56901f9 0x159c0c4432586e2)))) (q (q (q (w 0x976149825c8313 0x1df21d3c6150ed9 0x15a405a43ab8c2a 0xee30a803a816b) (w 0x3122041c5670105 0x31c04843ad8962 0xed632e87d08123 0x54a1ddc107188d)) (q (w 0x19ac60e415389fa 0x26f413143c586d6 0xd9c11e8766878f 0x10f43ae423d86ca) (w 0x446343cb888e 0x6437743cf91aa 0x276c1138081003a 0x149415282070d56))) (q (q (w 0x41b9401983be 0x179c08289871166 0x2f521b9c86505f6 0x2a5c13943db8892) (w 0x235a139c1bf0a42 0xf7e0df8001152e 0xf7c290843f07b5 0x235a1edc273037e)) (q (w 0xf6e1ed83df8046 0x13fc5ea8b8903a9 0x20dc1f282ed0d82 0x93a0eac3df04ee) (w 0x13fc116851704da 0x19442f985a717aa 0x9dc0c0822d8c9a 0x111c5ea43e387be)))))) (q (q (q (q (q (w 0x9dc1f18521083e 0x2ac23443e387be 0x140428a8921030a 0x1f8c1dc824e8157) (w 0x110c32485f30156 0xfac13b8405080e 0x15340ef81728157 0x23ec19e858710ae)) (q (w 0x6640da80c71012 0x1e9c1cb85210f96 0xf7c30d862707b6 0x2324195886f061e) (w 0x13fc456417383aa 0x5cc0558bd5030b 0x8b41f183df04ee 0xee2055c3df04ee))) (q (q (w 0x145c3f184a10886 0x5ce2f985e907d6 0xd20eac30f1325 0x111c198422d8e46) (w 0x6e400d841f07b7 0xa4c5cb87aa87bf 0x237407187f30d12 0xcc423184fb090a)) (q (w 0x4d4184851b083e 0x222c0fd82fb10ea 0x23721f1c80d1362 0x1fcc1b087ab03ba) (w 0x6f40a381c10a2a 0x222c406844707c6 0x21d409a83091362 0x20320eec1fb05f6)))) (q (q (q (w 0x4940d088dd0a02 0x16c412285be8343 0x8dc13187350852 0x11343518899045e) (w 0x161c31385ed0d36 0x177459983c6845f 0x11424e8b831096 0x1134117839515aa)) (q (w 0x1e1c36b874909ce 0x161c351848d0db2 0x22fc25b8b5687c7 0x179c35188f907c6) (w 0x41c58f88cf0676 0x1b5c3a484e70c22 0xfae53c88f887c7 0x15545e3831104f6))) (q (q (w 0x216c17f81af11e6 0x264415282d907c6 0x68436a87570da6 0x1b320d0c7d110ea) (w 0x14404342438486 0x116c0e9870f06be 0x21e25d85d708b2 0x9ee22b84af0b2d)) (q (w 0x216a1f1c47f1019 0x2e9442d43ef8bce 0x1fcc575880c87f7 0x22fa1fec2cd147e) (w 0x1b5c3a483fd12b2 0x241447c81a1024a 0xbe443a82fd1382 0xc241fd88dd020e))))) (q (q (q (q (w 0x161c1f782f51116 0x12dc1f4430990b6 0x23e21f4c33900c2 0x20340fe83ef8d46) (w 0x241419d8309043a 0x23e430c822c87f7 0xff6257845705ae 0xf721ffc56b1675)) (q (w 0x81c2b4839b00ca 0xfba201c4af08ae 0x101e19d83090616 0xf7e0dc83df0a41) (w 0x26419043fb87f6 0x1fcc2248085030e 0x6b40d283310f56 0x13f428180b10332))) (q (q (w 0x1a2c406871d0282 0x18425b8bd307d2 0xfec3e881a1020e 0x20fc27389050676) (w 0xe6c12040858612 0x18642bc88f911e6 0x17c149822d0c5e 0xb143d5405f8612)) (q (w 0xadc04282fb00be 0x26603483ee80bf 0x2ae440641878612 0x23cc53188f903fa) (w 0x214184821d080e 0x68617d88750676 0xc240d080990fa1 0x2c454d898e8133)))) (q (q (q (w 0x14a42b78c390432 0x13cc27a83950c32 0xb5c485849911f2 0xb6410e88ab11fa) (w 0x1fcc25784570c2e 0x86421383b68343 0x15bc0578a9b032e 0xf22057c6190a52)) (q (w 0x1b5427987050682 0xe6c27184030b6a 0x13405788f90ad2 0x2c4066814f0fe6) (w 0xb64246821d11fa 0xa941ce846d077e 0x3e4257845710ea 0x13cc18140af8216))) (q (q (w 0xe6c20185b50422 0x12bc22b82070ad2 0x53c53188f8829f 0x182447e810b015e) (w 0x115c43a82a5073a 0x23cc0dc8309095e 0x1d2455281a0815f 0x1b4c36b899112ca)) (q (w 0x143447980af0926 0xa9419d80850612 0x21d41ea880d0c12 0x12bc0c387d100be) (w 0x1f4402f8875080e 0x1a41f5405f830e 0x233c04c81fb0fa2 0x241402fc30900be)))))))) (q (q (q (q (q (q (q (w 0x2660dc8afa810b 0x2be17b805f1115 0x251c1a183d507f9 0x2f044d8880d1116) (w 0x2414184898511ba 0x22fc0fd88cf07be 0x1ae43f9410b92de 0x2bc45f82a5154a)) (q (w 0x237449886d31322 0x24141a182fb10ea 0xbdc44583df101a 0x52c5c2414f8216) (w 0x233c45f88f30392 0x9642b38b128297 0x1c9c2f6814b0322 0x53c4ad88f9040e))) (q (q (w 0x1b544c886b30eae 0x2bc49888bf0da6 0xd0c184850d11ba 0xa941ef880d120a) (w 0xbec43a82f71116 0x52429040af8216 0x42c1ef81dd0d82 0x26440f6414b815e)) (q (w 0x6640e08aa50f56 0xe5c29087f3103e 0x203448283430612 0xbdc44582a507be) (w 0x233c08582fb10ea 0x71c1ed414b8296 0x13ec1ed4147828e 0x42c17781470a36)))) (q (q (q (w 0x2be0a580af0c36 0x1f4407c80ff07c5 0x824198410b815e 0x1a8c5018a9506fe) (w 0x237402f85a0828f 0x4ea0a5c905028e 0xb7436b869315da 0x42c35188f9040e)) (q (w 0xcec02f88dd08c2 0xc24030814b0332 0x17e48280af0fa2 0x14b42b085b304c5) (w 0x42c04988f28217 0x1a6c16e86d50eae 0x23e42f6833b040e 0x1c9c2c2844d120a))) (q (q (w 0x22fc3e881070d46 0x42e18480af00be 0x22fc085837f11b9 0x6b4193405f80be) (w 0x6540a0410b80b6 0xf64485804d09ce 0x1b5c1ca86930e92 0x41c25882dd070e)) (q (w 0x2374308833b040e 0xdfc226890511f2 0x1f4418486a30b0a 0x50602f88cf015e) (w 0x66425180f91231 0xe544068a810a02 0xf341358a6d085e 0x158c4798ab1040e))))) (q (q (q (q (w 0x1a8c559824b11f2 0x1f4425d830900c2 0x241419d8611015e 0x50445f808511ba) (w 0x17e4fd805f119e 0xb7416f81cd1019 0x23e4103856916d2 0x17c36b87590d46)) (q (w 0x237448286110676 0xc240a088bf010a 0x96202fc0af0fa2 0x1b4c4c881910186) (w 0x21636a87570d66 0x178c51c40c385c6 0x77c11181610e4a 0xd20a0c4bb018e))) (q (q (w 0x17c44581411312 0x2bc3e88309117e 0x284c08a403591e6 0x122c46e836b13ea) (w 0x23e443a85250d82 0x1f4418486a31312 0x22fc02f888b015e 0x2c401a88cf11e6)) (q (w 0x20342248354822b 0x1eac290851b083e 0x2c6412e8199033a 0x1844c4887503be) (w 0x23cc2b580af0fa2 0x17c44588bf0612 0x6fc5cb414b822a 0x67c3d587f3029f)))) (q (q (q (w 0x26240a588750526 0x1f4418488bf00c2 0x17c44588f3015e 0x2f8407c82428297) (w 0x22fc03087f30492 0x61e43a88f30fa2 0xa4c3a786b707fd 0x6fc1b587ab13ea)) (q (w 0x21d429281870906 0x51c351898911f2 0x23cc1848061022a 0x1fc406819d08c2) (w 0x22fc0a584b711ba 0x17c4458035119e 0x187406880af0fa2 0x222a01ac05f1116))) (q (q (w 0xd601a805f1752 0x17e4d485e30cdd 0x202057c03518c1 0x484037411586f2) (w 0x51e32e88de80df 0x104c0a5c53506bd 0x206450285e10206 0x259448687050b2e)) (q (w 0x2adc346869109ba 0xdc42b581a50286 0x1784322410380c2 0x1e820c3c4790b2e) (w 0x50c1238199172e 0x15446980610976 0x1a54296814110d2 0x30400287e8832b)))))) (q (q (q (q (q (w 0x51c46e81950162 0x21a402a88d3043a 0x234a0cac52d0282 0x21a43f48055000a) (w 0x87405880c70182 0x10d436d40058a5a 0x206450284590826 0x1a444b287050b2e)) (q (w 0xdc40a18ab70d1a 0x6b428680610976 0x5bc00288d9112e 0x53c3d0419791ba) (w 0x2624440414f832e 0x234c0a787e90206 0x236446e800500aa 0x50443484bb0a5a))) (q (q (w 0x1c943a78186800b 0xdc42b58605032a 0x52a0a7c0050976 0x52e2b585e10dfe) (w 0x52c33583e71401 0x20645028413007a 0x65438487250e9e 0x236444b80b7018a)) (q (w 0xf600284bb06e2 0x14941cf86ff0ed5 0x61e61283a88297 0x1bfc26d85e11401) (w 0x6b41498326832f 0x65c35d8717086e 0x104c0a58187007e 0x1d3c40c8a050a9e)))) (q (q (q (w 0x65402a87090e4a 0x21a4002814f007a 0x225c25d80610282 0xdc42b5852d11b2) (w 0xae14e802a800b 0x8d201ec427008d 0x25b415f403f87ee 0x11e06682a5062e)) (q (w 0x3a002c0051185 0xc120a5c04905a2 0x53e31c82ab067e 0x62205cc2ad0171) (w 0x4561528191022a 0x138a061c2070185 0x30a042c2a5010a 0x8d2061c2a50c2a))) (q (q (w 0x188c0938a7d038e 0x62627d8958830f 0x656230821707ee 0x23a20cbc02311a9) (w 0x197446841a1806a 0x73622485208393 0x58a0eec2b705fd 0x140457541ed97ca)) (q (w 0x77c4c8832c83f7 0x826508819083fb 0x17a02ac05502c5 0x23a202fc1610bc2) (w 0x17540d041618046 0x86632e81a08423 0x231a111c33d0455 0xd2116c6010bfe))))) (q (q (q (q (w 0x5043e942358cba 0x77c02f42439182 0x22e202fc3710ad6 0xd2c46f42498e4e) (w 0xb8405c82dc853b 0x1fb205cc2d9015a 0x58a162c8c7154a 0x65c47942d18e46)) (q (w 0x39600480e4832f 0xb5e46980230431 0x2352081c0c10205 0x6fc0e64005800a) (w 0x39600780e4839b 0x82216fc3571351 0x4dc171420980c2 0x1ab44c889170322))) (q (q (w 0x1841528a450d5e 0xbfe34681f0826f 0xc0e09e86c70289 0x41c18c82bd06a6) (w 0x40578609018e 0xbe40b142bd8962 0xafc15c87d2860b 0x237a15cc2a51222)) (q (w 0x27f415e880f0a02 0x185415c895f054a 0x16fa15cc6a311f6 0x8dc0e18c190a06) (w 0x93456a889900f2 0x19344bd818103ee 0x169c1c942bf890a 0x1c43248aef1706)))) (q (q (q (w 0x18c21183bd0006 0x17a42f585ed057e 0x29543518ab30c4e 0x18e4b8896f0b0e) (w 0x295444682b90fa5 0x58c18c860312fe 0x1974031803512e2 0xae603180350392)) (q (w 0x9fc12285b116cd 0x1ad413189bb04ff 0x8dc5c142bf889a 0x8de22685cb078e) (w 0x212c11b827f0b7d 0x2b54211869b00e2 0x189c559822f0bda 0x1a8c4b780630572))) (q (q (w 0x7a415140638b0e 0x1434313865d0342 0x18c117c8c10b0e 0xaf455988b4846f) (w 0xbd417c887d02c6 0x29543e085870bce 0x18c11b827f9166 0x8be117827e80c7)) (q (w 0x18e117806312b1 0x2882117c1a5180d 0x7345fb42378c36 0x58a13ac275152e) (w 0x7943774105820a 0xe0c08d41e586f2 0x9fe15381628237 0x9d2077c0ef02c5))))))) (q (q (q (q (q (q (w 0x99c2344275837e 0x280c16481810442 0x13fc5fb81670c76 0x2eb4242827705da) (w 0x1184573885b07ca 0x1a8c409884f130a 0x196c3aa894484cf 0x70c01585c90b66)) (q (w 0x18c431f840f0306 0x192432885210722 0x169c2238003067a 0x139c1ca83b90fee) (w 0x1294253847f17ee 0x158c13b88131716 0x215c306861b0c4e 0xa9e12588550d46))) (q (q (w 0x1c843a58b0f0461 0x11b458281330b2e 0x213435188570f6e 0xbfa15cc4550be6) (w 0x1e5418780c7102a 0x263413a864d02c6 0x21541b8846d160a 0x17cc15c884d0496)) (q (w 0x186c31385630f6e 0x2fda15cc24b10aa 0x2cca17cca951406 0xac34585c90efe) (w 0x1f6c09981c316e6 0x1fdc19e87b71026 0x5a440a868c8267 0x9d410f879502c6)))) (q (q (q (w 0xc3c27385010266 0x194428b86310c7e 0x2c142d384470c92 0x1a8c42b860d0f6e) (w 0x2134125885506e2 0x11b415c82a701f2 0x2fda099c27705f2 0x217413b8133030a)) (q (w 0x4ce580837f04ce 0x99e42880231601 0x198c31c815d0d09 0x199433587890d7a) (w 0x26b4170803b0212 0x1b141458291122e 0xc5c552804703ca 0x1e543ed8339019a))) (q (q (w 0x7040de85250fee 0xbe442a81990372 0x143442c88490496 0x1854313856304ee) (w 0x211c15286a310ae 0x1824573885b1362 0x186c099872302c6 0x1b04427403b84ce)) (q (w 0x9dc17c803b0292 0x4cc573885b130a 0x58a01dc1b704ce 0x43405a40e181c2) (w 0x42617d8162816b 0x58a086c2d302c5 0x3a40b1413385e6 0x3ce15b80f281d3))))) (q (q (q (q (w 0x58a075c0eb02c5 0x3740b140d981b2 0x6de164816281bb 0x58a078c0f102c5) (w 0xabc0b142678596 0xa2e191816284eb 0x58a0fac2b703e9 0xcac0b14291858e)) (q (w 0xabe1948162854f 0x58a15cc9d702c5 0x87c0b142c793b2 0xb262328162843f) (w 0x58a165cb0902c5 0x2c340b142d3931a 0x5b60b6816285c3 0x58a179c79302c5))) (q (q (w 0xadc07b42f9906a 0x93615b824c81ef 0x58a17dc2b7181d 0xc40b142ff92ee) (w 0x89615b82248063 0x58a158c2b70561 0x26240b1401f803e 0xb9e15b82e682c7)) (q (w 0x882184c2b70781 0xadc0fb4221856e 0x46e15b811a83ef 0x189a07bc0f71679) (w 0x446b42a38546 0x1a6c0c342b78232 0x82a0c3c4610022 0x14641c2800909f6)))) (q (q (q (w 0x1184311821700fe 0x6541b1407f82ce 0x2c8c311807f07ca 0x1fe0b3818708c2) (w 0x128c00880a50025 0x2dd418480f30952 0x2960b384610bd2 0x4c40e3803f094d)) (q (w 0x133201fc2170296 0x12a410183f709f6 0xfc2f4813106c6 0x12a4550800e8263) (w 0x127c105414b875e 0x2dd424181310296 0x59c03f8461007e 0x13ec0528ada8263))) (q (q (w 0xb2405184a90026 0x2562051c1670016 0x28e05181310a02 0x120c1b181210295) (w 0x4d41c280d70226 0x11aa052c16708c2 0x36c30d803f089a 0x1fc23080a50146)) (q (w 0xfe230848502ce 0x23ec03fc65d11f1 0x2960da86868147 0xa0a06bc1ed03dd) (w 0x8cc01b8059066e 0xe6c0d8830b1246 0x27a201bc2a5040e 0x1ae43f388d10192)))))) (q (q (q (q (q (w 0x224c46580371166 0xde52a884f040e 0xd3202cc22501a1 0x6406482930f1e) (w 0x159c10389e90b2a 0x230c13b88d10c0e 0x213c02c88c7006e 0xf9200cc0d714aa)) (q (w 0xfc3288bad02f6 0x35e00080ae806f 0x4f206dc5ef0219 0x25940d4410d932a) (w 0x282098c6091322 0x15ec29f40a182b6 0xb4209ec3810b4a 0x220206dc10901b6))) (q (q (w 0x194446e414b9362 0x23720adc30f0632 0x74218417b828e 0x204359874b044e) (w 0x16740ad835b0d96 0x52c2b382070786 0x1a8c46b88511526 0x2efa00eca5511aa)) (q (w 0x1d3c0cc87a10dd6 0x170411885210bf6 0x192418785670b3a 0x21442f4833b1212) (w 0x197446e408191aa 0x18ac4b788b50102 0x295408288c30c5e 0x42446f86a311ae)))) (q (q (q (w 0x2040b188808103 0x1640bd401d803a 0x9a400e81af0212 0x197c161401d803a) (w 0xbf400e88d30aea 0x10c4010825880b3 0x234a010c2a50322 0x41600e80818e7e)) (q (w 0x73c5b880751075 0x46e2bd811a8297 0xf5c202841d01c9 0x17dc1c1858312d6) (w 0x2dc40e7807508c6 0x24c170811b0296 0x24e083830280eb 0xee2072c0c703e1))) (q (q (w 0x12630d82370092 0x128428b817304d9 0x197406b411b8be6 0x1a8c1f980488297) (w 0x12c406083ba8093 0x5ce06b84df08ae 0x1f0a0bdc6a317a9 0x23ba0c3cb1505f6)) (q (w 0x237a0c8c8bd0326 0xc1450d41938676 0x6a61828538832b 0x165c02b84dd010d) (w 0x27ec4d38143156a 0x1d1c3a68695135a 0xdc429285650e9e 0x9f411c40578182))))) (q (q (q (q (w 0x16740eb829b0b0e 0x149402b82310716 0x6a446b88c30aca 0xb6405686a3060a) (w 0xb1c0d2882b11b2 0x20ac46a87e90f8a 0x654153828b0046 0xc4a043c02300b2)) (q (w 0x161c15141958372 0x13f446d41a9877e 0x6ec5938165188a 0x39418087a10536) (w 0x1a345188ad314e6 0xb6405680910da6 0x14940f2882b11b2 0x78c30a86331006))) (q (q (w 0x1594152837105be 0x8c4618193018e 0xadc52a858706f6 0x21c0d483cf0d46) (w 0x193431d809c810f 0x1643e2404b8096 0x230a02cc0010976 0x8c04380590352)) (q (w 0x145c20a8138810f 0x170446d80290a42 0x10042048a0d0b86 0x6dc3bc848b125e) (w 0x12c0ee82f9055e 0xa601185390546 0x143518069056d 0xefc16c802906f6)))) (q (q (q (w 0x72014c0870076 0x2e9a00ec0290046 0xa60978215068e 0x237a04ec5650461) (w 0x4a2000c8d10002 0x2f0c56a80030726 0x1a8c32485170b4e 0x161431385e9089a)) (q (w 0x8740f5801d116a 0x161400e88b48253 0x6dc32641398af2 0x17a42f68129090a) (w 0x22d4042896f0c4e 0x1a8c46b801d11aa 0x7ac08287c50272 0x21646f821d0676))) (q (q (w 0x1a4c072825b0f41 0x1640ad89110d9a 0x168c0f488c30062 0xec03183bf010e) (w 0x4143e28139010a 0xc455488808063 0x3e418382b080b3 0xcbc0cc81bb0276)) (q (w 0x114c0338b97049a 0xffc0ff82930f42 0x7f434686af148a 0x14e4099804b061e) (w 0x235445a800500c2 0x1642b185790b0a 0x2204367861d0076 0x20408287c50062))))))))) (q (q (q (q (q (q (q (q (w 0x1f41488b5c800b 0x1665a485128063 0x962031c06d0075 0x1aac3a380cf135a) (w 0x11a2036c4c902f2 0x239a040c6a3022e 0x235a042c5070a0a 0x1ec2043c6150d46)) (q (w 0x1eba067c1a50336 0x1f1a067c0cf06ea 0x45e13c8805033a 0x4a60d582530f8d) (w 0x25a209cc65d015d 0x13fc1fb415b8afa 0x5f41c8417989f6 0xd8c32186a30496))) (q (q (w 0x6dc4c2417d86fe 0x280c0c080f50442 0x5f441f804b0d82 0xdfc1258391071e) (w 0x8c154404b86c6 0xd8c421804b0ebe 0x12c32f87728097 0xf94025c3631086)) (q (w 0x3d4011875e81eb 0x87c0bc811a81eb 0x1d9c081801505a6 0x186c4c282770266) (w 0x50402a87730d46 0x1c5437087370976 0x1d7c089804b03e6 0x1cf406b875f06fe)))) (q (q (q (w 0x2e943a1803b01ea 0x1d0a00ac7430426 0xdfc4be40f581ea 0xfb41fa80f504aa) (w 0x40e3a1801507e2 0xa9436486151265 0x8f425382070e2a 0xda40c6803b05ce)) (q (w 0x1cf41b383650096 0x3d412a861b02f6 0xfc41f6874307ea 0x2e9401d4113802a) (w 0xfd412a81410237 0x541f883ed0e86 0x1dc407a873d0206 0x56c17341038226))) (q (q (w 0x44c08187148227 0x40e3a1804b06d2 0x952089c3050ae9 0xfb41fa80f5130a) (w 0x56e3a1801507e2 0x1543b98289049d 0x44c01d815b0266 0xd9430d81ed0ee2)) (q (w 0x1d0c1fa825506ce 0x35c00a83f107da 0x5608180f50e7a 0x12043c617010d) (w 0x140404240f58046 0x29e05480a6810b 0x392054c617070d 0xbf401d40e58976))))) (q (q (q (q (w 0x115c25784d68207 0xdc406b86010aca 0x56e2c3803a8227 0xea0bcc5810075) (w 0xa7c01d417b85ea 0x63614b803a82fb 0xea03cc0790075 0x1cc01d407b80f6)) (q (w 0x1ae035803a80e7 0xea038c0710075 0xc1401d407780ee 0xee11d803a8327) (w 0x7e20cdc21d0435 0x8740fa41a9843a 0x6c610e82a08357 0x2420e3c21d03b9))) (q (q (w 0x15e429f40918976 0x1d0c1b4804b0b46 0x26bc1c54015802a 0x18ba025c5250e56) (w 0x77608181cf82b6 0x563a2865d0029 0x5120f1ca4904d5 0x2400a41458632)) (q (w 0x2002004c013001e 0x151a009c8c30a02 0x520f2c5a50712 0x5540a8804301a6) (w 0x82021c0250246 0x13c11440d38eae 0x54607a81a0809f 0x26b4171848f0a25)))) (q (q (q (w 0x1b141038613122e 0x159c29282a506b6 0x7ae4dc862a83d3 0x2b1a0f7cb39169d) (w 0x7c610380ff063e 0x138a061c1070185 0x3a412f405980b2 0x243406941f385a2)) (q (w 0x1b4c36a86ab1322 0x7b42bc84e311c2 0x220c19d80f51566 0x1a8c47188eb1362) (w 0x23ac32e81dd11d2 0x21ec3d9801481a7 0x3c401782b883eb 0x4cc16481f5005f))) (q (q (w 0x234a0fcc61b04ea 0x1f1c45b84b7130a 0xaac0f08a6e83fb 0x1adc4e382dd01fa) (w 0xa1c146875b0db2 0xcec29282410a26 0x80e103856900c2 0x80c470857903c9)) (q (w 0x2140958b4f072a 0x5409481f1100a 0x3c406e82e901de 0x20bc44d80b104ce) (w 0x12ec46288eb11ca 0x238c25b88d30c36 0x1f1c0c980610d46 0x186c06888e081df)))))) (q (q (q (q (q (w 0x7f4077848483cb 0x118441781f91106 0x12ec46284b711a6 0x23aa077c7c7116e) (w 0x3bc0f8c37f05ae 0x71c0ad40ef81a6 0x23a20fccab3130a 0xb640fc41fd8cba)) (q (w 0x22dc25b88d301de 0x80e06987c703e2 0x14240ec8ae90051 0x2e2c1c7840903ee) (w 0x4bc1e88483090a 0x15e4230861b0006 0x52014c7791566 0x3b636081a301da))) (q (q (w 0x1d2c4fa836b07c9 0x1fac05f8be10d96 0x2384292802901da 0x23a4559857902b6) (w 0x20bc10188830baa 0x234c25d88c501de 0x22dc35188e3096e 0x2fe06987c703e2)) (q (w 0x2d3a069c46103dd 0x11840f38045808a 0x112077c61b0d46 0xa040cd40418082) (w 0xacc09382c105d6 0x1d40a588c4808b 0x1acc3ab802111c2 0x1b4c36a8991121a)))) (q (q (q (w 0x81c08482a5138e 0x7744b782f71106 0x1d647586a311c6 0x23ac0a581f31189) (w 0xf7432a84f8824f 0x19436a85e10eae 0x81c19d89e900b2 0x238c1cd8569017e)) (q (w 0x26c444140598d46 0x49c45b88eb00b2 0x18a202cc1dd00ea 0x17540b0406582b6) (w 0x49e33e835a80eb 0x27460681d316b1 0x6c42e4412f8a4a 0x6aa0cdc5bf071a))) (q (q (w 0x10f400440338066 0x111c2d585c88357 0x74e50180088363 0x74a0f3ca950011) (w 0x220e9ca95152e 0x5200dc01b0a06 0x234a031c06300e6 0x23c004405980b2)) (q (w 0x1c006801480e7 0x1643e340078022 0x461b88090801b 0x5aa02cc4470011) (w 0x17414a408f8256 0x246208800880bb 0x4ae18b83b30fd5 0x26a0b5cc2111a1))))) (q (q (q (q (w 0x1ce0d986a500e6 0x1a9403984410011 0x132447a407382fa 0xc9204dc8c111f6) (w 0x2444c141ef83be 0x24618783151326 0x242039c1b300e5 0x9c4187831118e2)) (q (w 0x18a2048c00703b2 0x197c0b541b382f6 0x242cc80a682d7 0x34c5c5816712a6) (w 0x118418481f701e6 0x77c0e28430814f 0x10e17b804281e7 0x3cc18789931209))) (q (q (w 0x2c42bc838f11ea 0x2dd43938ab306d6 0x234423083e50d82 0x71632f81678c36) (w 0x17c433380330a7d 0xa4076403395de 0x46c33081c48053 0xdfc014409f813e)) (q (w 0x2dd40534029800e 0x186c35184610d82 0x18fc1f08250814f 0x15e4577824d0be2) (w 0xdfc05388c700fa 0xc24069407d800e 0x1b045ba808903ee 0x1f446788f308c2)))) (q (q (q (w 0xca03ec61b0d46 0x2d0c019c5790b46 0x3b600381d9048a 0x186c07680d111e5) (w 0xdfc32f824281db 0x49c3a740ed81da 0x240404d888d0122 0x26c42bc8b430cbe)) (q (w 0x133c351837f1566 0x3b409a82b509aa 0x27c236816b146e 0xda048c11b0cc2) (w 0x27e36081d30302 0x3ca076c8e1118e 0xdac1c780b103aa 0x11841f286c116ea))) (q (q (w 0x764122803306fe 0x88c0094127800e 0x243cf836f035a 0x3004024818504e6) (w 0x232c46288b30f86 0x12340b38567024e 0x77c138837f0c86 0x764122803301da)) (q (w 0x2ac4714013800e 0x231400c887e8157 0x1a8c05583b31362 0x49c009811a824f) (w 0x2612009c6a30156 0x1c4400941278206 0x5bc048864306b2 0x197412588f48027))))))) (q (q (q (q (q (q (w 0x6fc01387a682cf 0x74c35988bb0ac6 0x238c365837f1566 0x59c0ef80f30576) (w 0xf94360836b0162 0x1220b3c3190d46 0x59c0e4416b8312 0xe5c0b5805882cf)) (q (w 0x59c08d4059830a 0x60607988f482cf 0x4c0b3c1670341 0x50447040138122) (w 0x1b1c07241898066 0x59418787a31222 0x4434641c59326 0x1e8c47080e50aca))) (q (q (w 0x172c2e384410b46 0x2b2c0e280090b7a 0x5ec4418633100a 0x624032815b031a) (w 0x2fc0ec82450c36 0x23ac306837f116e 0x4600386a30156 0x220c01983ab11c1)) (q (w 0x443e389b10236 0x91435180ab11d6 0x22e2008c00703b2 0x4ec079868d102a) (w 0xcf43e94033818e 0x1ec43c681df0456 0x3e401987c10f92 0xe4400183b9051e)))) (q (q (q (w 0x6640c1840f06d6 0xc3c1cb85211082 0x111c0e581cd0c92 0x242b185a71326) (w 0x61413b86270236 0x186c1bf80110496 0x4635180ab08da 0x42019c6150c65)) (q (w 0x112072c0130122 0x2e30d86a30016 0x11604880e50421 0x31c079846f04b9) (w 0x1eb43e9856703be 0x73432e88fb11ea 0x92c0c2816b0012 0x3940d083190d46))) (q (q (w 0x16402280130122 0x63c1864183808a 0x23ec407888d0c2a 0x111c0e5865d0fa6) (w 0x5ac317800902f6 0xc64351815b030a 0x1bc5b1801482d7 0x52037c07b1392)) (q (w 0x5540ab812101be 0x40c037808100c6 0x1140c1816b037a 0x24400980e50342) (w 0x103c31f80d48027 0x264c1b58649049a 0x2407985a7088e 0x2c5413b818500fa))))) (q (q (q (q (w 0xc5c00380a70f86 0x46c022c0a70fce 0x6840538119118a 0xf82031c0a70392) (w 0x238432485790be2 0x22dc0c481410b52 0x57c0ba406f86fe 0x14411f82570d2e)) (q (w 0x19ec518814300ba 0x11c07d89170d26 0xcec08686c50d9a 0x220c15280331222) (w 0xdfc03288b702f6 0x226c05f86090c36 0x1bc18b86a311c6 0x134c26f81a111d6))) (q (q (w 0xbec3f581290f8e 0x16fc01581b08067 0x9340cd863f04a2 0x169c22389930c92) (w 0x9dc35181850012 0xcc0d0802b800e 0xcc26f8bb88067 0x4c04880630236)) (q (w 0x238c07981e48067 0x7ac1b5812b0d46 0x23141f286c10162 0xac10c40478c36) (w 0x60202ec04700a3 0x13ec1b580b105aa 0xbb41f286c109fe 0x1fd446888fb062e)))) (q (q (q (w 0x1c02386a300ba 0x17c4704047824e 0xdfc55988b70af2 0x1fac08d80cd017e) (w 0x203a028c05100bb 0x192452785f3163a 0x23d436285ad122e 0x1854103811507f2)) (q (w 0x26c41778009111a 0x137c0d0898504ee 0x1443fa820f11f6 0x49c02e861b0d46) (w 0x2440098033008e 0x29453b80088027 0x22019c501036a 0xdbc13b8047830a))) (q (q (w 0x17600382c680a3 0x7a02fc00703b1 0x1c0fa401f800e 0x6940988978800f) (w 0x21fa031c0c7062e 0x4b4104406f9362 0x12f40308137104a 0x77c30a8207054a)) (q (w 0x23840a088c480f7 0x1fd40148c5e80fb 0x181c03d819f111a 0x230400b88f500c2) (w 0x92c351865f11f6 0x23d203dc50d0236 0x24646088d10282 0x46c125807b0cbe)))))) (q (q (q (q (q (w 0x2ac0cf87ee80f7 0x3b402240a591da 0x336321846d11c2 0x112014c0290fd5) (w 0x67c0148045813e 0x11b435180a5019a 0xaa014c1f90c86 0x86401480bf013e)) (q (w 0x190c022402980c2 0x22dc10c804588da 0x92c35180291176 0x59a014c07b0236) (w 0x23ac02280a708da 0x46c351802911f6 0x443f6402980f6 0x4646384bb00c6))) (q (q (w 0xcf44c9830f0455 0x1e7c40082010012 0x1f9c13981fb030a 0x18c0b7802a80c7) (w 0x158c00881df0282 0x18403e80491566 0xaa008c11b0496 0x43a031c45300ce)) (q (w 0x18c420879d0526 0x22cc0ef8567018e 0x4445d88b71172 0x86408d824b0d46) (w 0x92c03d80290122 0x2694008c0130236 0x1f1c02283b48053 0x1a8c3e5811b0052)))) (q (q (q (w 0x1eba014c0110fa6 0x79a022c18717c2 0x12402281cd037e 0x9c3c6865f0f8e) (w 0x13243a786b70cfa 0x15a40ef80290f86 0x1f2c3e087d30f92 0x1a8c125811b0022)) (q (w 0x9845da401186fe 0x11840e88a870006 0x2540cd40038d46 0x120c328840b049a) (w 0x18ac2d38b890292 0xa624280e30d46 0x2e2c01e800f1846 0x11845a780d301de))) (q (q (w 0x4740ee861b0d46 0x1d4c041400f82ee 0x182404d81ef0e9e 0x234400b888d11ea) (w 0x197c47d89011182 0x77435185630af2 0x186c5dd8ab3001e 0x81c0648a4e801f)) (q (w 0x203c47a87f50c2a 0x15e432f88fb111a 0x1a8c0bf8ab31362 0x272c001401788c2) (w 0x3c00b81dc8007 0x23d445483a6802f 0x23ec468888d101e 0x26c42b185790cbe))))) (q (q (q (q (w 0x3c0ee86a31566 0xa410c400f802e 0x3bc5c58085007a 0x1a8c2308361169e) (w 0x774475811d0c36 0x238200bc00f0132 0x26c42bc888300da 0x231435188e31566)) (q (w 0x23ac45b81dd002e 0x18aa00bc00f0132 0x118430d81d3041a 0x26441ad81e48053) (w 0x4ac44184e30da6 0x238c4028003067a 0xe351802911d6 0x1a8c47180ab0055))) (q (q (w 0x238402c82c48053 0x243435987570042 0x138c36986d51322 0x2acc2bc82a50676) (w 0x9c2fd87988043 0x77c264874f0d6e 0x220c43e887f110a 0x158c2bc80290042)) (q (w 0xc10c8ab31362 0x860ee800f002e 0x10c07b80250029 0x22340e0812305ee) (w 0x26b401380830f5a 0x1d3c3a381df0d6e 0x1824125809b11ea 0x230446888eb0ad2)))) (q (q (q (w 0xc01088fb1202 0x1a8c007801703ba 0x4c008837f0102 0x542007c0f50007) (w 0x4143e240118006 0x5e28680108027 0x52010c00511b9 0x2d2012c07700e2)) (q (w 0x19840064027854a 0x23ec03488c08053 0xc745d1849a8057 0x10e03787c2807b) (w 0x11646a82c316f9 0x237c001865d0041 0x18740d940598006 0x16f4220837680c7))) (q (q (w 0x1cc004808d00d6 0x5f40b282f100be 0x20143d184e70342 0x5a424a865d0fd6) (w 0xefc1cd82cd147e 0x1a4c083815b0006 0x197c05f86a311c6 0x16409286d70e92)) (q (w 0x181c0ac821880bf 0x1c9c47085e90bda 0x231402f88b70112 0x49436989910cbe) (w 0x199a02fc059054a 0x162033caef0be2 0x222a02fc05f0696 0x198402f800301ea)))))))) (q (q (q (q (q (q (w 0x7202fc05f1106 0xb60ad8003005a 0x6640d68b970f59 0x197424280b10126) (w 0x1640ad86270bda 0xb40d081c90632 0x17a016c05f0a1a 0x6c28d4017802e)) (q (w 0x22c40cc880f0037 0x230434d8aed0126 0x16431385ed0cba 0x72418c860302b6) (w 0xb602f802d002e 0xf6401d818d1375 0x4ec0d1822e8077 0xec0268079004a))) (q (q (w 0x245c34982e303fe 0x2bb40a286c50d9a 0x2734226869b04c6 0x17b432e80bb1182) (w 0x2fcc0ad86270bd6 0x41c152805f0d46 0x190c02c802d096e 0x72400b4025802e)) (q (w 0x3c10c4017804a 0x5c446850d001f 0x5e0ad806300be 0x9600b814b00b1) (w 0x16401282bd1119 0x5e0ad8063002e 0x29200dca030035 0x4d40e3807f16ba)))) (q (q (q (w 0x5c32f8061096e 0x21fa012c6a300b2 0x197406b81a10a72 0x16432f802500d2) (w 0x9609a8017038e 0x68429c896f1165 0x197c32e802d81ae 0x4d400b81c7004a)) (q (w 0xd440d3402580b2 0xee012801700b2 0x1a8c45d8ac9175d 0x5c01d81c7004a) (w 0x22447a404d826a 0x30c446405f9182 0xec012805900be 0x22ca012c04d002e))) (q (q (w 0x944b7887d057a 0x16409a803b038e 0x6d400d4025802e 0x13622580088077) (w 0x922031c65f001d 0x18c0d3406981a2 0x1b61a4805880d7 0x1874037c0d111e9)) (q (w 0xf2038c063004a 0xec4078101033a 0x1c40cf88eb0fea 0x15a4036806100c6) (w 0x164035839b002e 0x9430e806317d6 0x5c25b8bea802f 0x164012861d00c6))))) (q (q (q (q (w 0x1f4c5db888c802f 0x18bc30e81c6804b 0x5c3e085850e4e 0xf635180a28077) (w 0x19740d08aef0039 0x17a430e87d30f76 0x340ee815b0c4e 0x1f2200ec003002e)) (q (w 0x16600b81c7035e 0x203c00dc1b90035 0xd3c01380590cba 0x5c00982d9007a) (w 0x2a9a013c6430006 0x26c45ad4059802e 0x74008802700b2 0xc00b806d001a))) (q (q (w 0x9e4af80e6803b 0x1a8c476880906b6 0x1ae00180170026 0x5c0ee800f0fa5) (w 0x1a41e1806a801f 0x193c2f6859d061e 0xc4c0a48485125e 0xb401d80cb032a)) (q (w 0x5c00680130342 0x25ba016c00f0006 0xee00b87c1038e 0x203a02fc65d00bd) (w 0x17c18d835b004e 0xec00d803d0632 0x3c01686430c06 0x5c036800d0026)))) (q (q (q (w 0x9e16c801d0006 0xb63e08ba90f75 0x9bc0d0865d0049 0x16144b787270bda) (w 0x9c01689b110fa 0x5c036800d003a 0x7240d040258006 0x23243e180430032)) (q (w 0x1a8c036800d004a 0x52c00cc003002e 0x9600b80030026 0x35a013c0170fa6) (w 0x5c00980190052 0x741ae40298006 0x5c009801901ae 0x1ae43fa401d8006))) (q (q (w 0x115c06b888d132e 0xc00b80130032 0xa400e896f05ee 0x2fa00cc025004e) (w 0x5c00980190692 0x1434007401d8006 0x164008400f803a 0x1b4008401d80da)) (q (w 0x203c2f6836c8023 0xf40f4865d00de 0x190c009800f0032 0x72400d83190c06) (w 0x1b4006801d0022 0x445ad8003002e 0x83a007c01d1362 0x2fa440788b1072e)))))) (q (q (q (q (q (w 0x7403188c1089a 0x35c18c84af0c12 0x6400784ad001a 0x3600180170026) (w 0x230444682f712dd 0x3c257800d00c6 0xc00b8013003a 0x141c04740038032)) (q (w 0x3e5658032801b 0x1fba008c4470355 0x7b200bc8f90156 0x3d405740198006) (w 0x197400ec24b0037 0xc16887d2804b 0x5e431740278c36 0x72014c0030326))) (q (q (w 0xbca016c24b028e 0x11b42bc87d30176 0xaa019c0250006 0x9401486a30112) (w 0x1542016c02d0066 0x2d6c00e4033922e 0x2d32016c02d003b 0xc016861d0266)) (q (w 0xb3c32f8000805b 0x82000c02d119e 0x600080d7059e 0xb4482803100cd) (w 0x432f80030af2 0x35c01040018cc2 0xb44e181ae8043 0xc06e403b8006)))) (q (q (q (w 0x10e00181b6807b 0x9d202cc00301e1 0xc153405f8006 0x1a600189c280c7) (w 0x87a02ec00300b9 0xc165406b8006 0x1be001816c80db 0x13c2038c00305e5)) (q (w 0xc17f40738006 0x1e6001813e80ef 0x15200fc003003d 0xc13f40558006) (w 0x1f6001816280f7 0x36203fc00306e5 0xc09940818006 0x22600181088107))) (q (q (w 0x3a2046c00301c1 0xc075408f8006 0x24e00180da8123 0x64a018c0030061) (w 0xc01740958006 0x35c00c81048007 0x92c1bd402f8076 0xbe057802d005e)) (q (w 0xbc5538089035d 0xdfc0188066805f 0x40fe8579005a 0x201408b83b08063) (w 0x23aa01dc0bf026a 0x1d2018c0010062 0x401888d30002 0xc604880148003))))) (q (q (w 0x259406280b70789 0xe8c36983ad07a6 0x2a416e83950742 0x18042588457020e) (w 0x54c56782da80cf 0x19c19c880f036a 0x4f410381730fea 0x17ac56486011202)) (w 0x11345be804511a2 0x21c016852d0af6 0xdc0290036 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1876192),(1,118211795673221),(2,16980295766),(3,609131486950353119917475250308),(4,14631420108),(5,968375087236538409),(6,9076766473647597805703),(7,1139534415212568733),(8,15101280465),(9,14362001432),(10,9798992004),(11,1035896090862026780),(12,1761433),(13,567044547966169245141327863833),(14,15369420854),(15,2072750),(16,14362312789),(17,2072663),(18,1876095),(19,14429437976),(20,1876008),(21,69520613892972046862065689),(23,1875992),(24,86321663197318),(25,1022574139820154865833218457622),(26,16913277052),(27,1139534415213011132),(29,67705675501922329349529608),(30,14295408787),(31,123709488275657),(32,1108003720128438407),(33,12685090965),(35,123709689618636),(36,123709756727496),(37,257522661737848336671320621092),(38,119860794867857),(39,89464347790445215167488007),(40,139103322226903),(41,11806195456742309232669),(42,1026874047126118425),(43,485940834323382555624576922151641522872345),(44,14295408773),(46,16980091054),(47,1499315),(49,16980091037),(50,16510287912),(52,116560648372248),(53,16980222109),(54,139100838723732),(55,16980336797),(56,127557644353689),(57,26296571794549288422514692),(59,135802304004244),(60,81922072674328),(61,14430150813),(62,183),(63,13423026248),(64,10537312403),(65,1515703),(66,1004420928095117408),(67,14362271799),(68,1515673),(70,10537345173),(71,14295441557),(73,11007107220),(74,1515560),(78,13134568225872584286281),(80,1062177338530972410665328869395),(86,1491011),(92,6287839163020111044943508718927876),(93,11073994836),(94,262463237855234218180017823750),(95,15033172057),(103,86871888822305),(126,89464311009554755215458329),(130,14362550358),(133,257518126310462718574099349521),(136,10330847735215691055112),(137,3800484190580992712726),(140,14227914836),(141,1761320),(143,7379400274594278998037),(148,123155772538913),(151,17979801889247713653753705176914877562318742765005438741676098),(156,2064511),(166,302206466937805720125092042900195741319176),(167,15385156547615750807578),(176,123153624596567),(184,7181353014),(185,4280036485001132613657),(194,15101255887),(200,13135108711154585501781),(203,125358687879268),(208,16912449632),(212,1026915284114505769),(230,123708816728209),(231,1507368),(233,15101255840),(241,184095863534691676056151856169533905417328754782576663),(258,122060220833990),(278,125358553669749),(282,16913277055),(291,10330573020586223763473),(293,1876183),(305,9298230997419579539660),(309,19608202276107172244603082199141761049),(315,139103322202327),(317,12544240881519320178708),(334,15034138750),(351,623991905983898525372012658889),(366,1396149973036613654),(370,31133566412661803815411720),(409,1876151),(410,108202661339699891323461673),(418,11953868503918762827785),(420,794711),(432,122060220833942),(446,1026937827123364040),(447,1761481),(466,12027664488512367419398),(472,26598397344524330000916488),(485,1026944424730042468),(498,14430150852),(525,13208332683068297371689),(530,72241878047169870420320452),(537,1396163716931960851),(576,1842030525603495980),(597,16980271292),(666,107598235323386772274356229),(688,13208364209366676987945),(820,1769950938648330244),(824,1823994134176776196),(841,3514649),(845,117112082899145),(847,31133566511758590756855849),(849,231),(857,3481897),(863,1819512527466643500),(864,14430150804),(876,3547447),(898,3481929),(938,3137895),(939,3481959),(999,981897982155882520),(1042,287233222680611878381157646344),(1056,900803498021822473),(1106,1026930674659663941),(1158,3416421),(1163,3383607),(1164,217896187293743957622208512008),(1184,16980566252),(1202,3416405),(1207,1646776),(1218,1761464),(1238,3383655),(1273,102762974757773327792111636),(1284,8412616117598292582454),(1286,1067478469435760772),(1299,314463368375831114154378469384),(1305,89464347903039054343880729),(1332,1819512527466668073),(1334,38386641647440321484890120),(1336,6715317487940734992405),(1344,1013428127618302111),(1369,1900759),(1371,227807566732794247322431291400),(1379,1396146123605008409),(1390,886400735277397602011667947561),(1401,37480722203628425615786028),(1419,10367538570177045381128),(1460,93695551328666361425813529),(1465,10330573013989154013204),(1467,117112082866309),(1475,8301863581822666064020),(1492,1646775),(1494,14430150789),(1495,16510427320),(1525,16509812808),(1542,107598678058758090038738980),(1562,8264843990133075779605),(1563,5829873772402676318229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x6c351802b11bd 0x2b412580250052 0x600e8001005e 0x91a00dc15d029d) (w 0x13200ec05b162e 0x2612012c0970882 0xccc00040298106 0xf402c80148003)) (q (w 0xb60408030802b 0xbe1bc89f30a69 0x26b43828565025d 0x1430d80648063) (w 0x1a01ec0950272 0xe30d805f0006 0x12ac036800d0059 0x209401d81d700c6))) (q (q (w 0x22dc004806106e2 0x23a41bf806f00d6 0x238c30d82070cba 0x1ec46286050d46) (w 0x197c00c87c711c2 0x2eba003c001007a 0x1f444140098c36 0x1942003c65f000e)) (q (w 0x21424285a70086 0x2bca006c46106c2 0x76c26984dd0732 0x209455b826b013a) (w 0x181461a837100ae 0x239444d80bf11c2 0x1f1c03082070fd6 0x344c2402d8002)))) (q (q (q (w 0x246407c802d118a 0xdfc45b80610076 0xcec103865d11d2 0x1a8c471860d017e) (w 0x643e380070252 0xc2006c03d0cbe 0x1a2c34884d309ba 0x19740a1802d956e)) (q (w 0x30d41b8805700c2 0x2446288b70c0a 0x220c041800b0006 0x643e38129001a) (w 0x238401e80070fd6 0x1834472889b017e 0x4351865f11c6 0x1e1038a268007))) (q (q (w 0x41446980550f89 0xe000803d0006 0x2604480770c59 0x17b41328b770351) (w 0x22431680710012 0x262c28001011e 0xa005c001032d 0xe32e865f02c2)) (q (w 0x36000800f0fd9 0x3e3608043006d 0x3043d282930039 0x201c0068a810376) (w 0x3c46384bb14da 0xf2c3e4856300c2 0x6455982071172 0x46c1bf8277130a))))) (q (q (q (q (w 0x36000800311aa 0x400686a311d9 0x340148884801b 0x3600088f311aa) (w 0x1974006848d0015 0x3604a81ce8017 0x11a007c08d170d 0x761bf804900d6)) (q (w 0x16cc32d87550ac1 0x70c31882990b92 0x111c2d385210c92 0x61400f84e70f9e) (w 0x341bf804900a2 0x1f2c306807d0f76 0x7e001801d0d46 0x1e3442082930299))) (q (q (w 0xdfc280851b0376 0x1f2c1038ab30ac6 0x3403e87bb0d46 0xa400f82348053) (w 0x6403e87bb0676 0x4e00580030026 0x9200fc50100a1 0x2504020808b0532)) (q (w 0x283420580150386 0x1b040e9837d00ba 0x118401b8bad07ca 0x29a200ac00104ee) (w 0x2cc33880bd0036 0x4ec0f08287073e 0x1a4c07e8a3315ba 0x1b5436b86b30eae)))) (q (q (q (w 0x2da410380610da6 0x46446588b30fce 0xcec16c80ad0c22 0x28200dc0ff033a) (w 0x1be433482ad08b6 0x2b7409d8039074a 0x1d5c34985350836 0x1b4c36a86d7121a)) (q (w 0x47c45d852516d2 0x4d425d86a30fca 0x9607f82d9015a 0x1a8c0308007002d) (w 0x1e001850d0fca 0x64405c828d00a5 0x243448b86e9005e 0x1a34345869312ca))) (q (q (w 0x9400380c116e6 0xdfc00a801b0c0a 0x740c5819d01fe 0x684308833b0236) (w 0x400181350a1a 0x50c02b802c800f 0x20243028c37002f 0x200403084bb06e2)) (q (w 0x202c00a87ff0d46 0x68409a87d5019e 0x1c1bf801f0a1a 0x4c005811b003a) (w 0xc28681a10c22 0x5a003c2d9015a 0x1843028a090976 0x21fc3ef8a710c1a)))))) (q (q (q (q (q (w 0x1f444380ad10fa 0x7406780150d46 0x46c28681a10016 0x4001813506fe) (w 0xc28681a1003e 0x1e009800702e2 0x1400385631565 0x1974001850d0342)) (q (w 0x143401181a0800b 0xe002865d0006 0x78411383451819 0x120435f86f70ce2) (w 0x2594039827a800b 0x12c3a984df03c2 0x1e19a81130d3e 0x2e24280430c99))) (q (q (w 0x4e001800111e9 0x56459806912dd 0xc3e980091181 0x152004c015001a) (w 0x3400480158692 0xa4c08540178002 0x2ea4446401b801a 0xa140278004803b)) (q (w 0xb742e682ab066e 0x16742cf843305c6 0x303429886d903b6 0xdac3ad86ad0e8e) (w 0x16cc21285610066 0x1a6c01a82630bfe 0x159c29282070016 0x161447d85e90bda)))) (q (q (q (w 0x41c351896f17d6 0x2404004888d010e 0x237c22688f5115e 0x230400b88eb007e) (w 0x2ea40018001001a 0xc46880031182 0x1f4c03c8092800b 0x54004c0030176)) (q (w 0x4006800311d6 0x1b0434981108017 0x203c56380ff0dae 0x223435188fb040e) (w 0x5600680030332 0x8143d6839505c9 0x74c00a85010376 0x1a8c47d802b11be))) (q (q (w 0x23d403083bf111a 0x1f40008003001a 0x24005800511a2 0x2623680058006) (w 0xc2468055004d 0x145a005c001001a 0x461bf80490022 0x1404407819d0761)) (q (w 0x18444682070022 0x23043e9807d0976 0x2c475837f0032 0x3400186a311f6) (w 0xc14e800b800a 0xc00588de8023 0x1fd40e687ac802b 0x12c408381730036))))) (q (q (q (w 0x161404482bf0fa6 0x8b432186a312de 0x81c00a800b0042 0xc00880130ace) (w 0x340008009000a 0x137c00787f48013 0x1fc089869f01f2 0x4400580210112)) (q (w 0x3e00680050006 0x81c16c80ad000d 0x1e00680050ace 0x4c00380091181) (w 0x140058021002a 0xc35188fb0006 0x26001801c800f 0x1c004800f0fa5))) (q (w 0x2e00180150026 0x20c089839b03c5 0x2304452805f0c3a 0x342588613111a) (w 0x2c0008003000a 0x5400380130012 0x186a311f6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h108 h110 h120 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3970,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z941,(R u37 Z1913 37),(R u57 Z2952 57)⟩,⟨⟨Z247,Z4055,Z247,Z247⟩,(R u85 Z1166 85),Z2143,Z3351⟩,⟨⟨Z519,(R Z4160 u127 127),Z519,Z519⟩,Z1447,Z2415,Z3652⟩,⟨Z709,Z1750,(R u124 Z2688 124),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3993,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u101 Z1987 101),(R u121 Z3040 121)⟩,⟨⟨Z429,Z4088,Z429,Z429⟩,(R Z1229 u96 96),(R Z2217 u108 108),Z3463⟩,⟨Z547,Z1532,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3712⟩,⟨(R u32 Z785 32),Z1782,(R Z2777 u56 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4015 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u120 Z2047 120),(R Z3155 u127 127)⟩,⟨⟨Z472,(R Z4113 u127 127),Z472,Z472⟩,(R Z1312 u28 28),(R u37 Z2278 37),Z3525⟩,⟨(R Z590 u28 28),Z1571,(R Z2589 u122 122),Z3761⟩,⟨Z821,Z1822,(R u120 Z2897 120),Z3928⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,(R u85 Z1104 85),(R u121 Z2093 121),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,(R Z1364 u28 28),Z2352,Z3613⟩,⟨Z645,(R u37 (R u1 Z1678 1) 37),Z2645,Z3813⟩,⟨Z899,(R u37 Z1876 37),(R u57 Z2926 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,(R u101 Z1937 101),(R u57 Z2956 57)⟩,⟨⟨(R Z298 u69 69),Z4059,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1188,(R (R Z2168 u110 110) u122 122),Z3424⟩,⟨Z524,(R u85 Z1481 85),(R Z2432 u127 127),Z3660⟩,⟨(R Z723 u110 110),Z1755,(R u120 Z2692 120),Z3887⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1014 u28 28),(R u101 Z1998 101),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4093,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R Z2221 u108 108),Z3495⟩,⟨Z555,Z1544,(R u121 Z2516 121),Z3718⟩,⟨(R u32 Z791 32),Z1791,(R u120 Z2794 120),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),Z2052,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z476,Z4117,Z476,Z476⟩,Z1326,(R u101 Z2320 101),Z3566⟩,⟨Z603,(R (R Z1603 u96 96) u127 127),Z2594,Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),Z1842,(R (R u120 Z2909 120) u128 128),Z3932⟩⟩,⟨⟨⟨Z172,Z4040,Z172,Z172⟩,(R u85 Z1109 85),(R u121 Z2106 121),Z3319⟩,⟨⟨Z501,Z4139,Z501,Z501⟩,Z1389,Z2383,Z3618⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1704 65) 101),Z2657,Z3824⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,Z1958,(R u57 Z3012 57)⟩,⟨⟨(R Z352 u69 69),Z4080,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1196 32),Z2188,Z3436⟩,⟨Z533,(R u32 Z1501 32),(R u64 Z2449 64),Z3666⟩,⟨Z754,Z1762,(R u37 (R u21 Z2719 21) 37),Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1026,Z2016,Z3105⟩,⟨⟨Z459,(R Z4102 u127 127),Z459,Z459⟩,(R u121 Z1274 121),Z2227,Z3510⟩,⟨Z559,(R Z1550 u96 96),Z2562,Z3724⟩,⟨Z804,Z1808,Z2804,Z3919⟩⟩,⟨⟨⟨Z150,Z4024,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2056 120),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z480,(R Z4123 u127 127),Z480,Z480⟩,(R Z1337 u122 122),Z2335,Z3572⟩,⟨(R Z614 u108 108),(R u64 (R u32 Z1615 32) 64),Z2616,Z3784⟩,⟨(R u85 (R u65 Z868 65) 85),Z1854,(R u57 Z2917 57),Z3938⟩⟩,⟨⟨⟨Z177,Z4044,Z177,Z177⟩,Z1129,Z2132,Z3325⟩,⟨⟨Z505,Z4143,Z505,Z505⟩,Z1423,Z2392,Z3635⟩,⟨Z678,Z1726,(R u124 (R u120 Z2678 120) 124),Z3839⟩,⟨Z925,(R u101 Z1894 101),(R u121 Z2939 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u37 Z1969 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,(R u120 Z1218 120),Z2194,Z3446⟩,⟨Z543,(R u32 Z1513 32),(R (R Z2483 u108 108) u110 110),Z3696⟩,⟨Z777,Z1771,(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,Z2042,(R u57 Z3118 57)⟩,⟨⟨Z466,Z4106,Z466,Z466⟩,Z1296,Z2234,Z3517⟩,⟨Z570,(R u32 Z1559 32),Z2579,Z3749⟩,⟨Z810,Z1814,(R u120 Z2838 120),Z3923⟩⟩,⟨⟨⟨Z157,Z4028,Z157,Z157⟩,(R u21 Z1080 21),(R u57 Z2070 57),Z3227⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,Z1341,Z2342,Z3579⟩,⟨Z618,Z1659,Z2641,Z3791⟩,⟨Z894,(R Z1869 u108 108),(R u57 Z2922 57),Z3942⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,(R u21 Z1142 21),Z2139,Z3335⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u124 Z1435 124),Z2406,Z3644⟩,⟨Z697,Z1732,(R u124 (R u120 Z2684 120) 124),Z3866⟩,⟨Z932,(R u37 Z1907 37),(R u121 Z2943 121),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R u65 Z19 65),(R u65 Z19 65)⟩,Z943,(R u101 Z1932 101),(R u57 Z2953 57)⟩,⟨⟨Z284,Z4056,Z284,Z284⟩,(R u85 Z1168 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3359⟩,⟨⟨Z520,(R Z4161 u127 127),Z520,Z520⟩,(R u21 Z1449 21),Z2417,Z3653⟩,⟨Z711,Z1752,Z2689,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R u101 Z1995 101),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z434 65),Z4089,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R Z2218 u108 108),Z3465⟩,⟨Z548,Z1533,Z2488,Z3713⟩,⟨(R u32 Z787 32),Z1785,(R u120 Z2790 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2048,Z3158⟩,⟨⟨Z473,Z4114,Z473,Z473⟩,(R Z1314 u28 28),(R u37 Z2287 37),Z3546⟩,⟨(R Z591 u28 28),Z1572,(R Z2591 u122 122),Z3763⟩,⟨(R Z824 u96 96),Z1828,(R u120 Z2898 120),Z3929⟩⟩,⟨⟨⟨Z162,Z4037,Z162,Z162⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R Z1365 u28 28),Z2353,Z3614⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),Z2647,Z3817⟩,⟨Z901,(R u37 Z1879 37),(R u57 Z2927 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u101 Z1938 101),Z2999⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,(R u32 Z1190 32),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3432⟩,⟨Z528,(R u85 Z1490 85),(R Z2434 u127 127),Z3661⟩,⟨Z724,Z1758,(R u124 Z2693 124),Z3892⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1015 u28 28),(R u101 Z1999 101),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),Z2222,Z3505⟩,⟨Z556,Z1545,Z2537,Z3719⟩,⟨(R u32 Z793 32),Z1796,(R u120 Z2795 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4021,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),(R u120 Z2053 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,Z1328,(R u101 Z2322 101),Z3568⟩,⟨Z605,(R u32 Z1608 32),Z2604,Z3780⟩,⟨(R u21 (R u1 Z847 1) 21),Z1843,(R (R u120 Z2910 120) u128 128),Z3933⟩⟩,⟨⟨⟨Z173,Z4041,Z173,Z173⟩,(R u85 Z1110 85),Z2112,Z3321⟩,⟨⟨Z502,(R Z4140 u127 127),Z502,Z502⟩,Z1390,Z2387,Z3619⟩,⟨(R Z669 u69 69),Z1712,Z2663,Z3830⟩,⟨Z922,(R u101 Z1889 101),(R u121 Z2936 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u37 Z1959 37),(R u57 Z3013 57)⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,(R u32 Z1199 32),Z2191,Z3437⟩,⟨Z539,(R u32 Z1503 32),Z2457,Z3668⟩,⟨Z757,Z1763,(R u37 (R u21 Z2720 21) 37),Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,Z2022,(R u57 Z3111 57)⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,(R u121 Z1277 121),Z2228,Z3512⟩,⟨Z564,Z1553,Z2563,Z3742⟩,⟨Z805,Z1809,Z2806,Z3920⟩⟩,⟨⟨⟨Z151,Z4025,Z151,Z151⟩,Z1076,(R u120 Z2057 120),(R u64 Z3213 64)⟩,⟨⟨Z486,Z4124,Z486,Z486⟩,(R Z1338 u122 122),Z2336,Z3574⟩,⟨(R Z615 u108 108),(R u64 (R u32 Z1616 32) 64),Z2618,Z3786⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1865 u108 108),(R u57 Z2918 57),(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z181,Z4045,Z181,Z181⟩,(R u21 Z1130 21),Z2133,Z3327⟩,⟨⟨Z506,Z4146,Z506,Z506⟩,(R u124 Z1424 124),Z2394,Z3637⟩,⟨Z681,Z1727,(R u120 Z2680 120),Z3841⟩,⟨Z929,(R u101 Z1895 101),(R u121 Z2940 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R u37 Z1970 37),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,(R u120 Z1221 120),Z2195,Z3454⟩,⟨Z544,(R u32 Z1514 32),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3707⟩,⟨(R u32 Z780 32),Z1773,(R u101 (R u85 Z2746 85) 101),Z3904⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u120 Z2043 120),(R u57 Z3124 57)⟩,⟨⟨Z469,Z4107,Z469,Z469⟩,(R Z1309 u28 28),Z2238,Z3519⟩,⟨(R Z586 u28 28),(R u32 Z1560 32),Z2580,Z3752⟩,⟨Z812,Z1815,(R u120 Z2839 120),Z3924⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,(R u21 Z1083 21),(R u57 Z2074 57),Z3237⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,Z1358,Z2346,Z3589⟩,⟨Z619,(R u37 (R u1 Z1666 1) 37),Z2642,Z3792⟩,⟨Z896,(R Z1870 u108 108),(R u57 Z2923 57),Z3943⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,(R u21 Z1144 21),Z2140,Z3337⟩,⟨⟨Z515,(R Z4153 u127 127),Z515,Z515⟩,(R u124 Z1436 124),Z2409,Z3645⟩,⟨Z698,Z1734,(R u120 Z2685 120),Z3868⟩,⟨Z933,(R u37 Z1908 37),(R u121 Z2944 121),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z944,(R u101 Z1934 101),(R u57 Z2954 57)⟩,⟨⟨Z288,Z4057,Z288,Z288⟩,Z1182,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3408⟩,⟨⟨Z521,(R Z4167 u127 127),Z521,Z521⟩,Z1470,Z2421,Z3656⟩,⟨(R Z719 u110 110),Z1753,(R u124 (R u120 Z2690 120) 124),Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3995,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),(R u101 Z1996 101),(R u124 Z3087 124)⟩,⟨⟨(R u65 Z437 65),Z4090,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R Z2219 u108 108),Z3467⟩,⟨Z550,Z1536,(R u57 Z2490 57),Z3715⟩,⟨(R u32 Z789 32),Z1787,(R u120 Z2791 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u120 Z2049 120),(R u64 Z3172 64)⟩,⟨⟨Z474,Z4115,Z474,Z474⟩,Z1316,(R u101 Z2316 101),Z3563⟩,⟨Z594,Z1591,(R Z2592 u122 122),Z3774⟩,⟨Z830,Z1834,(R (R u120 Z2906 120) u128 128),Z3930⟩⟩,⟨⟨⟨Z163,Z4038,Z163,Z163⟩,(R u85 Z1107 85),(R u121 Z2100 121),Z3317⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R Z1366 u28 28),Z2355,Z3615⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1698 65) 101),Z2650,Z3820⟩,⟨Z903,(R u37 Z1880 37),(R u57 Z2928 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u101 Z1941 101),(R u57 Z3010 57)⟩,⟨⟨Z334,(R Z4064 u127 127),Z334,Z334⟩,(R u32 Z1193 32),Z2170,Z3433⟩,⟨Z531,(R u85 Z1493 85),Z2435,Z3663⟩,⟨Z747,Z1760,(R u37 (R u21 Z2710 21) 37),Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,Z2009,(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩,⟨⟨(R u65 Z449 65),Z4100,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1251 57),Z2224,Z3508⟩,⟨Z557,Z1546,Z2541,Z3721⟩,⟨(R u32 Z794 32),Z1799,Z2796,(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u85 Z1066 85),(R u120 Z2054 120),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1331,(R Z2325 u110 110),Z3569⟩,⟨Z608,(R u32 Z1609 32),Z2607,Z3782⟩,⟨(R u21 (R u1 Z849 1) 21),Z1844,(R (R u120 Z2911 120) u128 128),Z3934⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u85 Z1111 85),Z2117,Z3322⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,Z1391,Z2388,Z3620⟩,⟨(R Z670 u69 69),Z1723,(R u120 Z2674 120),Z3833⟩,⟨Z923,(R u101 Z1890 101),(R u121 Z2937 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z979,(R u37 Z1960 37),(R u57 Z3014 57)⟩,⟨⟨Z401,Z4082,Z401,Z401⟩,(R Z1205 u56 56),Z2192,Z3439⟩,⟨Z541,(R u32 Z1511 32),Z2470,Z3670⟩,⟨Z763,Z1765,(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩,⟨⟨⟨Z87,Z4003,Z87,Z87⟩,Z1030,Z2024,(R u57 Z3112 57)⟩,⟨⟨Z462,Z4104,Z462,Z462⟩,Z1282,Z2230,Z3514⟩,⟨Z565,(R u32 Z1554 32),Z2565,Z3746⟩,⟨Z807,Z1811,Z2823,Z3921⟩⟩,⟨⟨⟨Z155,Z4026,Z155,Z155⟩,(R u21 Z1078 21),Z2064,(R u64 Z3219 64)⟩,⟨⟨Z488,Z4125,Z488,Z488⟩,(R Z1339 u122 122),Z2340,Z3577⟩,⟨(R Z616 u108 108),(R u64 (R u32 Z1626 32) 64),Z2619,Z3787⟩,⟨(R u85 (R u65 Z875 65) 85),Z1867,(R u57 Z2920 57),Z3940⟩⟩,⟨⟨⟨Z182,Z4048,Z182,Z182⟩,(R u21 Z1131 21),Z2135,Z3328⟩,⟨⟨Z507,(R Z4147 u127 127),Z507,Z507⟩,(R u124 Z1429 124),Z2399,Z3639⟩,⟨Z692,Z1728,(R u124 Z2681 124),Z3854⟩,⟨Z930,(R u101 Z1898 101),(R u121 Z2941 121),(R Z3960 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,Z989,(R u101 Z1985 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,(R u120 Z1224 120),Z2196,Z3456⟩,⟨Z545,Z1517,(R (R Z2485 u110 110) u128 128),Z3708⟩,⟨(R u32 Z783 32),Z1774,Z2753,Z3906⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R u120 Z2045 120),(R u121 Z3137 121)⟩,⟨⟨Z470,Z4108,Z470,Z470⟩,(R Z1310 u28 28),Z2241,Z3521⟩,⟨(R Z588 u28 28),(R u32 Z1563 32),Z2583,Z3756⟩,⟨Z816,Z1817,(R u120 Z2842 120),Z3926⟩⟩,⟨⟨⟨Z159,(R Z4033 u127 127),Z159,Z159⟩,(R u21 Z1085 21),(R u57 Z2080 57),(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,(R Z1362 u28 28),Z2347,Z3591⟩,⟨Z621,(R u37 (R u1 Z1672 1) 37),Z2643,Z3810⟩,⟨Z897,(R u37 Z1873 37),(R u57 Z2924 57),Z3944⟩⟩,⟨⟨⟨Z190,Z4053,Z190,Z190⟩,(R u85 Z1156 85),Z2141,Z3339⟩,⟨⟨Z516,Z4158,Z516,Z516⟩,(R u124 Z1440 124),Z2412,Z3649⟩,⟨Z700,Z1735,(R u120 Z2686 120),Z3875⟩,⟨Z934,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R u101 Z1935 101),(R u57 Z2955 57)⟩,⟨⟨(R Z294 u69 69),Z4058,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1187 32),(R (R Z2167 u108 108) u122 122),Z3412⟩,⟨Z522,(R u85 Z1475 85),Z2426,Z3658⟩,⟨(R Z722 u110 110),Z1754,(R u124 (R u120 Z2691 120) 124),Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1013 u28 28),(R u101 Z1997 101),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),(R Z2220 u108 108),Z3488⟩,⟨Z554,Z1543,Z2511,Z3716⟩,⟨Z790,Z1788,(R u120 Z2793 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),(R u120 Z2051 120),Z3193⟩,⟨⟨Z475,Z4116,Z475,Z475⟩,Z1325,(R u101 Z2317 101),Z3564⟩,⟨Z597,Z1596,(R Z2593 u122 122),Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),Z1839,(R (R u120 Z2907 120) u128 128),Z3931⟩⟩,⟨⟨⟨Z164,Z4039,Z164,Z164⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3318⟩,⟨⟨Z500,Z4136,Z500,Z500⟩,Z1367,Z2382,Z3616⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1703 65) 101),Z2651,Z3823⟩,⟨Z904,(R u37 Z1885 37),(R u57 Z2929 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3980 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z957,(R Z1957 u110 110),(R u57 Z3011 57)⟩,⟨⟨Z335,Z4079,Z335,Z335⟩,Z1194,Z2179,Z3434⟩,⟨Z532,Z1500,(R u64 Z2443 64),Z3665⟩,⟨Z751,Z1761,(R u37 (R u21 Z2716 21) 37),Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2011,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4101 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),Z2225,Z3509⟩,⟨Z558,(R Z1547 u96 96),Z2557,Z3722⟩,⟨(R u32 Z796 32),Z1800,Z2797,Z3918⟩⟩,⟨⟨⟨Z149,Z4023,Z149,Z149⟩,(R u85 Z1069 85),Z2055,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,(R Z1336 u122 122),Z2330,Z3570⟩,⟨(R Z613 u108 108),(R u64 (R u32 Z1610 32) 64),Z2615,Z3783⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,(R u57 Z2914 57),Z3935⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,(R u85 Z1112 85),Z2128,Z3323⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,Z1393,Z2389,Z3632⟩,⟨Z671,Z1724,(R u124 Z2675 124),Z3835⟩,⟨Z924,(R u101 Z1891 101),(R u121 Z2938 121),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,Z980,(R u37 Z1961 37),(R u57 Z3015 57)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u120 Z1215 120),Z2193,Z3445⟩,⟨Z542,(R u32 Z1512 32),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3690⟩,⟨Z772,Z1770,(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1032,(R Z2035 u56 56),(R u57 Z3117 57)⟩,⟨⟨Z463,Z4105,Z463,Z463⟩,Z1288,Z2232,Z3515⟩,⟨Z566,(R u32 Z1558 32),Z2567,Z3747⟩,⟨Z808,Z1813,(R Z2830 u56 56),Z3922⟩⟩,⟨⟨⟨Z156,Z4027,Z156,Z156⟩,(R u21 Z1079 21),(R u57 Z2067 57),(R u64 Z3220 64)⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,(R Z1340 u122 122),Z2341,Z3578⟩,⟨(R Z617 u108 108),(R u32 (R Z1627 u28 28) 32),Z2630,Z3789⟩,⟨Z883,(R Z1868 u108 108),(R u57 Z2921 57),Z3941⟩⟩,⟨⟨⟨Z183,(R Z4049 u127 127),Z183,Z183⟩,(R u21 Z1133 21),Z2138,Z3331⟩,⟨⟨Z510,Z4148,Z510,Z510⟩,(R u124 Z1430 124),Z2401,Z3641⟩,⟨Z694,Z1729,(R u124 Z2682 124),Z3861⟩,⟨Z931,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),Z2215,Z3458⟩,⟨Z546,Z1525,(R (R Z2486 u108 108) u128 128),Z3710⟩,⟨Z784,Z1775,Z2770,Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),Z2046,(R u121 Z3138 121)⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,(R Z1311 u28 28),Z2276,Z3524⟩,⟨(R Z589 u28 28),Z1566,(R Z2588 u122 122),Z3760⟩,⟨Z818,Z1818,(R Z2858 u127 127),Z3927⟩⟩,⟨⟨⟨Z160,Z4034,Z160,Z160⟩,(R u85 Z1103 85),(R u57 Z2083 57),(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z496,(R Z4132 u127 127),Z496,Z496⟩,(R Z1363 u28 28),Z2348,Z3601⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1677 1) 37),Z2644,Z3811⟩,⟨Z898,(R u37 Z1875 37),(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨Z191,Z4054,Z191,Z191⟩,(R u85 Z1159 85),Z2142,Z3341⟩,⟨⟨Z518,Z4159,Z518,Z518⟩,(R Z1441 u96 96),Z2413,Z3651⟩,⟨Z703,Z1749,(R u124 Z2687 124),Z3880⟩,⟨Z936,(R u37 Z1911 37),(R u57 Z2951 57),Z3969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
