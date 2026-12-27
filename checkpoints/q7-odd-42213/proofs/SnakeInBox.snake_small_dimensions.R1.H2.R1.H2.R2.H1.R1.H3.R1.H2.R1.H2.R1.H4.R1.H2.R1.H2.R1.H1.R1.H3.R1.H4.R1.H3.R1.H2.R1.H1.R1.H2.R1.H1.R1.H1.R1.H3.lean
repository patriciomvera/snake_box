import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2353793 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 131407277777095) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 50029859676187) (lf 3440927) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366241173652) (lf 117659958689846) (lf 103366241173652) (lf 103366241173652)) (lf 14027432133)) (node (node (lf 13221798021) (lf 139104127590605) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 3408215) (lf 55528894275589) (lf 55528894275589)) (node (lf 8120623129) (lf 15033368672) (lf 8120623129) (lf 8120623129)) (lf 1744981)) (node (node (lf 25840603766799) (lf 7852564565) (lf 25840603766799) (lf 25840603766799)) (node (lf 1384489) (lf 3309947) (lf 1384489) (lf 1384489)) (lf 12819292335) (lf 103367511432038389123694614)) (node (node (lf 47830836371463) (lf 16779165886) (lf 47830836371463) (lf 47830836371463)) (node (lf 15906218125) (lf 12215148598) (lf 15906218125) (lf 15906218125)) (lf 1630279) (lf 123710025113761))) (node (node (node (lf 1597573) (lf 62129454243941) (lf 1597573) (lf 1597573)) (node (lf 1279072873654419468) (lf 3506487) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 3691405351) (lf 917571) (lf 3691405351) (lf 3691405351)) (lf 14027448519)) (node (node (lf 84122371432583) (lf 16040911055) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229469349) (lf 3318163) (lf 125906229469349) (lf 125906229469349)) (node (lf 335897) (lf 138553901154406) (lf 335897) (lf 335897)) (lf 102762974726248130400632852)) (node (node (lf 12013707411) (lf 7986798679) (lf 12013707411) (lf 12013707411)) (node (lf 1044931881915957384) (lf 92369177608216) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 565315) (lf 66526426882121)) (node (node (lf 87421443301511) (lf 1024113) (lf 87421443301511) (lf 87421443301511)) (node (lf 16040468655) (lf 1335416) (lf 16040468655) (lf 16040468655)) (lf 7896134315035445444742) (lf 123709957996704))) (node (node (node (lf 1335443) (lf 128108608659625) (lf 1335443) (lf 1335443)) (node (lf 1288081172555022350) (lf 3342667) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 104465887019174) (lf 16913031292) (lf 104465887019174) (lf 104465887019174)) (lf 16040714439)) (node (node (lf 84122371432581) (lf 958547) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 3457381) (lf 1368103) (lf 1368103)) (node (lf 12685107355) (lf 16913358972) (lf 12685107355) (lf 12685107355)) (lf 14295908548)) (node (node (lf 117108257235091) (lf 2056411) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532079) (lf 10201530392) (lf 1532079) (lf 1532079)) (lf 1630403) (lf 51132995575837)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 13087604776) (lf 12282405043) (lf 12282405043)) (lf 936859236700815496) (lf 1876069))) (node (node (node (lf 10000343173) (lf 1941739) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 3424597) (lf 1351843) (lf 1351843)) (node (lf 450613) (lf 14228062292) (lf 450613) (lf 450613)) (lf 5839167571)) (node (node (lf 7379454313395251101828) (lf 2056403) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971885) (lf 48934106488855)) (node (node (lf 117108257235077) (lf 139105000063164) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685025453) (lf 10604183582) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 15101321431)) (node (node (lf 84122707067016) (lf 3547567) (lf 84122707067016) (lf 84122707067016)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 12175328519692063703106) (lf 1062977070778040484)))) (node (node (node (node (lf 1106053) (lf 1071984270166999206) (lf 1106053) (lf 1106053)) (node (lf 981886983952621714) (lf 3522847) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99517749035156) (lf 12214730806) (lf 99517749035156) (lf 99517749035156)) (lf 15906513101)) (node (node (lf 11208302727) (lf 139104127590573) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 3424599) (lf 99517413531813) (lf 99517413531813)) (node (lf 434217) (lf 15301804132) (lf 434217) (lf 434217)) (lf 51133264076869)) (node (node (lf 43432789811215) (lf 7852433461) (lf 43432789811215) (lf 43432789811215)) (node (lf 792726454291169416) (lf 3416479) (lf 792726454291169416) (lf 792726454291169416)) (lf 12819292319) (lf 53332287348821)) (node (node (lf 47832447049751) (lf 16779034814) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 917539) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 15101313232))) (node (node (node (lf 1204359) (lf 57731273498697) (lf 1204359) (lf 1204359)) (node (lf 720662262378037388) (lf 3547567) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11437512780695877238806) (lf 1597552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14966989007)) (node (node (lf 92919001325703) (lf 1076488969238724782) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905424130181) (lf 3514795) (lf 125905424130181) (lf 125905424130181)) (node (lf 991273) (lf 1925232) (lf 991273) (lf 991273)) (lf 102762974708232082422267924)) (node (node (lf 1220629) (lf 7986667575) (lf 1220629) (lf 1220629)) (node (lf 1044931881915941000) (lf 100065759117336) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 581699) (lf 8255152219)) (node (node (lf 100615985504407) (lf 991345) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 16912769148) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 15101198496))) (node (node (node (lf 1597587) (lf 128108608430249) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 3490127) (lf 123705863954585) (lf 123705863954585)) (node (lf 104465887019158) (lf 13422755912) (lf 104465887019158) (lf 104465887019158)) (lf 16040845519)) (node (node (lf 92919001325701) (lf 974947) (lf 92919001325701) (lf 92919001325701)) (node (lf 56628540137479) (lf 3359079) (lf 56628540137479) (lf 56628540137479)) (node (lf 103916399665309) (lf 983152) (lf 103916399665309) (lf 103916399665309)) (lf 14295908500)) (node (node (lf 99516339658901) (lf 2056379) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944579064430754) (lf 138548666662936) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1728707) (lf 1826911)) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 15771959336) (lf 12550840499) (lf 12550840499)) (lf 1044945627757707400) (lf 107598678076773038304280644))) (node (node (node (lf 11074084997) (lf 1958123) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 3473749) (lf 1368227) (lf 1368227)) (node (lf 450601) (lf 14362214486) (lf 450601) (lf 450601)) (lf 6107603027)) (node (node (lf 24740957921293) (lf 2056371) (lf 24740957921293) (lf 24740957921293)) (node (lf 100616656707719) (lf 3391859) (lf 100616656707719) (lf 100616656707719)) (lf 139100905971869) (lf 103367511432038939215151174)) (node (node (lf 117110136316053) (lf 16980590780) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 138549069316126) (lf 12684992677) (lf 12684992677)) (lf 125907571875973) (lf 15101321423)) (node (node (lf 87971199107208) (lf 3440925) (lf 87971199107208) (lf 87971199107208)) (node (lf 11363716796102272647188) (lf 12080513076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1695949) (lf 1044961022799544484)))) (node (node (node (node (lf 1204357) (lf 1044962122311188646) (lf 1204357) (lf 1204357)) (node (lf 51129237069845) (lf 3309867) (lf 51129237069845) (lf 51129237069845)) (node (lf 103366241058964) (lf 12214796342) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325)) (node (node (lf 11208417415) (lf 139104127393965) (lf 11208417415) (lf 11208417415)) (node (lf 125905692598437) (lf 3490135) (lf 125905692598437) (lf 125905692598437)) (node (lf 434201) (lf 138553766936676) (lf 434201) (lf 434201)) (lf 102762974726248130400632900)) (node (node (lf 1204243) (lf 8121147479) (lf 1204243) (lf 1204243)) (node (lf 1044931881915957412) (lf 3383707) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12819226783) (lf 48934106603593)) (node (node (lf 87421443301523) (lf 15973728446) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 1335408) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 15101313184))) (node (node (node (lf 1335431) (lf 62129454243913) (lf 1335431) (lf 1335431)) (node (lf 846764701413179532) (lf 3244363) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015642841239) (lf 983107) (lf 105015642841239) (lf 105015642841239)) (lf 16040730831)) (node (node (lf 110511187370119) (lf 7584211053) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229436549) (lf 3375461) (lf 125906229436549) (lf 125906229436549)) (node (lf 991257) (lf 983147) (lf 991257) (lf 991257)) (lf 102762974726246480931749908)) (node (node (lf 46732801187861) (lf 13946297033705294348346) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994736881380318609442) (lf 15771828248) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 680003) (lf 1126021967331868826)) (node (node (lf 100615582834823) (lf 991329) (lf 100615582834823) (lf 100615582834823)) (node (lf 16040583343) (lf 98967321215016) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 6913040483))) (node (node (node (lf 873787397950718084) (lf 128108474212521) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938201) (lf 3375445) (lf 123705863938201) (lf 123705863938201)) (node (lf 100617260679318) (lf 138551887888456) (lf 100617260679318) (lf 100617260679318)) (lf 123709085573321)) (node (node (lf 110511187370117) (lf 811059) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059377319) (lf 3506535) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021045) (lf 16912449648) (lf 139100906021045) (lf 139100906021045)) (lf 14295793812)) (node (node (lf 117108525703317) (lf 2072701) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 10469965852) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 15101321435)) (node (node (lf 88520954912905) (lf 3326211) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 11275206696) (lf 12148170899) (lf 12148170899)) (lf 1044949476249747592) (lf 107598678076773038304280612))) (node (node (node (lf 13221568645) (lf 2056427) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 3539285) (lf 1466531) (lf 1466531)) (node (lf 450585) (lf 14362280022) (lf 450585) (lf 450585)) (lf 5704933395)) (node (node (lf 42333143965709) (lf 1859763) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005875314855) (lf 3252619) (lf 127005875314855) (lf 127005875314855)) (lf 851282596235411612) (lf 103367511432038939215151126)) (node (node (lf 7822230220957683957892) (lf 16980476092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 11275624488) (lf 15906218149) (lf 15906218149)) (lf 7822338331541218279556) (lf 123710025097375)) (node (node (lf 87971199090824) (lf 3522845) (lf 87971199090824) (lf 87971199090824)) (node (lf 103915996881045) (lf 12080578612) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398220994) (lf 108203214782563847118798886)))) (node (node (node (node (lf 1335429) (lf 1908841) (lf 1335429) (lf 1335429)) (node (lf 1279072873654468628) (lf 3522869) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (lf 100949364644900102929432590)) (node (node (lf 13355901063) (lf 1067481769849749676) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063557) (lf 3539287) (lf 99517145063557) (lf 99517145063557)) (node (lf 991285) (lf 15436021862) (lf 991285) (lf 991285)) (lf 102762089264516544363790356)) (node (node (lf 10134659219) (lf 8121147447) (lf 10134659219) (lf 10134659219)) (node (lf 1044928033423917192) (lf 9664659472) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 860289795624386718) (lf 48934106603545)) (node (node (lf 100615582834835) (lf 1024121) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 983075) (lf 12819243183) (lf 12819243183)) (lf 56630687883271) (lf 123709957996704))) (node (node (node (lf 1597575) (lf 62129454227529) (lf 1597575) (lf 1597575)) (node (lf 1288081172555055126) (lf 3293515) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 105015642742935) (lf 1597560) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615)) (node (node (lf 110512261111943) (lf 7584194641) (lf 110512261111943) (lf 110512261111943)) (node (lf 8412526040113556504708) (lf 3391845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819341499) (lf 1925240) (lf 12819341499) (lf 12819341499)) (lf 102762974726248130400518164)) (node (node (lf 99516071190675) (lf 2072827) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433773) (lf 10201464856) (lf 1433773) (lf 1433773)) (lf 1614019) (lf 51133398294557)) (node (node (lf 7896026205551422750854) (lf 925793) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318457409680) (lf 100066832859176) (lf 97318457409680) (lf 97318457409680)) (lf 128107132035269) (lf 15504023779))) (node (node (node (lf 4630814725) (lf 1007723) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 3391829) (lf 123705863905425) (lf 123705863905425)) (node (lf 104465886920854) (lf 14227996756) (lf 104465886920854) (lf 104465886920854)) (lf 123709085556937)) (node (node (lf 110512261243017) (lf 111830139851395718072385586) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196615) (lf 3539303) (lf 96218610196615) (lf 96218610196615)) (node (lf 103915996946589) (lf 16912449656) (lf 103915996946589) (lf 103915996946589)) (lf 1761367)) (node (node (lf 99516071190661) (lf 16980590828) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686309) (lf 138548935098396) (lf 11879686309) (lf 11879686309)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 87971199107220) (lf 3350935) (lf 87971199107220) (lf 87971199107220)) (node (lf 12550856883) (lf 11275272232) (lf 12550856883) (lf 12550856883)) (lf 1044949476249731208) (lf 107598678058756990325784612))) (node (node (node (lf 13221666949) (lf 1941613) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 3359063) (lf 1351717) (lf 1351717)) (node (lf 991287) (lf 15033303136) (lf 991287) (lf 991287)) (lf 14698586323)) (node (node (lf 112710479093893) (lf 1728691) (lf 112710479093893) (lf 112710479093893)) (node (lf 127004935774343) (lf 3449251) (lf 127004935774343) (lf 127004935774343)) (lf 12819325111) (lf 103367511405016791359471638)) (node (node (lf 1237015) (lf 16779165918) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 12080930868) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 15101321375)) (node (node (lf 32437673631771) (lf 3359007) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366241173668) (lf 138550545711156) (lf 103366241173668) (lf 103366241173668)) (lf 1679437) (lf 108203214755541699262988326)))))
set_option maxRecDepth 65536 in
private def p2353793 : Prog := (q (q (q (q (q (q (q (q (w 0xbba10bc2170499 0x52126c12b023e 0x44a014c0290062 0x6640de403181e2) (w 0xb401a801485df 0xabe16182ae805b 0x97a19cc2c5053d 0x4c4041433b8472)) (q (w 0x6ca041c08b011a 0x95a045c2570472 0x24c03d433d849e 0xd0602d81b2867f) (w 0xd0e14f82c50529 0x96a1a2c24f04b5 0x44a1a3c24f0272 0xb0c14b41438286))) (q (q (w 0x9ec15f8298852f 0x96213dc089035a 0x3740694299849e 0xa14154828e8693) (w 0x412066c0cd02f2 0x8c40d742858146 0x4ec12d41a7834e 0x5cc0c081748277)) (q (w 0x6be06b80d28303 0x8c6174830f0029 0xa6e15882b90535 0x34a158c1f70356) (w 0x26c06342b9827e 0x24c0f2434b8132 0xace16282b2869b 0xd3e04981df03d1)))) (q (q (q (w 0x31c0a080d701dd 0xb3a1a8c1170192 0x19c00a435384d6 0x93c12f435580da) (w 0xaf615e827086af 0xd6609a813901a5 0x5e400082bd0519 0xd6e0788102857b)) (q (w 0x9d21aec22103f1 0xaac152427584ee 0x34a144c28904ef 0x94c06940f781ee) (w 0x9cc138800084a7 0x9ce07880fe84e3 0xa1a05cc0b901a5 0xa340bc427984f2))) (q (q (w 0x4dc09980d2850f 0x36e06d81008267 0x94a09bc22303f1 0x93c13041f9843a) (w 0xa3601b807c84a7 0x92c0858289037d 0x1fc04080cc8217 0xbbc1a181a88103)) (q (w 0x1f400d8102819b 0xad40ff401b80ae 0x42c15282350556 0x7aa085c249037e) (w 0xa6c0f941bf832e 0x10602080808513 0x45401180190071 0xa2011c07b00ee))))) (q (q (q (q (w 0x25c03d8077009e 0xe607381ae8053 0x20d7c23d01fd 0xec040400184ea) (w 0xae201dc0870112 0x2b408140818282 0x2261348332810f 0xa4027802d0045)) (q (w 0x23a011c07700f6 0xa040d581a5010a 0xa8c16282bf052a 0x7140ab81bd053e) (w 0x442014c2410332 0x504130802d81d6 0x4d40698077849e 0x3c4197807b8272))) (q (q (w 0x22419b811b060a 0x96409f8348810b 0x1cc12780770062 0x21403bc10101fe) (w 0x46c18280f1065e 0x8a042c089066e 0x304042801b06aa 0x46c18280f1061e)) (q (w 0x2160f681fc8047 0x8a056c0db0205 0x20401840238256 0x58c0f681fe81b7) (w 0x3c403d40eb8492 0x4e613482d280f7 0xb2c16682cf00f6 0x46e01181290236)))) (q (q (q (w 0x46c16783450271 0xba2011c0230252 0x332011c0230256 0x48c17e40cd8332) (w 0xa0a011c12b0046 0x9ac19a411b8516 0x1ac0a1412984ce 0x3d4037406b81e2)) (q (w 0x5440b5406f81e2 0x4fe10d822a8273 0x57a0a1c15102d1 0x53c0ae4151829e) (w 0x57e10c822682bb 0xe2057c099015d 0x82c07540398132 0x5a6147817881d7))) (q (q (w 0x61a0b5c29102f1 0xaec11b41798526 0x6f61608216830f 0x61a0fec2c504fd) (w 0xaac0bc41878586 0x82e145827c82f3 0x520b4c2a902d1 0x53c00a415382a6)) (q (w 0x85e1788014829f 0x5210dc3110029 0x4c0be40158616 0x26004817c8027) (w 0x85a007c00f02f9 0xbac10d417d85ba 0x561728014842f 0x2400780130461)))))) (q (q (q (q (q (w 0x19c118421b865e 0x2f4102422780da 0x7540ed800e840b 0x8de06f825a8457) (w 0x61411c815f82be 0x22e04581b3036a 0x51a0dac0810225 0x93c1ab826301da)) (q (w 0x8f605381028473 0x6140afc15f04ad 0xcf412781b18362 0x23c020809084b3) (w 0x5f2020c0910086 0xaf20bec06d00ce 0x98a0cdc19d0336 0x5240d2419d849e))) (q (q (w 0x5640cd4149829a 0x5260a481a9034e 0x53604c8021029d 0x53e137826d0665) (w 0xcac009800f0029 0x6040a88172801f 0x7740ca81e88027 0x66e13482f48303)) (q (w 0xd601a805700f9 0x3c40da80dd0531 0xbcc03b407d84e6 0xbcc03d80f105ba) (w 0x1ec03e407785ba 0x5f203ec2dd05e6 0x3c403b807d0036 0xbb409382f68037)))) (q (q (q (w 0x93417b401b8036 0x66c17c401b8036 0x3b4016401b8036 0x204132826303f2) (w 0x1de0748264805b 0xbda03ec2890355 0x6e00d82c9025a 0x3760f6820903e9)) (q (w 0xc220bec09503c9 0x4120cdc30d04d6 0xfc04141a58152 0x24c0ef81e4807f) (w 0x69e02a81b28107 0x7320d4c1ef03f5 0x9920d9c1d504a2 0x31a0dac18b031a))) (q (q (w 0x2f408a41cd817a 0x7400f807883bb 0x2a4027810283d3 0x7e6054835a83eb) (w 0x7ee1998269066d 0x3fe05480f301fd 0x34a102c1ef0409 0x96c12b80df025e)) (q (w 0xcac004800e849b 0x3e10882048013 0x31a0b4c1690379 0xb9a00cc0a70032) (w 0x62c0f541bd84d6 0x6f60de82e28317 0x7d2095c12b0035 0x7c00940f581ea))))) (q (q (q (q (w 0xbc118401f82e6 0x924193402f85ee 0x1ac16d41f5848a 0x1ae17f82d3060e) (w 0x2e005800300b9 0x81612282470601 0x814182824b0639 0x62e0c581e4840b)) (q (w 0xea123c0f10201 0x6f4000403b837a 0x9260de82708003 0x522020c1bd0081) (w 0x48c00d4149837a 0x2f410882028247 0x72c0b441bd83de 0x52614b81870292))) (q (q (w 0x6ea000c00102d5 0x8ec12b41698392 0x38406f808c82d7 0x2e604d80b8811b) (w 0x34606780d10279 0x45c08980b501ed 0x6e011801a81bf 0xcc410c821d04ad)) (q (w 0x572011c32b04d2 0x9ac17d401d803a 0x3de135831e81c3 0x57618380f10229) (w 0x1ec080418784ce 0x88c040819c8377 0x93c12b82e50606 0x72e13581c98046)))) (q (q (q (w 0x19c101c06d042d 0x21c056809901b6 0xc9418380f106b6 0x21e01182ff05a6) (w 0x8c07882e50375 0x9ac00440ad8606 0x34e01180d281b7 0xe2099c0230265)) (q (w 0x8c04040398046 0x6ee01183588103 0x8aa03dc02300f5 0x8c01642198046) (w 0x876011824c805b 0x37a05cc0230171 0x30409540238046 0x88e135830281bf))) (q (q (w 0x40c08a807303c9 0xd1c01680990136 0x9b407b402d81e2 0x9360c1815e8457) (w 0x8e2123c07b048d 0x8440d440f381e6 0x4b609683528353 0x26604e80990205)) (q (w 0x6ec07981450339 0x2a404c81a50206 0x3ce08f82228133 0x9b4135802d063d) (w 0x4a40e9812d01e6 0x9ac09382fa805b 0x4841a9402d805a 0x48605481a881e7))))))) (q (q (q (q (q (q (w 0x50404081330509 0x51603d83448267 0x8720d2c03700f1 0x6a612782630282) (w 0x97a108c0a904e5 0x63e09c818f0322 0xc2011c0810045 0xb5c17f80530266)) (q (w 0xc617c82eb060e 0x5dc01382130271 0x14e0ed81e102e2 0x27404d811505c1) (w 0x1b411e82168137 0x27618380f100ce 0x272099c2470605 0xc1a04ec12b015a))) (q (q (w 0x60c00440ad8406 0x754056824f04ae 0x15c0c581e503d6 0x27604e8073009e) (w 0xc404380290629 0x694099807100d6 0x27404d82450256 0x2ec10b403181be)) (q (w 0x2b6183818700d7 0x2b41a380230605 0x26c018804f00ae 0xc6095826b013a) (w 0x58c15a827702d1 0x2c405e832901d6 0xc1c043815d062a 0x4ca043c071048a)))) (q (q (q (w 0x6640d2808704d6 0xc402f809b0256 0xb4136826701ee 0x1ac0ae4087825a) (w 0x1ec111406b860e 0x13c02b806b068a 0xc402f809b010e 0x4b413380f70256)) (q (w 0x38408f802d04da 0x4fc1ab402d824e 0x5c4109819503c2 0x23419e403182e6) (w 0x341358014809f 0x30a003c011000e 0xcfa006c1bb01ce 0x13c0114011806e))) (q (q (w 0x30c06c8080802b 0x3f4006404f8222 0x56401e827a801b 0x11c08b403d83a2) (w 0x31406380e7005e 0x7e406082150032 0x8440dd80b50152 0xba419b83230626)) (q (w 0xbe05281368033 0xd403280690461 0x4418982d10126 0x60c0f340118626) (w 0x93c0ef815f04ae 0x460388010806b 0x14a023c1e30641 0xc4c0d2828d006e))))) (q (q (q (q (w 0x74c06680290096 0x57c0c28183008e 0x7c40db820504ae 0x93c18282d900c6) (w 0x8840b540658642 0x2640ed81d50436 0x1da034c0a90206 0x2dc10c80c3001a)) (q (w 0xd1412b81bb0442 0x34a006c24f0152 0x3a4129406b826e 0x9406180e700e3) (w 0x69408181bb00de 0xdc17481b7020a 0x3fc0d7806a804b 0x31c06580e50376))) (q (q (w 0x2a401b821500d7 0x6240a8817680ef 0x1aa043c01302f6 0x1f2035c0a90696) (w 0x2cc085407d8482 0xb4044408d82ce 0xcdc17481448113 0xb41828089005a)) (q (w 0x27613783328133 0xb40fd40a5805a 0xd60498034815b 0x95c0af8183008d) (w 0xa40e98047849e 0xb54125803505b2 0xc8c190824f0276 0x18c01a82d88053)))) (q (q (q (w 0x32014c3210052 0x1a402b82310056 0xba4083802901ea 0x522006c02d0642) (w 0x42400b807f0086 0x37404780910356 0xabc0f6808d0216 0x12c193811b052e)) (q (w 0x84c0b082a70542 0x5c417781a5058e 0x74c029809702ee 0x87c0cb81bf030a) (w 0x74412b815f008e 0x66c1258199036e 0xb6403180370666 0x93c09d82d50022))) (q (q (w 0x1dc19182410642 0xcdc174800d0626 0x9040324017805a 0x4403b8323002e) (w 0xba4083800d0626 0xc84127813b05aa 0xb42006c02d066e 0xb40068017823a)) (q (w 0x10c0d1803a801b 0x82c157809103e6 0x7b415382a10236 0x58402583270382) (w 0x5c40d282c70426 0x14c071809702ee 0x65c0df818503a6 0x11c0dd821f02fe)))))) (q (q (q (q (q (w 0x6dc1a2825702be 0x4ec16a819b0332 0x4416c8037049e 0x1dc19182410642) (w 0xb4417481c50626 0xb64031802d038e 0x71c0e282d10022 0xcdc190824b001a)) (q (w 0x3604c8089005a 0x460ea81db0435 0x36016809d0019 0xa6006802d05f9) (w 0x5cc0bb81890271 0x1b4055815b039a 0xae01b8215044e 0x2c405e80eb064d))) (q (q (w 0xee0ea821a806b 0x60b381650001 0x6a202bc2210435 0x8d407d406585d2) (w 0xb52034c2430562 0x1b6014804d02fa 0x74c032c0650159 0x464182407f805a)) (q (w 0xb4014807f0113 0xb44036832080ff 0xfc113406d805a 0x254174801500ce) (w 0x76c0ea821b0112 0x13416a806d03be 0xb4405680290096 0x19200ac02d0642)))) (q (q (q (w 0x6fc189403f805a 0xcc11340658642 0x9740b581dd009e 0xac403e809f043e) (w 0xbbc01a823303ea 0x6ac14a83390566 0xb4174819902ae 0x7d410981cc8067)) (q (w 0xce403482ef013e 0x6ac14e829504f2 0x4e201ac2430332 0x5c40d282130016) (w 0xd40aa805302ee 0x19401b8197012a 0x75410d80330626 0x6dc0d0803f03b6))) (q (q (w 0x2b4014824301f2 0xb4403f8321002a 0xb40148089005a 0x6040eb821a802b) (w 0x754112821a8067 0x8c0d4833d03b6 0xb4190803585d2 0xfe056801500be)) (q (w 0xc14031808305b1 0xb419082d1007e 0xb4200ac0a5002a 0x15a01fc321069a) (w 0x6a412b81db03aa 0xc1419082e9049e 0x1940194053805a 0xb440498313007e))))) (q (q (q (q (w 0x46402940338642 0x2b400a83230052 0xa409280a5005a 0x9840c9819c802b) (w 0x4fc1294029849e 0x674076821c807f 0xa401f405386ae 0x15e097813c807f)) (q (w 0x5c202fc24d04ad 0x86c0cb81770402 0x674014825303aa 0x19e09182fc80c7) (w 0x7940c580650075 0x98c014803a80cb 0x95c0688221043a 0xa612782e9068a))) (q (q (w 0x7fa000c14b0001 0x274190403b8372 0xbf409282d080d3 0x1f6013802280db) (w 0x2bc010c02100c5 0x73406480d70102 0x7c41048327017a 0xd2031c20705d2)) (q (w 0xdc03183230056 0x50a015c333060a 0x3c017822900fa 0xc9c19181ef037a) (w 0xac189820d041e 0x81c17483050666 0x540348119001f 0x6dc17e806700da)))) (q (q (q (w 0xd7400e402b865a 0x7bc054812100d6 0x6ec0518272803b 0x2f408881410102) (w 0x3c400c8209064e 0x11a00cc2e904aa 0x1a2017c2e900ee 0x6140bb40358036)) (q (w 0x86c0cb804784ae 0xc8401781db03aa 0x4741688037013a 0xc4c1998019060a) (w 0x54103824f0056 0xc9a00cc32d006a 0x83c1068323003a 0x64199816d040e))) (q (q (w 0x6840158035002a 0x1941904015865a 0x70c00d83208033 0x204010401d802a) (w 0x3241a880d7044e 0xba410980bd039a 0x43c0634021806e 0x1e40f0814d04c6)) (q (w 0x63c00f817502e6 0x7e01b80050006 0x89c0c780bb06a1 0x25c01b801f0026) (w 0x7a40678030803f 0x13a015c0370046 0xc4087810d029a 0xac1a280d1007e)))))))) (q (q (q (q (q (w 0xdc0028003031e 0x6dc1748021049e 0xbf404a8119060a 0xc4c00e8019012e) (w 0xb440e18321038a 0x102001c015038e 0x160fe82b30076 0x924143804302f1)) (q (w 0xad408d804100c2 0x8bc0008085056e 0x7cc0e780a1045a 0xa5415681ad03ee) (w 0x2c40f181d3000a 0xc408a815502de 0x3540c780450092 0x8c005805d019e))) (q (q (w 0x7c0018227034a 0x664191803d03da 0x93c01b830d065a 0xb1c19981a1001e) (w 0xba401081f5064e 0xb5408c8305036e 0x90c01982d9012a 0x7400c809705fa)) (q (w 0x70c19081c50626 0xa400a81c705a2 0xb440e28019012a 0x540e18321038e) (w 0x784023821a8003 0x81c01781db03aa 0x93c00c8001001a 0xc84189801d006e)))) (q (q (q (w 0x71c0e181c505a2 0x51a000c32d002a 0xe068803f025e 0x2e4064803900e1) (w 0x1bc08081350376 0x21c00980270272 0x9410380a70146 0x13417e800d00ee)) (q (w 0x69404a809305aa 0xc841898037051a 0x71c0e181c505a2 0xd419682e9002a) (w 0x6840db80010096 0x240ea81c88003 0x60168000800b 0x2612782370679))) (q (q (w 0x8ec11f81b102d5 0x36098813c8017 0x3e0a7822b0641 0x16c04540138036) (w 0xd040d3800c802b 0x361a2819f0366 0x6d419d834100ad 0x62c0f18095031a)) (q (w 0x3bc061401983b6 0x3440578003017e 0x14403a8153012e 0x9640f5805500b2) (w 0x241a2834f0116 0xb7a001c24f00be 0x5408380030232 0x44c04d80028037))))) (q (q (q (q (w 0x154039801b00ae 0x54005808b03d6 0x93c02f8009068a 0xe0078013025a) (w 0x88406d800d01e5 0x3c004833d0006 0x4c13580048027 0x3c19e80030442)) (q (w 0xd1400c80f2800b 0x72c00780050012 0x3c001800503b6 0xc08c82fc8007) (w 0x1400a8016800b 0x1cc08940058006 0x17c005808b03d6 0xba4040806d049e))) (q (q (w 0x14182807b0012 0x3c1a2800305d2 0x3400c821a800b 0x88400b8009068a) (w 0xc007833d000a 0xc14040819c8017 0x1411080110016 0x2419e800305d2)) (q (w 0x9ac18b4003801e 0x600180010632 0xba2001c26b0635 0x40fd4005800e) (w 0x261278052800f 0x7ea003c0070639 0x14004400b8252 0x4001800583b2)))) (w 0x1a2000c1290456 0x4003800b000a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2353793 : (runProg 5 (evenMask 217) (s2353793,get4 s2353793 0) p2353793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h64 h108 h110 h120 h122 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u64 (R u32 (R u28 Z1613 28) 32) 64)
  have u30 := (R u64 (R u32 (R u28 Z1619 28) 32) 64)
  have u16 := (R u64 (R u32 (R u28 Z1625 28) 32) 64)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) u128 128)
  have good : Claims4 f s2353793 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2626,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z622,Z3463,Z622,Z622⟩,⟨(R (R Z1337 u92 92) u122 122),Z4055,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R u101 Z1932 101)⟩,⟨⟨(R u65 Z71 65),Z2796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z3718,Z903,Z903⟩,⟨(R u28 Z1404 28),(R Z4138 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2117⟩,⟨⟨Z308,(R u57 Z2954 57),Z308,Z308⟩,⟨Z989,Z3871,Z989,Z989⟩,(R u127 Z1597 127),Z2196⟩,⟨⟨Z530,(R (R u127 (R Z3259 u123 123) 127) u128 128),Z530,Z530⟩,⟨(R u85 Z1112 85),Z3986,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1765,Z2470⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2648,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z3578,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u28 Z1343 28),(R Z4095 u120 120),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u101 Z1985 101)⟩,⟨⟨Z172,(R u127 Z2849 127),Z172,Z172⟩,⟨Z924,Z3756,Z924,Z924⟩,⟨(R u32 (R u28 Z1411 28) 32),Z4152,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2140⟩,⟨⟨(R u65 Z440 65),(R u57 Z3013 57),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1040 u92 92),Z3922,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 (R u1 Z1666 1) 37),Z2231⟩,⟨⟨Z543,(R u64 (R u32 Z3279 32) 64),Z543,Z543⟩,⟨(R u85 Z1159 85),(R Z4012 u124 124),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1813,(R (R Z2486 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z3670,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R (R Z1389 u92 92) u123 123),Z4100,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u101 Z1996 101)⟩,⟨⟨Z178,(R u57 Z2917 57),Z178,Z178⟩,⟨Z936,Z3780,Z936,Z936⟩,⟨(R u85 Z1481 85),Z4159,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R (R Z2164 u108 108) u110 110) u122 122)⟩,⟨⟨Z489,(R u127 (R u121 Z3143 121) 127),Z489,Z489⟩,⟨(R u85 Z1066 85),(R Z3937 u124 124),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2347⟩,⟨⟨Z565,Z3321,Z565,Z565⟩,⟨(R u121 Z1265 121),Z4021,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z1866 u108 108),Z2541⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3710,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z4121 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u57 Z2067 57)⟩,⟨⟨Z190,(R u121 Z2940 121),Z190,Z190⟩,⟨Z969,Z3830,Z969,Z969⟩,Z1544,Z2179⟩,⟨⟨Z500,(R (R Z3206 u122 122) u128 128),Z500,Z500⟩,⟨(R u85 Z1104 85),(R Z3978 u124 124),(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1729,(R u127 Z2414 127)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3339,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1288,Z4032,Z1288,Z1288⟩,(R u37 (R Z1888 u5 5) 37),(R Z2589 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2642 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z670 u69 69),Z3467,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z4061 u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u101 Z1934 101)⟩,⟨⟨(R u65 Z117 65),Z2797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z3719,Z920,Z920⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z4145 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2128⟩,⟨⟨Z309,(R u57 Z2956 57),Z309,Z309⟩,⟨(R Z1036 u92 92),Z3875,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u127 Z1598 127),Z2224⟩,⟨⟨Z531,(R (R u127 (R Z3260 u123 123) 127) u128 128),Z531,Z531⟩,⟨Z1129,(R Z4009 u120 120),Z1129,Z1129⟩,Z1773,(R (R (R Z2482 u108 108) u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2650,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u110 110),Z3620,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1367 u31 31),(R Z4096 u120 120),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u101 Z1986 101)⟩,⟨⟨Z175,(R Z2855 u120 120),Z175,Z175⟩,⟨Z925,Z3763,Z925,Z925⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z4155 u120 120),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2141⟩,⟨⟨Z459,(R u57 Z3015 57),Z459,Z459⟩,⟨(R Z1041 u92 92),Z3924,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2284 37)⟩,⟨⟨Z544,(R u64 (R u32 Z3282 32) 64),Z544,Z544⟩,⟨(R u85 Z1168 85),Z4014,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1817,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z3686,Z810,Z810⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z4111 u124 124),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u101 Z1998 101)⟩,⟨⟨Z181,(R u57 Z2920 57),Z181,Z181⟩,⟨Z956,Z3784,Z956,Z956⟩,⟨Z1532,(R (R Z4162 u120 120) u124 124),Z1532,Z1532⟩,(R (R (R Z2166 u108 108) u110 110) u122 122)⟩,⟨⟨Z497,(R u127 (R u121 Z3144 121) 127),Z497,Z497⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3938,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2382⟩,⟨⟨Z592,Z3322,Z592,Z592⟩,⟨(R u121 Z1268 121),Z4029,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z1868 u108 108),Z2562⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u85 Z2742 85) 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3712,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z4129 u120 120),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u57 Z2070 57)⟩,⟨⟨Z261,(R u121 Z2941 121),Z261,Z261⟩,⟨Z970,Z3835,Z970,Z970⟩,Z1545,Z2191⟩,⟨⟨Z501,(R (R (R Z3207 u110 110) u122 122) u128 128),Z501,Z501⟩,⟨(R u85 Z1107 85),Z3979,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1754,(R u127 Z2416 127)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3454,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1313 u30 30),(R Z4046 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u101 Z1889 101),(R Z2591 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2644 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z678,Z3524,Z678,Z678⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z4062 u124 124),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u101 Z1937 101)⟩,⟨⟨(R u65 Z128 65),Z2799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z922,Z3722,Z922,Z922⟩,⟨(R u32 (R u28 Z1406 28) 32),Z4146,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2138⟩,⟨⟨Z406,(R u57 Z3002 57),Z406,Z406⟩,⟨(R Z1037 u92 92),Z3881,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u127 Z1599 127),Z2225⟩,⟨⟨Z539,(R (R u127 (R Z3262 u123 123) 127) u128 128),Z539,Z539⟩,⟨(R u85 Z1156 85),(R Z4010 u120 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1782,(R (R (R Z2484 u108 108) u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z723 u110 110),Z3665,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1379,(R Z4097 u124 124),Z1379,Z1379⟩,(R u101 Z1987 101)⟩,⟨⟨Z176,(R u64 Z2861 64),Z176,Z176⟩,⟨Z929,Z3775,Z929,Z929⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z4156 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2142⟩,⟨⟨Z478,(R Z3129 u63 63),Z478,Z478⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3935,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2325 u110 110)⟩,⟨⟨Z546,(R u64 (R u32 Z3283 32) 64),Z546,Z546⟩,⟨(R u85 Z1170 85),Z4017,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1818,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z816,Z3707,Z816,Z816⟩,⟨(R (R Z1391 u92 92) u123 123),Z4112,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2042⟩,⟨⟨Z182,(R u57 Z2927 57),Z182,Z182⟩,⟨Z967,Z3791,Z967,Z967⟩,⟨Z1533,(R Z4163 u120 120),Z1533,Z1533⟩,(R (R (R Z2169 u108 108) u110 110) u122 122)⟩,⟨⟨Z498,Z3158,Z498,Z498⟩,⟨Z1076,(R Z3958 u124 124),Z1076,Z1076⟩,Z1712,(R u127 Z2411 127)⟩,⟨⟨Z602,Z3327,Z602,Z602⟩,⟨(R u121 Z1271 121),(R Z4030 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z1869 u108 108),Z2563⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u85 Z2746 85) 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z3715,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z4130 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u57 Z2074 57)⟩,⟨⟨Z262,(R u121 Z2943 121),Z262,Z262⟩,⟨Z971,Z3854,Z971,Z971⟩,(R Z1547 u96 96),Z2193⟩,⟨⟨Z510,(R (R (R Z3210 u110 110) u122 122) u128 128),Z510,Z510⟩,⟨(R u85 Z1109 85),Z3982,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1760,Z2417⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3458,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1331,(R Z4047 u124 124),Z1331,Z1331⟩,(R u101 (R Z1904 u69 69) 101),Z2616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z3570,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1341,Z4063,Z1341,Z1341⟩,Z1983⟩,⟨⟨(R u65 Z129 65),(R Z2802 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z923,Z3724,Z923,Z923⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z4151 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2139⟩,⟨⟨(R u65 Z434 65),(R u57 Z3003 57),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1039 u92 92),(R Z3915 u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R Z1600 u96 96),Z2227⟩,⟨⟨Z541,(R u64 (R u32 Z3277 32) 64),Z541,Z541⟩,⟨(R u85 Z1157 85),(R Z4011 u124 124),(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1785,(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2659,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z3668,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1384,(R Z4098 u124 124),Z1384,Z1384⟩,(R u101 Z1995 101)⟩,⟨⟨Z177,(R u64 Z2873 64),Z177,Z177⟩,⟨Z934,Z3776,Z934,Z934⟩,⟨(R u85 Z1475 85),(R Z4157 u124 124),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2143⟩,⟨⟨Z488,(R u127 (R u121 Z3132 121) 127),Z488,Z488⟩,⟨(R u85 Z1060 85),(R Z3936 u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2336⟩,⟨⟨Z564,(R u64 (R u32 Z3284 32) 64),Z564,Z564⟩,⟨(R (R Z1232 u96 96) u120 120),Z4018,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z1856,(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u21 Z2720 21) 37),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,Z3708,Z821,Z821⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z4120 u120 120),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2048⟩,⟨⟨Z187,(R u57 Z2929 57),Z187,Z187⟩,⟨Z968,Z3792,Z968,Z968⟩,⟨Z1543,(R Z4165 u124 124),Z1543,Z1543⟩,Z2170⟩,⟨⟨Z499,(R (R (R Z3205 u110 110) u122 122) u128 128),Z499,Z499⟩,⟨(R u85 Z1103 85),Z3959,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1726,Z2412⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3328,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u121 Z1274 121),(R Z4031 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z1870 u108 108),Z2565⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z3716,Z883,Z883⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z4137 u120 120),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u121 Z2096 121)⟩,⟨⟨Z291,(R u121 Z2944 121),Z291,Z291⟩,⟨Z972,Z3861,Z972,Z972⟩,(R u127 Z1592 127),Z2194⟩,⟨⟨Z512,(R (R u127 (R Z3258 u123 123) 127) u128 128),Z512,Z512⟩,⟨(R u85 Z1111 85),Z3984,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1763,(R u127 Z2418 127)⟩,⟨⟨Z621,Z3460,Z621,Z621⟩,⟨(R (R Z1336 u92 92) u122 122),Z4048,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,Z1905,Z2618⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2353793 ok2353793)
