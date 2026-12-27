import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2349994 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 101717107875993) (lf 15638012073) (lf 141838207991812)) (node (lf 1677893651) (lf 1630279) (lf 2105537) (lf 1677893651)) (node (lf 106113677893785) (lf 53331750395977) (lf 3457353) (lf 106113677893785)) (node (lf 7315234829) (lf 1826911) (lf 85771570872336) (lf 7315234829))) (node (node (lf 2617319431) (lf 499771) (lf 16040960209) (lf 2617319431)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 3383707) (lf 47832447000599)) (node (lf 368677) (lf 679955) (lf 3424599) (lf 368677)) (node (lf 91277957943850287122137102) (lf 1144037465621479630) (lf 123155503644696) (lf 91277957943850287122137102))) (node (node (lf 40134925950983) (lf 69823216705591) (lf 2105561) (lf 40134925950983)) (node (lf 10330320810210796666888) (lf 181425459019852) (lf 3457321) (lf 10330320810210796666888)) (node (lf 127004935774343) (lf 122609976533143) (lf 3539301) (lf 127004935774343)) (node (lf 12953460911) (lf 7047241765) (lf 1753174) (lf 12953460911))) (node (node (lf 7379454317793767399558) (lf 106115691389089) (lf 2089087) (lf 7379454317793767399558)) (node (lf 85837127663781805736280084) (lf 1695823) (lf 3522869) (lf 85837127663781805736280084)) (node (lf 8560118009301034123428) (lf 6376087579) (lf 3187075) (lf 8560118009301034123428)) (node (lf 169328817618964) (lf 130857454854310) (lf 109964048269376) (lf 169328817618964)))) (node (node (node (lf 9798992004) (lf 12953526441) (lf 15906472108) (lf 9798992004)) (node (lf 1677893637) (lf 47833655336967) (lf 3219847) (lf 1677893637)) (node (lf 123708011454621) (lf 14027448521) (lf 3244363) (lf 123708011454621)) (node (lf 12684992677) (lf 69825498701911) (lf 105562780467216) (lf 12684992677))) (node (node (lf 4765048839) (lf 4362575917) (lf 1153052362330144976) (lf 4765048839)) (node (lf 10256777027746147745798) (lf 99135754491495030974873608) (lf 3375385) (lf 10256777027746147745798)) (node (lf 30239724216359) (lf 186923151409172) (lf 3211615) (lf 30239724216359)) (node (lf 16040452263) (lf 1585320401457348688) (lf 92369446043676) (lf 16040452263))) (node (node (lf 40133852274697) (lf 140200686117051) (lf 1040507) (lf 40133852274697)) (node (lf 1261025489527668744) (lf 14631420108) (lf 3244331) (lf 1261025489527668744)) (node (lf 1035923583082487942) (lf 123709622509769) (lf 3539303) (lf 1035923583082487942)) (node (lf 12953460909) (lf 1603340847951921188) (lf 100066832859176) (lf 12953460909))) (node (node (lf 95117487743109) (lf 9445602264933595480224) (lf 1720444884026638398) (lf 95117487743109)) (node (lf 88521223397517) (lf 7449731143) (lf 3473719) (lf 88521223397517)) (node (lf 483375) (lf 6510321755) (lf 3416479) (lf 483375)) (node (lf 1499191) (lf 7047274569) (lf 139650862661696) (lf 1499191)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 1648378493358686254) (lf 4630683653)) (node (lf 86321931657363) (lf 118211393167559) (lf 3293443) (lf 86321931657363)) (node (lf 123708011454609) (lf 15101206733) (lf 3375445) (lf 123708011454609)) (node (lf 3288719399) (lf 12913288357932669026382) (lf 139647641436176) (lf 3288719399))) (node (node (lf 13355786375) (lf 106115557073053) (lf 1153051262549885104) (lf 13355786375)) (node (lf 118207768879239) (lf 119310502125705) (lf 3490073) (lf 118207768879239)) (node (lf 56627600613383) (lf 1761367) (lf 3440993) (lf 56627600613383)) (node (lf 1450033) (lf 1585320401323032608) (lf 117658213859356) (lf 1450033))) (node (node (lf 110511187370119) (lf 140200551866551) (lf 8255283293) (lf 110511187370119)) (node (lf 7969714099905612644488) (lf 7315497029) (lf 3457327) (lf 7969714099905612644488)) (node (lf 22542605918217) (lf 119311441666201) (lf 3342703) (lf 22542605918217)) (node (lf 450611) (lf 61029808365639) (lf 123156577386536) (lf 450611))) (node (node (lf 114909770817673) (lf 5167980613) (lf 140754603065534) (lf 114909770817673)) (node (lf 18143888220177) (lf 16040730831) (lf 3277119) (lf 18143888220177)) (node (lf 1532079) (lf 6510321741) (lf 3539325) (lf 1532079)) (node (lf 105015777091751) (lf 1908967) (lf 139651399532616) (lf 105015777091751)))) (node (node (node (lf 13221568645) (lf 12819341499) (lf 16040911023) (lf 13221568645)) (node (lf 30238247673875) (lf 127007083520135) (lf 3449251) (lf 30238247673875)) (node (lf 3020234789) (lf 15101206673) (lf 3490133) (lf 3020234789)) (node (lf 3154436111) (lf 140202833862871) (lf 100065759117336) (lf 3154436111))) (node (node (lf 1122313) (lf 69823350956091) (lf 811091) (lf 1122313)) (node (lf 819738705199775878) (lf 8560226109437932765320) (lf 3211559) (lf 819738705199775878)) (node (lf 10847144912193109417990) (lf 1540282755446259734) (lf 3391845) (lf 10847144912193109417990)) (node (lf 11215841098488869093392) (lf 9445746397716005126304) (lf 1376296) (lf 11215841098488869093392))) (node (node (lf 110511187370117) (lf 1441187619047702576) (lf 208915397443644) (lf 110511187370117)) (node (lf 7969822190145161560200) (lf 15906513101) (lf 3391797) (lf 7969822190145161560200)) (node (lf 10920940892388331929608) (lf 14564270233) (lf 3506547) (lf 10920940892388331929608)) (node (lf 4094058533) (lf 131407277777063) (lf 117659958689846) (lf 4094058533))) (node (node (lf 1543675923) (lf 630853) (lf 17249067201) (lf 1543675923)) (node (lf 53328528744465) (lf 16040845519) (lf 3522881) (lf 53328528744465)) (node (lf 4094042157) (lf 123709890977949) (lf 3441023) (lf 4094042157)) (node (lf 101167352037526) (lf 128108608430249) (lf 139653010145376) (lf 101167352037526))))) (node (node (node (node (lf 1106053) (lf 12416639145) (lf 1941613) (lf 1106053)) (node (lf 172051) (lf 47834058006599) (lf 17248821441) (lf 172051)) (node (lf 123705863938201) (lf 53331750363153) (lf 3490121) (lf 123705863938201)) (node (lf 11879686309) (lf 53332690034775) (lf 1179664) (lf 11879686309))) (node (node (lf 4764803079) (lf 4362575917) (lf 16040927409) (lf 4764803079)) (node (lf 47832446984211) (lf 1035945575865442438) (lf 3244301) (lf 47832446984211)) (node (lf 303109) (lf 5839151123) (lf 3473751) (lf 303109)) (node (lf 11879702695) (lf 1144036915530088654) (lf 126454038577176) (lf 11879702695))) (node (node (lf 40133852209157) (lf 69823216672815) (lf 2105529) (lf 40133852209157)) (node (lf 1261025489527685140) (lf 1695949) (lf 3522857) (lf 1261025489527685140)) (node (lf 127005875364007) (lf 122060287959238) (lf 3359079) (lf 127005875364007)) (node (lf 106114751766697) (lf 7315677221) (lf 1835104) (lf 106114751766697))) (node (node (lf 7379454317793767399556) (lf 106115288670369) (lf 1720444884832075870) (lf 7379454317793767399556)) (node (lf 85837127663780156267462668) (lf 5436465223) (lf 3359031) (lf 85837127663780156267462668)) (node (lf 8560118005452542083208) (lf 14967087323) (lf 3219847) (lf 8560118005452542083208)) (node (lf 169328146415636) (lf 1071984270166769830) (lf 117660629778496) (lf 169328146415636)))) (node (node (node (lf 1409359877) (lf 12953526425) (lf 1957999) (lf 1409359877)) (node (lf 204821) (lf 56630687948871) (lf 3227907) (lf 204821)) (node (lf 106113677861009) (lf 15101206735) (lf 3293515) (lf 106113677861009)) (node (lf 15906218149) (lf 69825498701903) (lf 109960827043856) (lf 15906218149))) (node (node (lf 9597689991) (lf 499757) (lf 1153052362330144944) (lf 9597689991)) (node (lf 100615582834835) (lf 12101532526851584983048) (lf 3408153) (lf 100615582834835)) (node (lf 56628003282983) (lf 186922480205844) (lf 3318163) (lf 56628003282983)) (node (lf 12819226767) (lf 12986944728738600452128) (lf 100066027552796) (lf 12819226767))) (node (node (lf 40134926016521) (lf 106115691372719) (lf 1007707) (lf 40134926016521)) (node (lf 101715631349911) (lf 1679437) (lf 3260715) (lf 101715631349911)) (node (lf 1035927981531652230) (lf 15101272279) (lf 3211631) (lf 1035927981531652230)) (node (lf 106114751733905) (lf 1603338648525766692) (lf 105564391079976) (lf 106114751733905))) (node (node (lf 113261375774854) (lf 9445602264933327044768) (lf 14093884496544365527102) (lf 113261375774854)) (node (lf 8117288054694580748428) (lf 7449862223) (lf 3506487) (lf 8117288054694580748428)) (node (lf 163831125229612) (lf 761947) (lf 3441021) (lf 163831125229612)) (node (lf 1396149973036711974) (lf 7047274537) (lf 117661166649416) (lf 1396149973036711974)))) (node (node (node (lf 4630814725) (lf 4094124083) (lf 1648386740299874350) (lf 4630814725)) (node (lf 86321931657349) (lf 127007486189767) (lf 3326211) (lf 86321931657349)) (node (lf 1008894837687255184) (lf 123709085556881) (lf 3391829) (lf 1008894837687255184)) (node (lf 4228259887) (lf 123710025195735) (lf 85772107743256) (lf 4228259887))) (node (node (lf 11208417415) (lf 103916332482716) (lf 1007715) (lf 11208417415)) (node (lf 118209782161559) (lf 128106595147913) (lf 3522841) (lf 118209782161559)) (node (lf 56628540203047) (lf 1540282755446358086) (lf 3514795) (lf 56628540203047)) (node (lf 35737416622121) (lf 123710025179297) (lf 123155772080156) (lf 35737416622121))) (node (node (lf 110512261111943) (lf 864796144299327662) (lf 8255283261) (lf 110512261111943)) (node (lf 7969822190145161576596) (lf 7315628109) (lf 3178801) (lf 7969822190145161576596)) (node (lf 10920688686960707141640) (lf 14564384921) (lf 3482023) (lf 10920688686960707141640)) (node (lf 483379) (lf 13208364209916567371846) (lf 139649252048936) (lf 483379))) (node (node (lf 6493974569610265067656) (lf 598085) (lf 140754602934462) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 14027448463) (lf 3375425) (lf 35736342732825)) (node (lf 12483674284) (lf 6510321693) (lf 3359103) (lf 12483674284)) (node (lf 101717107859607) (lf 15638257865) (lf 123159664394326) (lf 101717107859607)))) (node (node (node (lf 7231862348606289805445) (lf 12685107355) (lf 17114718415) (lf 7231862348606289805445)) (node (lf 47830433718291) (lf 127008023109831) (lf 3482023) (lf 47830433718291)) (node (lf 2751766533) (lf 8265082710607389065360) (lf 3539285) (lf 2751766533)) (node (lf 7449468967) (lf 140202833862863) (lf 105563317338136) (lf 7449468967))) (node (node (lf 13745036271623) (lf 35738356211759) (lf 811059) (lf 13745036271623)) (node (lf 963853893275631750) (lf 8560262138234951729288) (lf 3309863) (lf 963853893275631750)) (node (lf 100617059377319) (lf 122610110881991) (lf 3424613) (lf 100617059377319)) (node (lf 11215908654132681342992) (lf 9445746397715736690848) (lf 1490998) (lf 11215908654132681342992))) (node (node (lf 110512261177481) (lf 1441187619047702560) (lf 208915397312572) (lf 110512261177481)) (node (lf 1270064576834265106) (lf 14832738501) (lf 3424565) (lf 1270064576834265106)) (node (lf 10920940892388331913224) (lf 1008925627905540248) (lf 3539315) (lf 10920940892388331913224)) (node (lf 3422855189) (lf 128108608413863) (lf 123157516910646) (lf 3422855189))) (node (node (lf 10134659219) (lf 565253) (lf 17249067233) (lf 10134659219)) (node (lf 53330676293657) (lf 16040714383) (lf 3547567) (lf 53330676293657)) (node (lf 7315267629) (lf 123709890863261) (lf 3506559) (lf 7315267629)) (node (lf 106115288719529) (lf 1908937) (lf 139653412798566) (lf 106115288719529))))) (node (node (node (node (lf 1204357) (lf 12416639129) (lf 893005) (lf 1204357)) (node (lf 1946361877) (lf 56630151028807) (lf 17248821441) (lf 1946361877)) (node (lf 106113677893777) (lf 12396576851988690042896) (lf 3539273) (lf 106113677893777)) (node (lf 12685025453) (lf 69825498701915) (lf 92368640737296) (lf 12685025453))) (node (node (lf 2617434119) (lf 4362575901) (lf 17248936145) (lf 2617434119)) (node (lf 47832446984199) (lf 1646665) (lf 3211543) (lf 47832446984199)) (node (lf 11544076420) (lf 6241804309) (lf 3490135) (lf 11544076420)) (node (lf 12819243183) (lf 1843297) (lf 139648178307096) (lf 12819243183))) (node (node (lf 40134925950981) (lf 11732696719620923932718) (lf 1777849) (lf 40134925950981)) (node (lf 1261021641035644936) (lf 1794253) (lf 3162411) (lf 1261021641035644936)) (node (lf 127005875298439) (lf 122060287959190) (lf 3408231) (lf 127005875298439)) (node (lf 11879686313) (lf 7315431461) (lf 1884262) (lf 11879686313))) (node (node (lf 9887797121270329483268) (lf 9445602264933595545776) (lf 1720444884832075838) (lf 9887797121270329483268)) (node (lf 85837127663781805736230924) (lf 7449747535) (lf 3408183) (lf 85837127663781805736230924)) (node (lf 8560118009301034123400) (lf 122060556427418) (lf 3375485) (lf 8560118009301034123400)) (node (lf 1387141673934684180) (lf 127558852591782) (lf 123158187999296) (lf 1387141673934684180)))) (node (node (node (lf 4630585349) (lf 12416524441) (lf 69826438291535) (lf 4630585349)) (node (lf 237589) (lf 56630687883271) (lf 3252619) (lf 237589)) (node (lf 123705863905425) (lf 123709085556937) (lf 3342667) (lf 123705863905425)) (node (lf 12684992653) (lf 69825364451415) (lf 117657408552976) (lf 12684992653))) (node (node (lf 10134560903) (lf 499741) (lf 1153052362329948336) (lf 10134560903)) (node (lf 118207768879251) (lf 12101532530700077006856) (lf 3424537) (lf 118207768879251)) (node (lf 30239321546759) (lf 1531274456344330260) (lf 3375457) (lf 30239321546759)) (node (lf 16040583343) (lf 1585320401457348640) (lf 105563585773596) (lf 16040583343))) (node (node (lf 40134926082057) (lf 140200686117047) (lf 1007675) (lf 40134926082057)) (node (lf 101715094462601) (lf 7315529805) (lf 3309867) (lf 101715094462601)) (node (lf 1384489) (lf 123709622509721) (lf 3244399) (lf 1384489)) (node (lf 12953460905) (lf 1603340847951675428) (lf 109962437656616) (lf 12953460905))) (node (node (lf 1187857) (lf 9445602263833815416992) (lf 140203773386943) (lf 1187857)) (node (lf 8117414157133615890572) (lf 14027448519) (lf 3522871) (lf 8117414157133615890572)) (node (lf 1433773) (lf 794717) (lf 3473789) (lf 1433773)) (node (lf 1396149973036711958) (lf 57731273269289) (lf 123158724870216) (lf 1396149973036711958)))) (node (node (node (lf 10000343173) (lf 4228341787) (lf 17114718439) (lf 10000343173)) (node (lf 85771907383428) (lf 127008023060679) (lf 3350935) (lf 85771907383428)) (node (lf 1351717) (lf 15101206729) (lf 3424597) (lf 1351717)) (node (lf 7449485359) (lf 140202833862875) (lf 1245208) (lf 7449485359))) (node (node (lf 13355901063) (lf 1564735) (lf 1007699) (lf 13355901063)) (node (lf 118209782145171) (lf 119311039013001) (lf 3244315) (lf 118209782145171)) (node (lf 56628540137479) (lf 1540282755446358038) (lf 3539297) (lf 56628540137479)) (node (lf 35737416605737) (lf 9445746397716005191888) (lf 126454307012636) (lf 35737416605737))) (node (node (lf 84122371432581) (lf 1581121) (lf 7315628093) (lf 84122371432581)) (node (lf 7969822186296669536392) (lf 7315496973) (lf 3211569) (lf 7969822186296669536392)) (node (lf 10920940892388331929636) (lf 15101272265) (lf 3359091) (lf 10920940892388331929636)) (node (lf 417811) (lf 13208364209916567371814) (lf 105565330604086) (lf 417811))) (node (node (lf 7674638256168252850316) (lf 4899512325) (lf 2105599) (lf 7674638256168252850316)) (node (lf 53328528777233) (lf 14966972615) (lf 3408193) (lf 53328528777233)) (node (lf 1417261) (lf 761933) (lf 3383707) (lf 1417261)) (node (lf 104465954168998) (lf 15638257865) (lf 139652339056726) (lf 104465954168998)))) (node (node (node (lf 1105927) (lf 1548349) (lf 17114718383) (lf 1105927)) (node (lf 30238247673863) (lf 127008023044231) (lf 3514795) (lf 30238247673863)) (node (lf 335909) (lf 712787) (lf 3359063) (lf 335909)) (node (lf 4228243471) (lf 140202699612375) (lf 109961363914776) (lf 4228243471))) (node (node (lf 22541666164743) (lf 69823350956087) (lf 679987) (lf 22541666164743)) (node (lf 1253401) (lf 8560262142083443769480) (lf 3375401) (lf 1253401)) (node (lf 127005338443943) (lf 122610110881943) (lf 3457381) (lf 127005338443943)) (node (lf 106114751783081) (lf 9445746396616225063072) (lf 1572928) (lf 106114751783081))) (node (node (lf 110512261243017) (lf 1441187618913386528) (lf 1711434935858593852) (lf 110512261243017)) (node (lf 119859250946194) (lf 15906480325) (lf 3473717) (lf 119859250946194)) (node (lf 101716705222823) (lf 6376104027) (lf 3252619) (lf 101716705222823)) (node (lf 4093943829) (lf 131407143297191) (lf 126456051843126) (lf 4093943829))) (node (node (lf 10403111059) (lf 13691846853) (lf 17249067201) (lf 10403111059)) (node (lf 53330676293649) (lf 1712209) (lf 3227975) (lf 53330676293649)) (node (lf 7315234853) (lf 123160135155916) (lf 3539327) (lf 7315234853)) (node (lf 106115288719513) (lf 1908905) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 106115288604825) (lf 892973) (lf 1204359)) (node (lf 1946361877) (lf 56630687899719) (lf 3195139) (lf 1946361877)) (node (lf 123705863938193) (lf 123709085573321) (lf 3195211) (lf 123705863938193)) (node (lf 15906250925) (lf 53332690001999) (lf 100065222246416) (lf 15906250925))) (node (node (lf 4764917767) (lf 532541) (lf 17248936113) (lf 4764917767)) (node (lf 10256632912558071889926) (lf 12101532530700077023300) (lf 3277079) (lf 10256632912558071889926)) (node (lf 1368103) (lf 186923151409220) (lf 3539287) (lf 1368103)) (node (lf 12819226791) (lf 53332690051105) (lf 1277980) (lf 12819226791))) (node (node (lf 22541666230281) (lf 106115691405495) (lf 140753059381432) (lf 22541666230281)) (node (lf 1261025489527685128) (lf 1794255) (lf 3195179) (lf 1261025489527685128)) (node (lf 819750800968704134) (lf 118761685827734) (lf 3457383) (lf 819750800968704134)) (node (lf 106114751766673) (lf 1603340847951921220) (lf 2080894) (lf 106114751766673))) (node (node (lf 86321394720901) (lf 9445602264933595545760) (lf 1720444884831944766) (lf 86321394720901)) (node (lf 88521223397525) (lf 6375989319) (lf 3424567) (lf 88521223397525)) (node (lf 8560118009301034107016) (lf 1810525) (lf 3391869) (lf 8560118009301034107016)) (node (lf 169328817504276) (lf 1908841) (lf 126456722931776) (lf 169328817504276)))) (node (node (node (lf 2483200005) (lf 864792845495894168) (lf 69826438291503) (lf 2483200005)) (node (lf 172037) (lf 12027736546106405347334) (lf 3260675) (lf 172037)) (node (lf 123708011454617) (lf 14027432137) (lf 3244369) (lf 123708011454617)) (node (lf 15906349229) (lf 69825364418639) (lf 126453501706256) (lf 15906349229))) (node (node (lf 11208302727) (lf 106115557187741) (lf 1153052362061512880) (lf 11208302727)) (node (lf 100615582834823) (lf 119311039013063) (lf 3473689) (lf 100615582834823)) (node (lf 56628540153895) (lf 186923151294484) (lf 3408225) (lf 56628540153895)) (node (lf 16040452239) (lf 1585320401457250336) (lf 109961632350236) (lf 16040452239))) (node (node (lf 92919001325703) (lf 140200686117039) (lf 8523833435) (lf 92919001325703)) (node (lf 6789122479188201341064) (lf 6241755205) (lf 3326251) (lf 6789122479188201341064)) (node (lf 26940786663461) (lf 14564384969) (lf 3285391) (lf 26940786663461)) (node (lf 12953460881) (lf 1892455) (lf 117659019165736) (lf 12953460881))) (node (node (lf 97317584773257) (lf 1613893) (lf 140754603065566) (lf 97317584773257)) (node (lf 1318945) (lf 14966989007) (lf 3359035) (lf 1318945)) (node (lf 1532077) (lf 6510321693) (lf 3506557) (lf 1532077)) (node (lf 1396146124410372118) (lf 7047028777) (lf 126457259802696) (lf 1396146124410372118)))) (node (node (node (lf 11074084997) (lf 94905178124558541550665754) (lf 16040911055) (lf 11074084997)) (node (lf 1237015) (lf 118210990497927) (lf 3416479) (lf 1237015)) (node (lf 3020234789) (lf 14027399313) (lf 3473749) (lf 3020234789)) (node (lf 4228243495) (lf 123710025162959) (lf 92369177608216) (lf 4228243495))) (node (node (lf 13356032135) (lf 35738356244535) (lf 1007667) (lf 13356032135)) (node (lf 118209782145159) (lf 8560262142083443769540) (lf 3490077) (lf 118209782145159)) (node (lf 10847144907794660253702) (lf 1540278906820018198) (lf 3375461) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 9445746397716005191840) (lf 139648446742556) (lf 35737416572945))) (node (node (lf 92919001325701) (lf 35738356260897) (lf 208915397443676) (lf 92919001325701)) (node (lf 7969822190145161576584) (lf 14027432133) (lf 3375413) (lf 7969822190145161576584)) (node (lf 10920940888539839889416) (lf 15101272217) (lf 3391859) (lf 10920940888539839889416)) (node (lf 3691405331) (lf 13208337187768711561254) (lf 109963377180726) (lf 3691405331))) (node (node (lf 7674638256168252833928) (lf 4899512325) (lf 17249067233) (lf 7674638256168252833928)) (node (lf 35736342700049) (lf 16040714439) (lf 3440961) (lf 35736342700049)) (node (lf 3288703013) (lf 761885) (lf 3408255) (lf 3288703013)) (node (lf 104465954168982) (lf 15638257833) (lf 126458870415456) (lf 104465954168982)))) (node (node (node (lf 1543577607) (lf 4362575931) (lf 1144045712428351662) (lf 1543577607)) (node (lf 47830433718279) (lf 963883583378350214) (lf 3547567) (lf 47830433718279)) (node (lf 2751766533) (lf 745555) (lf 3408215) (lf 2751766533)) (node (lf 7449600047) (lf 140202699579599) (lf 117657945423896) (lf 7449600047))) (node (node (lf 40133852209159) (lf 69823350956079) (lf 1666398938913718322) (lf 40133852209159)) (node (lf 18143619768329) (lf 8560262142083443753096) (lf 3408169) (lf 18143619768329)) (node (lf 127005875314855) (lf 119311441649815) (lf 3506533) (lf 127005875314855)) (node (lf 106114751783057) (lf 843875) (lf 1638472) (lf 106114751783057))) (node (node (lf 6198790635083801870468) (lf 106115691389105) (lf 208914457788476) (lf 6198790635083801870468)) (node (lf 1286173) (lf 15906611405) (lf 3506485) (lf 1286173)) (node (lf 101716168335497) (lf 6376087635) (lf 3449251) (lf 101716168335497)) (node (lf 169328817618980) (lf 130857454854342) (lf 139650191573046) (lf 169328817618980))) (node (node (lf 1220629) (lf 13691822212) (lf 2105569) (lf 1220629)) (node (lf 88521223381137) (lf 53331750412361) (lf 3408201) (lf 88521223381137)) (node (lf 7315365933) (lf 121510666272924) (lf 83572547584016) (lf 7315365933)) (node (lf 12953526455) (lf 15638012073) (lf 12953526455) (lf 12953526455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca2fec2870665 0x14c22ffc28b070e 0x119a298c4ad0abe 0xc7419a46018892) (w 0x92412781728c07 0x181e21a84668c0b 0x14602880590011 0xce202cc5690a71)) (q (w 0x31c25484a10a3a 0x74404581e08a73 0xe7e1cf83428c13 0x138a305c5750a39) (w 0x7b4254860d8aea 0x22c307c1d10186 0x184e2b485668c23 0x28406146158a5e))) (q (q (w 0x3b410d80dc8c2f 0x182c25440dd81d6 0x119c21b81ec81d7 0x126424e857909d6) (w 0xcd2076c5210a4a 0x7440f6421b887a 0x186e18e83288c33 0x159430ec5750ae5)) (q (w 0x188604281e08c3f 0x17b2311c20d0b95 0x1682312c35906ae 0x1896312859d06aa) (w 0x1474313c5750a21 0x18ae2b484f48c53 0x141a311c20b0c45 0x43c2e1462d8ac6)))) (q (q (q (w 0x18c62ba852c8c5f 0xebe1d786338ae6 0x10fa31ac6290655 0x136a2aac4a10aaa) (w 0x183426b46378abe 0x100620084468c73 0x144a31dc4390795 0x18fe297863d8ad2)) (q (w 0x1362318c6310a39 0x13640f146418c56 0xa541a34643892e 0x165c104859a8c8b) (w 0x157c28a46238c46 0x192621a84628c8f 0x169a325c23d08cd 0x1294053464d8202))) (q (q (w 0x129630684f2814f 0x193e27b863703cd 0x7aa328c3fb088d 0x7aa0ccc19d0332) (w 0x7440f1419d89c6 0x12de24e84b68ca7 0x142a32ac1cd0855 0x5ac16084cd0a56)) (q (w 0x196611a81f68caf 0x133e0b58495099d 0xf2a32dc297068d 0xb5c15e465d8876) (w 0x15a426c42d78576 0x146429984de8cbf 0x198e19581e30cc3 0x19961ac83530bd5))))) (q (q (q (q (w 0xcac29e85530a2d 0x18fc1d846678796 0x79421e832c8cd3 0x19a6334832e8cd7) (w 0x59a336c5330a31 0x40c2e1466f839a 0x19ce2ba85428ce3 0x19de1eb86758a6e)) (q (w 0x5aa33cc43d0655 0xb6c16444cd899a 0xeec1de82f506c6 0x19f60e6826a8cf7) (w 0x19fe05880ad0011 0xffc0b3818b0855 0x2bc05580088d03 0xffc0e681648d07))) (q (q (w 0x1296252825a8d0b 0x15aa31bc6370ad5 0x18dc22d46878abe 0x1a2e1b9845a8d13) (w 0x1a360d880ef04b9 0x1592347c61f08b1 0x8f422d81eb0c1a 0x8f40f546918892)) (q (w 0x1a5604880088d27 0x12940f546978126 0x18ac2b34699847a 0x1a6e2b484be8c57) (w 0x144049c09301b1 0x142055c0ab0d06 0x2ac06b80d30122 0x24634481de80a3)))) (q (q (q (w 0x152a055c43d03c1 0x18b620882c10c5a 0xccc2bc855f0a41 0x15e42af84e68d07) (w 0x1a2623381eb09cf 0x15fa34ec1a3085d 0x1574245469f8096 0x1a8616080010a12)) (q (w 0x42438489014d 0x122630a845a814f 0xcca30ac1d103bd 0x15a427f46a38712) (w 0x7440f546a58a26 0x1aa608e83ca8d4f 0x124a355c63308cd 0x6240b94493892a))) (q (q (w 0x14962998524892b 0x4740aa46ad89d6 0x116c12b86008d5f 0x14b42b28579075a) (w 0x147429084a10932 0xdb4224831d0666 0x1ac611e86a684af 0xdbe1b7808d0651)) (q (w 0xf2a359c44908b5 0x99a35ac11d07de 0x9cc2f046b7848e 0x182419782270d73) (w 0x138c25084d70a22 0x1aee21e808b03d6 0x137c30482270b79 0x1aec1948519093a)))))) (q (q (q (q (q (w 0xcec22382090b76 0xdb41ed8127052a 0xdc0d38147046a 0x8d435346bb8116) (w 0x16ec28884a109c6 0x111c15881668d7b 0x178c30282090386 0x18240f18227022a)) (q (w 0x7ac27184a109ae 0xca421e831d0bb2 0xbd41b6829f0d7a 0x51c35d808b046a) (w 0xf6c01b8127034e 0x1aee2ca83dd08e2 0x159425084e30d4d 0xf7435d846e8d7b))) (q (q (w 0x1afe24483ac8d77 0x10a20f8c1f108e1 0xeb20c3c42f030e 0x61c0b946c18c62) (w 0x9441ad82af0d87 0x111c23784710676 0xe9435d814303e2 0x11ba35dc3dd07b6)) (q (w 0x102219dc4470676 0x51a0c3c429030e 0x1162362c1a302ba 0x3ec113825d0c56) (w 0x100c0a381ff0bc6 0x10bc21481b102ba 0x3ec113869882bb 0x11240ae462b83a2)))) (q (q (q (w 0x7ba0aec2ed0d3a 0x74419c869d8d5a 0x14cc28146c78142 0x12ce24f84b28a07) (w 0x175a364c5710192 0xc7413985d9052a 0xc9a365c329065e 0x191c2b546cd84e6)) (q (w 0xca2368c32f0d9f 0x15ac28c845b086a 0x136c26f8499093a 0x17a411386090da7) (w 0x15bc33686ca8dab 0xdb4113862b08b6 0x5aa315c4490116 0x122c24684c98992))) (q (q (w 0x90c04e86d78002 0x4c36586bd03de 0x7840f1822b0442 0xcbc194843d0642) (w 0x126427184db0a2a 0x22c2b2856b0942 0xa5432a85e08027 0xf741ed82730b82)) (q (w 0xca418e832f0806 0x235ec36d0116 0x1b5a245c48d0916 0x90c04c809d0246) (w 0x7ac0f781e3091b 0x128424e84e309be 0x74435e85110a32 0x884115862b0116))))) (q (q (q (q (w 0x4fc009845708b6 0x1af6224836d024e 0x100c35e86550ba9 0x1124315801308ae) (w 0xdb41ee83db024e 0x12840ce4013827e 0x9b40388166833b 0x102418d818f0316)) (q (w 0x10ac15782ed05b2 0x111c0e683a5085e 0x1b541ed83dd0412 0x4fc04580130bbe) (w 0x4740f3401386da 0xdb411386d300e3 0x126428a83288c57 0x116c0f0856b087a))) (q (q (w 0x11c2c846558da6 0x10ac0d881cf02a6 0x12fc2b584570806 0x144c28a84970932) (w 0x195421e81d90652 0x9cc2f841538116 0xc742fa829503b3 0x127428c832f0652)) (q (w 0x54c08e81e309be 0x4740f141538116 0x146424e84df0d7b 0x54c21a84370652) (w 0x49c2e9862b0bd2 0x4c1b683dd07b6 0x54e2ca808b0d76 0xabc0a381ff088d)))) (q (q (q (w 0xdc21584290346 0x100c35185e30c57 0x126428e856b08ae 0xca428885150942) (w 0x11241b68281087a 0xca431486a28d97 0x100c31546d5863a 0x136c24c856b08ae)) (q (w 0x1b2c2f1811d03c6 0x1b541ee83db052a 0x112432a82270502 0x57422344db86da) (w 0xdc1d2835b053e 0xdb436a83dd07b6 0x22c0a984db0502 0x5762ca86bb0026))) (q (q (w 0x55c315c69b0a25 0x1a6e13983ef065e 0x9a422b80ef0d91 0x50c215820f0806) (w 0x51a0a1c1a70346 0x9b413481ff034e 0x17842d781cf020a 0x1b26023804d0b16)) (q (w 0x51a34dc69b0bc1 0x9920a1c14303fe 0x16ba365c1a70346 0x3bc082866904e6) (w 0x9b417e82d90636 0x1b661d2842f0856 0x1b6436dc1c902e5 0x1b2c0a381f7048e))))))) (q (q (q (q (q (q (w 0x1a6c0a18447067e 0xf6c01b81270d92 0x8b4113821d07ba 0x136c1b684490caa) (w 0x1aec009808b02a6 0x4740ae829b0b2a 0x165435d80130b72 0x10bc16c84088027)) (q (w 0x89c32a41438856 0x133c2a841538116 0xb6613985d682bb 0x13b2261c49f0985) (w 0x54c2ca44db893e 0x172a276c36d0892 0x14f424085e10d6a 0x22c19785170936))) (q (q (w 0x4fc14a84390937 0x22c1e181e28d37 0x137c22b849b0876 0x146424c849d0ad6) (w 0x112434d83270a2a 0x1ae224cc13f052a 0xdb414a84990902 0x126e24085d48933)) (q (w 0x138228ac08b0ca5 0x123428a449f893e 0x138c26f81eb03de 0x144428c84a1093a) (w 0x88424086b9065e 0x126c0e886550456 0xdb422481270116 0x165427682950932)))) (q (q (q (w 0x12042de448d8026 0x126e36981e08933 0x89c045849d886e 0x11d42f4415382a6) (w 0x54c24684a18902 0x1236009836d0b2a 0xb02271c43b03d5 0x10d422d44ed8a12)) (q (w 0x125c2898567064e 0x13642b484aa892f 0x142602c84fe89b3 0x1a4a289c059097d) (w 0x22c0f145678c72 0x14062a985008ca7 0x161602680490b09 0x12aa349c43708cd))) (q (q (w 0x182c26b469b8c7a 0x13062a984c08d77 0x1a7419b46c9895e 0x1b4e12684708d97) (w 0x22c36a81530941 0x95e1c482568943 0x30a36cc49f0ca5 0x128236ec3290d36)) (q (w 0x16542e0836d0502 0x12b2009c013091a 0x1a8a246c4f70abe 0x1b72250c3890d82) (w 0xc7435144ad863a 0x178c0ff85d889ef 0x1b0626c81e28d47 0x31a36fc1d103dd))))) (q (q (q (q (w 0x7da246c25d091a 0xfbc0ab46e18886 0x10dc22d46e3823a 0x1b9e2ba84bc8dcb) (w 0x126a374c16d0285 0x34a24dc22d011a 0x171a375c07f01de 0xdb424c82270d22)) (q (w 0x1bb62dd812703a2 0x2cc2e082570931 0x1afc37586548ddf 0xdb42248499044e) (w 0xe241a285c08dd7 0x171c37786eb0702 0xa0422184410dda 0x57420844438026))) (q (q (w 0x884172819f02bb 0xea4231860102fe 0x14b42bc845708b6 0x14842ba855f0aca) (w 0xdb422484f70a3a 0x14762e084f78712 0x110a290c1b704b9 0xbb40c3444388ea)) (q (w 0xd4c1ac829f0586 0x51c1068579888e 0x4c1ee83db006e 0x8142bc46eb8886) (w 0x4c1ee83db006e 0x68c0a140138886 0x110c00986eb02da 0x11c2009c3db07ba)))) (q (q (q (w 0x110e01b8147034e 0x50a2bcc63903c1 0x824238825302de 0xf6c3628443027a) (w 0xf740f8803707ba 0x69c12886c283e3 0x94436385da84a3 0xabc1aa86250be6)) (q (w 0xe0417a829f054a 0x111c19d847108de 0xdc140812703e2 0x171c00983dd07b6) (w 0x4c23f85f883e3 0x1b3c193425183e2 0x126a129c27308be 0x11d412842af86ee))) (q (q (w 0xddc32a41f183e2 0x10ec1e44251845a 0x157c270853b03c6 0xcee2b8856b09f6) (w 0xddc30d86cf08b5 0x11aa1edc22d011a 0xca2219c3d30866 0x92c0b9444386ee)) (q (w 0xc05d449b848e 0x1a9415644e1800a 0x1a1e343853a8d4b 0x5ca361c3970685) (w 0x9ac1338185045e 0x1bb61c983428dd7 0xca205ac0b50011 0x162a377c6030c52)))))) (q (q (q (q (q (w 0x5ca378c04d008e 0x9b2117c22f0462 0xdc0fc46f38212 0x142415546f5806a) (w 0x1bde18a82be8a13 0x111a37cc3550ca1 0x69c0a446fb87e2 0x1bfe01780d68dfb)) (q (w 0x7e40fb86f50df9 0xcda37ec0b3068e 0xc74143861b0c52 0x1c0e23f84468e03) (w 0x23411683770cd5 0x9b4125822e8cd7 0x8bc35b470584d6 0x1c140e481c102e6))) (q (q (w 0x1c1e367845c8d6f 0x1c2613c8405065a 0x15ca29dc55f0a75 0x154c2a3455f8c4e) (w 0x15ce18583ba8a8f 0x189e18583970775 0x1c2e188837b0779 0x1c361c98379076d)) (q (w 0x18022a1c6e70a85 0x7d2373c381046a 0xf66126847107b2 0xf361e6868708b9) (w 0x19ae28b84dd0cd5 0x34a343c5530a79 0x1bea00ac0d7002a 0x1c461ab870f88fe)))) (q (q (q (w 0x9b4123824b0db5 0x137c0f2424b84ce 0x146435a85330876 0x2342a983270a7a) (w 0x474139866b06ee 0x14f612381728a33 0xf9236dc24d03e9 0x124c00047138062)) (q (w 0x1c5602582ac8927 0x1c5e10e823504cd 0x116a0a2c14503f1 0x6a40fa471986ee) (w 0x1c761df83d48e37 0xf5a27cc4fb09f1 0x110a27dc287077e 0x5c4119471f811a))) (q (q (w 0xc74377417182da 0x1a3e34786008467 0x13ea377c47f0df1 0xd3c32d44fb87d2) (w 0x1a060e286808cb7 0x1c22128c08d04a1 0x124400046f986ea 0x121e24380008923)) (q (w 0x5aa000c48f0001 0x131c0b5448f898a 0x5ae265816a898b 0x85a0d0c4d10341) (w 0x141c160421789de 0x132e28582c0898f 0x10fa160c50d0581 0x156c21f44d18aae))))) (q (q (q (q (w 0x10fe2ac843e89df 0x134210bc575042d 0x154c0d044d18ad2 0x12c629984b08343) (w 0x121a247c561091d 0x158c26244878ac6 0x131e2b184c6898b 0x227ec55d09f9)) (q (w 0x153c0b540018a9e 0x1246295849082d7 0x1462265c52b0995 0x19740ef4507845a) (w 0x142e32f8059023a 0x7b2286c13f07c9 0x49228cc57d09b6 0x195a295c1630306))) (q (q (w 0xf241e5817b05a2 0xc8c144848a8a67 0xed22a7c3350672 0x9aa2a9c39b0616) (w 0x71c29e4557849e 0x14f61368267037e 0x1566190831f0d41 0x3242adc69b065d)) (q (w 0x18f433c81e08abb 0x127432a45618cbe 0x4ac09886d6893b 0x71c0df81728257) (w 0x71e04c848a837f 0x129a2b1c12f0e39 0x18cc1d640018002 0xda61b48326894f)))) (q (q (q (w 0x15a62dd824d0b8d 0x18f430e86070651 0x15d61d6852f0a5a 0x7ba1cfc291073d) (w 0x4142c14655825a 0x71e04e81c68cbb 0xdb41d8467983de 0x9140b584f08763)) (q (w 0x2dc05a416b8422 0x64c0ca8464848b 0x6ec24784d289e3 0xa4614882c88377) (w 0x7aa247c43b07ad 0x9c1eb44d38326 0x6540c8871c8e13 0x1c2601287088e43))) (q (q (w 0xf1a391c415085d 0x9341324725877e 0x1ca618182ac8e4f 0x56a007c00f02ad) (w 0x5ca364c0c90d92 0x143c182472b8382 0x1cbe0e785868e5b 0x16422a6c54d0821)) (q (w 0x100c2184731839e 0x6d4266473388ae 0x187423341b58366 0x2dc1a3473589e6) (w 0x1cd412d40b7852e 0x1cd618f8326852f 0x11ca0dac4910369 0x11c239bc47d0c0a)))))))) (q (q (q (q (q (q (q (w 0x1ce623e81c90c0a 0x4bc1e5851302ad 0xba41eb4513877e 0x4bc1df83eb0ac6) (w 0x1cf618782c88e77 0xf32253c4a70c01 0x46608c8229080e 0x152239fc4490d7d)) (q (w 0xe14276454989b6 0xc7c1b443858716 0x6760ce84bc86d3 0x1caa3a0c36d0759) (w 0x73c136472b8392 0x13cc30681ec8e87 0xb5c13f82ba8e8b 0xf7c0d4814685af))) (q (q (w 0x6415b474787ca 0x9fc15b4019857a 0xeb431f83288e93 0x1d2e30e84648c7f) (w 0x18ce1d6863308c5 0x11c23a6c44908c5 0x108c39c474f883a 0x1ca602487288847)) (q (w 0x12440e3813503dd 0xf4a3a8c4cd0992 0x104a171c2e505c6 0xe741a142e58a96) (w 0xf7c0f883e08827 0x89c22c41f188c2 0xbd41a0829e8a97 0x12042234341806a)))) (q (q (q (w 0xeea3aac3fb0ea7 0xbd41514757860e 0xcb6336832c8547 0xa8239cc4150e71) (w 0xc4416447598062 0x1c4e01787128eb7 0x1d7608a849f03c9 0x1d7e0fc802f01a9)) (q (w 0x18c61d686310669 0x1afa3b0c0b30689 0x18f438f822d086a 0x1afe1b683ad0a5e) (w 0xa823b1c0b3068d 0x1d961a3834505ea 0xb6069802d01b1 0x1d9e1ef801307c1))) (q (q (w 0x1da62fe86290d99 0x52238dc1ad0e35 0xcf40fb476b8066 0xeb219ec24d08e6) (w 0xd6c22346ab8d56 0x1dbe23c84728edb 0xcba3b8c3150861 0xc541dd477384e6)) (q (w 0xca23bbc3490eeb 0xcda1afc35d06be 0x7440f047798142 0x1df624183b68ef7) (w 0x1df22adc55b0185 0x15c049477d821e 0x24e07d80c280af 0x1df23bfc47f0769))))) (q (q (q (q (w 0x19840f0477d86ae 0xc541a483b48f03 0x1e1604681e08f07 0x15023a4c0190e91) (w 0x3ac0614787893e 0xd1417a834681d7 0xd5c08780d28f13 0x3ac19b478b8416)) (q (w 0x155426b81e081d7 0x1d163a2825a8f1b 0x111a3c7c4490c95 0x1e461ab820b0906) (w 0xd123c9c1d109a1 0x18223cac343006a 0xd3c1a34797844e 0x1c4c16b47998066))) (q (q (w 0x1e6e00183f50532 0x1e3a0f8c41503e1 0xe641da479d8712 0x1e8602e82bc8f3f) (w 0x7b23d1c3fd088d 0x1e641f247a5847a 0x1e661fa82950e8e 0x58a1d7c3af08d1)) (q (w 0x2bc3af47a7827e 0x76e0ed84d08ebf 0x1d8a268c13f03f1 0x22c30b47638062) (w 0x1ea610d81ee8c2f 0x1a6434883a70d11 0xaaa1d3c23d0892 0x1eae27d828702a2)))) (q (q (q (w 0x1eb6169835d0581 0x1ebe12082430cad 0x18ce1b684490c65 0x124a3d8c0fb0b29) (w 0x125a3d9c083011e 0xc34164449786da 0x8b43454307860e 0x8ac22d430d8892)) (q (w 0x1ed613983ca8d17 0xcd21ecc3d90291 0x11c06446498c92 0x1a7634e83348f6f) (w 0x1ee6224838908c5 0x3223ddc36d0c35 0x93433e40f181e2 0xf8417b829e8cfb))) (q (q (w 0xbbe17783bc8f7b 0xef20f8c3f103e1 0x116a346c7710d1a 0x12723dfc4490ae2) (w 0xbc420f47c186da 0x1ada178c42b0862 0x11ec2a947c383fa 0x1d9600387648aa7)) (q (w 0x18a289c3eb0a25 0x158a030c0610006 0xefc354406387d6 0x1bc434f859c8ac7) (w 0x1e438486d68d3f 0x78c0ef81930422 0x127c35381ef02aa 0x4bc0e884db0986)))))) (q (q (q (q (q (w 0x5540bc81de8d53 0x744261849f0d52 0x6740aa4179825e 0x4bc1f58721033e) (w 0x1e4248406380c6 0xf2c0f780110e12 0x197c02c860d03c6 0xefc0e884bf097a)) (q (w 0x4609783eb023a 0x127c0bc800b03c5 0xc84277417983a2 0x14cc00684910896) (w 0x8c0bc85410796 0x1334008815702aa 0x4bc1f583d70e76 0x4740e88063077e))) (q (q (w 0x11342ac84ee8023 0xf240bd801105a2 0x1cec0bc85410796 0xf5c0ab802302aa) (w 0x18e1df812f07d6 0x844121817f02b9 0x115c22d8283050e 0x15bc199860108c6)) (q (w 0x1444336860b0c3a 0x67618e8273064e 0xc9a141c12303c5 0xb4618e82730d4a) (w 0xf2a225c66103cd 0x19cc28086870f56 0xc7436685110a2e 0x182c3d44533877e)))) (q (q (q (w 0x26c19b45598c1a 0x1e1c1e5409b8646 0x1b3c221432383c6 0x1a9621b843d08b6) (w 0x846108821303d5 0x6540c984e307a9 0xefc14383d2832b 0xf4e05080c48427)) (q (w 0x1e00380030129 0xe4204ac28b0d41 0xcda1c8c4c70a52 0x15240f743d5850e) (w 0xe242e344e389f6 0x3d42d345298b82 0x89c1d340f58b06 0xbbc1db43a783a2))) (q (q (w 0xc441bd83b885df 0x7ac01280a88d43 0xa5437640a983da 0x113c1c684628d53) (w 0x1c2617e84308de3 0x12ee24884bb026d 0x1bca390c11d0b9d 0x5c0b046f3845e)) (q (w 0xd341de401782ca 0x14241e3473b821e 0x6fc0348072878f 0xa741f2406980aa) (w 0xe0c27640738282 0x8943c24141870e 0x74405081ec837f 0x13b427e828e844b))))) (q (q (q (q (w 0xa7605981f8851f 0x67622483890339 0x1ee06b807b01b1 0x31227ec12f0d4d) (w 0x11e423845098116 0x9040bf80108f0b 0x197c0e884fd03be 0xf2425e86730c1a)) (q (w 0xefc08e84bf00b2 0x1dac0fb417f87d6 0x5fc0aa44bd83ea 0x1e1e05083388ed7) (w 0x1ea60f7843d0ef1 0x10a2019c0330dfd 0x2cc06b46ff8632 0xd2c1aa829e8f57))) (q (q (w 0x190632082588f8b 0xfac097811d0ed5 0x74c0ea812a8ed7 0x1f1e1b681528257) (w 0x7aa3e4c2730ac5 0x7ae26d8673091e 0x3461a3875901a1 0x14ca247c0370541)) (q (w 0x150c38e453387da 0x1294112471d8d5e 0x1f2e09386b0894b 0x14623e6c31d064d) (w 0x1e3c076c0ed0436 0x1b3210dc23d0142 0x4740ef45198d9e 0x1f46139832a8f9f)))) (q (q (q (w 0x77a3c3c3890f0d 0x9cc2b047d383a6 0xdac39a45618116 0x9ec1e5473584e6) (w 0xe3c276411f823e 0x1324096848a8fab 0x8c01087a88faf 0x131425c47a98142)) (q (w 0x8e426647d9826e 0xc642164239847e 0x1f6e052848a885b 0x53e12c814f0d4d) (w 0x55a000c0010151 0x2a608e83bf02f2 0x1b340bcc2730c75 0x1f76047848a8c77))) (q (q (w 0xf601e809f0189 0x4e23efc40708b1 0x4e60ab815b0322 0xde40c8c37b0591) (w 0x1f8e01481568fc3 0x11923f2c1090b85 0xe3416047e7847a 0x8a611487de871b)) (q (w 0x1f7e1f98315056d 0x7f60fe824d03ed 0x4e2007c00b001d 0x113c16041398972) (w 0xdd41b584ec889f 0x1f4e11087d28fd3 0x1f0a03cc079014d 0x16942db85df0202))))))) (q (q (q (q (q (q (w 0x1f0e01187e2814f 0xcdc012801f02ad 0xe40ac47c38f86 0x1fae12684728fc7) (w 0x1fb614480410555 0x16ca3f7c1b70afd 0xe423f8c101021e 0x1b323f9c2e70f5e)) (q (w 0x18a41ea47f58c7a 0x1f963f285a68c53 0x99c13681c30c09 0x1fe6027814a8fef) (w 0x117a3fdc3bf0791 0x10dc0ef445f844e 0x87c11184cc8ffb 0x88e04585a0843f))) (q (q (w 0xf2a3fec7fd08b5 0x2342c943cb877e 0x19c42d347ff8116 0xee01d80c68ce3) (w 0x16b2400c1090b79 0x11ba401c10f0206 0x15a40fb446f85ee 0x4da402c0970b7a)) (q (w 0x100c1e34807832e 0x10460cf84109013 0x1ada0bec17d03bd 0x13c412c480b890a) (w 0x20c04786d684b3 0x5c092816089e3 0x203e184841e901b 0x1c1a405c1091015)))) (q (q (q (w 0x1c1e38f8377045a 0x1ef61fb87bd07c9 0xb22408c3550801 0xc641de437986f2) (w 0xc7431486cc9027 0x146628c845a8c53 0xd5c381c3fd0e05 0x6761b6819c902b)) (q (w 0x49240bc36d0db9 0x5940c187bd0006 0x14ac0b2416382c6 0x151c2bd84328a57) (w 0x103419985230a4a 0x8ca219c28b071e 0x10740a1452380fe 0x96240cc22f0462))) (q (q (w 0x18e4112423f847e 0xf8a12cc23d0c12 0x4fc3de46398816 0xc1607e83049037) (w 0x6fa3b4c31d0ed1 0x65c0b541bf8cc2 0x6fc38f466183de 0x187c3ce41bf83a2)) (q (w 0x19b438f461f8d66 0x83440a479d89be 0x1dd61aa8774902b 0x111a40ec54509f5) (w 0x1c4c0b1481f87ee 0xfdc101813f1036 0x20863e385c282c7 0x164a411c22f0fed))))) (q (q (q (q (w 0x7c42ef482586ee 0x404117826c904f 0x1c2620187089053 0x9aa411c1011045) (w 0x208e411824f037a 0x10c438d830b083d 0xac40b2471b8856 0x9b20b2c13f0a1a)) (q (w 0x20442eb482b81de 0x404411482d8bb6 0x25614680949047 0xa9a31cc2810c71) (w 0xa34365482f85fa 0x7443d24135826a 0x20c602d81668f4b 0xeea419c20309a1))) (q (q (w 0x20542e1483586ae 0x19461ac8650906f 0x9ec41cc67300c5 0x5fc0f1832309ae) (w 0x20ee0e8811d077e 0xdba09ac0a50269 0x82c2ca483d8cda 0x1c561818714907f)) (q (w 0x150429b84c31071 0x7441df811d0792 0x20e607c87b68793 0xf8a420c43b0ccd) (w 0xd542eb4843882e 0x8242dc48458bb6 0x294096869c908f 0x151c08f80629093)))) (q (q (q (w 0x139427480590982 0x47e0e8811d077e 0x16ea425c7710b85 0x15a4132484d8142) (w 0x7ec09d880c909f 0x210e1498842901b 0x13f20d1c1a30855 0x214e1f58851823e)) (q (w 0x1a1c3fdc3eb0ff5 0x68e0d481a290ab 0xef231cc1270c71 0xfac41d46718ce2) (w 0x87e248821e9077 0x1f0e25f851f0f85 0x215e1ab81030779 0x77a10fc0a3043d))) (q (q (w 0xd243544859822e 0x210e1f988428d53 0x1dd22b1c3eb0ac5 0xfbc3e4477588fe) (w 0x19f623e867c8f93 0x1a92411c2071045 0xfe40b246a586ee 0x656099819482cb)) (q (w 0x201238ec3eb0e39 0xfac1e4480583d2 0x18e08e80628793 0x84a40cc47d1031) (w 0x7ec33e421387d2 0x14ce13985328cfb 0x47a034c10b00d1 0x1184402411f87d6)))))) (q (q (q (q (q (w 0xf4e02683d2900b 0x18a42ac85509b9 0xf5a42dc6730982 0x7ac2884095812a) (w 0x15241eb41eb8a36 0x18fe18e863e87af 0x16aa42ec0f30185 0x2342da485f811a)) (q (w 0x218e081800690c3 0x1c1232bc1b30cad 0xd42864865820a 0x492286c3f71036) (w 0x206e0b080170316 0xf8a0d2c1a502e5 0x74c0f043e3853e 0x156431c864883a7))) (q (q (w 0x284305861d0f0e 0x74435e45598712 0x16b231cc4ab0cbe 0x6dc0ad47879002) (w 0x153c174854c82b7 0x4e20dbc3390c92 0x67c3034139890e 0x18740db8649066a)) (q (w 0x4a435341b78c16 0x29432a42e98486 0xce632087ce814b 0x1dea2a6c1d10f9d) (w 0x1af2303c0c309b2 0x1504261849f001e 0xfac08e83c90ff6 0x1b8a007c12f03a2)))) (q (q (q (w 0xf5a1e4c4fb0a86 0xf5e36581ef0872 0x13ea2a1c63907a5 0x2843034639825e) (w 0xfe61fc87a08c0f 0xf4a2bcc5790449 0x6c43f146418d82 0x195609581568c93)) (q (w 0x2a2360c1fb0e4d 0x56a054c4c3025e 0x1044231415b8096 0x1c9e077826a8823) (w 0xb92051c0a30fb5 0x84c27d84c70336 0x84e05087a48337 0x11c2172c2cb0581))) (q (q (w 0x11c6126847d082a 0xd1a263c22f04c9 0x10f433347a186a6 0x4741f782730646) (w 0x1f8e04580c28fb7 0x1d4a400c3f507bd 0x734263475383fe 0x4a43eb413b8276)) (q (w 0x1f5e24587e8898f 0xa7a032c2d500c9 0x7e420b833f0dea 0x19e216ac3e107ca) (w 0x7440408089098e 0xf7c01b8146867f 0x18dc22e414787c2 0x8b4046837703c2))))) (q (q (q (q (w 0xc7433687d088bb 0x2343c0871e8cf3 0x46c13a86628f03 0x9d63ca82a08237) (w 0x1732392c2730e49 0x1d5a433c5850d3e 0x1d6a1a4c349072e 0xc4439d42ef85de)) (q (w 0x1d5e11588588e77 0x1ada42cc01303f1 0x21a610281010902 0x5243af88630065) (w 0x20540fb81f9034e 0x1baa019c20506ae 0x3dc29046eb8212 0x80c1fb87a68a43))) (q (q (w 0x1c0e1a587028ebf 0x12b22bcc1d10af1 0xff433744ad86ee 0x1f6c21c87d08cdf) (w 0x218e23a86508f4f 0x152627e85490c71 0xb8c142c285054d 0x20c047800085c7)) (q (w 0x20c3ee400183a2 0x82c24087a28c73 0xbb617682a08f47 0x1e9a3eec4810ca1) (w 0x216c26e47a78116 0x204242dc1d109ae 0x1de2408c4830412 0x3dc3db46bb8d76)))) (q (q (q (w 0x744113874481ef 0x1b8c31587a68e8b 0x134284462b809a 0x1b8e1c987948a13) (w 0x121a3dbc435066d 0x1aec304486b8102 0xa4c3a446bb863a 0x184c3fe486d87ea)) (q (w 0x184c37287ce8ffb 0x197c3fe46e58cbe 0x1e0611687808ffb 0x18f402c8179064d) (w 0x60c0c582f082f3 0x4bc36f418382da 0x19060e88640864f 0x28430a84d9018d))) (q (q (w 0x4bc14383d68dbf 0x21be0c1812487af 0xbe61ef82f90685 0xc8a361c29b0d85) (w 0x8b40f34871877e 0x8842634873810a 0xa3e173828e898f 0x135404f803b0371)) (q (w 0x64c26684c50922 0x21c201dc25d04b6 0xc2c3bf409f823a 0x158c09786768327) (w 0x216a0dcc3eb077e 0x7443e781b904ee 0x10dc21e87068373 0x9de23d872284b7))))))))) (q (q (q (q (q (q (q (q (w 0x1aa173c3890e7d 0x6b40b941af835e 0x124621e86cc886f 0xeda082c1050e85) (w 0x207a1bcc6a106f2 0x63c21b44cd8412 0x10de10c8431085e 0x70621481c1083d)) (q (w 0x1ed2214c74b0a21 0x8ca26ac687022a 0xdb431f45638712 0xdb424483a88c7f) (w 0x4042ab88288913 0x155e1a784008203 0x1bea0e0c1c10861 0x10640a146778902))) (q (q (w 0x106611782310287 0xe2405080ed0c01 0xf8401b86c481db 0xfd4223403787be) (w 0x1a6c30d46c586aa 0x9d420943d387a6 0x6be17d81ae8827 0xbee021803f0915)) (q (w 0x119a1a8c3510ec1 0xbfc1d444118822 0x1214216438b8716 0x73c03b442d839e) (w 0x6ac03544678216 0x234055836e80d7 0x14bc31e8535093e 0x8e416984ca8157)))) (q (q (q (w 0x119422c845b071e 0x18742b886f10e9a 0x6ae22484d7093e 0x69211cc08910d5) (w 0x1d620c2c219030a 0x6963c483470566 0x14aa159c8670189 0xd4c3de8003009e)) (q (w 0xc8a265c3f706b2 0x234352452b8872 0xc743c04535855e 0x3c604280f08d37) (w 0x1a960f6880703dd 0x1806300819f0e99 0x192195c44b0655 0x5bc03440658302))) (q (q (w 0x5be104866e80d3 0x1faa0c0c0b30f41 0xa6c17c444b88f2 0x6160c284368537) (w 0x18a17cc22d0a69 0x5b4406406383a2 0x14d6161886c886f 0x27a0bcc27302f1)) (q (w 0x7ec09d409f87d6 0xf5e1f683d68277 0x342159c0bd0565 0xfac05440d18f12) (w 0x46e047811a8153 0x582043c0870959 0x1e02256c1cd03f6 0x1ce413b425b84b6))))) (q (q (q (q (w 0x19be42686dc84ef 0x113c2a8838d0821 0x104623f8812871b 0x18820aac4d302a9) (w 0x1c44019444f845a 0x2c1914033840a 0x18540ab885b001a 0xefc0e8812f02fe)) (q (w 0x7fc35b44d3823a 0x8943f983348aa3 0x284306860b0ef2 0x1de414783348c43) (w 0xe5c0c9428f8142 0x72e0e58830866b 0x7440f6871703c1 0xaf60af82bc83c3))) (q (q (w 0x197c26086550ca5 0xe5e06084ab095e 0x12be18e863507a9 0x1f4213ac2750685) (w 0x10e41964635863a 0xadc16d8748865b 0x1af40448062856f 0x151c26084e50cbe)) (q (w 0x10ec36c42db89d2 0x4743d387db0a36 0x19ec37b443b8116 0x13a642086628983) (w 0x53e26d84f9029d 0xb522a3c12f0e39 0x21ba32ac13f02ca 0x73436d84ad002e)))) (q (q (q (w 0x734103826a895b 0x3140a88514840f 0x1a7429384b3093e 0xc74050808b0c06) (w 0x9ec42d415183a2 0x105620a87668d6f 0x1b6604681d1013d 0x195a300c3890c01)) (q (w 0xe2410d46578e6a 0xb0c163837c8437 0x1b6e1b687cc86fb 0xdc41d482cd08ad) (w 0xbe017814a859b 0xdc62fa8529094d 0x4a426d84c302a9 0x5561cd85728253))) (q (q (w 0x9da1cdc08d0ef5 0x1dea13bc31507e6 0x1852253c5d9093e 0x44a0a7c49f029e) (w 0x17661328573845e 0x185610587dd0b7d 0x2bc36981a907b1 0x82c0fe81f5088e)) (q (w 0x1d1a057c24d08f2 0x1e6c362829503fe 0xd54241881107ea 0x1af435b809e83eb) (w 0x8242ab409f83a2 0xf6602381ba83fb 0xca20f0c0a103c1 0x69c24a455786da)))))) (q (q (q (q (q (w 0x61415a868502de 0x1004135826d0432 0xfec2408209039a 0x171c224868e892b) (w 0x6b4294842b0806 0x86411a860502e6 0x3d41d74685843a 0xebe11a84610a52)) (q (w 0x8d442686110ad1 0x14a412686118b82 0x2ac1d5468f81ea 0x15a2055c5b106da) (w 0x2ac11a808b0af2 0x102c1d780f50d1e 0x1a14118818f0856 0x8740c282fd062e))) (q (q (w 0x12041fd826b04da 0x180a055c755069e 0x16ec11284eb0a4a 0x9242e0884d0a52) (w 0x1f0207ac235048e 0x99c10e82318116 0x1204055872b01ea 0x1982055c755069e)) (q (w 0x284112822b0ac6 0x136c1b681d10ef6 0x22c3dd851b093e 0x8bc2b4826881eb) (w 0x1ee42d585df083a 0x10bc201840b04b6 0x161c39783170862 0x187407a85c91072)))) (q (q (q (w 0x1eec28d85110966 0x8be0458255063a 0x12542e7808b0d79 0xc5c399424783a2) (w 0x1634124c435039e 0x19b42b888390652 0x91c26f849f0962 0xdb411785cf0d46)) (q (w 0x12541fd848104aa 0x8be055808b03fe 0x5ec174821107b1 0x5fc16d84d302ae) (w 0x4741f5800f0ed6 0x9540bdc12f03a2 0x91e19d84568423 0x10ac21881ad101d))) (q (q (w 0x11c36441ad84be 0x6c4397826781f2 0x91c20181ad04d2 0xdb4224849d043a) (w 0x844045811d07d6 0x22c04f41ad88c2 0x22c13342118bbe 0x4741f585470e5e)) (q (w 0x1cf421842478362 0x1e141ce840b048e 0xfec240839f08e6 0xb6c27e4247869e) (w 0x9ec1cb426783a2 0x22c07c80470aba 0x4741f582670b0e 0x1cdc1b2817506ce))))) (q (q (q (q (w 0x25c05c82c900fa 0xc5c1878795068a 0x97c215843108da 0xe7c0ff8247046a) (w 0x1f61a783fb0902 0x22c329843d0aad 0x150429f849f0cda 0x100c07cc11d0ff6)) (q (w 0x1e640d6821100fa 0x2ac0ff83fb0902 0x9242c7407d892a 0x19b42b888390aae) (w 0x1af426f849f0962 0x177404581d106da 0xfec240879900fa 0x16e424a80ab03fe))) (q (q (w 0x16fc30a8495045e 0x113c26c80f080fb 0x1d5c31b868a8157 0x185403e859481e3) (w 0x114c09484ee80fb 0x23c42d87cf02d6 0x3c04f8851080e 0xc7408e83bf07d6)) (q (w 0x5c425e412983a2 0x92c0b5c471049a 0x5d624081ff0aa2 0x19ec15180310ded) (w 0x5442fa4031862a 0xe0401881f10ba6 0xc541de82b70eea 0x8442fd41ad87f6)))) (q (q (q (w 0x6b414a83990ba6 0xc543ba83bd056e 0x17da0d6c3fb03d2 0x17440f8808b013e) (w 0x125424081ad0bf2 0x6b41aa85c2835b 0x185403e85950b7e 0x92c33e816a835b)) (q (w 0x17c42eb81ff0aa2 0x12540ba416b8902 0xe6401882b682eb 0xc543ba8277077a) (w 0x12040ba85db108a 0x7fc377403187f6 0x5ac01885f90bbe 0x21ca018c07d035a))) (q (q (w 0x154418e85b30f3a 0xd3c2e8811d0be6 0x12040ff87530dde 0x16542dd849507f6) (w 0x8ca0b5c07d0c2a 0xef41b383810116 0x1dd41aa8481062a 0xa420bac5c10142)) (q (w 0x7d415b81c105be 0xef41b181750692 0x12041aa83150eea 0x5ac2e183fb08c2) (w 0xc430a807d0b2a 0xc7433740318b7e 0x1f6077808b06da 0xc7436e83770fc9))))))) (q (q (q (q (q (q (w 0x1f442680ef0116 0x21ca03ec5c10062 0x1dc42d5840310aa 0xec20b5c11d0212) (w 0xc5c2c388390a62 0x3e4201843105fa 0x1774045816b0bb6 0x98c1fd848101de)) (q (w 0x84207cc34f0eaa 0x3c0bd8403048e 0xd3c3aa826104aa 0x212a0b5c7990b8a) (w 0xfec240800f0806 0x1d54131816b0b8a 0x1e6407c834f0f32 0x16e401885bf00fa))) (q (q (w 0x14bc294874080fb 0x1eec40b863d100a 0x170c18e81ff04aa 0x190a07cc08b01de) (w 0x1f8c40b84ab087a 0x14a42ba416b8116 0x7dc11a824d0bea 0x17cc1b6816b012e)) (q (w 0x3bc04580f90e42 0x1d4c377834f03fe 0x16fc1fd807d03fe 0x2134043407d8062) (w 0x129a043c0ef0be6 0xc341b9857105ce 0x3bc042822d010e 0x95407a87e4810f)))) (q (q (q (w 0xe24045863e81f3 0x21c2e080f9105a 0x18fa043c20901de 0x22c3f280f98712) (w 0x8d41b8416b81de 0x17cc2d8836d0276 0x7f440880ef02d6 0x8241fd84ad08c2)) (q (w 0x203c215413b8902 0x1a04204416b8862 0x5d618782b50842 0x10240c181cb0225) (w 0x5d4217841f0586 0x204409d80df02d6 0x118424082090802 0x5941fd81cd086e))) (q (q (w 0x7f40e68811010e 0x21e24082090802 0xc029812502dd 0xc430a80868227) (w 0x213a043c5bf00fa 0x107c1618409031e 0x19540b58175085e 0x12cc30b85df086e)) (q (w 0x17e404587bb0a36 0x10040e688110bea 0x12040fe820907f6 0x52c2b986c08277) (w 0x14e408805b00a6 0x44c15182dd0571 0x5bc0c587370812 0x206c21781a900a6))))) (q (q (q (q (w 0x7f41fd81cd02ea 0x8240f884810802 0xc5c30285d880a7 0x1b04308826480b7) (w 0x10740b7805b0312 0x14c218842b056a 0x7f420080870276 0x1f44088209039a)) (q (w 0x3bc30a85bf07f6 0x1b5a018c4810062 0x8ac110819f004e 0x18c4041808f0d56) (w 0x128422482e70c66 0xdb418e838901f2 0x18540188594804f 0x4cc0ca81a08063))) (q (q (w 0x14e1218199081e 0x16e1f982950031 0x1f61dd83630779 0x16e2043c3930f05) (w 0x7cc1a340f9823a 0x4ce35f85b68227 0x11240f3863708b1 0x17842f882270116)) (q (w 0x52e12d85a88277 0xef20b2c2f70f89 0x7fc2cd416b8626 0x10ec2f0416f840a) (w 0x1a1c1b6863a82eb 0x5ee26f866d09ba 0x16ba0c1c1790aed 0x10e427441958876)))) (q (q (q (w 0x193c29041998fb6 0xc74283419f8116 0xb0c18581868343 0xfc41ef81878f8a) (w 0x164a0d4c70f08fe 0x166a0d6c251032a 0xd2c05d417582ea 0xc00287110e1e)) (q (w 0x17ac21d859e8383 0x11fc0b281868397 0x70410284e082cb 0x1c3435082c8830f) (w 0x97406387ee83eb 0xaa20fec4f90966 0x8462ce83ef04e6 0x844117c19f0b05))) (q (q (w 0x45434f81fd0a0a 0xd9407480e70036 0xbf4188827d0592 0x15c43598367076a) (w 0x41c34f806103fa 0xa041a081f501de 0x61c1a583e50536 0x53404b8175044e)) (q (w 0x7fc10283f108fe 0x2ea00dc1c103e6 0x18618a835500b6 0x6c05dc003000a) (w 0x6b200dc1c1040a 0x81400d80610892 0x6e00180050382 0x1a1c26f832d0d69)))))) (q (q (q (q (q (w 0x8b4046866b03ce 0xc2030c377023a 0x166410780e78876 0xc5426040e9829a) (w 0x16ac18587e0830f 0xd040308835076e 0x32c0c385d705b2 0x59422380e9019a)) (q (w 0xfc423f801b0e8e 0x16e200dc14d0006 0x33600d80cb8406 0x3cc21881cf0b95) (w 0x1f840a585a90806 0x3bc18c83810772 0x182c06182b30c06 0xc7428d85110966))) (q (q (w 0x17342e7808b0c6a 0xd2c20b81630b2e 0x1c4438786ef0352 0x25c1f8847f019a) (w 0x2e2061c01b0006 0x6c06185c9102a 0x209c00dc003000a 0x1c3c37782d48187)) (q (w 0x7c42e98203027e 0x30c00d80cd87e2 0x17c421d85a481d3 0x10ec05d85f081e7) (w 0x2ee0f882050b4a 0x2ec38886ef01e5 0x6c06180e903e2 0x2ee0f885c68037)))) (q (q (q (w 0x592061c0f30ba5 0x1ffc24e40e9806a 0xd9c3f085bd044e 0x7fc102847f076a) (w 0x3ce01a829f062a 0x15c425980c10b29 0x16f4201854b0ffe 0x17c03781070ee2)) (q (w 0x9fc07782bf0072 0x3cc1d182c500fa 0x118404b829f062a 0x80c0ff820508fe) (w 0x105c05a8449006a 0x11141f283e1006a 0x7cc1f880bb0036 0xd60ba85ca8037))) (q (q (w 0x1bbc2dc862b0b7d 0xf94093859500bf 0x1bbc074834b0a1a 0x16ec00d87110e1e) (w 0x16fa00dc5c307e2 0x49c02f406f8876 0x6c387883305aa 0x17e1f885c30dde)) (q (w 0x89c232850b0aed 0x9cc2c9880b0b36 0x17c312850707de 0x7dc11a81cb063a) (w 0x7c441980c30892 0x1bbc019870f0696 0x6c0a281a90816 0x10a431a405f8b86))))) (q (q (q (q (w 0x173c2cb85cd0116 0x8d4224840b00be 0x5140fb80c30352 0x7c4377834b1066) (w 0x170c00d80330e1e 0x1f60f880c280bf 0x6ac2c5840b0dfd 0x79c0cf8403080e)) (q (w 0x118421d811d0276 0x89c2dc81cb00fa 0x6c01980350116 0x7fc1f885c308fe) (w 0x1a3203ec05f0406 0x1acc2a583670806 0x197c24f84f50ae2 0x2d61138449062a))) (q (q (w 0x2d404580f903cd 0xdac3ea40c1844e 0xca4199809b0916 0x12c43368281007a) (w 0x135c26f87df0c16 0xcac0f3826f04f6 0xc7404584490df2 0x1e1c1de403d823a)) (q (w 0x8b42d6809b8fc2 0x30435185cb007a 0xd541f883150a6a 0x3bc208403d88fe) (w 0xca4064859106ce 0x12c4336803901ee 0x79c13784df057e 0x22c18e82270656)))) (q (q (q (w 0x3342fa85e9023a 0xc541aa81f1007a 0x7fc1f885c300fa 0x16e201ec05f0406) (w 0xd2c322807d80de 0x80c2e1801b007a 0xcc2ca403d80be 0x16ec01e85c30036)) (q (w 0x1d7c27081248037 0x134414a82b1038a 0x132c1f2865505aa 0x16ec101813f088e) (w 0x157c3dc403d87e2 0x22c2f485e30f76 0x1ff42bb405f8f8e 0xdb4060c7b9044e))) (q (q (w 0x16942cf859b023a 0xa94018805f0b2e 0x7c401e83a50eda 0xfc400d87670816) (w 0x30608e80c0819b 0x17342f085f10cca 0x173c24887ce81d3 0x127c30e86470f72)) (q (w 0x1acc2b885650ad6 0x6d2079c22706da 0x5ec3f686af0fa6 0xfbc08e84bf09fe) (w 0x7642fa85d3092e 0x1274041808f01e6 0x1ee2079c36d044e 0x178c1f7811d0306)))))))) (q (q (q (q (q (q (q (w 0x3a407985e90b96 0x1fd42bb40e986da 0x17041b687b9063a 0x17d40d085d281e7) (w 0x3a401880f3014e 0x2f41ac82d5024e 0xf42dd8447019a 0x6c3b3840b03e2)) (q (w 0x3040b740cd87e2 0x169410285970b3e 0x7fc102836d00be 0x7c401e85bb019a) (w 0xfc400d87670816 0x157408285848183 0x22c21d82730b52 0xbe410e824b01de))) (q (q (w 0xdb401885950462 0x1f4c2028656819b 0xf3432386af0716 0x12fc297817b0232) (w 0xfbc08e82730ad6 0x165c2ce86b30dca 0x33401a87c7044e 0x49c1b680c30892)) (q (w 0x111c1a7835305aa 0xf41f885bb0036 0x44a061c0c103e2 0x4e2dd801b0026) (w 0xd4066c7c70b29 0x111400983e5052a 0x16ec061820503fe 0x3041f8801b007a)))) (q (q (q (w 0xfbc08e81988027 0x1264009403584e6 0x2cc42c8180807b 0x17042dd82050036) (w 0xf4066801a8183 0x1f1c01e40c18182 0x1e40db40c38036 0x12741448565011e)) (q (w 0x30c1b6825708b6 0x11240608389079e 0x16fc01e82270036 0x306122864480f3) (w 0x159430e87b90b81 0x1124113836d08b6 0x1d9c060840b007a 0x1e400984410036))) (q (q (w 0x147201ec3f10b76 0xf402d80190502 0x10942208079079e 0x4c1f8801b0ece) (w 0x4e00984750b8e 0x133200dc7c701e9 0x1ea4062403d8906 0x183430584b1051e)) (q (w 0x135c26f837506d6 0x284045860902a6 0x188202dc227063a 0x12a408b837506d6) (w 0xc74284864107a6 0xf203cc08b0142 0xa94018403d8696 0xee0bb803a8183))))) (q (q (q (q (w 0x30e1f8816d0285 0x972066c023051d 0x12c427981df0076 0x1394275860d0cbe) (w 0x89c044808101f6 0x152c3d6845a8077 0x184c30587b7099e 0x12ac2548177070e)) (q (w 0x31c36f848d0a72 0x7bc25d80210052 0x129411d82370076 0x74407d80a1044e) (w 0x5342de80890102 0x1dea01dc3cf0026 0x12ac32f80c7844e 0x4c050803b0126))) (q (q (w 0x102c3f3403b8b7a 0x1594093861d07c2 0x24e22486b30d22 0xc2074c3530ced) (w 0x167c0f885c7033a 0x1b4418640f38026 0x20a42d88273011a 0x67424081cd0186)) (q (w 0x3cc01881f10b8e 0x30e104801306da 0x3ce2cf87910be5 0x155416883c103c9) (w 0x146c2888039093e 0xddc046871f02ce 0xbf40b985b30312 0x61410c821d0832)))) (q (q (q (w 0x81c13681d1027a 0x19dc24081cd0996 0xfdc10487910c5e 0xc42248013063a) (w 0x15541e181e481eb 0x1c1c28d8511093e 0x1ffc2c98635045a 0x106413640f7863a)) (q (w 0x7340e880f70212 0xc407a85a10906 0x112400983f70412 0xfdc06180f30b8e) (w 0x83438840c383e2 0x2ea079c5c30b2a 0xfdc2f182270126 0x3d61b6801303a2))) (q (q (w 0xf9426d87cb0bc1 0x1ee4140857d07f2 0x10942e3819d09ee 0x111c20580f503e2) (w 0xfdc00983cf0ece 0x3d610680f30186 0x3de009819d0175 0x3cc07a83590b7e)) (q (w 0x9400040f58b82 0x1e9435881e30003 0x74411e84db093e 0xdb4113861e804b) (w 0x30c2cd80130176 0x30e07980f50b3e 0x25c23484e70f49 0x8f41a183470702)))))) (q (q (q (q (q (w 0x96012857c81e7 0x15c426d80010f49 0x89c11e83a70d66 0x15c33f83448003) (w 0x1a242d980ef0702 0x89c15784490d32 0x7443b383e1024e 0x8f41a983f7041a)) (q (w 0x11a202bc0130176 0x2b41a28381004a 0x58400b81150012 0x102c21380f307ba) (w 0x2ec11e847f00ae 0x8341a9844700e6 0xcc41fb80130b2a 0x19dc2de40178186))) (q (q (w 0x188c061859506a6 0x1c3a00bc14d002e 0x1652012c5c3107e 0x962e1802506ae) (w 0x4c0f4820f088d 0x16f202bc47f07e2 0x7c400985c7047a 0x6cc19c4073804a)) (q (w 0xd7416982eb0c5a 0x1acc22c878f08ca 0x30e0a785710afa 0x30a079c12d09e1) (w 0x30e11381d10892 0x5743168361042d 0x30c05d40f585d6 0x16e41e7801300e6)))) (q (q (q (w 0x1ba40a340f9802e 0x1f4c0794037806e 0xba435386bd0eae 0x4740e884db093e) (w 0x16b4401837881e7 0xd1434d85e281f7 0x135c30681ed012e 0xe0407d822d0f9e)) (q (w 0x105c079857d08d6 0x7c42e380370816 0x7a41f8871108fe 0x4c0e8835700e6) (w 0x170c00b80f90b96 0x2ea012c0250b2a 0x131a012c0250892 0x5e427f40378456))) (q (q (w 0x82c07440738e2a 0x6742e340e98b82 0x3a407b802481e7 0x16542de80310b7a) (w 0x1c540dd86ae81d3 0x12fc27f803705d2 0x5e42a687d309ca 0x11241b6817b01e2)) (q (w 0x9cc08e83ef03a2 0xde01a808f0106 0x16e2078c23d0185 0x10542e340c38186) (w 0x3a40128013047a 0xf3c061402587e2 0x4c00b80e9004a 0x6200bc1f10b8e))))) (q (q (q (q (w 0x1c4c15d4019860e 0x41c0b540258532 0x4c11e80ba8187 0x17941a585e281d3) (w 0xbec1c283ac81ef 0x18f404c83010a5e 0x1dcc2ad855d0cd2 0xc42f140f984e6)) (q (w 0x41e21d85d081f7 0x17b2089c52b0cc5 0x16c2f24107820e 0x17c00b41178be6) (w 0xec3e385e28233 0x4c1e78117002e 0x10943a4403b802e 0x1d1a092c3f51002))) (q (q (w 0x7a424084cd0f36 0x92096c3f50026 0x111a001c00304fe 0x1d1c1f2815f024a) (w 0xfd400981e90006 0xec05c8644804b 0x1d1c01282d7000a 0x2f400981e9025a)) (q (w 0xfd400182a5002e 0x16152803a8007 0x1af40cb80210fb1 0x12cc24f8619018a) (w 0x8ac110852709b6 0xc7435d83370d96 0x7442f980a10116 0xee0f88118804b)))) (q (q (q (w 0xa5405cc01b0049 0xf3c00980170502 0x3ee3e380fa8233 0xa0414a80250232) (w 0x5c00983cf0006 0x3ec2f94003854a 0x3ee01885bc804b 0xa4c42183090579)) (q (w 0xd0c0f883a08233 0xb141618005052a 0x45a001c0c10006 0x4c0f483cf0f32) (w 0xc400182a5002e 0x102c01d4005854a 0x1406087990ece 0xfd400981e90006))) (q (q (w 0x46418a809a8007 0x16b402b870f08fe 0x2f42f1831d0f02 0xfd400b801303a2) (w 0x11fc05a40058006 0xfd400b80130c12 0x1405d8003044e 0xf940af8702800b)) (q (w 0x1aa400c82d70f32 0x4c0f48005052a 0xe060800307ea 0x198c19482cf051d) (w 0x54418e80a506be 0x182c306808b03a2 0x145426f866d09ae 0x5c00983cf004a))))))) (q (q (q (q (q (q (w 0xa94001834f06aa 0xa041f24005823a 0x28409383f5066e 0x1f6200cc013002e) (w 0x78c3bd81210442 0x1a940cb84b90472 0x149c26d849f044a 0x140e883cf0032)) (q (w 0x1600980170142 0xd5400b83cf0171 0x660098003069e 0x1600c80290009) (w 0xd3c1aa8025002d 0x332001c2a50006 0xca41af80c506ea 0x149431e80a10116))) (q (q (w 0x1a7427284eb0962 0x28400c800503de 0x4c0e883cf0006 0xa002c2a5002e) (w 0x4da001c005063a 0x5a410a86a700de 0x12e403280e301b6 0x71c24384a3096a)) (q (w 0x10d418f845d04f6 0x2741bb8781065e 0xf3c05580c50132 0x183411680850006) (w 0x19b425b84b109ae 0x4c0e8844f09be 0x12ec3534005802e 0x1940b48215008e)))) (q (q (q (w 0x39425184b501b6 0x27405f81c701c2 0x135c306822d010a 0x74422784df096e) (w 0x12ec02680308033 0x186435c8021032e 0x117400c885d03de 0x10d418f8321001a)) (q (w 0xf3c1bb8781065e 0x135c30680850006 0x113c26f866d0962 0x1400b801303a2) (w 0x1ebc0e38618800b 0x10fc202831f09da 0x136c224838b08ae 0x19b42b7863d0a5e))) (q (q (w 0x145409081d10506 0x22c3b9851b093e 0x1f1c2de400d86da 0x8744154019802e) (w 0x22c1b6849d01f2 0x82424081cd0062 0x1f400980170b8e 0x169a010c0170006)) (q (w 0x3bc06480490cba 0x11e410487f6804b 0x1dec10e802500fa 0x1dcc28d84b3093e) (w 0xc009808b06da 0x640188021002e 0x1b0c1644019800a 0xd2c084870d0e16))))) (q (q (q (q (w 0x6542d440218906 0x5c00181070042 0x8401e85c28043 0x8a407a87e68043) (w 0x11243c78375047e 0x15c407485c7065e 0x13d42bb81f10cda 0x158426b84df093e)) (q (w 0x89c04582730c12 0x7441e785af0b5a 0x9600180170026 0x1d141b380ef076d) (w 0x744113823d0126 0x1f843c383b68077 0x1b0c1a280970076 0x192c2b085768077))) (q (q (w 0xe042de85bf044e 0xfc423f84490076 0xd2c00180170026 0x170c05d8021004a) (w 0x162e080050032 0x132419f86ad0a9d 0x1a9200cc0890142 0x10c01f854f0d5a)) (q (w 0xb841f140218142 0x1ee41c681270816 0x74144857b0d8e 0x13242a7848b0a4a) (w 0x28419883cf099e 0xb3407682430482 0x14b41c484490aca 0x7604480810ab2)))) (q (q (q (w 0x96115817d08b1 0xf3c00e80210189 0x132425483890142 0x135c01284c50972) (w 0x74422485590aca 0x7607682410486 0x19e427582130b79 0x8240f040218116)) (q (w 0x13ac26f85b90fca 0xc7403c86790f02 0x11fc2df80210116 0x1400181d1074a) (w 0x862e38013002e 0x7401280190a85 0x904121856509ae 0x7441c480ed0ab2))) (q (q (w 0xc00b85c30892 0x842e38013000a 0x17b410d85e08033 0x4c01080190062) (w 0x171c0028003002e 0x9d2001c1f107e2 0x161cc834308de 0xdfa009c23d0b75)) (q (w 0xb0c1da83bb0206 0x8f43a24017858e 0x761bd80c28033 0x8613d81230645) (w 0x104a012c2270939 0xd3401dc2c7073a 0xfe2418834807b 0x33a003c0070059)))))) (q (q (q (q (w 0x87a016c26b0c92 0x6e400f80450476 0xa1c1e4854909c6 0x1c6200fc1d1025e) (w 0x1fe40b04043845a 0x9cc030404582ce 0xdb40008024808f 0x13634383ca8003)) (q (w 0x124a02bc47d0e9d 0x1b8c15040238046 0xa9a032c34b0dda 0x192037c2710602) (w 0x1ff2032c003058e 0x89c22f8497078a 0xcba03cc61306da 0xc2e2407d88aa))) (q (q (w 0xfa402685168103 0x1c92026c77304e6 0x2c011408587d2 0xaaa005c2ad054e) (w 0x59c2dc40238052 0x2260e685b88053 0x1ca049c4d50a2d 0x16e2039c3ef04e6)) (q (w 0xff42dc404f809e 0x26e21187908133 0x2341fe875d0089 0x169c2dc851b045a) (w 0x72408085330d9a 0xc105824f0c0a 0x18540408479063a 0x1160e881e906da)))) (q (q (q (w 0x81a04ec1d10d35 0x25c1eb40a588f2 0x16e41f6812f005a 0x18f43dd807f014a) (w 0x17f4293851f0986 0x274326876f0702 0x11e418e820b008a 0xb60e886150102)) (q (w 0x1160e883d70b71 0xe04411844b0b55 0x11e429987690b72 0xe0422585ba813b) (w 0x110c288860b0bfa 0xdb4016809d011a 0xb630a8081063a 0xfc1f382d9105d))) (q (q (w 0xa942ed810f0f22 0x17f41c0844b0736 0x145c24f860b0a02 0x234221851b0a22) (w 0x204143831d045a 0x16e201fc02d0c2a 0x11e42d388230a66 0x2762e1877d06ce)) (q (w 0x170c052c8150b71 0x136c11a84fd0157 0x2741c085fd0a4e 0xc74040802d007e) (w 0x9d8c2a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4685909891169443569688),(1,231),(2,77380661330765482903134408),(3,7969822190145362927751),(5,1012734087889932559898323886098),(6,4685914400816921763865),(7,59380540563497),(8,13208332659427186671657),(9,100064081485887),(10,7969822190145161576581),(11,77379554490087314971811993),(12,571992890495205398),(13,53332152868889),(14,9445746394416463192209),(15,3800421132488285806633),(16,468428240671899653),(17,99135754459967082723344391),(18,6174547988),(19,69825498636320),(20,8560118009300698333224),(22,1148524018120007767),(23,1035927981531652233),(24,1581128),(25,123707340300438),(26,4899282964),(27,4685909884022550880297),(29,9408875425917187055816),(30,77077507516136843392909465),(31,1148524018119925789),(33,25502367773),(34,6198569927361683709974),(35,4899282973),(38,463921344053280788),(39,84121834545192),(40,65289410679070554162700441),(41,8620910540316525224013882622099503),(43,140200686108847),(44,3416421),(45,3763527643791110889497),(47,9371909865325208543257),(48,40136738152477),(49,13209201878894280777732),(50,123709756727496),(52,7121222419309793493125),(53,113262516625542),(55,12101532540046194319430),(56,169328817545236),(57,3579082721600297271313),(60,27985190977),(61,7969822190145161552008),(62,1531283801253584916),(64,102),(66,195720318345289),(67,9445746396616426447049),(68,12953460776),(72,549489736101019684),(73,1535818189622755401),(74,59485062437019035182344139724971720708),(76,1908776),(77,1148541612991062169),(78,9408708777333582651447),(79,56628540153876),(81,1787976884513071108),(82,15100747816),(83,77380624270589712572579864),(84,1950255458145460265),(85,10268442664),(87,9408812361226537730201),(90,765124324091123025032975999041),(91,972895730502393991),(99,169329153204244),(101,12416639016),(104,569517707998534876020811677844),(110,66498963579883003948712076),(115,12952346649),(117,26297162157915840696205332),(118,4685909891718998056985),(120,572013232131596329),(121,1143967637505122359),(123,977386678698819648),(125,589888),(128,77380661164109754017226905),(130,9445602263833815261329),(137,468411747997614100),(141,369335304974573573),(143,170980970782761),(148,4649043425169477394473),(149,3800258986957171122180),(153,9371648620262064898080),(154,3800421137435417001991),(156,49183545467196757096742478844696510468),(160,1783478785128718412),(167,15975173135897138225193),(169,6174547993),(170,9445881507353825239200),(173,89464347903048400192700433),(183,101717107015704),(184,12685009052),(188,1878058225392754724),(191,1337638915230064681),(192,118210789040281),(200,1013431426824650909),(201,1013431976714764495),(202,900805690132758553),(205,886403153092084788631398088777),(209,1153051262549614759),(210,8597218685024631701641),(215,16040190086),(223,45084339265565),(233,169328817692692),(236,139651399532613),(237,15385134050509878239253),(245,103064763508823717417771046),(273,123155503644693),(279,5312955060192230539289),(297,486439342794416188),(299,572010484829044801),(300,4685864843627962228761),(322,99135754595081671299113028),(331,38387896201692564689485856),(334,968375087236694169),(352,224306412503116),(364,109963377156150),(369,886464203882927368394676707396),(370,224314130120782),(372,1396185707164590121),(374,1035942826683719814),(375,77379554481081215765586080),(376,77380624464302782478155950),(386,831925025839625061987854589985),(390,208915732897821),(401,3837364157481820127252),(403,1396172513025007638),(410,1013430876934693071),(414,77380661272213188645421239),(424,999917328266616985),(436,186923487027268),(439,186923486953501),(446,15034196175),(456,4649011904371877331020),(483,32644834493755219658702856),(485,1603338648861311012),(490,12618036865013211799574),(493,8187994141),(529,140203370487985),(534,1071986468787331217),(537,38387232159450403762200638),(541,4899282969),(559,208914457788481),(563,7674714813513627435144),(580,549492487162036284),(583,1035941177416278183),(587,229254684508220),(589,106115691372716),(591,3547445),(599,3800421132488486862868),(609,3547433),(612,217707194990636),(617,4685941425712348454953),(621,3547447),(627,3137847),(637,1612345297286537254),(640,3481929),(641,3514697),(645,1878058223782035497),(649,3800335554198150348808),(652,549489737577603132),(657,671088027699437590),(665,463921344993108009),(669,3449189),(670,77378373745326616365760657),(678,169328817659945),(681,1148541614803321039),(682,1860053722890649650),(688,229253073829913),(689,4685909894469454577684),(691,11400659830442998251558),(700,3210012724991398977556),(766,12618036868861838114889),(767,12618036870511105556559),(768,1720444883154165807),(769,188022797295638),(770,140200686117036),(771,3210003715041821663252),(773,3383639),(775,2287643980713353723924),(778,12953264200),(781,186923151450132),(782,3383679),(787,9445746394417134690464),(788,463921344993107990),(791,106113677860960),(796,26642391046),(798,3416405),(808,140750978744473),(812,101167351906367),(813,118210990096519),(815,3416373),(819,3837364165179609481236),(822,3514709),(824,633893310309008307950621294620),(825,3383655),(826,2941285),(828,235851083227156),(833,1724930340168548422),(835,3481957),(841,1720444882952634419),(842,707149264137011332),(843,86321931657350),(857,208915732856892),(860,109964048244800),(861,391851654515187737),(862,169328146456596),(870,186923151409225),(871,3121493),(874,4685909894469454970900),(876,463908148705828893),(877,186923486994500),(880,141299996352662),(882,229254348898345),(883,210021687746687),(885,77379554359468630516023453),(887,15101141176),(889,77379554359465331444269213),(890,109413756493959),(894,69521204589656107308613785),(896,3800443658183540654100),(898,77378373727311667630702749),(899,67077457723421),(900,1153049059767722065),(909,5192925803409968284175089326809264),(914,1603340847951962185),(915,9445602264933327044641),(916,99135754568056224505602065),(918,14610186140833836236816),(919,869294795519344656),(920,1144020420103487504),(922,22817759305),(925,77379554481079565759815833),(936,51509674068472335329081600336944316420),(941,123709689569486),(944,999917878961954969),(945,7969961814377993674887),(946,8486475169636828758163),(948,463922444840394825),(953,186923151335444),(955,9445746397715669524640),(964,118761685901462),(965,1013416029299327124),(966,4501446951832616583188),(967,1720444882952658999),(968,127558449897625),(969,1878068121400131639),(970,122060287959175),(971,169329153204249),(975,77380661308244735987212496),(977,118760209195161),(981,65289927187904618030112904),(984,83569393803297),(985,27447697414),(986,1603338648525807652),(991,237503035179068),(993,125732122554547016065908743),(995,6510092313),(996,195719982555177),(1003,418877647506948100),(1008,123709890871453),(1010,106113677393948),(1012,26575872078),(1013,1153061707239137463),(1016,869283249036984348),(1021,1603340847884345380),(1023,10470227989),(1025,1013398437112578076),(1028,71632692176327010542977032),(1036,9408884418820978376861),(1038,1873554075674026022),(1040,15032918041),(1042,85772108275736),(1051,11342651488),(1053,572013781216206868),(1054,235851754389533),(1059,12953526312),(1060,28412966863738020437499911),(1062,100061396803607),(1065,56629010030633),(1067,9445746396615687774361),(1069,1391668913397637124),(1071,100066027552789),(1072,126454307012629),(1073,140201222930585),(1074,77378373727311667630678161),(1076,106115154288793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2349994,get4 s2349994 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2349994 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x274135809b0b85 0xfc3f884790416 0x21a42d9409d805a 0x9342d540b98bb6) (w 0x2e404d810104d6 0xb401f87f1013a 0x16ea016c20b08f2 0xca01fc5a710d2)) (q (w 0x17ec2ef8701012e 0xf6a019c0030bf2 0xb430a80330892 0xce01f8377011a) (w 0xfa40cd84050e49 0x19cc30a85fd0706 0x17ec2ff85170d0e 0xc336856f061a))) (q (q (w 0xdbc288860b005a 0xce019831d007e 0xcc01680f30c29 0xb601685c6807f) (w 0x170a04dc03f106d 0x197c35e409d807e 0x1fc01c8159097e 0x11404b878b01ae)) (q (w 0xf9c1ab820b025e 0x2e62dc81d10f22 0x10cc0f587e90c35 0x1e2c135807f046a) (w 0x2e404b80a30362 0x17140978045050e 0xc7410580030236 0x26c2dc803f0c5e)))) (q (q (q (w 0x120c019802d03a2 0x185404e879107ce 0x2b40d2807a805b 0xfe08e80728067) (w 0x17041a987a30b72 0x1161b68615005a 0x161c08086d90b01 0x16e4057842304e6)) (q (w 0x164424087a3088e 0xc10580450b1e 0x185401685c106a6 0x1ee11a8852808b) (w 0x40413585ab0b6a 0x1e8c0e785b9015e 0x82c23c810b0006 0x26e01685c106a6))) (q (q (w 0x9ac053807b0b71 0x17ec39884810f46 0x82c00180bd0136 0x1b401685c106a6) (w 0x1ee022806d8216 0x1a423382f300d5 0x5cc0c6800900aa 0x5c410c80338066)) (q (w 0x73c223826d04d6 0x1ec06f80070902 0xc10580450216 0x11601685c106a6) (w 0x5c410c80070065 0x111c136826b01be 0x82c24081cf00da 0xb42e083530006))))) (q (q (q (q (w 0x11e42fc40338216 0x1842d940558906 0x14211810104e6 0x16e42238615054a) (w 0x11402a80030f46 0xb42e083530416 0x4740258512808b 0x17ec0ec85910bbe)) (q (w 0xcc2dc86fd008a 0xd4c10580030f46 0x1854152802d0b82 0x23c33980628067) (w 0x1f2441d817f0a6e 0x12e1bd873a808b 0x16d403286270592 0x1843f880450bee))) (q (q (w 0x120401982a50006 0x17041a987a30b72 0x15630a8273005a 0x184164804b0b55) (w 0x176c08780650c4e 0x1854152827300aa 0xc3d186fd0b72 0x17041a9820b0902)) (q (w 0xdc2dc404b805a 0x8742b6845a806f 0x1f24085826d0d0e 0xdc2ee85870e5e) (w 0x12c1b6811d00e6 0x12043d185b90dfa 0xd4c001820b04aa 0x112430a802d0b82)))) (q (q (q (w 0x2b43b2402d8066 0x170a019c3530006 0x11ec3cf40378f62 0x1561ff85b88097) (w 0x8202bc24f00ad 0xfac2694021811e 0x1a610685b880c7 0xc7441e406b888e)) (q (w 0x10e22480430ade 0x18a4042845103b5 0x1641e584af077e 0xfa418e83d50a3e) (w 0x70c2dc406d84e6 0x1ee0de85b880e7 0x16e204dc1fb0b71 0x8042dc405d80ba))) (q (q (w 0x28e0b085b8813b 0x1ed2053c14d0291 0x2b61df84fb0cea 0x5e424b81dd0ee5) (w 0x2be139836d0c7a 0x216a037c06f0335 0x1f42b040b98042 0x18f40458273010a)) (q (w 0x1c24156405980b2 0xa43438039010a 0x26e04d826a80fb 0x179a05dc09d0539) (w 0x2fe00185a3005a 0x12fc020802302ad 0xdb422f402389fe 0xeec3bb82ec8083)))))) (q (q (q (q (q (w 0xd0c04b801901de 0x1e3c1c08795068a 0x661a5847f0006 0x1d2060c34b0669) (w 0x1a52015c0770056 0x2cc06b80d30ec6 0x93404d4077802a 0xd1c37a82a08137)) (q (w 0x1e2400180b3040a 0x2e605c854c8187 0x31604c847500d5 0x2ec0c082f5091d) (w 0x29a05dc0030ec2 0x13c34b40a7834e 0x1f5a027c0d301ae 0x19cc28180c985c6))) (q (q (w 0x33e11081d2819b 0x1e340ea812b0129 0xca4203836b08a2 0x19cc343866d0ff6) (w 0x9ec26b84dd09be 0x47433381e704f2 0x25618e83bf07d6 0xf402585530eb5)) (q (w 0xc2c00b40d3869a 0x27604e87aa802f 0xf406980170321 0x5e1cc847b069a) (w 0x424135807b0dd5 0xc9c04b8344807b 0x75c190855480f7 0x246113809081a7)))) (q (q (q (w 0x26a06dc227029d 0xc342d3409b88fa 0x17c43e485fa81bf 0x38e08e817881c3) (w 0x1da072c0cb088d 0x2cc03bc353040a 0x11fc043806481d3 0x215c043c75b00cb)) (q (w 0x170a079c0c108fe 0x8bc2ca40f586da 0xb2400e8227023a 0xd9c060847f00ca) (w 0xd9c07980f50696 0x4c14b401d81ea 0x3bc2e382270892 0x12c1da83bd0702))) (q (q (w 0x111c16480cb0622 0x264060847f00ca 0xc9406340138696 0x15f42bb849f0f26) (w 0x3d400e80128097 0xddc2d9401386ce 0xfec05a8070803b 0x89c1a5847f032a)) (q (w 0x64c043407186ee 0xd2c23b8399076a 0x164c03885b6810f 0x7404387ff06ee) (w 0x12c00c407186ce 0x111c06583bf0b56 0x16d41a5809908fe 0xddc2db84490006))))) (q (q (q (q (w 0x740388367010e 0x19c200cc01306da 0x194164831106ee 0xd4c1b380c108fe) (w 0xdb40098019003a 0x661b685e48027 0x120404c8847088d 0x1c14039849a803b)) (q (w 0x20941bb81948097 0x740188109054a 0x1941648311077a 0x11fc1a583670182) (w 0x19600985bd01ea 0x19401680130031 0xb41bb85ac80e3 0x4c032807101e6))) (q (q (w 0x8ac264401386ce 0x6bc21640658442 0x6340c7802b00ea 0x44429e826b0936) (w 0x1a4a015c4850632 0xbfc14240718cb2 0x21e111877280eb 0x12e084804b0079)) (q (w 0x34c02980cf0ea1 0x19cc045844903a2 0x2d607f80e880a7 0x8f411380db0f7d) (w 0x151422680108183 0x463728091080e 0xefc018800d0b29 0x1784006859a819f)))) (q (q (q (w 0x2041df85c7019e 0x160c43280de801b 0x13fc33687290ade 0x22c13980af0ee6) (w 0x2be1f485950b76 0x145c08a850100f9 0x22c1398773009a 0x12041f480af0b4a)) (q (w 0x26442380890062 0x4c00680810b7a 0x127c0908052801b 0x8419184db00a7) (w 0x9cc28d85110a2e 0x21c1df83e90116 0xd2c2d085f70bf2 0x744001801d0062))) (q (q (w 0x1444029851680fb 0xcbc08984e50a36 0x22c35c802100b2 0x179c2f483bf07d2) (w 0x74403e85e10b36 0x68c17840218006 0x21408a84030146 0x9cc28b86870796)) (q (w 0xd2c2fb808707d2 0x22400e80310902 0x14e04c8003108e 0x17942ea847f01c9) (w 0x34010805301ee 0x3604c80130662 0x86051802f0051 0x2c20d82e50635))))))) (q (q (q (q (q (q (w 0x62c181842b0862 0x41439a86050afe 0x2064336807504ca 0x1ffc041853f09fe) (w 0x1343da81790116 0xfa41398021022a 0xc0f48081077e 0xc404483a508ea)) (q (w 0x2e04c884700ae 0x8404581150099 0x2c19e85990bba 0x22400e803100ae) (w 0x11d404c8003108e 0x24c010400b8b7a 0xcf404383bf07d2 0xc41a585f700ae))) (q (q (w 0xc4238089003a 0x1792010c4750132 0x2c01080f7000a 0x4c198800d08ea) (w 0x39c2ca40058006 0x1652002c5bd000a 0x16009800502a6 0x54c00282a501f5)) (q (w 0x16f2002c5950026 0x42dd400b805a 0xcc405d85c7001b 0x8600580bd06a6) (w 0x47428c843d0121 0xa62f782270892 0x1f22017c0f10bb9 0xa42b585bf0a76)))) (q (q (q (w 0xa600182270d66 0x862e380210016 0x200c06b40538156 0x81422381a500c2) (w 0x1ae402285d50166 0x179c2f485e508fe 0xb41a980030bc2 0x14c0108029008b)) (q (w 0x1c00a80088053 0x434059820500ee 0x56c05485910bbe 0x14dc08e84c30ce6) (w 0x17e41f680e10a82 0x11401485fb0be2 0xd4c001802100a6 0x2d42ea40078066))) (q (q (w 0x151404680a90b5a 0x38c2c4804d0a82 0xfa401f811d0f92 0xb400185e10bce) (w 0x3c1138010802b 0x31400a81d1023a 0x3e0408353000e 0x19c164837d01b9)) (q (w 0x2c416080090596 0x1ecc068807506d2 0x8c07f84ff0cda 0x217c2c380e30a7e) (w 0xfb43e4811d00fe 0x175c01a803f05b2 0xe94001803b0066 0x2041a98007018a))))) (q (q (q (q (w 0x2cc0614009801e 0x47c03d400f86a6 0x179c2f285d50732 0x5c02385b48023) (w 0x31400185ef0bee 0x74405c401586a6 0x16aa010c3eb077e 0x176c2eb8047002e)) (q (w 0x4400a82270042 0x1c062800f0012 0x1e01683530006 0x2f419880010b8d) (w 0xcc400640018016 0x1b9c1a84009817a 0x187400480b30dc2 0xfec03586b30aca))) (q (q (w 0x2c003822706a6 0xe0434b81328013 0x2741a880d501de 0x242ef80b3016e) (w 0xd4c02e80690002 0x29c0fc4001800e 0x814328865b0dc2 0x171a004c0030166)) (q (w 0x4005c00b0182 0x1c00080090b76 0x16ec00580018156 0x600380010012) (w 0x89c1f583bf0171 0x16f42e285bb03a2 0x443180c5040a 0x141a9802d000e)))) (q (q (q (w 0x180a000c0130006 0x135c145860b0722 0x1611387970d76 0x1c1a003c23501d9) (w 0x1a0c2314009863a 0x180427382e88017 0x17a401685a4801b 0xd6402a806a801f)) (q (w 0x167401685e08023 0x120c423803c8027 0x5e00085c0802b 0x862de802d0b29) (w 0x181412780730de5 0xdd405080048053 0x52002c15306d6 0x5624188470052))) (q (q (w 0x7440978567018d 0x181c11a87268053 0x1c3f2402d8af2 0x874116826d04ca) (w 0x211c2dd808b005a 0xf1a003c0170112 0xefc13983e90092 0x242da8581050e)) (q (w 0x12c015871b0806 0xc2308449000e 0x211c04480170132 0x405e801d06b6) (w 0x1772003c031054a 0x8b41bb802d0e02 0x8d430740098116 0x874136826501de)))))) (q (q (q (q (q (w 0x16aa016c08b005a 0x2401685df002a 0x264238003109a 0x2243f583b30135) (w 0xfa40248808802b 0x164438d8287077e 0xac00a85fb03b2 0xa941ad80070012)) (q (w 0xc400e8089108e 0x26405e80030002 0x1c2003c5bd002e 0xf4430e85550196) (w 0x17c28880970baa 0x158c36a801b0712 0x17942f384490652 0x11fc24085e90032))) (q (q (w 0xc74045800708ea 0x1e00b80030002 0x5c2dd822704b1 0x1402d4009800e) (w 0x22c3cb84df0cf2 0x5c00485bb0f8e 0x20840034005800e 0x49c02c881c8013)) (q (w 0x3ac00ac09703f2 0xc7400185c5050e 0x2437785bf0116 0x2600280cb002e) (w 0xc2e2801500d9 0x2401b86ef0b7e 0x5c05e80050196 0x3ec21d8005800e)))) (q (q (q (w 0x1034145800a800f 0x2540404009871e 0x1400b808b044e 0x1e0108005800e) (w 0x1652005c0050b29 0x1ba00ac5c3014a 0xe0c1c386730a02 0x1b343b485110a2e)) (q (w 0xc7405f828707d2 0x2fc3b4838906da 0x400285c106da 0x10142a2819a802f) (w 0x94c24b8383070e 0xa1c12b82730ed2 0xc7400b82270102 0x5e00085c106da))) (q (q (w 0x215a00ac005002a 0x661ab847f05de 0x14dc29f81310199 0xefc041808f015a) (w 0xd4139811d0f92 0x170405f83ed0a66 0x6e0008005002a 0x6c00a801f0101)) (q (w 0x4e200ec0010b82 0x40c25f80d90072 0x23c430850b0046 0x9cc08e807f0106) (w 0x81422383e7006a 0x5423f80030bba 0xd5c00e801b044e 0x5e00b85c30016))))) (q (q (q (q (w 0x11fc1db83950031 0x5543f0810306ae 0x151406440198206 0x23c285802309fe) (w 0x4741df85330106 0x5c1f6803504e6 0x170400a801b044e 0xc141d440158002)) (q (w 0x5e2878141075a 0x101436d86cf0081 0x18e400b401b84f2 0x148a00bc7c30bfe) (w 0x3bc02780d9012e 0xe2402180270b5a 0x1a402e80c5001e 0x42e0836d0062))) (q (q (w 0x1400a801306b2 0x18e4032401d8016 0x34424809f00c6 0x7405f831d03a2) (w 0x142e085c30712 0x5bc028400d8002 0x342ea401f86b2 0x9c2d680ef003e)) (q (w 0x17042e180310086 0x54009800b0002 0x5bc2ea400d800a 0x34007812910c6) (w 0xc400980bf003a 0x142e085c3002a 0x1cb2002c00b0002 0x122401280fd0c72)))) (q (q (q (w 0xe240048027051a 0x5418e844904ae 0x1400d822706da 0x171c00085c10b86) (w 0xfac00b400d8102 0x11d400885be801f 0x3600a800b001a 0x147c297800f0101)) (q (w 0x3408e8079004a 0x170c1b680050036 0x5400085c1063a 0x1944102802e800b) (w 0x5400185ef0bf6 0x2c00280a508fe 0x23c3eb4003800e 0xa406081350106))) (q (q (w 0x1400580a503a2 0x1124003831d0012 0x16fa004c0010b82 0x242dd400d802a) (w 0x3432882050006 0x171c005800508fe 0xd5c23f80188007 0x3e0df85a68013)) (q (w 0x814007885f0129 0x204004800d0ca2 0x29400382270006 0xc74005800508fe) (w 0x10b82 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h120 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u62 := (R (R (R Z3979 u15 15) u79 79) u126 126)
  have good : Claims4 f s2349994 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1428,(R u124 Z2693 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u26 Z462 26),Z1765,(R u124 (R u120 Z3308 120) 124),(R u26 Z462 26)⟩,⟨Z815,Z2022,Z3656,Z815⟩,⟨(R u21 Z1086 21),Z2382,Z3896,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u62 (R u26 Z1507 26) 62),(R u120 Z2888 120),(R u1 Z91 1)⟩,⟨Z522,(R Z1814 u97 97),Z3341,Z522⟩,⟨(R u50 (R u26 Z901 26) 50),(R u57 (R u42 Z2074 42) 57),Z3719,(R u50 (R u26 Z901 26) 50)⟩,⟨Z1154,(R Z2432 u79 79),Z3931,Z1154⟩⟩,⟨⟨Z151,Z1566,(R u124 (R u122 Z3090 122) 124),Z151⟩,⟨(R Z586 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3512,(R Z586 u28 28)⟩,⟨Z972,Z2214,Z3783,Z972⟩,⟨(R u120 Z1217 120),(R u50 Z2545 50),(R (R Z3971 u15 15) u79 79),(R u120 Z1217 120)⟩⟩,⟨⟨Z192,Z1638,Z3211,Z192⟩,⟨Z694,Z1958,Z3570,Z694⟩,⟨Z1037,(R u37 Z2291 37),Z3866,Z1037⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R Z2642 u113 113) u123 123),Z4067,(R (R (R u26 Z1311 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u124 Z1438 124),(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u26 Z473 26),Z1774,Z3320,(R u26 Z473 26)⟩,⟨Z819,(R u120 Z2043 120),Z3665,Z819⟩,⟨(R u85 Z1107 85),Z2388,Z3903,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u62 Z1515 62),(R u120 Z2906 120),(R u1 Z104 1)⟩,⟨(R Z534 u15 15),Z1841,Z3432,(R Z534 u15 15)⟩,⟨Z941,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3752,Z941⟩,⟨(R u85 Z1168 85),(R (R Z2456 u44 44) u64 64),Z3943,(R u85 Z1168 85)⟩⟩,⟨⟨Z159,Z1583,(R u62 (R u57 Z3106 57) 62),Z159⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3521,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z985 u81 81),Z2254,Z3792,(R Z985 u81 81)⟩,⟨(R u120 Z1223 120),(R (R u50 Z2563 50) u58 58),Z4018,(R u120 Z1223 120)⟩⟩,⟨⟨Z285,Z1656,(R (R Z3236 u59 59) u64 64),Z285⟩,⟨Z699,(R u37 Z1970 37),Z3577,Z699⟩,⟨(R u21 Z1050 21),(R u42 Z2330 42),Z3875,(R u21 Z1050 21)⟩,⟨Z1341,(R u50 Z2650 50),Z4078,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),(R (R Z2829 u53 53) u56 56),(R u1 Z44 1)⟩,⟨Z486,Z1796,Z3325,Z486⟩,⟨Z823,(R u120 Z2051 120),Z3707,Z823⟩,⟨(R u21 Z1130 21),(R Z2406 u15 15),Z3917,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1540,(R u120 Z2911 120),(R u65 Z118 65)⟩,⟨Z547,Z1853,Z3437,Z547⟩,⟨Z946,Z2170,Z3760,Z946⟩,⟨Z1182,(R (R Z2461 u44 44) u64 64),Z3951,Z1182⟩⟩,⟨⟨Z176,Z1592,(R u62 Z3166 62),Z176⟩,⟨Z613,(R u37 Z1911 37),Z3540,Z613⟩,⟨Z992,Z2258,Z3825,Z992⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2606,Z4025,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z397,(R u42 Z1723 42),(R (R Z3259 u123 123) u125 125),Z397⟩,⟨Z788,(R u101 Z1987 101),Z3610,Z788⟩,⟨(R u85 Z1066 85),(R u62 Z2343 62),Z3879,(R u85 Z1066 85)⟩,⟨Z1372,(R u124 (R u120 Z2678 120) 124),Z4113,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1475 85),(R u120 Z2839 120),(R u65 Z65 65)⟩,⟨Z515,Z1801,Z3333,Z515⟩,⟨(R u50 Z896 50),(R u120 Z2057 120),Z3713,(R u50 Z896 50)⟩,⟨(R u21 Z1141 21),Z2414,Z3924,(R u21 Z1141 21)⟩⟩,⟨⟨Z141,Z1557,(R u57 Z2926 57),Z141⟩,⟨(R Z559 u79 79),Z1867,Z3500,(R Z559 u79 79)⟩,⟨(R Z962 u17 17),(R (R Z2195 u44 44) u59 59),Z3776,(R Z962 u17 17)⟩,⟨(R Z1205 u56 56),Z2485,(R (R Z3963 u15 15) u79 79),(R Z1205 u56 56)⟩⟩,⟨⟨Z182,(R (R Z1628 u28 28) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z182⟩,⟨Z617,(R u101 Z1934 101),Z3564,Z617⟩,⟨(R Z1014 u28 28),(R u124 Z2269 124),Z3840,(R Z1014 u28 28)⟩,⟨(R u26 Z1293 26),Z2627,Z4055,(R u26 Z1293 26)⟩⟩,⟨⟨(R u1 Z408 1),(R u50 (R u42 Z1729 42) 50),(R u124 Z3297 124),(R u1 Z408 1)⟩,⟨Z795,(R u101 Z1998 101),Z3619,Z795⟩,⟨(R u21 Z1078 21),Z2359,Z3883,(R u21 Z1078 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2683,Z4140,(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z1429 124),Z2753,(R u65 Z19 65)⟩,⟨(R u42 (R u26 Z469 26) 42),Z1770,(R u124 Z3309 124),(R u42 (R u26 Z469 26) 42)⟩,⟨Z816,Z2029,Z3658,Z816⟩,⟨(R u85 Z1103 85),Z2383,(R (R Z3897 u15 15) u79 79),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u26 Z1511 26),(R u120 Z2892 120),(R u1 Z92 1)⟩,⟨Z528,(R Z1817 u97 97),Z3375,Z528⟩,⟨(R u50 (R u26 Z903 26) 50),(R u57 Z2080 57),Z3721,(R u50 (R u26 Z903 26) 50)⟩,⟨(R u85 Z1156 85),(R Z2434 u79 79),Z3933,(R u85 Z1156 85)⟩⟩,⟨⟨Z156,Z1571,(R u124 (R u122 Z3091 122) 124),Z156⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1889 101),Z3515,(R (R Z588 u28 28) u44 44)⟩,⟨Z980,(R (R Z2217 u105 105) u123 123),Z3784,Z980⟩,⟨Z1219,(R u50 Z2548 50),(R (R Z3972 u15 15) u79 79),Z1219⟩⟩,⟨⟨Z193,Z1649,(R (R Z3232 u59 59) u64 64),Z193⟩,⟨Z696,(R u37 Z1959 37),Z3572,Z696⟩,⟨Z1039,(R u101 Z2304 101),Z3868,Z1039⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2643 u113 113),Z4069,(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z1439 124),Z2806,(R u1 Z37 1)⟩,⟨(R u42 (R u26 Z475 26) 42),Z1782,Z3321,(R u42 (R u26 Z475 26) 42)⟩,⟨Z820,(R u120 Z2045 120),Z3668,Z820⟩,⟨(R u85 Z1109 85),Z2390,Z3906,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u62 (R u26 Z1518 26) 62),(R u120 Z2907 120),(R u65 Z115 65)⟩,⟨Z541,(R Z1842 u44 44),Z3433,Z541⟩,⟨Z943,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3756,Z943⟩,⟨(R u85 Z1169 85),(R Z2457 u44 44),Z3945,(R u85 Z1169 85)⟩⟩,⟨⟨Z160,Z1584,(R u62 (R u57 Z3111 57) 62),Z160⟩,⟨Z597,Z1905,Z3522,Z597⟩,⟨(R Z988 u81 81),(R u124 Z2255 124),Z3820,(R Z988 u81 81)⟩,⟨Z1225,(R (R u50 Z2565 50) u58 58),Z4019,Z1225⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1657,(R Z3237 u59 59),(R (R Z352 u69 69) u79 79)⟩,⟨Z719,(R u37 Z1972 37),Z3578,Z719⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u62 (R u42 Z2335 42) 62),Z3876,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u50 Z2651 50),Z4104,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1452 21),(R (R Z2830 u53 53) u56 56),(R u1 Z45 1)⟩,⟨Z496,Z1797,Z3327,Z496⟩,⟨(R Z825 u79 79),Z2052,Z3708,(R Z825 u79 79)⟩,⟨(R u21 Z1131 21),Z2409,Z3918,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1551 u90 90) u126 126),(R u57 Z2923 57),(R u65 Z128 65)⟩,⟨Z548,Z1854,Z3439,Z548⟩,⟨Z954,(R (R Z2191 u44 44) u59 59),Z3763,Z954⟩,⟨Z1187,Z2468,Z3952,Z1187⟩⟩,⟨⟨Z177,(R Z1600 u79 79),(R u62 Z3167 62),Z177⟩,⟨Z614,(R u37 Z1913 37),Z3545,Z614⟩,⟨(R Z1010 u28 28),(R u124 Z2259 124),Z3830,(R Z1010 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2615 u59 59),Z4033,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z400,(R u50 (R u42 Z1726 42) 50),(R (R Z3260 u123 123) u125 125),Z400⟩,⟨Z789,(R u101 Z1988 101),Z3614,Z789⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u62 Z2345 62),Z3880,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1375,(R u120 Z2679 120),Z4124,Z1375⟩⟩⟩,⟨⟨⟨Z87,(R u85 Z1481 85),(R u120 Z2840 120),Z87⟩,⟨Z516,Z1808,Z3335,Z516⟩,⟨(R u26 Z897 26),Z2059,Z3715,(R u26 Z897 26)⟩,⟨(R u21 Z1142 21),Z2416,Z3925,(R u21 Z1142 21)⟩⟩,⟨⟨Z146,Z1558,(R u57 Z2927 57),Z146⟩,⟨(R Z560 u79 79),Z1868,Z3505,(R Z560 u79 79)⟩,⟨Z967,Z2201,Z3778,Z967⟩,⟨(R Z1206 u56 56),Z2486,(R (R Z3965 u15 15) u79 79),(R Z1206 u56 56)⟩⟩,⟨⟨Z186,(R (R Z1629 u28 28) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z186⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1936 101),Z3566,(R (R Z644 u5 5) u15 15)⟩,⟨(R Z1015 u28 28),(R Z2271 u106 106),Z3841,(R Z1015 u28 28)⟩,⟨(R u26 Z1296 26),Z2630,Z4056,(R u26 Z1296 26)⟩⟩,⟨⟨(R u65 Z434 65),(R u50 (R u42 Z1732 42) 50),(R u120 Z3298 120),(R u65 Z434 65)⟩,⟨Z796,(R u101 Z2000 101),Z3620,Z796⟩,⟨(R u21 Z1080 21),Z2370,Z3885,(R u21 Z1080 21)⟩,⟨Z1425,(R u124 (R u120 Z2690 120) 124),Z4153,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z1430 124),(R u62 (R u50 Z2770 50) 62),(R u65 Z21 65)⟩,⟨(R u26 Z471 26),Z1771,(R u120 Z3310 120),(R u26 Z471 26)⟩,⟨Z817,(R Z2034 u56 56),Z3660,Z817⟩,⟨(R u85 Z1104 85),Z2385,Z3900,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u26 Z1512 26),(R u120 Z2893 120),(R u1 Z102 1)⟩,⟨Z532,Z1818,Z3424,Z532⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u42 Z2124 42),Z3722,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R u85 Z1157 85),Z2435,Z3939,(R u85 Z1157 85)⟩⟩,⟨⟨Z157,(R Z1577 u15 15),(R u124 (R u122 Z3094 122) 124),Z157⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1891 101),Z3517,(R (R Z589 u28 28) u44 44)⟩,⟨Z982,(R (R Z2219 u105 105) u123 123),Z3786,Z982⟩,⟨(R u120 Z1221 120),(R u50 Z2560 50),(R (R Z3974 u15 15) u79 79),(R u120 Z1221 120)⟩⟩,⟨⟨(R Z270 u5 5),Z1654,(R (R Z3233 u59 59) u64 64),(R Z270 u5 5)⟩,⟨Z697,(R u37 Z1961 37),Z3574,Z697⟩,⟨Z1040,(R (R Z2325 u105 105) u125 125),Z3873,Z1040⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R Z2644 u113 113) u123 123),Z4070,(R (R u26 Z1313 26) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z1440 124),Z2823,(R u1 Z39 1)⟩,⟨(R u42 (R u26 Z478 26) 42),Z1785,Z3322,(R u42 (R u26 Z478 26) 42)⟩,⟨Z821,Z2048,Z3670,Z821⟩,⟨(R u85 Z1110 85),Z2394,Z3908,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u62 (R u26 Z1519 26) 62),(R u120 Z2909 120),(R u65 Z116 65)⟩,⟨Z542,(R Z1844 u44 44),Z3434,Z542⟩,⟨Z944,(R (R u42 Z2142 42) u58 58),Z3758,Z944⟩,⟨(R u85 Z1170 85),(R (R Z2458 u44 44) u64 64),Z3946,(R u85 Z1170 85)⟩⟩,⟨⟨Z161,Z1586,(R u62 (R u57 Z3112 57) 62),Z161⟩,⟨Z599,(R u37 Z1908 37),Z3524,Z599⟩,⟨Z989,Z2256,Z3821,Z989⟩,⟨(R u120 Z1226 120),(R (R u50 Z2567 50) u58 58),Z4022,(R u120 Z1226 120)⟩⟩,⟨⟨Z353,Z1658,Z3257,Z353⟩,⟨Z723,(R u101 Z1985 101),Z3579,Z723⟩,⟨(R u85 Z1060 85),(R u62 (R u42 Z2341 42) 62),Z3877,(R u85 Z1060 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2657,Z4105,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1461 21),(R u120 Z2837 120),(R u65 Z63 65)⟩,⟨(R (R Z510 u90 90) u106 106),Z1799,Z3328,(R (R Z510 u90 90) u106 106)⟩,⟨Z883,(R u120 Z2054 120),Z3710,Z883⟩,⟨(R u21 Z1133 21),Z2411,(R (R Z3919 u15 15) u79 79),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1553,(R u57 Z2924 57),(R u65 Z129 65)⟩,⟨Z554,Z1862,Z3445,Z554⟩,⟨Z956,(R (R Z2193 u44 44) u59 59),Z3764,Z956⟩,⟨Z1193,Z2482,Z3954,Z1193⟩⟩,⟨⟨Z178,Z1606,(R u62 Z3178 62),Z178⟩,⟨Z615,(R u37 Z1915 37),Z3546,Z615⟩,⟨(R Z1011 u28 28),(R u124 Z2266 124),Z3833,(R Z1011 u28 28)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2616 u59 59),Z4050,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z403,(R u42 Z1727 42),(R u124 (R u120 Z3295 120) 124),Z403⟩,⟨Z792,(R u101 Z1995 101),Z3615,Z792⟩,⟨Z1076,(R u62 (R u42 Z2346 42) 62),Z3881,Z1076⟩,⟨(R (R Z1389 u89 89) u123 123),(R u124 Z2681 124),Z4132,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1500,(R u120 Z2841 120),Z88⟩,⟨Z520,Z1811,Z3337,Z520⟩,⟨(R u50 (R u26 Z898 26) 50),(R u57 (R u42 Z2067 42) 57),Z3716,(R u50 (R u26 Z898 26) 50)⟩,⟨(R u21 Z1143 21),Z2420,Z3928,(R u21 Z1143 21)⟩⟩,⟨⟨Z149,Z1560,(R u57 Z2928 57),Z149⟩,⟨Z565,Z1869,Z3508,Z565⟩,⟨Z969,Z2203,Z3780,Z969⟩,⟨Z1213,Z2487,(R (R Z3966 u15 15) u79 79),Z1213⟩⟩,⟨⟨Z187,(R (R Z1632 u28 28) u64 64),(R u62 (R Z3183 u58 58) 62),Z187⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1937 101),Z3568,(R (R Z670 u69 69) u79 79)⟩,⟨Z1020,(R u37 Z2278 37),Z3854,Z1020⟩,⟨(R u26 Z1305 26),Z2639,Z4058,(R u26 Z1305 26)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1759 u97 97) u106 106) u114 114),(R u120 Z3299 120),(R u65 Z443 65)⟩,⟨Z797,Z2011,Z3645,Z797⟩,⟨(R u21 Z1083 21),(R (R Z2376 u106 106) u126 126),Z3886,(R u21 Z1083 21)⟩,⟨Z1426,(R u124 (R u120 Z2691 120) 124),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1437,(R u62 (R u50 Z2771 50) 62),(R u65 Z25 65)⟩,⟨(R u42 Z472 42),Z1773,Z3319,(R u42 Z472 42)⟩,⟨Z818,Z2042,Z3663,Z818⟩,⟨(R u85 Z1106 85),Z2387,Z3902,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u62 (R u26 Z1513 26) 62),(R u120 Z2894 120),(R u1 Z103 1)⟩,⟨(R Z533 u15 15),(R Z1839 u44 44),Z3427,(R Z533 u15 15)⟩,⟨Z936,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3724,Z936⟩,⟨(R u85 Z1166 85),Z2439,(R (R Z3940 u15 15) u79 79),(R u85 Z1166 85)⟩⟩,⟨⟨Z158,Z1580,(R u124 (R Z3103 u123 123) 124),Z158⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1895 101),Z3519,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z983 u81 81),(R (R Z2220 u105 105) u123 123),Z3789,(R Z983 u81 81)⟩,⟨Z1222,(R (R u50 Z2562 50) u58 58),(R (R Z3980 u15 15) u79 79),Z1222⟩⟩,⟨⟨Z284,Z1655,(R (R Z3234 u59 59) u64 64),Z284⟩,⟨Z698,(R u37 Z1969 37),Z3575,Z698⟩,⟨Z1041,Z2329,Z3874,Z1041⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2647,Z4072,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1441 u90 90),Z2824,(R u1 Z43 1)⟩,⟨(R u42 (R u26 Z479 26) 42),(R Z1788 u33 33),Z3323,(R u42 (R u26 Z479 26) 42)⟩,⟨Z822,(R u120 Z2049 120),Z3691,Z822⟩,⟨(R u85 Z1111 85),Z2399,Z3911,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1529,(R u120 Z2910 120),(R u65 Z117 65)⟩,⟨Z546,Z1849,Z3436,Z546⟩,⟨Z945,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3759,Z945⟩,⟨(R u85 Z1171 85),(R (R Z2460 u44 44) u64 64),Z3949,(R u85 Z1171 85)⟩⟩,⟨⟨Z175,Z1588,(R u57 Z3117 57),Z175⟩,⟨Z612,(R u37 Z1910 37),Z3525,Z612⟩,⟨Z990,(R u124 Z2257 124),Z3823,Z990⟩,⟨(R u120 Z1228 120),Z2594,Z4024,(R u120 Z1228 120)⟩⟩,⟨⟨Z396,Z1712,(R (R Z3258 u123 123) u125 125),Z396⟩,⟨Z777,(R u101 Z1986 101),Z3589,Z777⟩,⟨(R u85 Z1062 85),(R u42 Z2342 42),Z3878,(R u85 Z1062 85)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u50 Z2663 50),Z4107,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1470,(R u120 Z2838 120),(R u65 Z64 65)⟩,⟨Z512,Z1800,Z3331,Z512⟩,⟨(R u26 Z894 26),(R u120 Z2056 120),Z3712,(R u26 Z894 26)⟩,⟨(R u21 Z1140 21),Z2413,Z3922,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1554,(R u57 Z2925 57),(R u65 Z130 65)⟩,⟨Z558,Z1865,Z3456,Z558⟩,⟨(R Z959 u17 17),(R (R Z2194 u44 44) u59 59),Z3775,(R Z959 u17 17)⟩,⟨Z1199,Z2484,Z3960,Z1199⟩⟩,⟨⟨Z181,Z1609,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z181⟩,⟨Z616,(R u101 Z1932 101),Z3563,Z616⟩,⟨(R Z1013 u28 28),(R u124 Z2268 124),Z3835,(R Z1013 u28 28)⟩,⟨(R u57 Z1251 57),(R Z2618 u59 59),Z4053,(R u57 Z1251 57)⟩⟩,⟨⟨Z405,(R u50 Z1728 50),(R u124 Z3296 124),Z405⟩,⟨Z794,(R u101 Z1996 101),Z3616,Z794⟩,⟨(R u21 Z1077 21),(R u62 (R u42 Z2348 42) 62),Z3882,(R u21 Z1077 21)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u124 Z2682 124),Z4134,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u26 Z1501 26),(R Z2858 u117 117),(R u1 Z90 1)⟩,⟨Z521,(R Z1813 u97 97),Z3339,Z521⟩,⟨(R u50 Z899 50),(R u57 (R u42 Z2070 42) 57),Z3718,(R u50 Z899 50)⟩,⟨(R u21 Z1144 21),Z2425,Z3930,(R u21 Z1144 21)⟩⟩,⟨⟨Z150,Z1562,(R (R (R u57 Z2929 57) u58 58) u59 59),Z150⟩,⟨Z570,Z1870,Z3509,Z570⟩,⟨Z971,Z2205,Z3782,Z971⟩,⟨Z1216,(R u57 (R u50 Z2490 50) 57),(R (R Z3969 u15 15) u79 79),Z1216⟩⟩,⟨⟨Z188,Z1637,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z188⟩,⟨Z671,(R u101 Z1939 101),Z3569,Z671⟩,⟨Z1023,(R u37 Z2287 37),Z3861,Z1023⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R Z2641 u113 113) u123 123),Z4064,(R (R (R u26 Z1310 26) u28 28) u58 58)⟩⟩,⟨⟨Z459,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u124 (R u120 Z3307 120) 124),Z459⟩,⟨Z814,Z2016,Z3653,Z814⟩,⟨(R u21 Z1085 21),(R (R Z2380 u106 106) u126 126),Z3895,(R u21 Z1085 21)⟩,⟨(R u124 Z1427 124),(R u120 Z2692 120),(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
