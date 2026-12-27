import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528777233) (lf 69823350956087) (lf 1062977070777794724)) (node (node (lf 11342585993) (lf 105563719991326) (lf 11342585993) (lf 11342585993)) (lf 8486322024707362447522) (lf 14027382981) (lf 16040911055)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715618958) (lf 15101206733) (lf 16980484317)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 9076653868811560468630) (lf 139103053766869) (lf 3309867))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 123705863938201) (lf 105015642808479) (lf 8781695141208057757862)) (node (node (lf 87420906365063) (lf 12215148598) (lf 87420906365063) (lf 87420906365063)) (lf 97318121808009) (lf 1794253) (lf 1908945)) (node (node (lf 47832446984211) (lf 12214689846) (lf 47832446984211) (lf 47832446984211)) (lf 11879686313) (lf 121510330671253) (lf 2089209)) (node (node (lf 85837127663781805736280076) (lf 138553766936676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614280857) (lf 1826911) (lf 3547567))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 1597507) (lf 136904835915945)) (node (node (lf 6493974569610265067656) (lf 15436374118) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532067) (lf 15906611405) (lf 991333)) (node (node (lf 100615985488007) (lf 139650862661696) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 1108007568553951430) (lf 3252619)) (node (lf 86441664369572614550798358) (lf 9224227824150620029082) (lf 123710025097375) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 1630279) (lf 1925347)) (node (node (lf 7748434236364146507923) (lf 14228455464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 14966972559) (lf 206716307046488)) (node (node (lf 88520954929289) (lf 16912449603) (lf 88520954929289) (lf 88520954929289)) (lf 170428463505430) (lf 16846135515) (lf 3473689)) (node (lf 8191210140077751713934) (lf 106115557138605) (lf 12986944727638820388896) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 83572547584016) (lf 1597573) (lf 1597573)) (lf 53330676293657) (lf 69823216705567) (lf 61029808136231)) (node (node (lf 86321394720901) (lf 117658348077086) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663433) (lf 15637979273) (lf 140203773452463)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 15101206673) (lf 1139548160517701820)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 139103322218709) (lf 3391797))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 9371810785588751548590) (lf 66527500755045)) (node (node (lf 96217938911367) (lf 1597475) (lf 96217938911367) (lf 96217938911367)) (lf 8560081976655523119240) (lf 1925327) (lf 2056439)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 106114751733905) (lf 990909030104334484) (lf 2072825)) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (lf 136901614182553) (lf 69825498701911) (lf 3162443))) (node (node (node (lf 13355786375) (lf 10201423896) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 1728707) (lf 15638241449)) (node (node (lf 7674638256168252850312) (lf 1925283) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094042157) (lf 6376005711) (lf 827445)) (node (node (lf 6715326495144419672198) (lf 14362894422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996995749) (lf 1108007568553853078) (lf 3350935)) (node (lf 122606352326807) (lf 68723839311931) (lf 140202699579599) (lf 3318163))) (node (node (node (lf 9731907719) (lf 123155772080156) (lf 9731907719) (lf 9731907719)) (lf 56627600613383) (lf 12027736546106338197510) (lf 15906676941)) (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 53331750412305) (lf 17114833147)) (node (node (lf 101715094446217) (lf 14363033686) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 14967070875) (lf 3522845)) (node (lf 35736342749213) (lf 103915996946589) (lf 15101304993) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 106115691405471) (lf 1612345848116068390)) (node (node (lf 112710479093893) (lf 136350046027806) (lf 112710479093893) (lf 112710479093893)) (lf 10920940888539839889416) (lf 127556637982856) (lf 16040960209)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 14698586323) (lf 210015244501054)) (node (node (lf 981886983818403986) (lf 15772418144) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107875993) (lf 121510330736797) (lf 3506487))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773776) (lf 1441187619047702560) (lf 15638257893)) (node (node (lf 927837191354318991) (lf 1736867) (lf 927837191354318991) (lf 927837191354318991)) (lf 876591) (lf 6241787981) (lf 2056419)) (node (node (lf 100615985504407) (lf 117660629778496) (lf 100615985504407) (lf 100615985504407)) (lf 7084346957107568115856) (lf 52232641372183) (lf 2072769)) (node (node (lf 121508719730829) (lf 16644923512) (lf 121508719730829) (lf 121508719730829)) (lf 4228358203) (lf 69825364451415) (lf 3293515))) (node (node (node (lf 11208417415) (lf 139648178307096) (lf 11208417415) (lf 11208417415)) (lf 99517413499013) (lf 15369674949) (lf 2040041)) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (lf 11879686285) (lf 7449862223) (lf 16712130743)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 66526426882073) (lf 3383707)) (node (lf 122606218076303) (lf 35738221912093) (lf 9371954918371161194702) (lf 3514795))) (node (node (node (lf 84122371432581) (lf 136349911810076) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 15503909063) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 1712335) (lf 17114816699)) (node (node (lf 828746454143238280) (lf 1736811) (lf 828746454143238280) (lf 828746454143238280)) (lf 135802505322663) (lf 1810525) (lf 3227943)) (node (lf 53328528793625) (lf 9298023808194401697948) (lf 1876069) (lf 3506553)))) (node (node (node (node (lf 1409359877) (lf 14228258832) (lf 1409359877) (lf 1409359877)) (lf 106113677910161) (lf 106115691307167) (lf 127008828350631)) (node (node (lf 1171471) (lf 11275624488) (lf 1171471) (lf 1171471)) (lf 92919941079177) (lf 745551) (lf 1941737)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 12953460911) (lf 14698569875) (lf 9408965512754617893054)) (node (node (lf 51131384569883) (lf 126459138850916) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 8265136760400524181660) (lf 3408193))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 319523) (lf 12953575585) (lf 16712016103)) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (lf 1532077) (lf 15906513101) (lf 1859763)) (node (node (lf 118209782161559) (lf 12885778496) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 12617996333166656798742) (lf 1843393)) (node (node (lf 8117414157133615939724) (lf 17047576702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325083) (lf 123710025195679) (lf 3359063))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 117111747289221) (lf 1925227)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 14966972615) (lf 16577781975)) (node (node (lf 10330573015638421454856) (lf 1597547) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 846777897163456660) (lf 6376104027) (lf 3277077)) (node (lf 8191075032088930599054) (lf 139101174472891) (lf 12986944728738600517712) (lf 3457383))) (node (node (node (lf 10268778629) (lf 10940039198) (lf 10268778629) (lf 10268778629)) (lf 100617059360903) (lf 118211393151111) (lf 69826438291535)) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 14027448465) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 17047388286) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925158) (lf 68725987057693) (lf 3522857)) (node (lf 18143888220177) (lf 35738356244535) (lf 1062977070778040516) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 53330676293661) (lf 69823350956079) (lf 1892455)) (node (node (lf 11342651529) (lf 10603749406) (lf 11342651529) (lf 11342651529)) (lf 8486285992611741450374) (lf 13356277897) (lf 16040911023)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 123709085556881) (lf 16980484285)) (node (node (lf 120407194837147) (lf 15772336214) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 121510733455517) (lf 3326251))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 140200551833775) (lf 9076843046387410583718)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (lf 101716168319113) (lf 1925325) (lf 1908913)) (node (node (lf 47832447049751) (lf 15772074038) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 120960574963908) (lf 17114800321)) (node (node (lf 88521223397525) (lf 139653278580836) (lf 88521223397525) (lf 88521223397525)) (lf 106115288604825) (lf 53332690034775) (lf 3227975))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 1351717) (lf 581699) (lf 15638257833)) (node (node (lf 7674566190327676371080) (lf 876579) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925307) (lf 15906480269) (lf 991285)) (node (node (lf 118208171532423) (lf 1736771) (lf 118208171532423) (lf 118208171532423)) (lf 1387141674136010772) (lf 999917328870719638) (lf 3260675)) (node (lf 86441664369572614550765582) (lf 1548349) (lf 140202699612375) (lf 3227993))) (node (node (node (lf 9740061023700435124228) (lf 13087506460) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 30239724216359) (lf 56630687948871) (lf 2056427)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 16040714383) (lf 16712130745)) (node (node (lf 101715631349911) (lf 16913031292) (lf 101715631349911) (lf 101715631349911)) (lf 170427993604118) (lf 14832853147) (lf 3490073)) (node (lf 1318945) (lf 106115557138589) (lf 123710025212113) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 69823216672815) (lf 1612349146718330950)) (node (node (lf 95118293082253) (lf 123155906297886) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128487) (lf 127557309087940) (lf 140203773255855)) (node (node (lf 117110136283269) (lf 136351522422836) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 1712273) (lf 2089087)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 123709890928797) (lf 3522869))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 9371810785588751483038) (lf 57731273498665)) (node (node (lf 113810124955783) (lf 1335363) (lf 113810124955783) (lf 113810124955783)) (lf 8560118005452542083208) (lf 1794243) (lf 2023651)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 12953460905) (lf 120960574849172) (lf 16980582625)) (node (node (lf 88521223348365) (lf 138553901154406) (lf 88521223348365) (lf 88521223348365)) (lf 7084382990303170461848) (lf 53332690001951) (lf 3195211))) (node (node (node (lf 10134610055) (lf 15771828248) (lf 10134610055) (lf 10134610055)) (lf 99517145063557) (lf 1859779) (lf 16712016101)) (node (node (lf 7674638256168252833928) (lf 16643981347) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009381) (lf 7449747535) (lf 17114800375)) (node (node (lf 7895918115861830975622) (lf 15033172035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447589) (lf 9076798001593970114710) (lf 3449251)) (node (lf 87421577519247) (lf 35738221977645) (lf 122609976598687) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 125354795368476) (lf 92919001325703) (lf 92919001325703)) (lf 88858040197222780681601030) (lf 14430101703) (lf 15906676909)) (node (node (lf 10182836931262867980292) (lf 11275165736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228243495) (lf 53331750395921) (lf 16980599003)) (node (node (lf 6789122479188201341064) (lf 15034122336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 14698569883) (lf 3490079)) (node (lf 53328528793629) (lf 139100905971885) (lf 1013431976714698912) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 88521357598865) (lf 106115691372719) (lf 13208364209916567142438)) (node (node (lf 918820095555379332) (lf 138549069316126) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331929608) (lf 127557309087880) (lf 1958121)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 97318524493969) (lf 14295916691) (lf 1720444884026638398)) (node (node (lf 981886983952621714) (lf 136354475212896) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297257) (lf 139103053717661) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 92369177608216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671490523280) (lf 11806208975238779502624) (lf 136904835916005)) (node (node (lf 927837191354310790) (lf 14362001443) (lf 927837191354310790) (lf 927837191354310790)) (lf 10994736881380318609442) (lf 6241755149) (lf 2056403)) (node (node (lf 118208171548823) (lf 123158187999296) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 1540282755513507910) (lf 16980385985)) (node (node (lf 6936696433977169445004) (lf 16912449643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819341499) (lf 52232909938719) (lf 3342667))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 125906229502117) (lf 14295801989) (lf 16712016041)) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 14027448519) (lf 17114783975)) (node (node (lf 10330320810210796666888) (lf 15435874371) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163571348) (lf 66526963769369) (lf 3211529)) (node (lf 122608365592731) (lf 68723839311917) (lf 8265145767599913156766) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707719) (lf 14430036103) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 14027448465) (lf 16846119099)) (node (node (lf 828750302635278472) (lf 1925332) (lf 828750302635278472) (lf 828750302635278472)) (lf 135802505322647) (lf 53332555816989) (lf 3375401)) (node (lf 35736342749201) (lf 9298023808194401632412) (lf 125909316706469) (lf 3539321)))) (node (node (node (node (lf 2483101701) (lf 117657408552976) (lf 2483101701) (lf 2483101701)) (lf 123705863954577) (lf 105015911309471) (lf 131407143297191)) (node (node (lf 25840603766799) (lf 12080021539) (lf 25840603766799) (lf 25840603766799)) (lf 101716705222823) (lf 12175328519692063703106) (lf 1941713)) (node (node (lf 30238247673863) (lf 123157516910646) (lf 30238247673863) (lf 30238247673863)) (lf 11879702673) (lf 8043744303020015894674) (lf 17114833145)) (node (node (lf 51129505521685) (lf 15301697636) (lf 51129505521685) (lf 51129505521685)) (lf 136902151184565) (lf 9298167940976811344028) (lf 3440961))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 1351843) (lf 106115557105825) (lf 1908967)) (node (node (lf 82209907429036952849072136) (lf 15301640227) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925293) (lf 14832738501) (lf 1728691)) (node (node (lf 100615985488019) (lf 15772155968) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 1540282755446259734) (lf 1144052860462039232)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845889723) (lf 123710025162959) (lf 3424599))) (node (node (node (lf 22541666164743) (lf 98966515908636) (lf 22541666164743) (lf 22541666164743)) (lf 8412490009117514285188) (lf 125907840311429) (lf 909419)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 16040714439) (lf 16577781943)) (node (node (lf 10330573015638421438472) (lf 1925315) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1499191) (lf 6241869851) (lf 3277079)) (node (lf 8191210140627843104918) (lf 103916399665309) (lf 12986944728738600517664) (lf 3539303))) (node (node (node (lf 11342520453) (lf 92369580261406) (lf 11342520453) (lf 11342520453)) (lf 127005875364007) (lf 127007486173319) (lf 13503516619794991923246)) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (lf 12819226767) (lf 15101206733) (lf 16980599005)) (node (node (lf 50029859676187) (lf 123159664394326) (lf 50029859676187) (lf 50029859676187)) (lf 9076653869361651925142) (lf 12839492372788972978204) (lf 3162411)) (node (lf 35736342732825) (lf 69823350956091) (lf 1062977070778040484) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 35736342700049) (lf 69823350956063) (lf 61029942616135)) (node (node (lf 6198790635083801870468) (lf 13087522846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 15638077637) (lf 16040714415)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 14027432081) (lf 16980353213)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 139103053766813) (lf 3178801))) (node (node (node (lf 11074084997) (lf 136349106503696) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 140200551833759) (lf 9076870068535266164902)) (node (node (lf 96217938927759) (lf 12886237248) (lf 96217938927759) (lf 96217938927759)) (lf 6789194545579406164104) (lf 1695939) (lf 1712305)) (node (node (lf 47832446984199) (lf 136351656640566) (lf 47832446984199) (lf 47832446984199)) (lf 12953460909) (lf 120960574963860) (lf 2089185)) (node (node (lf 86322065875085) (lf 15435915366) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184553) (lf 69825498701915) (lf 3293511))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 88255274414894044026257412) (lf 1614019) (lf 16712016101)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1053944579064430754) (lf 1695823) (lf 1024101)) (node (node (lf 118209782210711) (lf 1736899) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740197) (lf 1108007568553951382) (lf 3293443)) (node (lf 88521357615255) (lf 35738222026805) (lf 122610245099679) (lf 3293529))) (node (node (node (lf 84122371432583) (lf 14228357148) (lf 84122371432583) (lf 84122371432583)) (lf 56628003282983) (lf 56630687883271) (lf 1941613)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 8781650092566125265038) (lf 16712016057)) (node (node (lf 101715094462601) (lf 17046683715) (lf 101715094462601) (lf 101715094462601)) (lf 1396149973036613654) (lf 14967070931) (lf 3522841)) (node (lf 18144022470681) (lf 139101174472885) (lf 123710025212065) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 86871082516496) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 69823216672799) (lf 1612349146718330918)) (node (node (lf 112710479126669) (lf 125354929586206) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241161) (lf 114362498449544) (lf 9372022478413690945710)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416572945) (lf 15101206673) (lf 210015244632158)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 123709890863261) (lf 3359031))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (lf 7084274890716363292816) (lf 1581121) (lf 66527500754985)) (node (node (lf 927828394321764486) (lf 1597603) (lf 927828394321764486) (lf 927828394321764486)) (lf 8560118009301034123400) (lf 1925339) (lf 2023635)) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (lf 11879653521) (lf 1761367) (lf 16980582593)) (node (node (lf 121508719763613) (lf 139653412798566) (lf 121508719763613) (lf 121508719763613)) (lf 9150449853405433594024) (lf 69825498701903) (lf 3244363))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 125906229469349) (lf 14295867589) (lf 136904835899561)) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 6375989319) (lf 16712130791)) (node (node (lf 7896026202252887867526) (lf 15033983072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101716973625493) (lf 66526963769431) (lf 3514795)) (node (lf 122606218076311) (lf 35738221977629) (lf 140202699579551) (lf 3440993))) (node (node (node (lf 10268778631) (lf 126454307012636) (lf 10268778631) (lf 10268778631)) (lf 100617059377319) (lf 15503843527) (lf 16980484301)) (node (node (lf 86321931657363) (lf 15771959336) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 1513254010252525584) (lf 16980598971)) (node (node (lf 720660063086346376) (lf 15302557796) (lf 720660063086346376) (lf 720660063086346376)) (lf 135802102669463) (lf 16846119067) (lf 3522847)) (node (lf 18144022437905) (lf 139100905971869) (lf 15504023779) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 105562780467216) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677910169) (lf 106115691372703) (lf 1612349146650951718)) (node (node (lf 918828892453732493) (lf 139648580960286) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940892388331913224) (lf 127557309071496) (lf 1958097)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 11879702697) (lf 14698602707) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 1335331) (lf 1441187619047604256) (lf 15638257893)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (lf 1433773) (lf 14027432133) (lf 2056371)) (node (node (lf 100615582834823) (lf 125357211287616) (lf 100615582834823) (lf 100615582834823)) (lf 12550840499) (lf 1540282755513507862) (lf 2040033)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107355) (lf 69825364418591) (lf 3178833))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (lf 125906229436549) (lf 15369543813) (lf 1908905)) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (lf 11611185293) (lf 14966989007) (lf 17114783959)) (node (node (lf 10330573015638421454868) (lf 15436636262) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 828761849185206420) (lf 1549304248956297302) (lf 3293455)) (node (lf 122608365592719) (lf 68723839311901) (lf 9371954918371161129118) (lf 3359079))) (node (node (node (lf 9731907717) (lf 139648446742556) (lf 9731907717) (lf 9731907717)) (lf 127005875314855) (lf 15503777927) (lf 9298226494919463764140)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 15101206735) (lf 9372081034554964132026)) (node (node (lf 828750302635262088) (lf 16644735096) (lf 828750302635262088) (lf 828750302635262088)) (lf 135801968320663) (lf 68725987057741) (lf 3424553)) (node (lf 53328528793617) (lf 9298023808193998979228) (lf 128108474179749) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 123154966773776) (lf 1409392645) (lf 1409392645)) (lf 88521223381137) (lf 140200551866551) (lf 9076870068535266394310)) (node (node (lf 43432789811215) (lf 12080930868) (lf 43432789811215) (lf 43432789811215)) (lf 101716168335497) (lf 1695949) (lf 1941681)) (node (node (lf 47830433718279) (lf 125356540198966) (lf 47830433718279) (lf 47830433718279)) (lf 106114751766697) (lf 121510330785989) (lf 2089213)) (node (node (lf 51131384602653) (lf 15772450916) (lf 51131384602653) (lf 51131384602653)) (lf 101716973658265) (lf 9298167940976811278492) (lf 3506497))) (node (node (node (lf 2617368583) (lf 13087473688) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 12953559201) (lf 15638257833)) (node (node (lf 82209907429036952849055752) (lf 15302156388) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532079) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 118208171532435) (lf 136352327729216) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 135804653068487) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550824091) (lf 140202833862871) (lf 3473751))) (node (node (node (lf 13745036271621) (lf 100066027552796) (lf 13745036271621) (lf 13745036271621)) (lf 8412526037914533249156) (lf 125908377182341) (lf 1941739)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 13893165199) (lf 16577650871)) (node (node (lf 88520954929301) (lf 16643981379) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973036613654) (lf 14967087323) (lf 3375385)) (node (lf 8191210140627843104910) (lf 139100906021045) (lf 12986944728738600452128) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 98966650126366) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 127008023044231) (lf 13503584176538449985582)) (node (node (lf 117108525703317) (lf 14228553780) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 1712333) (lf 16980598973)) (node (node (lf 10404369013426366930962) (lf 125358687682646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9076626847213796245654) (lf 123709890978005) (lf 3195179)) (node (lf 53328528777241) (lf 35738356211759) (lf 1044961022799544484) (lf 3506557))))) (node (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 53328528744465) (lf 69823216705591) (lf 61029942616103)) (node (node (lf 1155085) (lf 14228373534) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 14027366537) (lf 140203773452495)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622097) (lf 1843409) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 123709890928845) (lf 3326257))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (lf 106113677861009) (lf 140200551768223) (lf 1908841)) (node (node (lf 113810124972175) (lf 548899) (lf 113810124972175) (lf 113810124972175)) (lf 8560118009301034123428) (lf 1794255) (lf 1071986469257216176)) (node (node (lf 84023517546408279781031942) (lf 138550679928886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879686289) (lf 117112082825364) (lf 2089153)) (node (node (lf 103914386186381) (lf 15772467302) (lf 103914386186381) (lf 103914386186381)) (lf 136902151184537) (lf 53332690001999) (lf 3342663))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 99517413531813) (lf 1630403) (lf 1908965)) (node (node (lf 7674638256168252850316) (lf 1335403) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1417261) (lf 5436465223) (lf 1024053)) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (lf 101716973740181) (lf 1108003719927611542) (lf 3326211)) (node (lf 105014166282395) (lf 35738222026781) (lf 140202699612319) (lf 3277149))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 56628540153895) (lf 12027664488512300269574) (lf 16980484325)) (node (node (lf 15944596496389) (lf 125355600674856) (lf 15944596496389) (lf 15944596496389)) (lf 3288719375) (lf 1712209) (lf 136905708339384)) (node (node (lf 101715631349909) (lf 17047249022) (lf 101715631349909) (lf 101715631349909)) (lf 101717107957927) (lf 16846151899) (lf 3293467)) (node (lf 18144022470673) (lf 139101174472877) (lf 15101305041) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 9663963152) (lf 1597575) (lf 1597575)) (lf 88521357631633) (lf 106115691405495) (lf 13208364209916567142438)) (node (node (lf 112711552868493) (lf 15771877406) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929636) (lf 1044949476048404616) (lf 1958125)) (node (node (lf 7822122132367603810436) (lf 139650057355316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11215841098488869093392) (lf 14430150867) (lf 210015244632126)) (node (node (lf 981886983952629915) (lf 15033262176) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184567) (lf 139103053717709) (lf 3424567))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (lf 8265006124671624773784) (lf 1441187619047702576) (lf 66527500738601)) (node (node (lf 927837190414786694) (lf 1736739) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 87421443301511) (lf 14228652096) (lf 87421443301511) (lf 87421443301511)) (lf 12953460881) (lf 52232775720983) (lf 2072801)) (node (node (lf 103914386137229) (lf 16643981419) (lf 103914386137229) (lf 103914386137229)) (lf 9150449853405433495704) (lf 69825498701855) (lf 3260747))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 125905424130181) (lf 15369609413) (lf 15638241449)) (node (node (lf 1812111379) (lf 16912449571) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 7449731143) (lf 16712130775)) (node (node (lf 7896026205551422750854) (lf 15301640259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996881045) (lf 53332287348761) (lf 3547567)) (node (lf 105014032031887) (lf 68723839311925) (lf 140202699514015) (lf 3490145))) (node (node (node (lf 11342520455) (lf 15771861020) (lf 11342520455) (lf 11342520455)) (lf 96218610196615) (lf 13893165191) (lf 16980484269)) (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 15101206735) (lf 17114816731)) (node (node (lf 828750302635278484) (lf 15436775526) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 9224371956933029675162) (lf 3178789)) (node (lf 35736342749209) (lf 139100905906333) (lf 8634112179769926238370) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 140200686117047) (lf 128108608413863)) (node (node (lf 918828892453707908) (lf 11274616867) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168335525) (lf 647245) (lf 1958065)) (node (node (lf 30238650343447) (lf 14228570166) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783057) (lf 14430134419) (lf 17114816703)) (node (node (lf 33537051025429) (lf 139653010145376) (lf 33537051025429) (lf 33537051025429)) (lf 106115288703145) (lf 9298167940976811344076) (lf 3375425))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 303139) (lf 1441187618913386528) (lf 128108608659625)) (node (node (lf 44533509398543) (lf 15033172003) (lf 44533509398543) (lf 44533509398543)) (lf 1417379) (lf 14832771277) (lf 1859795)) (node (node (lf 118207768879239) (lf 126456722931776) (lf 118207768879239) (lf 118207768879239)) (lf 12148170899) (lf 1540279456911376406) (lf 2040001)) (node (node (lf 8117414157133615939732) (lf 17046683755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845873339) (lf 123710025195735) (lf 3211601))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6641602578041397330052) (lf 125908377247941) (lf 16712016041)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 16040730831) (lf 17114783927)) (node (node (lf 10330573011789929414664) (lf 1925187) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 846776247694688404) (lf 1549304248486510616) (lf 3522833)) (node (lf 7010483411371519295630) (lf 106115557187765) (lf 1843297) (lf 3424615))) (node (node (node (lf 92919001325701) (lf 10603487262) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774343) (lf 127008023109831) (lf 1957999)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 11745419407) (lf 123709085573265) (lf 2072701)) (node (node (lf 1269787) (lf 16913170556) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 53332555702301) (lf 3457321)) (node (lf 53330676293663) (lf 1564735) (lf 130307497435301) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 140200551866527) (lf 9076870068535266394278)) (node (node (lf 9961593105863934074886) (lf 12214255651) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 101716705222821) (lf 1679555) (lf 15906513073)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 121510330785941) (lf 17114833089)) (node (node (lf 51131384569877) (lf 136354743648356) (lf 51131384569877) (lf 51131384569877)) (lf 136901614280873) (lf 9298167940976408625308) (lf 3522881))) (node (node (node (lf 2617434119) (lf 14228324376) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 7121298999747529801888) (lf 16712016103)) (node (node (lf 97317584773257) (lf 15435874339) (lf 97317584773257) (lf 97317584773257)) (lf 1925295) (lf 13758931085) (lf 1024121)) (node (node (lf 118209782145171) (lf 138551351017536) (lf 118209782145171) (lf 118209782145171)) (lf 6863008549520194945170) (lf 135804653068439) (lf 3227907)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 16845856923) (lf 123710025162911) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 1958123)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488437388) (lf 16040845519) (lf 2039929)) (node (node (lf 101715094462613) (lf 16644595832) (lf 101715094462613) (lf 101715094462613)) (lf 170428463505446) (lf 14832853203) (lf 3424537)) (node (lf 8191210140627843072142) (lf 139100906021021) (lf 12986944728738332016672) (lf 3244399))) (node (node (node (lf 10268844169) (lf 100066161770526) (lf 10268844169) (lf 10268844169)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 17114718439)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (lf 16040452239) (lf 14027432081) (lf 139105067049149)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651826838) (lf 123709890977949) (lf 3244331)) (node (lf 35736342732817) (lf 35738356211743) (lf 1062975421309026468) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27060f483ff0861 0x270e4b4854d12d5 0x271603280710029 0xdde1bb86af06fd) (w 0xdfe3af87ed0f99 0x41412883e906b1 0x2726199837a938f 0x272e082824b06b1)) (q (w 0x524e6c40d0e21 0x14e24e7c06d00f2 0x5643ae87510f72 0x274e2d5854f13a3) (w 0x27562d5854f0a71 0xf8c4ebc39906a5 0x1b542e4854093b3 0x277640087b893b7))) (q (q (w 0x1d744efc8010f19 0x5544f1c36113c3 0x279e2d789cc93cb 0x2ba3fcc7fb0ff1) (w 0x28c06242ff85fe 0x1d72051c4af012e 0x27ae29a89e993ba 0x1eec3a588030e21)) (q (w 0xbc07a80148e97 0x14924f6c5230a4a 0x48c1b049ef8d66 0x27ce36a854493e3) (w 0x20043ff49f58266 0x5fc07981b293ef 0x4a4097801493f3 0x150c356854893f7)))) (q (q (q (w 0x15262dd846b0a87 0x42c4fec4530a4d 0x275608c89d493ff 0x280648686671205) (w 0x280e4bb866712d9 0x104620884190589 0x180220cc21502e5 0x1492502c451049a)) (q (w 0x1c6c49f4a078206 0x1cb44a047238e46 0x1f2a391c723137e 0x1ffe3ff8a099002) (w 0x282e31f86cd0dcd 0x28361ce83a111dd 0x1b82507c54d0bbd 0x15a508c70f0c0e))) (q (q (w 0x1c7c49e4a1388e6 0x1c8e39189bb137a 0x28563ec87e50f79 0x285e36b842506f5) (w 0x114450cc6670bf1 0x287632785f89437 0x287e46d83911221 0x287c1c683a311b1)) (q (w 0x282650487b8943f 0x11c43114a218a66 0x28963e887ce9447 0x11c42a34a278f3a) (w 0x28ae2df85449453 0x242a516c44d0a45 0x283650688d70752 0x91c126899d0589))))) (q (q (q (q (w 0x11cc2a14a2f8476 0x28ce20087109463 0x219251ac9df0f2d 0xd4a51bc85b0206) (w 0xc741624a398d5e 0x28ee226852a863b 0x262251ec7010bf1 0x235a51fc6cb0d9e)) (q (w 0x1b9a520c8e10206 0x291632b8a438da2 0x291e485810312e9 0x5c2524ca350869) (w 0x40c4bc4a4b8206 0x1f243d84a4d921e 0x293e159849b0f02 0xd4a528c27306f9))) (q (q (w 0x295607b8a53866e 0x1b9a52bc0f70029 0x11cc00a4a598cae 0x2976123835894b7) (w 0x1e0e15987490f05 0xdea52fc50f0a49 0x9cc1bb4a618dae 0x17344fa4a63882a)) (q (w 0x17743ff89cc93eb 0x299e106816c94cb 0x29a607d80fd11f9 0x164c2924a37946e) (w 0x160c2c884ae94d7 0x235c1c888f494db 0xe741c388d894df 0x12d42494a6f94de)))) (q (q (q (w 0xb341624a718922 0x1e263fd878894e7 0x1fee466895f0029 0x14aa4afc4730a8d) (w 0x29d6226859101ea 0xd4a53bc33b0029 0x9b41bb4a7987da 0x29f620e82c494f7)) (q (w 0x11441ab86bb0a51 0x111c52d4a7f849a 0x2a0619582ae94b7 0x2a0e11d823d0555) (w 0x1e6c3f5c7ed0fd5 0x2a1e40087d4950b 0x2a2635686bb06f9 0xaca545c6d706f9))) (q (q (w 0x9dc15647818f02 0x29dc1be4a8d8c86 0x29de13a86db08ea 0x2a3e2ae84bb095d) (w 0x61628c81850add 0x2a463a887b90a69 0x4b400a4a938f96 0x3ec0ba4a95826e)) (q (w 0x221400a4a97843e 0x4dc096888590f2 0x27ec4444a998266 0x27ee54c88b51292) (w 0x228454cc6dd06f9 0x29e254dc23d047e 0xcac1564a798666 0x28d42184a9d8caa)))))) (q (q (q (q (q (w 0x1d443c68362953f 0x27b653689ec9543 0x262252bc10b14ad 0x10c42008a6d8e42) (w 0x144426084ae9547 0x95c01685270a56 0x17e42fe829705ae 0x23fc364897d08a2)) (q (w 0x1b343738983047a 0x12540128356954b 0x14ac2c784b707e6 0x144c2578015089a) (w 0x1af2553c6bb0a22 0x12bc19b8aa98ac2 0x1494229844d002a 0x295e52b8aa70a4e))) (q (q (w 0xe2413f82b5057a 0x654552839b073e 0x1b343738983047a 0x1134083852a954b) (w 0x144c25780150b22 0x219c553c9ed0a22 0x11c44c18969154a 0x15411e844708da)) (q (w 0x28ea552c6190c2e 0x14442578aab8b22 0x125425b852a955b 0x144c25789cf089a) (w 0x19d435349cf8a22 0x114424084af0b02 0x273c2938525089a 0x3c400a49cf888e)))) (q (q (q (w 0x111c4e78aaf8202 0x2ac6186881a939f 0x149a559c07f02d9 0x15842ce4ab588ba) (w 0x149c29289ed08b2 0x149c5478524956f 0x5fc4e24a8f955e 0xd7651a835c938b)) (q (w 0x2abe2878a8f0a89 0x20fc55cc3a111f9 0x57c55b8a949577 0xe2441b4a958a1e) (w 0xe8447a4ab7906a 0x1af255bcab7072a 0x4b4292833f0df6 0x2af62878aaf02be))) (q (q (w 0x24ba55fc40106bd 0x3b400a4ac18e6e 0x2a7c1af40ed81f2 0x3e40ba4a9f8802) (w 0x1dd43f6879a81f3 0x1b9c3638aba9587 0x185c552854f12ee 0x1742562c7290d9a)) (q (w 0x1bec2924ac78ad2 0x11b44e746fb8d7a 0x186c30b8055047a 0x9fc15a82bf05e2) (w 0x15411e83950752 0x185c3668ac50dce 0x2b26363884e939f 0x153c4e78acb8e52))))) (q (q (q (q (w 0x11442fe4acd954a 0x2b4637986bc959f 0x295c4f681091559 0x295e13f82b5057a) (w 0x2adc41a835b073e 0x8f4223842d159a 0x2b14373861900aa 0x11b442586170d9a)) (q (w 0x2ab6552854f139e 0xe6c3968ac91069 0x1b9c4e78aad1072 0x185c3668aa50a9e) (w 0xf341018a9e939f 0xe7c1c48a56954b 0x295e373823d0736 0x295c556cacb1069))) (q (q (w 0x154366844708da 0x2b1642586190c2e 0x151401780d10029 0x15842b385230a4a) (w 0x7dc4164ac98a1e 0x1d343df85329597 0x10042d4835f0f22 0x1eee3f687ba8e9b)) (q (w 0x101421a4acd9006 0x1fb43c74ad383ee 0x1c441af8ad59006 0x2b661f582c495af) (w 0x2b623bac7ed0ee9 0xccc1aa4ad987ba 0x2b762d4853295b7 0xb12338c6710bf1)))) (q (q (q (w 0x1c421efc3df07de 0x16bc2ef8adf8ffe 0xee42144ae1880a 0x1d1a571c1df03b2) (w 0xcdc07047478e92 0x17ec34e82ae8e93 0xb12572c39f049a 0xd541a9841b05a6)) (q (w 0x52573c3331392 0xce435e4ae981e6 0x1efe3e887be95d7 0x1d424a4aed8f22) (w 0x294e0798a5295df 0x1af2578c40115ad 0x103456b4af38dd6 0x2b1441f4af58b5e))) (q (q (w 0x288651085da958b 0x9fa504ca090bb5 0xb1214dc2f10536 0x2bb41b14af78de2) (w 0x16a408f853915f3 0x274e08c89d295f7 0x23b2c74f0ec9 0x76a39fc7410e7e)) (q (w 0x1840ac47418302 0x2bfe28a8ad095fb 0xd42580c7830fc5 0x1d3c3bc4b038666) (w 0x1e4e3a787928ef3 0x1e2a582c2710589 0x94c581474f8e9e 0x2c1e1c48ada8f17))))))) (q (q (q (q (q (q (w 0x126a3bfc77f0565 0xf5c16247ad8f5a 0xfa41ed82c49613 0x2c3649d885f1617) (w 0x2c3e3908729137d 0x1bbc2e381830add 0x2c4e02c815a9623 0xd4a58ac02d06a5)) (q (w 0x292455f4b1785a6 0xe245814a498802 0x2c6e1bf85e09633 0x17ea58ec3891391) (w 0x45c1b24b1f8ce6 0x8240fe885e9643 0x2c962068b209647 0x2c641a9802d15d1))) (q (q (w 0x2ba619983891616 0x1d843bbc7e50eed 0x2be657c85368ec3 0x176a57bc66315ed) (w 0x9ec5744b278b42 0x46c0ac4ae9847a 0x274e0f889d29653 0x1e6c3afc7ed0ebd)) (q (w 0x2cb61ff83649657 0x2cbe2d48a0915b9 0x2c0214dc23d0535 0x1c44177867b07f6) (w 0x1ee456e4b018e1a 0x1fd43b747518ea2 0x295e2368a568edf 0x295a598c6f7161d)))) (q (q (q (w 0x185c02a86cd088e 0xe7c3734a578c32 0x176a599c6170d9a 0x11742fe4b358f96) (w 0x1ee63dc8536966f 0x56252bc2bf14ad 0x1b9a59cc4371656 0x295c13f8b3b8712)) (q (w 0x15411e86cd1666 0x2cbc4bc4a578c2e 0x2cce2bc82090e42 0x2ccc59ec47112d1) (w 0x25dc56289cf08c2 0x2cf2599c72914ae 0x118439089790e9a 0x2ba448b89cf04c2))) (q (q (w 0x1544b98b3310ca 0x295c5608a57088e 0x2ba6212871894af 0x25dc52b86c711f9) (w 0x27b442f4b338e52 0x2bec49349ed9276 0x111c5534afb930e 0x2bea553c055047a)) (q (w 0x98423084710d8e 0x2bee3948ac5139e 0x2c3a59ec08b018d 0x2bee57d8b3f8d8e) (w 0x24fa5a0c327018d 0x2d0e39486c70e6e 0x1d725a2c45d0a55 0x1b244d047518ea2))))) (q (q (q (q (w 0x209c285849508a2 0x1d440ad805900c2 0x21cc0748209161e 0x11844c3846d154e) (w 0x2d0c59989cf0c2e 0x9d447889b5158a 0x3a6238872915f6 0x1d4647185a911e5)) (q (w 0x2d0e289833b0d79 0x3d45a3c17f01c1 0x2d2e20f87189693 0x16a45a6c721121d) (w 0x15e43e585db169f 0x1ee442d880103fa 0x2434484811f154e 0x118457d88f511fe))) (q (q (w 0x295c3948ac5139e 0x1ee6599847108da 0x142c35386650df1 0x10dc181830d1026) (w 0x1f3c3e8879d0ffa 0x15e41ea8b4f0bb6 0x23dc553820910b6 0x186c47f890911ae)) (q (w 0x11b452b8ac5139e 0x1ee41c7839308e2 0x2ccc30b86cd0dce 0x3a4486438f8d8e) (w 0x3a63948a57071e 0x1d3447f84771579 0x23dc38d82bd121e 0xe9c486890904fe)))) (q (q (q (w 0xe5455b83a10752 0x1b3411e82610dce 0x185c02a844708c2 0x3a40a889cf0c32) (w 0xe3c55c80e8871f 0xe3e30b86cd0dce 0x3a430cc3950dcd 0x1dca3dcc6cd0c2e)) (q (w 0x1f406447cf9002 0x75c4e2816c8ffb 0x224c41389c58266 0x19ea52bc1f70416) (w 0x16bc38985df0996 0x1fdc3ee89c51126 0xf1441382b30efa 0x10d454f830d0612))) (q (q (w 0x111c11e80ed14ae 0x10044d988cf00aa 0x1e5c230874d130e 0x200c3c688010f96) (w 0x98455f878f0fda 0x10d4186882681db 0x21cc07681e3043a 0xb8417b82f5154a)) (q (w 0x1e5c1d4827f11e2 0x2afc3c688010dce 0x98439b893f0802 0x2c3c4938055047a) (w 0x273c30b86cd0c06 0x1ee4394838f01d2 0xe3e1d486e681db 0x2aba3bec50f0a89)))))) (q (q (q (q (q (w 0x1af23c6c44708ee 0x3b21dfc3bf077a 0xbdc060478f8d8e 0x20063788b4a8f73) (w 0x5d24e2c2f7015d 0x2a961d48a578106 0x1c62553c30d086d 0xbd43c68a8f152a)) (q (w 0xe541d4827f057e 0x1b3411e86e70a1e 0x186c30b8055088e 0x3a407686f70bae) (w 0xe8437340ed88ee 0x4cc57a887c8c37 0x3b43c68ab7121e 0x186c48488fd0dce))) (q (q (w 0x154366823d04c2 0x1e3c07481510c2e 0x23dc3a68b4c81db 0x2adc1d083a711fe) (w 0x5444e7846104c2 0x1b9c076878f01d2 0x2c22074c6cd0c2e 0xb4c1f940ed87c2)) (q (w 0x1e3e19687fc8f1b 0xfc61f882b907e9 0x17aa1aec35d0869 0x143c29343f58b7e) (w 0xf540fd84368ffb 0x16d42028710939f 0x2a5617b80b2951f 0x293a557c0a50191)))) (q (q (q (w 0x200a0bcc17902f6 0xae4215417b8fda 0x17b43114ab9856a 0x52a55ec6cd0c66) (w 0x6f2562c0050006 0x16ec2a04af58116 0xccc58a8b1895f7 0x9143b7877a9613)) (q (w 0x145c2a342458566 0x1fea3b7c6dd027e 0x26d40764b15827e 0x1541be4b3387ca) (w 0x17b430f4b4b80a6 0x2d4617a8282969f 0x2d425a9c04702e5 0x151c1be837b1696))) (q (q (w 0x941aa4b518272 0x27325aac0ff02ea 0x200c38a4b578b6a 0x1c5630687d70fda) (w 0x1f620bdc17b0fad 0x4e454d47d98fca 0x1f3c3ea47e596a2 0xbc409a82828f9f)) (q (w 0x1f561bc837b047a 0x5e207cc07901f1 0x18cc373409b8136 0xecc3c641798d9a) (w 0xc023c6c35506a6 0x9ec1bc4b51814a 0x2d6e0c083c096b3 0x2d7636b841706f1))))) (q (q (q (q (w 0x2d7e011802506b1 0x29ca5b0c6bf12ed 0x1243114a7385e6 0x2d96081852696c7) (w 0xd525b3c6b906a1 0x143c5b24b698d72 0x1d1e3a3800096d7 0x187a5b6c2671351)) (q (w 0x16dc2a14b6f8da6 0x2dce023837c96e3 0x77a5bac27d06f9 0x2840644b77814a) (w 0x2dee1d9842a96f3 0xfca53ec42314f9 0x9541aa4b7d857a 0x2e0617c837896ff))) (q (q (w 0xccc4e482f506f9 0x1aa437682c51707 0x2d6636d8b58970b 0x2dea5c3c6db1391) (w 0x124a5bdc9c91706 0x2c5c1aa4b8988ea 0x14001814e962f 0x20143df853a9717)) (q (w 0x1e7e3d0879e971b 0x77a219c8070866 0x2e3e210837705ee 0x14d25c8ca7d1391) (w 0x2dea5c9ca8f159a 0xccc1a98b8315ce 0x2e4636b8b90972b 0x105e20b86d71391)))) (q (q (q (w 0x96a5cbc0a709c9 0x2e661aa852708a2 0x2e6e023804d0181 0x2e760058003021d) (w 0x17e23ebc7ed0fad 0xb123f6c669089e 0x18721ecc3e707b2 0x9c29343e78bda)) (q (w 0x2e8620a8376973f 0x285a3b6c7a10ed9 0x53a50bc3330262 0x1c425d1c333066e) (w 0xb5412d4ba58b6a 0x138c17f4ba78052 0x2a560268a9485ff 0x2e9a4e2c04d1389))) (q (q (w 0x8f41404ba78476 0xcfe11f833e8503 0x1a3237ac6630de9 0x111c23f468d8cbe) (w 0x17be22585ee88ff 0x117a28dc4490a35 0x8f413f445f888a 0xa1611e828484ff)) (q (w 0x19d2141c23d0505 0x8ec12d46758cba 0x95e11d825684b7 0x97a12ec23b04b9) (w 0x8ec12c425f8476 0x2c763688b1c84b3 0x105a5d4c6cf0dcd 0xe1c50b44178706)))))))) (q (q (q (q (q (q (q (w 0x29ce11d8a72942f 0x9aa4ecc0fb13b1 0x110c233426b8472 0x11a6221846888cf) (w 0x19ea33ec65b0cf9 0x504531467b8cb6 0x2a5e1cc8a9694c7 0x2c32546c06f1519)) (q (w 0xe245844b0d914a 0x29161c98a449613 0x29da5d5c1231659 0x12ac5644a77888e) (w 0x2b9e5c18ae69593 0x1f924f6c92d13d9 0x3c05147e586b6 0x1d163a280008147))) (q (q (w 0x239ec73d0001 0x1dec15940018e86 0x1d0e3d4849a8567 0x126a3bdc7ab0935) (w 0x1ec424d47a98f5e 0x126e3d9849a8f57 0x1daa3b1c7d10ec5 0x1e843b4476b8fa2)) (q (w 0x1d5e3d087568ed3 0x1d0a159c7f50565 0x1fdc39e47438fea 0x1dee3fb877a8e7b) (w 0x1e8a3b8c7e70ee1 0x1f9c3e147a18fce 0x63f080008f47 0x1d523d4c7e10f51)))) (q (q (q (w 0x1f243b347558f92 0x1e963e487a48ecf 0x1d123d7c7c90f89 0x1f243d547458f92) (w 0x1e1e3ca87868f57 0x523cac95b0029 0x112400a44a5894a 0x111622280148893)) (q (w 0x523d8c8a90029 0x110400a47b392b2 0x111e22380148883 0x52225c44b0029) (w 0x12ac00a449f893e 0x1f0e46f80148957 0x523e2c9510029 0x24b400a47c9928a))) (q (q (w 0x1f864b180148fa3 0x523f3c9670029 0x245400a47f59292 0x22a64aa80148fef) (w 0x5241ec83d0029 0x23ec00a48df929a 0x205e40b801491f7 0x12ba00ac8630029)) (q (w 0x22b425740138026 0x2600484ae90c7 0x218a007c00f095d 0x23243ca44af9192) (w 0x17be12085ee8f2b 0x1eca3d8c2350f61 0x22ac22047b3918e 0x112e120844a8883))))) (q (q (q (q (w 0x1f0a431c38b14c5 0x22f43e247c39132 0x22b645887c88f8b 0x1f823e8c8a50fa1) (w 0x23543f347e191a2 0x1fd645a87f48fcf 0x22a23fbc8a10fed 0x20c441e48a99182)) (q (w 0x237e45c88de907b 0x205a47dc89d11f5 0x215c00a48119022 0x205e3548ac8802b) (w 0x2b9242bc1f715c1 0x22944f649158c9a 0x1f9636e87e4925b 0x1122051c0030145))) (q (q (w 0x1494295851308a6 0xf3c43949458b12 0x114424a4949879a 0x2546283894d8c8e) (w 0xd5458b802504b5 0x3c00987fa92ab 0x12524acc9b10012 0x256e323850708aa)) (q (w 0x258e09a812b0889 0x188a4b3c3ff13e1 0x27c613a89ed8db6 0x298e403879306c1) (w 0x2b26091840d16ae 0x17ec19a866b07e5 0x9345b4835906aa 0xb3412f4ae18c92)))) (q (q (q (w 0x9dc3218a8d0556 0x93419b835495cb 0x298653e8a60975b 0x124a5d7ca850861) (w 0x25b25d8c5070caa 0xffc4944bb38d82 0x92c1aa4bb5880a 0x216a5dcc333176f)) (q (w 0x11225ddc3cf07aa 0x2682544ca8904e6 0x2efe35f8bbd8d82 0x281c5e0c5130889) (w 0x1b0c4814bc38a56 0x26c0e14bc58d82 0x26e0e1809d0382 0xdf204ec2750c3d))) (q (q (w 0x2f1e36e81471736 0x6f25e4c02d06a1 0x2f361ac8bcb974e 0xc5e19183170589) (w 0x22b2191c5a50e21 0x1ad43844bcf81e6 0x2f4e073815a97a3 0x2d6a5eac2670c19)) (q (w 0x8dc1474bd7866a 0x4f40704bd98472 0x5fc19b851717b7 0x43ad4bdd81e6) (w 0x46c3a34127824e 0x2f7e08983608eb7 0xe0c0a2841506f5 0x176a5f0c6dd0666)))))) (q (q (q (q (q (w 0xe0c5814be38b4a 0x2f9e05380c697cb 0x2f8a000c0010eb1 0xb3412d47598ae6) (w 0x2fa625f809697c7 0x2fae40a820f10bd 0x164c5f6c1090a49 0x5525f8c50f17df)) (q (w 0x18425f9c11301ca 0x42c2204bf584ce 0x12ec4ac4bf781ee 0x276e23589da97f3) (w 0x25625fdc58f1459 0x1d125fec5cb0b8a 0x4c3e84bff81ca 0x1512600c009001e))) (q (q (w 0x3c3f34c038222 0x32a602c9b90012 0x2de2603c08900ea 0x22c0604b7980d2) (w 0x2f8448e4c098142 0x10243884be1926a 0x302e5d380ca8813 0xd82606c47110d9)) (q (w 0x50c5184c0f822e 0x564073875a9463 0x22423adc15b17e6 0x1db40e04c118b5e) (w 0x30564fb87109827 0x257a60bc0e30a49 0x172c2a14c198286 0x50c239800f1837)))) (q (q (q (w 0x160c2c884530f8a 0x267428785250a4e 0x301c5bc87fa983b 0x304660889bc983f) (w 0x308609e81430ff5 0x1c4a58ac1471629 0xeba611c2e505d2 0x30961ac83570666)) (q (w 0x1d0e27687430f69 0x1ed636c84710a81 0x309e199838306a5 0xd8a5a8c42116a1) (w 0x1d943c981590512 0x197c17c8ad89853 0x5143be4c2b847a 0x4fc3f04c2d8dba))) (q (q (w 0x1e1c24d4c2f828e 0x30c631d86a68f0f 0x3092000c00101d5 0x10430840eb8486) (w 0x1334268860a8083 0x13461f28c26899b 0x1fca01fc03f0081 0xf9458140418eca)) (q (w 0x1cc44884c338706 0x1f1c072857a986b 0x30de3d687a90e7e 0x30e64b087311255) (w 0x1c4261dc65b0e19 0x1cc44a04c3d87f6 0x1c9c4df4c3f8e3a 0x70a620cc3f127e))))) (q (q (q (q (w 0x1b82172c2e505ce 0x142c35340418082 0x1872621c63b05cf 0x132c3864c4588e2) (w 0x10c2623c5ad0bbe 0x143c5f64c4987f6 0x313602a85429897 0x214a627c0310889)) (q (w 0x245a628c8871896 0x312c4354c5394be 0x15c4360857912da 0x315e07b87c498ab) (w 0x151c4ff852508e6 0x316e0888c598a1e 0x55262ec91d0dba 0x317460bc50f182e))) (q (q (w 0x154c37087f30eca 0xf1c3c04c5d8ae2 0x100402f84310e8a 0x1b5407189a302b6) (w 0x22ec4cd8c590a4a 0x44c088850f129e 0x2fc44358c170236 0x1b843f9879f0eca)) (q (w 0x15c42a983050612 0x1cfc02f875a98bf 0x311c08d87ad0936 0x27dc5128c1717e6) (w 0x1fcc3f487f10eca 0x21ac2b985770dc2 0x24d438f8bf11346 0x266c2a98c5d18be)))) (q (q (q (w 0x2fce2b8894f1176 0x25b2594c05b1651 0x24d25f9c9a117e6 0x2fcc1048c5d8e62) (w 0x2fce3608c551342 0x1f1262ac77d12d9 0x143c0a3813f13fe 0x25b436e8c5518bf)) (q (w 0x99c00f829098c3 0x1b6402f899902b6 0x4440898c550e8a 0x30a4594894f1176) (w 0x1de445d899b0f02 0x2fc44354c638eca 0x10c41e483c71342 0x318448e8c6307f2))) (q (q (w 0xc24182820912da 0x154c37087f30f3e 0x1fc451285db0b42 0x2fc62a982090dc2) (w 0x176c20b85af1345 0x1b843f88a2518be 0x24745f0888d0aa6 0x1b642a54be1926a)) (q (w 0x99c3e2899908fa 0x7c435829117ba 0x5c02f815b0eb6 0x2ca44a788bb0e8e) (w 0x45c44681130222 0x99c2338610803f 0x1e9c62a86d91332 0x25b42878111003e))))))) (q (q (q (q (q (q (w 0x30a426485a11652 0x2a1c51285db0bc2 0x1fa43f887650ef2 0x2f842a986e10fe6) (w 0x1f1200fcbf112da 0x13260048013001e 0x22340848bdd1839 0x7c0fe81f110d6)) (q (w 0x7e3608bf312da 0x314a3adc67f0e31 0x2f8642e89170212 0x2fc643a8c4b12f1) (w 0x5525f9c10b0fc1 0x1fbc3704c1d8082 0x234459947778eee 0x38c0754b3387ca))) (q (q (w 0x14a2075c15b052a 0x3092614c50f0212 0x8ec6274bcb9796 0x10dc54286e0989f) (w 0x314e0a28380950b 0x315608885a10a85 0x5443b2877901d5 0x24ec60040eb850e)) (q (w 0x317e36e877c9803 0x250a630c3d51509 0x12ec2ce4c638efa 0x13e40634c658a4e) (w 0x316c60b4c67814e 0x1fcc3b2896d182f 0x154c10486d50dc2 0x31a6009844698b7)))) (q (q (q (w 0x27fc4ed8541001e 0x25b428785830b22 0x267445e8c6110d6 0x15c42ed85a10daa) (w 0x1fc4512820918b6 0x268262dc5530dc2 0x24d400f8c5b0e3a 0xb2c1224c5b8d82)) (q (w 0xe0402f8261051e 0x1b74199814501d6 0x1014201891d111a 0xec462d89a30802) (w 0x1e7c3bc843507ee 0x2a1437083c30fe6 0x154c1a089350412 0x1b0445d899b003e))) (q (q (w 0x3ae3f1867a803f 0x91635f87311341 0x142c6038b790f89 0xec600487c48597) (w 0x207c5ee832f0595 0x91400f42cb911a 0x139c249401f8d82 0x1f342d080450bbe)) (q (w 0x14942a080d1088a 0x3164291875f13fe 0x25b445e850f182e 0x11c436c86270aa6) (w 0x7c317862d1332 0x176c1bf8158848b 0x15042a385a10222 0x142c40f4b798a1e))))) (q (q (q (q (w 0x2de402c80610926 0x154c122857112da 0x266423886d90c4e 0x91600f862f0c5a) (w 0x81c43582cb1269 0x78c0fe820903e2 0x7e00f862f048a 0x1e02122c3c91891)) (q (w 0x187a165c3050612 0x1fd25bcc68304f6 0x260c0098009001e 0x312635d8524982f) (w 0x7c62cc6c112f9 0x10d45618292803f 0x1b7458a85449587 0x3dc58b8b9898b7))) (q (q (w 0x3042630c9ff066e 0x15042a186d50286 0xebc63087fb08e6 0x27fc46685a118b6) (w 0x51c2a34c118a1e 0x2fe2635c6dd08e6 0x1494293856908d6 0x4fc07b80e10ede)) (q (w 0xccc62d8c6b0ff6 0x267a5fcc50f13fe 0x31b600f8c5b8d8a 0x293a637c71d1375) (w 0x1e6c2184c71987a 0x2cac0ad4c738ebe 0x31d637687089657 0x1e4404c876b0385)))) (q (q (q (w 0x8bc08b8b250192 0x24f420081511122 0x30845fe8542845f 0x8bc31d8b6c97fb) (w 0x209428580690926 0x8be49e8303061a 0x1e5c5b6c9df06c1 0x8bc63bc4351843)) (q (w 0x11cc5fe8891022e 0xebc2008c610ff6 0x27fc5f78bfb124a 0x25d42878c1117f2) (w 0x31b44dd8c6f137a 0xa1c2eb8151127a 0x8be00f8985119a 0x309a3e7c7cf0525))) (q (q (w 0x26ea5fcc3e30212 0x11342934bfd8d8a 0x267c3988bfc9823 0x1ed628787b498db) (w 0x8ba63cc6770e19 0x2c92117c01f18da 0x278608b815913c2 0x31b631d84710925)) (q (w 0x31ee27884fd12b1 0x2c9463ecad513cd 0x38c2ae852498ff 0x1d9434081530baa) (w 0x279c13088070c4a 0x320638585d718fe 0x2f74197850b183d 0x21c449e8891104a)))))) (q (q (q (q (q (w 0x7f410481f1040e 0x7c4c2822f03c6 0x10d41448b24803f 0x1d0a117c79f0f26) (w 0x96a144c5730aee 0xcbe1c48b031612 0x10d2592c6830c49 0x2ae41974b2b9656)) (q (w 0x1f6a197cb1d16f6 0x4c60247db8f26 0x3c1d84b7b9372 0x289c2ed43b1933a) (w 0x25942e68882980b 0x17142e58c00983f 0x99c3e786109907 0x1d840ac47cf8c56))) (q (q (w 0x15c42ed47618526 0x321e2bc85da990b 0xc6619283190589 0xc9611f823b06a1) (w 0x32260ad837f0bbd 0x322e084810b0029 0x424645814310a5 0x11ac2398c68991b)) (q (w 0xd5c16b867498d3 0x2fe0d680bf0d4e 0x223439486c51125 0xd5c5d381b2991f) (w 0x324e18d80c69923 0x2fc6488b0b0362 0x1f9c05fc33701b2 0x124c26f84e100d2)))) (q (q (q (w 0x2dec63485410a8e 0x2fc429384bb0b06 0x21d428789ff0212 0x25e428589b911aa) (w 0x1b9436782871052 0x325600f87210e52 0x138403480bf0fed 0x151c24985d509be)) (q (w 0x160c2c88c690a82 0x248c5f088a10212 0x142c28789ff10ba 0x1a405f87e097c3) (w 0x124c2ea84df09c2 0x26d463485410a8e 0x11342c186c511a2 0x175c084852714be))) (q (q (w 0x143c4ff86cf050e 0x32043da40bf8a16 0x201c4368c0d045e 0x217c63f89cd04ce) (w 0x103408b850f0b5e 0x26641178c80981b 0x31a413388070a82 0x11342c18c7f139a)) (q (w 0x297c45e899d126a 0x303408480bf0a4e 0x175c5f08117081a 0x27fc2d786cf050e) (w 0x1b1441340bf8a1e 0x25da05fc0bf103e 0x2fc5f0c96d0d8a 0xe243948721192a))))) (q (q (q (q (w 0x2fe00f8c8f0dca 0x32064d186c5161d 0x1b144934c958e42 0x65c0a94c97923a) (w 0x45c3b6822f0382 0x201c5194197881a 0x1d743cb89c1032e 0x16bc08b840d16da)) (q (w 0x24d4362893e832f 0x325464b8197045f 0x3dc22341978e52 0x323c1c48196992b) (w 0x323e3948be0832f 0x2fe00f8197017d 0x7a0cbc50f13fd 0x172c2a04c998e42))) (q (q (w 0x11346344c9b88d6 0x149c3be85470ad2 0xcdc07b813d01c2 0x1fda64ec1970a1e) (w 0x143c0cb8c9d1832 0xd5a64fc8a11246 0x1a42494ca1866a 0x29c422f84909947)) (q (w 0x329e3e985e0994b 0xe243678c9f122d 0x1112654c0bf003e 0x3234293844d095e) (w 0x15042a385c5027a 0x143c64d8197037e 0x322e07b8c8a991b 0x542238583095d)))) (q (q (q (w 0x2f744378c9c9957 0x11346554cad8022 0x3234645852714be 0x32b42878c9b032e) (w 0x1ca43f04c8d8d9e 0x2db43cb843107aa 0x4f43e887e70802 0x32b636785470222)) (q (w 0x32be3e286c50fc1 0x1df42b484a30b39 0x4f40708c9d14be 0x32bc008833701ee) (w 0x32340ca81970bae 0x32c6367850f1832 0x111c11f8af3095d 0x198437d4af38896))) (q (q (w 0x4419b80f7193a 0x32b46588bfb15e6 0x65c64d8c19191a 0x2db264ec6cf0a1e) (w 0x1d42494b6d8802 0xbe413f4cad8a16 0xb12658c6230c3a 0xc9c0188b0d1942)) (q (w 0x30c0658495014a 0x142c03a81050112 0x24ec40a885f17d6 0x142c2494b0d800e) (w 0x323a650c06917d7 0x2fc64c8ca9193a 0x1ca464b40bf803e 0x1752647c01f0712))))))))) (q (q (q (q (q (q (q (q (w 0x1504249855d09e2 0x269c2c18012992f 0x31fc4464c9990da 0x326413387cf1346) (w 0x11ac655892d061a 0x113464b846108e2 0x322c042852714be 0x1b3c14385d702a2)) (q (w 0x65c2878061016a 0x2fc40848c0c925b 0x11464b8a5f18a2 0x175c49684730a8e) (w 0x1af2496c50f0d9e 0x12b440b8bf18bde 0x113464b859d08e2 0xcdc07b852714be))) (q (q (w 0x175c0428caf0022 0x6540cb850f0d9e 0x12b42b38bf0902f 0x297c2ea8625068e) (w 0x124c64b84f10d2a 0x15042a3804500a2 0x1ca4496881708e6 0x1b3c14385d702a2)) (q (w 0x1b94390850f016a 0x24b633085ee902f 0x122a5f8c0851949 0x13c4606c493004e) (w 0x151c2a185150baa 0x31465f880050292 0x18418687cf12dd 0x24dc1338c7e8f9f)))) (q (q (q (w 0x11c43e788811282 0x117c24547cf88c2 0x175424e84f1192f 0x1142a385430a2a) (w 0x1f3c6288003194a 0x175c0a8872112da 0x205c05a86cf050e 0x7c3728389191e)) (q (w 0x1c8464e47cf817e 0x245c40bc6cf193e 0x314600f83890f9e 0x25e463bc40118ed) (w 0x2b0a647c5470222 0x25bc20082670c56 0x32c41d88ac392f2 0xc3464786b70a2a))) (q (q (w 0xec60028061050e 0x320c60085150a81 0x303427884fd0762 0x2d4143815117e2) (w 0xc34561896c816b 0x188c1d8c92f00c2 0x306465286b7008e 0xec205ac0b50006)) (q (w 0x1b3c39080b508e2 0x2fc3e7881718a2 0x2d600f83890dca 0x2d405fc6510dcd) (w 0x149a05ac01f0d9e 0x1b3c05f43b181ee 0x205e5e483528f9f 0x1bd2561c0450919))))) (q (q (q (q (w 0x145c2244bc98ac2 0x176c3ff870c97e3 0x314627385dc8fff 0x2d600f87370169) (w 0x20546568ca10fa1 0x2c342234c8397ba 0x2f744528c8308e6 0x7f459188810ca2)) (q (w 0x2c3610381f10412 0x1b3c2878c191919 0x2d439b8b0c9907 0x2340de40b5803e) (w 0xc6c05280c6961b 0x4245858352991b 0x3266362897c991f 0x327605a8987016a))) (q (q (w 0x327e4be86c5130d 0x7e00f87291939 0xd8264ec1171111 0x177a652c11707fe) (w 0x131c30544cd899a 0x13362668ca98996 0x32c05080890fa1 0x1cc3e84cab8192)) (q (w 0x84063407380ce 0xc2c21b40218192 0x32be1368378995b 0x2cb2659c5c30a81) (w 0x242234b2d822e 0x149c2c3857d01a2 0x1bd265ac0530a46 0x166a38bc7170776)))) (q (q (q (w 0x1fc22cdc59f0942 0x114412d459f944a 0x76417d80ae996f 0x137423f4cb983b6) (w 0x32f6238876e9977 0x32fe03c80ff02e9 0x2d8a5bac6db16e9 0x9459b4b63808e)) (q (w 0xdf402381709983 0x33162bc88f09987 0xdda549ca930bb5 0x1c40ba4cc784f2) (w 0x332e31c86e69993 0x1b9a666c06d0891 0x4bc0b94ccf8c96 0x334e2b88a9299a3))) (q (q (w 0x17d601885f504b5 0x33560b7804502e9 0x17f265bc453196d 0x2c5c12d4cd796d2) (w 0x14a266dc35519b3 0x94c2fd4cdd8a22 0x1b645a74cdf8cd6 0x1874074861e99c3)) (q (w 0x33962f685fa99c7 0x18cc673c5ed0bf1 0x29417880c099d3 0x2e0617e8b8099d7) (w 0x33b609d81410f85 0x14aa677c50f0a8d 0x1441414cf1996e 0x33d656f85da99e7)))))) (q (q (q (q (q (w 0x1b3431985ed19c5 0x33e6025814a99ef 0x122a50aca150c21 0x143c2914cfb88e2) (w 0xa601480c099fb 0xd5267fc4510a45 0x103c5394d0199e2 0x341617882829a07)) (q (w 0x702681cd031605 0x5ec38741998332 0x1e2e1f4878a82f7 0x33ba683c10516fd) (w 0x7340da4d09828e 0x47c29b41c98392 0x34362f686bc9a17 0x2592687c4530a45))) (q (q (w 0x14944a14d118802 0x1db420681c09a27 0x34564f385af100e 0xd641a98337189d) (w 0x346610481549a2f 0x110268dc74b0a75 0x343c2928d1d81a6 0x1d2a68fc5630ad6)) (q (w 0x250a690c5a90802 0x16d45c64d1f9a3e 0x2e362218123151e 0x14aa68ec1011a39) (w 0x34960838d2388a6 0x253a693c6c311f1 0x2fdc6934d2988a2 0x1c7468884309a57)))) (q (q (q (w 0x3382688c7090786 0x2b644a789530d06 0x1b0431382611422 0x1b841af894711f2) (w 0x1fac2008add0d86 0x25944ef89dd13ee 0x344438e87970f36 0x255c45584430e12)) (q (w 0x3386360894e9423 0x20ea688ca110cce 0x34442a985251a3a 0x34b635f895c9a23) (w 0x1d6a697c4530881 0x9544a7475b8da6 0x1b0c47c86c106ae 0x34ce236861c9a63))) (q (q (w 0x259269ac6d30d0e 0x34e62008d378e3a 0x64269dc6bf12c2 0x64269ec335066e) (w 0x1d2a69fc3b507da 0x35062218add0b52 0x34ec69b8d438a9a 0x258269bc9131256)) (q (w 0x34de69b8d3b8d7e 0x27d2609cc130f81 0x114467049f58a1e 0x34742878d458a4e) (w 0x252c69b89471286 0x88410b818c9a6f 0x352636c8c449a8f 0x304e2218c130a75))))) (q (q (q (q (w 0x2514696cd2d12c1 0x22ac6a380d31286 0x20c1d64d478dbe 0x2f0c06c816d02de) (w 0x14ac45584530882 0x34dc6a386df1a3a 0x250a1d6c9431a3e 0x352e4b08d478b12)) (q (w 0x353600980090881 0x34dc1d685891a75 0x1afc6a543ad9286 0xed41f181909a6f) (w 0x353e35d8b649a97 0x352c6a8c3531a2e 0x253a6a5c3991a3a 0x8540b74d53849a))) (q (q (w 0xd4c4ec83b5031e 0xe646a580d901ba 0x1e40ba49d99a3a 0x87c10a818c9a97) (w 0x352e2208d4b1aab 0x32c26abc6d90a8d 0x253c36c84710bda 0x189c316862f12a6)) (q (w 0x11442934d5991ba 0x357616b82569ab7 0x21826afc08302e1 0x1b645144d6182fe) (w 0x2fd62218bf49453 0x1b0c47c89d91285 0x1b821d6cd1f075a 0x35144a1428d851a)))) (q (q (q (w 0x2fdc12a844101be 0x2766360894f1286 0x11042c9845d0a51 0x1aec19a83370322) (w 0xf945fb89d906ae 0x1b044b0894f1286 0x28a44a949d98d7e 0x276668f89d89a8b)) (q (w 0x1c226b1c4710921 0x303464b4d658b26 0x34c0838440992f 0x27664ec8d269acf) (w 0x35a606f8bef1285 0x33826b5c72f1a75 0xd4c1ab83af049a 0x24ac36f84310786))) (q (q (w 0x199c22886009adb 0x251c3138d59049a 0x27743f58d0b0dc2 0x34e46b687970f36) (w 0x154c360894f1286 0x21840fd8d6b1296 0xeb441d84431ad2 0x34ec4ec892b1226)) (q (w 0x220a69cc0dd01a6 0x34e46934d619ac2 0x143c2c48d0e9a73 0x34c469f88f89ad3) (w 0x34ac4a24d318d86 0x92c1d749459156 0x250a695c35306ae 0x34c24a2cd3b128a))))))) (q (q (q (q (q (q (w 0x359c2c98d110d6a 0x251c287844110c2 0x34aa69fc4011a86 0xef41da8d2717ee) (w 0x1b7c68f81950322 0x276469c84411286 0x1aec69843bd875a 0x164c4b286e91a22)) (q (w 0xef44308d3f1ace 0x25144a582091286 0x24ac69d8d390882 0x244c1d6883b13b2) (w 0x278c68c43ad9a3e 0x17bc22e852701c6 0x15142a0811108ee 0x63400483bf0b96))) (q (q (w 0x343c2c9858f0322 0x35044a386cf0a1e 0x2594200844112ae 0x326c0c643bd8e36) (w 0x149c5fd81070012 0x251c22986cf0a1e 0x11044ab83bd0a9e 0x48c2d58c12877b)) (q (w 0x4042c98d228dd3 0x96404a8032928b 0x5b41d083a90426 0x44468d425982e2) (w 0x192c51e49d98886 0x16a403c89d904b2 0x1adc287858f128e 0x100469785270a56)))) (q (q (q (w 0x63438d82b912ca 0x20ec08089450322 0x1104395894b077a 0xef61d48a5884b3) (w 0x347c48982591285 0x96649583ad12ba 0x962395c39b102d 0x9661d6895d0e5a)) (q (w 0x5524a2c6c9129d 0x11ac2a349d993d2 0x28f6367854493d3 0x250a52ccd471295) (w 0x27a40094c1394be 0x1b3c06c80df12ae 0x304e0698c129a23 0x3444609858f1285))) (q (q (w 0x34461098ab29827 0x23e268dc3a106a5 0x11444a78d1b0d92 0x153c4a1883b0a4e) (w 0x2cbc38d89649a47 0x80c6b04b2f8886 0x34c6918b2f03ee 0x29642b880dd01be)) (q (w 0x251c06980df1a26 0x2966396892b1826 0xd4a4ecc9d90a75 0x1f40b54b2f8736) (w 0x1c142924c138426 0x296406f80d31286 0xeb44ae8d1f04b2 0x143c6328a5e84b3))))) (q (q (q (q (w 0x3196632852494b3 0xcc12a86c5129d 0x319406f844908a6 0x1d940ac80591156) (w 0x1da40d08087023e 0x110c2a78d0b0f82 0x23e45fb8a59128e 0x25842bc81770d8e)) (q (w 0x21e430894b03fa 0xf544958d3d165d 0x23e45fb80870786 0x21e43089610d8e) (w 0x6860b881c502e9 0x346c3b4c6c711f1 0x1aec06f8191076a 0x21c41d8d1d18ca))) (q (q (w 0xffc374408792c2 0x29660f1820d1106 0x29640ba83a10ed1 0x9644b0817700f2) (w 0xeb44ae84411ace 0x2966489850f128e 0x344e6b383a71a95 0x347c6898a591255)) (q (w 0x359c4fe83ad12ba 0x359c4fe4a598882 0x257412c80870882 0x344e4898d1f075a) (w 0x2fd64a98bf511b9 0x125423686270cae 0x178400484e7091a 0x114c29585710b22)))) (q (q (q (w 0x1f643e5815900b2 0x1f043de89dd0eca 0x251c08f854f1a16 0x110c1048d130a1e) (w 0x20ec2208d6712ae 0x257412c808714b2 0x252c4898d1f075a 0x6a439587688f7b)) (q (w 0x114c293852b0d76 0x359c4b087bd1256 0x257412c80870882 0x1cae4898d1f075a) (w 0x25944a385c91479 0x7c41ff8d150dd2 0x2cbc41d892b022e 0x4c36388f91a36))) (q (q (w 0x220c2928c110352 0x37c06c80dd02fe 0x255c0438d670e56 0x257468f81771226) (w 0x252c12c8961075a 0x3766108430810f 0x250a12cc30d0869 0xeb44ae8735010e)) (q (w 0xeb639a895c810f 0x1ba6221811f0a75 0x1512395c40d181d 0x64a3dec54100a6) (w 0x18fc60c85ef077e 0x1ef42b4800b0c96 0x255c4a1850f0d9e 0x11e42a145ef810e)))))) (q (q (q (q (q (w 0x1b3c28787bc8f83 0x1e42607c94314b3 0x1dae1ff81c10ed6 0x2cb608b8b2d03de) (w 0x143c367813712bd 0x2cb460c88829a27 0x250c2878d131076 0x2cb62d086cf04ce)) (q (w 0x1dae08b876b1949 0x1b1c47c839f1751 0x303c0bb8b2d11ba 0x303e39b892a965b) (w 0x1ca44b04b2d965a 0x21c4898b2d1a27 0x14540074b2d8bde 0x29c42a3854309aa))) (q (q (w 0x11c02886cf0926 0x20ec1048d149a3b 0x4dc4b2892b1106 0x1ef439b8111039a) (w 0x1b3c0bb85470e42 0x1cd44a5847d0d6e 0x73633385fa82ef 0x5dc68acd1d0c45)) (q (w 0x17bc596895308fa 0x1b3c043891312ae 0x17be028854682ef 0x1cb41cd876912c1) (w 0x2cb6519892a8e5b 0x1b9c3df88050e5a 0x1cb62d486390d9a 0x23e424884511289)))) (q (q (q (w 0x20ec30d847500da 0x18e439686e91286 0x252a374c6cd0b52 0x2594374872d8e6a) (w 0x251c04389130e42 0x1cdc59646e982ee 0x2516280800e8f7f 0x2b5a596c58919fd)) (q (w 0x17e268fc40104ce 0x153c6854d2388a2 0x16a45194d2b8886 0x1cdc4b2892b1a5f) (w 0x259456e8acd0e42 0x1da2566c4430e42 0x2e3444181a10206 0x1ca439b89611256))) (q (q (w 0x195c37386cb12ca 0x20ec4a1806d0752 0xd7a0d0cacd0a9e 0x201c20087698f26) (w 0x99c39b87bf1256 0x1c844b247bf8b52 0x1cb40d088dd0f7e 0x5dc4a386e912a6)) (q (w 0x350a0bbc0871226 0x1afc61c41a18802 0x1aec38283528dd3 0x1cb60818b650a56) (w 0x259435f871d12c1 0x257437481a10f7f 0x1ff20d0c91302ee 0x253c4a18acd88a2))))) (q (q (q (q (w 0x34640718b8d8d82 0x154c1b087910ec6 0x318e36a8c628f23 0x220c4b28c1f0286) (w 0x21c3c883ff0802 0x20ec48981a1128e 0x3a3c8c17712ba 0x143c5fd4c1f8b96)) (q (w 0x25743c886e89a63 0x11e42a5479182ee 0x284422b86a9001e 0x253c47c86671852) (w 0x164c0c186c10d86 0x143c088895710c2 0x1bb42b6819088f3 0x163c3e0800e8adb))) (q (q (w 0x255c3338a110ac6 0x11e40ca856d0222 0x45c44182091286 0x175c385873b0aa6) (w 0x20ec3c886e9085a 0x5dc4ae81a1128e 0x3384043800b1226 0x259223cc17712ba)) (q (w 0x1e44088847918c6 0x30a223cc1a1128e 0x1b0c4a788f908ae 0x163c508856d0d82) (w 0x1cec4a1866d0016 0x15a42e585cd001e 0x1ba4216820908f2 0x154c3c881171106)))) (q (q (q (w 0x257404389571076 0x251c2eb891302ee 0x3f453544798342 0x15a460f818c8adb) (w 0x2c2398d310a86 0x5bc2b18d54831b 0xe642878103140e 0x1046208843e8ad3)) (q (w 0x281c39d85930319 0x143c09b800b0ad2 0x25744ab89431a4e 0x257a0c6c9470bae) (w 0x250c36a81370a1e 0x6844a38479031a 0x1252043c177010e 0x158c292418d89e2))) (q (q (w 0x1fa437041a18ad6 0x1fa41468af888f3 0x47c69589d113ba 0x251a146c5530886) (w 0x176c2b8828d19fa 0x172c518428d8aa6 0x173623a84908ad3 0x21e043872f1295)) (q (w 0x19b635486b30f79 0x28c23b5c1ef0ed5 0x21c69647918b7e 0x7bc218408782ee) (w 0x143c67f417787fe 0x257e228852a90c3 0x145c07049d18206 0x284609680ef066e)))))))) (q (q (q (q (q (q (q (w 0x28a2535c5130a49 0x3c6a64af98a1e 0xe740ba4c1f92ae 0x1f02631c0830206) (w 0x1e44ad47c1826e 0x34b62898d5a92b7 0x5b269cc5ed0bf9 0x10ba69ec11100b2)) (q (w 0x11b42454d3f8802 0x350e36389609a83 0xeb26a3c40106c1 0x3c422043ad9ad6) (w 0x190632086e69a97 0x17b455e8d1d1961 0x255c1cf88dd016a 0x11c436783ad1296))) (q (q (w 0x28a205ac63f128e 0x34546584d1d8a2e 0x345631f84710d9e 0x34526a6c1011a95) (w 0x30645fb4d558bda 0x220c4a1850f1ab6 0x254c00f826718fe 0xe7c05a896511ba)) (q (w 0x186c37387211076 0x19441d6894b1226 0x350a05ac6cf0a5a 0x2d605a88f90e52) (w 0x356c6a1c08312a9 0x40c0b886ad0d5e 0x20ec088861b0742 0x200c3dd8d2b0a76)))) (q (q (q (w 0x25942d48a331286 0x110c36388f90e42 0x251c32883ad1296 0x303c6898913016a) (w 0x141404680ca816b 0x2d4374895c8a77 0x303e31386e08dd3 0xd5a689c1971285)) (q (w 0xf0c3608d591aa6 0x1e5c3f481770dc2 0x2d44ae85531226 0x32926a9c3ad1296) (w 0x2f6c4418d5313be 0x2fdc6898441066e 0x143c3748913010e 0x19b42b744419286))) (q (q (w 0x177c60f85710b42 0x124c27384f10bc2 0x11cc32a806f14e2 0x143c1d6894b010e) (w 0x28c42d0828c810f 0x25744a1891308a2 0x252c3748209016a 0x21c46e428d875a)) (q (w 0x32944a78883051a 0x244c3f88a250d82 0x82405a895d0aa6 0x250c1d6894b0dd2) (w 0x2812043c9df0882 0x18b46a2428d8c4e 0x199c0a1828d11ba 0x32944b0894f1106))))) (q (q (q (q (w 0x21c37086bf0d82 0x1ba42a9891313be 0xeb44a580b512ba 0x21e22089430a1e) (w 0x254c220c45119cd 0x199c14688dd0c5a 0x1b043138961129e 0x21c3f486e10d7e)) (q (w 0x252c05a895d0aa6 0x1efa043c943075a 0x21c4a38d2b1a42 0x1ba405a895d1226) (w 0x257469383ad1296 0x11442454087816a 0x11ac2788647051b 0x195431d8bf48cdb))) (q (q (w 0x1b843f48a870c4e 0x244c05a895d0c4e 0x946a58d5a8dd3 0x122c24a86b708de) (w 0x199c22885f90c02 0x25743748ce109e2 0x1ba6043883b016a 0x307a3dfc2030861)) (q (w 0x1ba62c785810dd2 0x251c05a8b8d12b9 0x1b426a848c9107 0x1294489c1370a86) (w 0x11ac08080f10a42 0x1ba42a689471106 0x22ac2c0858f183e 0x2d44ae83ad1296)))) (q (q (q (w 0x257469d80871076 0x40455a43ad816a 0x220e036816c8dd3 0x276a55ac5ab0bb5) (w 0xeb44a14b8d8a1e 0x253c4e88942875b 0x2fd623a861c97b7 0x2d45fbc6c312b9)) (q (w 0x20ec3608bda983f 0x23e405a895d010e 0x297a043c3ad183e 0x14542a240b58206) (w 0x2f6e1c38d26875b 0x17e260fc6b70bf1 0x1adc652c5fd1aba 0x339e283849499c3))) (q (q (w 0x23e2689c4ef0929 0x2fde1c3839517ee 0x9d41554d2b810e 0x35160788d2c9a77) (w 0x352e09a806d02e5 0x2d942958707183d 0x23e4199810306a6 0x1afc36189611286)) (q (w 0x2572383cd2b010e 0x21c69587071486 0x330e09a8cc28e0f 0x2fa383c6470e0d) (w 0x35660438d538da2 0x1c1c4a786c112ba 0x2372383c08717ee 0x18a4317895304ea)))))) (q (q (q (q (q (w 0x20c24a4bf7810e 0x35862c485229abb 0xd526b3c27506f9 0x34dc5034d6b8206) (w 0x2e441158b950d5a 0x2c5c018896302de 0x255c45581031ad6 0x34de04383330e0e)) (q (w 0x21c5ed8d271286 0x3534695817097b7 0x143c2a38c6b0906 0x251c4a186dd0272) (w 0x21c5ed894b0a9a 0x12842ea4bdb8e0e 0x25741ca8d589a57 0x18625edc08717b6))) (q (q (w 0x1b1469446198da2 0xe1c69b4d4d8e0e 0x251a69bcd27010e 0x25945ca8add0dba) (w 0xe1c0818b171722 0x252c36188f90666 0x1b843f489dd1a6e 0x21c4ab88ab0886)) (q (w 0x13424a3c42d17b6 0x251c4958d270206 0x24ae0438d4d12c2 0x2584495872912b9) (w 0x29dc311492b9a9a 0xdf44a988dd0d72 0x253c5fb86290c5e 0x1b9c4ae845108a6)))) (q (q (q (w 0x189c38380871156 0x18a469449479256 0x1b4436d895d12a6 0x24ac3838087128e) (w 0x23743178d28928f 0x251c1ca839112ba 0x24ae38380871256 0x22ac495845312c5)) (q (w 0xd52383c707010e 0x5ca455c24d01de 0x350c0b8492b8106 0x1c1e3838942928f) (w 0xe0253bc6d715d1 0xd4a574c6d7084a 0x93456d4bdb870a 0x1d42464bf7870a))) (q (q (w 0x2400988ac9a4f 0x2f5a694c973001e 0x2bdc585841f883e 0x2f5e193831b058a) (w 0x34de07780ff1159 0x150c2a2847d17e1 0xcd41a84bf18db2 0xc4418e4d43849a)) (q (w 0x9c418a82ac863b 0x136c024847e9a9b 0x18726acc48b092a 0x1b6c5754d6d8da6) (w 0x35be018825695d7 0x35c615782f10555 0x182c30882ed04d5 0x2e5e2798b9684d7))))) (q (q (q (q (w 0x35ce10581f71019 0x31d2565c2091595 0x20f263ac2c507be 0x212c004800f0026) (w 0x144c07b87489aeb 0xee61dc81909aef 0xd824a2c4ef1289 0x176a6bcc9df023e)) (q (w 0xd1c19f4d7b8a9a 0x72c056434781aa 0x145465940ad8096 0x161c5164cb38daa) (w 0x35f62d48534945b 0x1642308beb101d 0x2f641488611061a 0x35fe4fb8a8e97d7))) (q (q (w 0x2e4e2da85511725 0x18a444b8bf71175 0xe246a94d818c5a 0xd4c06887b09b07) (w 0x1ec407f8b7e9b0b 0x361e19981350256 0x22ba6c4c0f7115d 0x4143d84d8b8206)) (q (w 0x7ec43b88550282 0x5526c6c0d103de 0xb3c1524c7398e6 0x1ec408588ae9b1f) (w 0x32be2098cae9b23 0x2cae030830d1655 0x6ae06481ab0189 0x2eda6c9c6bf1195)))) (q (q (q (w 0x51c5284d958216 0x361640b8d8494a3 0x191c6cbc6c11175 0x20ba6cccd831196) (w 0x4ac3d84d9b9b16 0xccc4a34d9d826a 0x362c5fb83851b3f 0x367407f8bb69b43)) (q (w 0x2ede1c283331b42 0x36763d88d95115d 0xccc1be82731b12 0x8c1554d89870a) (w 0x2e4c4694da18496 0x91c6818a7d1146 0xaac1568877069e 0x51c02281411166))) (q (q (w 0x8d41b78da10f62 0x36646c188cb118a 0x4445db882f070a 0x1446ce4d0381a2) (w 0x36240688d0306f2 0x228a681c3850666 0xab443b8b930656 0x36843d880450282)) (q (w 0x366408880d106ea 0x22cc36b88d3070a 0x2edc4178d030dba 0x365a5dbcd831196) (w 0x1afc4674d03849a 0x231411a8ad91b13 0xccc1a88d831196 0xbcc1534d9d870a))))))) (q (q (q (q (q (q (w 0x36646ce826d06ee 0x2e4a5dbcbb7070a 0x340c5db4b938232 0x365a5dbcd831196) (w 0x360c4658bb717ee 0x2fde2688d88976f 0x365a681cd831196 0x360c4658d9d9b0e)) (q (w 0x19dc5a8880e9b43 0x2f643068303061a 0x1fcc3f48779150e 0x15445c986e110ee) (w 0x340c4518da1105e 0x2edc44b823906ee 0x1b7445986d711a6 0x232c36d88bf1b02))) (q (q (w 0x17dc5d34d039b06 0x142c06286a7091e 0xc3402c8461101e 0x2a1c5ec82910c22) (w 0x1b843f987e90ef2 0x17de44b82370472 0x15442fb8bf71145 0x232c6c08bb71b32)) (q (w 0x356c6cf4bf79b06 0x2fdc41786ad115e 0xbdc178837517ef 0x22cc199835505f2) (w 0xdd636d88bf0dba 0xbcc17d82fd17ed 0x22fc1ba8d0306e6 0x1b7436d83551166)))) (q (q (q (w 0x367441743758666 0x360c46583751706 0x4fc0cb87b097ef 0x154445988af028e) (w 0x2d3a681cd831196 0xbec2fb4b4f84f6 0xbc42fb4d9f85e6 0x22fc6cf837905ee)) (q (w 0x22ec26888a3169e 0x1afc3608355119e 0x2e045c18bf71a06 0x36645db83750666) (w 0x22ea2fbcd831196 0x18b431788bf169e 0xccc1ba8b810bee 0x225c6cc8d831196))) (q (q (w 0x2d3c6cb4375976e 0xccc36d8b810bef 0x2fde6cc8d831196 0x232a6c8c2791b21) (w 0x36426d0cd830d82 0x36465c1837501a2 0x367c1a883c318e5 0xfdc20988a31b1a)) (q (w 0x20bc6818d9106f2 0x4446d088bb1b0e 0x36641998b811706 0x22fc316837501c6) (w 0x225c6c188cb17ee 0x154460e4c73976e 0xc045a88cf89b0f 0x1841818677101e))))) (q (q (q (q (w 0x2a1c0ab8bd90c1a 0x1fcc3f487650ef2 0x4441b980d10dc2 0x18b41ba80e30472) (w 0x2edc44b8bf7117e 0x1b74459855102a2 0x55e6c188cb18e6 0x10844518b9310ed)) (q (w 0x232c0ab83770826 0x22cc36b88d31b06 0x15a0abcc730dba 0x15e308805908c2) (w 0x55e1ba81571b35 0x22bc08580f70f61 0x55e1ba815704f2 0x1d94543805702b5))) (q (q (w 0x4443f987e90152 0x2e4c6c386e110ee 0x307202bc5510472 0x1b5c21183810222) (w 0x7ec13c805711a6 0x42407b88550f62 0xe0c45183330216 0xe1c417855101c6)) (q (w 0x360c465862d02ae 0x15e4578bb7112e 0xc0636d86830bed 0x232c02b8373917e) (w 0x232a02bcd991b06 0xc066cc8d830602 0x2faa1bac7a10fbd 0x1fcc3f48779150e)))) (q (q (q (w 0x18b445182370472 0x143c59645f79196 0x22dc45788cf1176 0x1b842a986bf0d82) (w 0x20bc1c18d990bee 0x360c465862d070e 0x22fc4598bb7112e 0x15e0ab80570602)) (q (w 0x1b044578acd1175 0x15c6c188cb1166 0x22ec22888ae8603 0x203c285848f0d82) (w 0x1844186805908c2 0x1de45438bd90522 0x8dc11c87f30fd2 0x360437085f79196))) (q (q (w 0x15c5db88971b32 0xe1c41783010aa2 0x232c0ab83831146 0x360c46583731b06) (w 0x286c45740579b32 0x36640abc6bf119e 0x22fc31788bb0bda 0x232c5db88970c5a)) (q (w 0x8a406443019b06 0x362c0b843738a1a 0x1fcc3bc829100b2 0x8e46c188cb0dc2) (w 0x2edc44b8301046e 0x199c45d47a1870e 0xe1c6ce87a08fbf 0x21523d0cd831196)))))) (q (q (q (q (w 0x21dc0aa8c8f03ca 0x309c0a080e3115e 0xe0c08883331b0a 0x8d402b88c501da) (w 0x232c37087f30eca 0x1e8441783011b06 0x2fae3978d88965b 0x234c29a85a9116e)) (q (w 0x22fc28586a70cfe 0x44459688a30bee 0xc0c3f489dd1b32 0x20bc030880f17b2) (w 0x1fcc3bc82910f42 0xc0411b82390dc2 0x360c4658bb7112e 0x22dc2d4870c965b))) (q (q (w 0x234c33b87e913ee 0x203c28586a70cfe 0x8dc11c829100c2 0x1fcc3bc8bd90606) (w 0x1b8445185f7117e 0x1e844658301105e 0x360c6cc8bb7112e 0x17de6c188cb17d6)) (q (w 0x2152399c7331b11 0x13342ef85db0512 0x1b6c0f18223117e 0x1c441fb89c9087e) (w 0x27dc54388c3114e 0xc0c3f88a250fd2 0x20bc030880f17b2 0x1fcc3bc82910f42)))) (q (q (q (w 0x8e46c188cb0dc2 0x2edc44b8301046e 0x15c46280ed0706 0x16a420b88d3046a) (w 0x105c4698733116e 0x360c4658b2d0bee 0x1b043ef88ce8447 0x232c11182358d7e)) (q (w 0x8d446542239b06 0x183445f42899b06 0x142c353867718da 0xc046cc83030472) (w 0x203c11188b30512 0x1643d0882f00c2 0x1de45438bd90522 0x8e437087f30fd2))) (q (w 0x225c6c188cb046e 0x292a111c301176e 0x20bc45783870272 0x143c6358084846f) (w 0xa265db88af032e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163423802475829895813851561988),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,8412530502476195242009),(16,7674638256168252850309),(20,53198824209243672341971077),(31,1612345848115683335),(32,154489504727128),(43,100617462079523),(57,7084310912915574169664),(67,1491011),(77,26125523834744210752942738446213621525698821931025),(78,74357719601440902302064809),(81,38884340957047103400135936313234882695),(86,927826745524093071),(90,990910129817165977),(95,16712122552),(110,2398355985748178763798),(116,1121523314164293729),(117,1837529677708247086),(118,8633945525140149616802),(124,828750302903738501),(147,1744450650320982405170890815881220),(171,1044961022798929955),(187,11806208974138932191257),(188,136904701681848),(189,197370860912702),(194,9224371956933029240979),(198,127557241962632),(203,118211795656837),(204,5801001907481576369783034735730710),(208,120410818699412),(213,62870636581021727692275848),(228,67405731727066671241920652),(230,1139538264443338916),(273,100617461366819),(279,138553767493696),(282,15905792035),(283,7932924209941845401624),(290,11806488233050628382752),(299,810742502202318980),(300,11806208975237504303121),(301,1026915284316102788),(302,1026919682362613892),(303,1026919682631049348),(309,886453928013460628651850924038),(319,819750800968704134),(320,1035927981531660455),(321,1035923583082487942),(322,1035927981531652230),(324,64986515127852400938917923),(326,1044961021927227590),(333,833265998501306502),(345,14352044302795457003554),(357,122105418783587037975224354),(370,86441664311034065799340054),(371,1071986469256954001),(383,131401304367238),(395,8633945523490613641361),(396,1053948428160475298),(398,8633945523490613698722),(401,1720444883154198590),(402,103366442524835),(407,345768262003079605576786357421379933159574),(415,837769598330101906),(419,837771247731761301),(430,19647332212727234408218646),(441,8301827550826086908040),(442,3006791),(443,855785096552431766),(447,2892057),(455,1121531562716111001),(470,1108007568822427798),(472,959382182505652371),(476,981889732597473426),(478,136905707823257),(479,1108009767241474203),(492,9335106449725394895010),(495,9335106447525364908189),(499,9076870068535266418886),(504,1135012671898681500),(506,8302025743298779676831),(516,1720444882952609823),(520,4746561748935957752424567479206047),(523,1148524020133961878),(524,7121271962204766388360),(527,77078245219249011094184093),(537,14130498728526183006240),(544,1062977070912282837),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(559,1026937276964839556),(563,1468220762757849094),(564,1468229558850871302),(572,226507516346456),(575,1035945575865442438),(589,15053020595190753755202),(591,923326993851793540),(594,932334193106534532),(597,986377388634980484),(599,119860593524899),(612,8634103167071704154212),(614,886471457437845055620573159456),(616,1139516820879220884),(653,981902380739747986),(669,7563957791726800871560),(673,122060220711062),(676,123709488226454),(692,118211392823431),(694,1139527817807241369),(717,1135030266232471708),(719,3088737),(742,1044962120297414791),(759,9076766473646993891463),(762,1049447026616762533),(780,136904768413849),(781,1121531562716209305),(800,1121531562649125033),(822,125908511531215),(824,9335097462319832735940),(826,1135037413527748780),(829,1648378493358686254),(830,1648386740299874350),(838,1144045712428351662),(884,1031441426750316677),(890,1144052860663316666),(893,76473634906640188267970708),(899,1253443),(906,38387453524891684802379814),(907,138555311210687),(913,69277555032128),(917,1396185707164459033),(918,9335011875782152069273),(926,14499438098204019703812),(927,14647012050793696116740),(928,67102393593621030745907350),(929,32039854998555396720312336),(930,14942159955973048942596),(931,15089733908562725355524),(932,7748447747163028619411),(933,188574767759422),(934,314466089676631053209595994150),(935,3547445),(936,9371909852130196578344),(938,3318031),(939,3547409),(940,106390158035981287140098077),(941,1148555359436914878),(943,3449113),(944,2109588490735310590562870363340808),(945,3514649),(946,3547417),(947,3318043),(948,238048428613670),(949,3468280650071825137689),(950,3547423),(951,118210789040275),(952,3252519),(954,3449129),(955,163285597749336),(956,3547433),(957,14499618272979467206722),(958,1108007568553975958),(959,14610298719827390726178),(960,14905446625006743552034),(961,15089914065743839068194),(963,11252991316006586122306),(964,3416373),(965,8449437548707872874653),(966,623979815286658158755778363540),(967,7674606730971398152334),(968,123709487833223),(969,3547447),(970,129202415255684),(975,3547457),(977,3252569),(978,3318087),(980,14794766178158820032578),(981,14942340130748496445506),(982,14610298737421724516418),(983,3318105),(984,80273342496803),(985,80273342496875),(986,127008492937429),(988,53199193175658590463164552),(989,3449175),(990,1108007568553951367),(991,11806353092076257116189),(992,999917328669024391),(993,756685010740740136),(994,1026900988382969956),(996,954852191243387012),(999,16711868600),(1000,864771401797632064),(1002,4990042272347147856988088550359193),(1003,3449191),(1004,3481959),(1005,2941239),(1008,1134987379439861884),(1010,569517405582540486678446145689),(1011,1143994578694602878),(1013,3449209),(1014,127558718603469),(1018,963850593599782998),(1019,819735405523927094),(1020,3416445),(1021,1116972980930379896),(1022,118211795779732),(1023,38387453493361539474456608),(1024,9408947493956987871391),(1032,657604719426961424),(1035,846777897163571333),(1054,684627416702812184),(1067,4685909892269961912351),(1072,125908847091925),(1073,869295344739147911),(1089,720660063086346375),(1090,711649014467035166),(1108,1035908187637710950),(1109,69217792390006045798506643),(1110,116558031536260),(1135,1008886589873487968),(1149,810728206269186100),(1161,7933032305682778628231),(1162,9187509997278986576008),(1173,828755250907390102),(1174,15436906723),(1186,1053966022494265479),(1187,68915560935102387431063700),(1188,1134992872366907445),(1190,125908377272456),(1192,125909182619784),(1194,68915560935102388437680265),(1196,1117012568181407864),(1197,125909182128261),(1199,125908847075476),(1201,7268841412844082880644),(1203,1396163717603188767),(1248,11806208974138932191261),(1249,1008923978503233625),(1250,113260906021007),(1251,828761848849604741),(1252,9076653869361651949718),(1253,6936804533563372576901),(1254,1720444882952577055),(1255,11806479192864883712025),(1256,1031445275242569881),(1257,3579060201952221798408),(1258,12618009843414641926169),(1259,7121289988699581522068),(1260,232759326963731751916120752148),(1261,140202162667727),(1262,3383639),(1263,3383607),(1264,314463368375831114154378469384),(1265,154485544902678),(1266,26598655675502555197259796),(1267,1720444883153903647),(1268,1108003719927685270),(1269,1265563178243907606),(1270,8560329705973257527462),(1271,138003474981012),(1272,8560329705973257527465),(1273,1148539965200285846),(1274,1148536116774953113),(1275,3383679),(1276,56826191963905616159858828),(1277,689133764974657566),(1278,117112082432133),(1279,117112082702469),(1280,1067452076055625780),(1281,130306355986532),(1282,8707908163812835369129),(1283,990909030104211609),(1284,12654903335411828588576),(1285,16711999672),(1286,833250051756556328),(1287,106389936675054051826204704),(1288,968373436022988947),(1289,7932847631706153353351),(1290,1544791853705510950),(1291,1148518522441425049),(1292,1139538264443338948),(1293,1139538264443338965),(1294,1062975421309026473),(1295,833250047998476328),(1296,29319919527920164951080992),(1297,9076843046387410722982),(1298,3514721),(1299,2892097),(1300,127008023134358),(1301,9076811512392851906710),(1302,123709354033357),(1303,6863004042621361627236),(1304,122060220391559),(1305,1720444882952658999),(1306,2629943),(1307,84122639171612),(1308,1112492474403037332),(1309,120960574922900),(1310,1121518367436062870),(1311,136905774579798),(1312,756688860037414952),(1313,136904768422071),(1314,16711606441),(1315,1116976830227611700),(1316,4685765758937796493344),(1318,1143998427991883828),(1319,2150158270771006118241827568320546),(1320,74356870835014338048499847),(1321,846777897163399315),(1322,959370087072440467),(1323,828755250907390100),(1324,1121518367436087431),(1325,968383332164452484),(1326,6936804533563641110676),(1327,120960709206164),(1328,631420148985217471730276384918),(1329,210560637919254),(1330,314466089898014505589134327839),(1331,5866771764703841648776),(1332,86321931657268),(1333,120960574455955),(1334,136903559987286),(1335,833250047327371304),(1336,127557107761288),(1337,1053947328648847525),(1338,117111746961555),(1339,9408965508355497320607),(1340,9334881264245931221140),(1341,7010591510958125162646),(1342,9408893424920318804130),(1343,69219120699700039325655188),(1344,8560158546095726952584),(1345,1044936279962443912),(1346,36573843362462369485029408),(1347,3383655),(1348,522466313918402277334697787524),(1349,9408668240540568174742),(1350,1040432680804884615),(1351,1720444882482896927),(1352,1860038329056813078),(1353,29319919527920164950769686),(1354,113260906135695),(1355,869294244422164616),(1356,7932928714643804045462),(1357,968375085894385718),(1358,869295894495019144),(1359,4685765761687045324832),(1360,227052842434582),(1361,792356888670508195455361802272),(1362,1121489226686472340),(1363,11806208974137992675345),(1364,9076816019291618558130),(1365,117111746961556),(1366,136901278498840),(1367,62870636662092569238446216),(1368,7895855029177391915049),(1369,720660063086346385),(1370,106389051208817217095598111),(1371,1121498015665127448),(1372,1144019871287582878),(1373,1121512867863363608),(1374,1121523316177813670),(1375,1396185707835744294),(1376,16711843904),(1377,936857587298787463),(1378,963857191877664901),(1379,9371954918370892693659),(1380,69824827285535),(1381,711652310518341665),(1382,125908511531156),(1383,1044961022799683748),(1384,9076816018191502762162),(1385,11806488217657465503775),(1386,3137847),(1387,572008833883758630),(1388,9335106447525834768546),(1389,828762948898160788),(1390,12618144956902229598278),(1391,194072325898302),(1392,623990997887383082222459519124),(1393,5152281742740121736583994464714894),(1394,571997213710776280842255786116),(1395,4990052174054036508104200006320276),(1396,9408663734191356371094),(1397,9224412492627606724791),(1398,2810167),(1399,1044949475913769093),(1400,572008834085085222),(1401,5132058759699407531524040141357188),(1402,66497856833787026402869393),(1403,1148555905367113890),(1404,127008023158934),(1405,9076811512392852299974),(1406,84628054184646193696653329),(1407,9076816018191838306482),(1408,7748194937405214367497634535800866),(1409,846777897297813668),(1410,70730683680981960566825122),(1411,1121496924677243028),(1412,1121499673590669445),(1413,8633927506343123763357),(1414,66498484090639526938181777),(1415,16711139452),(1416,9408830389920510238877),(1417,10330793722806957973524),(1418,9150553435095270719608),(1419,828761849185280148),(1420,1121499673590669476),(1421,10367507069172064059424),(1422,1121500773102297238),(1423,9335097462319832473764),(1424,11437260579115939127321),(1425,864776896871931929),(1426,9076843046385531347110),(1427,12987512183940916641824),(1428,84628054247701536751951879),(1429,217897094246376596424905359377),(1431,9187347846801680384148),(1432,16980582526),(1433,869298644079460476),(1434,15200554017583746711584),(1435,8560320698775009263749),(1436,217897094172621145327458762760),(1437,1121531562716225717),(1438,62870636653085369849487502),(1439,16711139381),(1440,7674624745369370738828),(1441,9224480046622218576019),(1442,1031445275242299525),(1443,63475173286816934754680979),(1444,64383048328718116948459667),(1445,9076694401758298259591),(1446,136901278285876),(1447,74357719601440902503391407),(1448,71937838568131166416920721),(1449,6789154008234084974727),(1450,6789217068524942598277),(1451,1720444882482815007),(1452,8523251547150365376687),(1453,75564874335441879278280861),(1454,9408708773487305965734),(1455,846777897163235461),(1456,16913170553),(1457,9076843046387410083975),(1458,959382182505652377),(1459,1022420481855627428),(1460,1022418282630906004),(1461,968391031027835033),(1462,1860056469454905366),(1463,9408911461862038323366),(1464,1013430327111630998),(1465,74355727132375417770549383),(1466,8523224525002509566087),(1467,67102393539577835217404049),(1468,9076843046387410460847),(1469,1144034165945630846),(1470,9298023808193663434908),(1471,8449437547608159715461),(1472,9076874545743393079471),(1473,9076626847213997645974),(1474,5132071146352543551689834926194838),(1475,8523251547150365401238),(1476,1044962121102721159),(1477,963870386419851397),(1478,140202162692303),(1479,67102172214685994126139542),(1480,631420148985217473379543826582),(1481,4686017978110256078873),(1482,42207978918347550889745713414492307604),(1483,8781650092015765151889),(1484,35394955149406796885025996782125088900),(1485,6494006103054195196039),(1486,954848893111279751),(1487,959382179284066437),(1488,7121271975399778410646),(1489,7896021713497137275014),(1490,1720444882482872351),(1491,125355601207437),(1492,136904768676024),(1493,11437373174605322436639),(1494,8449437547607555735699),(1495,1697892797807820832),(1496,123708347064456),(1497,15302557817),(1498,1144014365272825887),(1499,100617462030371),(1500,6789226077374068719749),(1501,810733703222796349),(1502,138553766936697),(1503,16913301625),(1504,7859263343234412232836),(1505,544757999263912821904232202372),(1506,15302295673),(1507,4361173682034490242070852326752391),(1508,1144052860663341242),(1509,337597995446056364462690448302451536887956),(1510,4624934140076169162931527503552660),(1511,7822234725107067043972),(1512,1139540462862303411),(1513,84628054144112147782762501),(1514,13208364209916567019561),(1515,631420148874509976893289373841),(1517,6936800029964349284500),(1518,968373436358566035),(1519,1396149973036507155),(1520,16913301716),(1521,1026918033095172228),(1522,869298094457921700),(1523,62871780364728738858016908),(1524,887303695062114436),(1526,990909030104211613),(1527,1139527817807437981),(1528,8523395679379461947524),(1529,76170185763930494244798588),(1530,9076870068535266394247),(1532,959372835784401053),(1533,139102516822221),(1534,138555109081189),(1535,1002751380351690879196421210116),(1536,981897982156210240),(1537,1108007568553951255),(1538,11843246596168608317472),(1539,7674638256169058181253),(1540,435807185773826451725500874887),(1541,564563528550763975474693677192),(1542,127557309087877),(1543,206723823378520),(1544,117112082899092),(1545,55616823417926319323906193),(1546,227057674731582),(1547,981902380337037398),(1548,1108003719927292039),(1549,968387732626989206),(1550,36573843362444225194147860),(1551,1062977070777917636),(1552,176475777458198),(1553,1720444882952527919),(1554,614076294861681134167680811156),(1555,869298094457921684),(1556,8117535783463230546077),(1557,1139542110049312935),(1558,999917329071923359),(1559,9298127387684947132540),(1560,1071986469190107312),(1561,1139516820879220900),(1562,139100435251254),(1563,1382790497486574173689316830798016512346079236),(1564,8322048064),(1565,210015244607582),(1566,1720444882952659003),(1567,16979574848),(1568,8456732736),(1569,1071986469189845137),(1570,9076870068535266394327),(1571,115465402853035462605004832),(1572,120960574709908),(1573,990910129817165981),(1574,999917325984645255),(1575,108312969494662),(1576,12987449133546267705376),(1577,74356870862035935812698271),(1578,118210788319255),(1579,68916630846242718391238756),(1580,125358687854678),(1581,136354743689336),(1582,139103522553920),(1583,999917329071923350),(1584,64383048355751810078883987),(1585,959366237774938265),(1586,76170591758968490734878868),(1587,7637744768021773295756),(1588,70730204196258027511496836),(1589,118211594346631),(1591,140204376555640),(1592,4259615213975922570278424086425014243451830306),(1594,626468995135826796303411855517),(1595,4685765758937796444182),(1596,210022760964190),(1597,136354073288824),(1598,1400689309610598431),(1599,4685909874125201203225),(1600,139654688702590),(1601,9187446939737377726492),(1602,12987503176741796118560),(1603,106390084249006641569333277),(1604,240188780625111979652970348552),(1605,959366236432547868),(1606,7674633752569565028492),(1607,579420320474669516182225436829),(1608,4624854909797813294788254985568404),(1609,7674633752568625479820),(1610,64382642513860942950875268),(1611,8560316187478465282246),(1612,125358687887446),(1613,1108003719927685279),(1614,7895918079571503816727),(1615,138553767673942),(1616,127556637565063),(1617,1044949476047986823),(1618,70126147164355531113824388),(1619,15938423779432348647456),(1620,1612345848116158543),(1621,34563822548854970544230584226231156800),(1622,11806208974138261110801),(1623,74356059178275094828277929),(1624,609136625549358428175966994566),(1625,140202431144134),(1626,4746640984655217755168260771561623),(1627,959375034069352613),(1628,549707643026093256057979797638),(1629,1035945575395221638),(1630,127008022913171),(1631,828761847977156741),(1632,8560320698775009042565),(1633,74355727132375417971966087),(1634,9297915671219567656989),(1635,7010591510958125006983),(1636,6789122479188067098757),(1637,136905708331192),(1638,7785255666367503343748),(1639,136905708314808),(1640,6789122482486937452679),(1641,66796730625445310878711830),(1642,828750302635262087),(1643,70126147029240945290018964),(1644,564556275180358766082617671812),(1645,68915560935102388437680260),(1646,990912328840544404),(1647,1044961022799421613),(1648,70126147096801536703266948),(1649,75264709141079201391853665),(1650,1062977070912282788),(1651,127558449922184),(1652,1121526065091354820),(1653,52896666541324006669254792),(1654,6752265023136403062824),(1655,1108003720128938134),(1656,8117526753722108256404),(1657,1035923583082487959),(1658,38386973864503724363726880),(1659,1121527164602982497),(1661,1044962121573073092),(1662,120960709206212),(1663,125908847075538),(1664,544757999374678868484915789972),(1665,6752323565529350823961),(1666,1035925232349929606),(1667,8449437547608159789189),(1668,9076766475296261464199),(1669,12617969311017995788313),(1670,9224480049372071608498),(1671,120960574963845),(1672,716156463458975889),(1673,1044958822501220488),(1674,75264266387692935362035880),(1675,7268863942938726662278),(1676,84628386437726844896854036),(1677,9187325324955051303060),(1678,127008022642835),(1679,4685936917165254303785),(1680,12655038445049581412407),(1681,1062977070778040533),(1682,120960574529669),(1683,936857587298738309),(1684,119860996194508),(1685,9371954918370355814558),(1686,125908376780947),(1687,14093884482798926438455),(1688,139102651064525),(1689,9076870068535266394319),(1690,1148545463832297679),(1691,954862637073735814),(1692,1044962122512498852),(1693,70126220762173494038659208),(1694,720660062951104521),(1695,11806488200064943972400),(1696,1044962121103302852),(1697,8449455565305607004329),(1698,125908376821907),(1699,1396185707835744278),(1700,1071984270166999255),(1701,828762947488784519),(1702,8560329682881969725576),(1703,959374484917608601),(1704,64382236699012565851865222),(1705,16711614647),(1706,75264266387694584629477544),(1707,1040449725517054102),(1708,8818588628804915822788),(1709,125908377288852),(1710,1044949475913965721),(1711,828755250437603476),(1712,1139534415078768836),(1713,1044962121572974728),(1714,9335178530960543547549),(1715,74357461130824696754151574),(1716,1139534415213011077),(1717,7859141737249454194841),(1718,9408911461862038323398),(1719,887308094182588581),(1720,8560118008751278293128),(1721,711647912471830561),(1722,981897982155882520),(1723,959366236768223379),(1724,1860034479021023257),(1725,106389936675054052161806368),(1726,12618144956902229598230),(1727,1860056470931382303),(1729,16711606453),(1735,57128534157826009028919432),(1737,16644022307),(1738,7859141737249454235781),(1739,15301812259),(1740,128105387040803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf43d88cbd0505 0xe1c09c807900da 0x15c5db83330512 0x365c46540578dba) (w 0x178c24a42899b06 0x143c3be845119fe 0x154c68188b7115e 0x1b746cc8d831196)) (q (w 0x22ba11bc2370512 0x145c3b784830762 0x15c03480750f62 0x344c0044057846e) (w 0x144c66187b100f2 0x15f42c38b650d5a 0x35ac58b8d01196e 0x22dc45783870206))) (q (q (w 0x22cc2a8854d105e 0x232c19988c500ae 0x88c5db8d991b06 0x88e030815a80af) (w 0x2c7a11bc6bb06a9 0x1adc567428984a6 0x22ec2f681568603 0x18b431788bf02af)) (q (w 0x365a2f1c6e10c4e 0x17de4578b6b08a2 0x225c45d8a05115d 0x178c3138629046a) (w 0x1b040ab42358dc2 0x20ba0abc6e10c4e 0x15342a988b30bee 0x17de2f68c448bc7)))) (q (q (q (w 0x232c11a8157117d 0x2afc4ef87e90e52 0x234c02b889f0472 0x55e39888a30e3a) (w 0x22dc39485e31195 0x1ec20abc1570e5e 0x83c2858bdd180e 0x168440788551462)) (q (w 0x2b5c181830d07aa 0x10045248a9f10ee 0x8e439088d318fe 0xe7c44b8057113e) (w 0x22dc1048157119e 0x20bc1cd88a30e6a 0x35aa11ac7cf0742 0x2bc22f1c6e70d5e))) (q (q (w 0x8e439088d30b52 0x8d44598057113e 0x228a02bc735116e 0x178202bc0570e6e) (w 0xe7460942358af2 0x9c61388b248473 0x1cce115810314ad 0x10423d0c51318c1)) (q (w 0x15c6c94411842a 0x14a202bc157119e 0x1b1c44d415788a2 0x7c455a47b180ae) (w 0x1b441c986e68fbf 0x1ec439488ce901f 0x20be1898aae8f63 0x15ea42ac4050861))))) (q (q (q (q (w 0x8246bd48778962 0x1b6c5a748978b52 0x228e19c8b5a913f 0x226c3d886c31195) (w 0x44429a405780ae 0x226e0968d1c8f63 0x20ea453c50f13f9 0x143c51e47078e0e)) (q (w 0x22be0818d369077 0x1842459c3851771 0x1b3467148b78c52 0x22fe3678a2a9177) (w 0x3422461c6cd1a19 0x1b7452848c58dba 0x233e31e8d4c9197 0x178a455c39d1155))) (q (q (w 0x18f413845e38742 0x1e8600887a084e3 0x2f0a469c00315c9 0x8145954a058206) (w 0x28f61078caa9457 0x1892197c389065d 0x22aa310c6210d56 0x18ac5ea4625866e)) (q (w 0x234e03788d29157 0x2662197c6d1065d 0x2082524c62d0c5e 0x1fea410c81f0c52) (w 0x2a22525c8ef00de 0x1dbc36e85471536 0x15c0738bfe94a3 0x9a402d82909513)))) (q (q (q (w 0x2abe13383629537 0x14d2264c99d0991 0x4b43f34ae5822a 0x42c64a4af1826e) (w 0xd8a595c525164b 0x3fc6644b2d8242 0x40c66c8d6a969f 0x2ee61158174976f)) (q (w 0xe646ca86bb13fd 0x11142ce85289787 0x26225eac49f0956 0x22525ecc5af0b56) (w 0x2f665ec88890b52 0x25f444681231525 0x14d25f5c6c1123a 0xa925fbc1230b6a))) (q (q (w 0x14454e4bff84de 0x149c222808302e2 0xd4c19286bb066e 0x5d2603c3990206) (w 0xab221dc43b0542 0x40c1cc843b0106 0xa6421e81748877 0xe6408186550876)) (q (w 0xb1214ccbc3180e 0x12b4035831d17fe 0x1aec19b8c6517aa 0xf8c14c8355047e) (w 0x301c1f083e507ae 0xa665e183990206 0xc76406820110a5 0xc740f581f51015)))))) (q (q (q (q (q (w 0x240098810863b 0xdda1ebc823001e 0x2f6a21dc4150716 0x8146564bc38666) (w 0x1004610842e97ab 0x2de05b85dc97b7 0x150a5ffc0511899 0xd92603c0450092)) (q (w 0x349a609c40d0246 0x16c43864c4588a6 0x4642d98534989b 0x1e9e3d384688b67) (w 0x318628184f70011 0x562636c6b70a51 0x325608c8c7383de 0x12c62ef84b10bb5))) (q (q (w 0x1cf2580c0571601 0x15c3a3473d80ae 0x1cfe02b873e8e8f 0x1e023a2c0570e89) (w 0x15c04d478180ae 0x1e0e02b87828137 0xaca3bfc0570efd 0x15c09342b380ae)) (q (w 0x31c602b8c70824f 0xb2a527c057149d 0x15c61b42cb80ae 0x602b8000986f) (w 0x13b202bc55d0ba5 0x1dec52787b70616 0x174e394897689db 0x1c423dbc4530921)))) (q (q (q (w 0x247a655c4050b5e 0x1f1a656c91d0c52 0x1f1e43b87a98f52 0x136443bc55d0ba9) (w 0x18d42fb44d98a8e 0xc2e1858a4e8bef 0xb5435384e30189 0x1e7c21844e38cde)) (q (w 0x10146558cbd900e 0x1a9a664c1f71957 0x26b266cc2d7059a 0x237a671c6cb0d9a) (w 0x26440098009001e 0x34063a3849a99f3 0x10c421b83f90595 0x321e1018c8687f3))) (q (q (w 0x1512681c54d15b9 0x342628b86dd027e 0x214a689c4b70919 0x2c120f6c1ed03f2) (w 0xe1c5c14b05847a 0x317e09c8c5e9a3b 0x2c0a693c399197d 0x168c3d64d37870a)) (q (w 0xba433d4d4d8b4e 0x3fc1c38b7e9b03 0xb7616e80949b07 0xffc1b08a351381) (w 0x359e36d8d66946b 0x361622981010a55 0x348a6c3c3851b29 0x3626330865d0c6a))))) (q (q (q (q (w 0x26726c5c6c31361 0x1b6c04e4d8d9b12 0x3646318861e813b 0x35460818cd51aa1) (w 0x2fd6330865f17e9 0x24226c9c6bf1369 0x3440ba4d958d86 0x99c5904d9782e6)) (q (w 0x198432e8d229643 0x366632389731a47 0x26726cdc6cf199d 0x3c43ca4d999b32) (w 0x367e13382929b3b 0x24226ccc6c11b31 0x33cc1bd4da18d92 0x36644d84cf386f2))) (q (q (w 0x193c6914d998e6e 0x1cce39982989b47 0x1e9a6d2c11f0a71 0x359443747a78e8e) (w 0x1b042644da7936a 0x36a64b98d230993 0x13262648d8912e5 0x12b425484a31b51)) (q (w 0x36a645d8cf89b13 0x12b425484a30991 0x17ec6b785f88947 0x1326330865d0576) (w 0x6426b7c12902dd 0x9fa0c8c0fb01de 0x1445a94dab80a2 0x4b4078817096a7)))) (q (q (q (w 0x36be360899c9b5b 0x2642251c4a31361 0x18e445d8db18e6a 0x128e330865f0946) (w 0x36ce01780d3088d 0x31de104811f18ed 0x36d62d48d210a71 0x10d460acc150f2d)) (q (w 0xccc1c38bb69b6f 0x267451785fa9b73 0x198432e82c3057e 0x198432f809c945f) (w 0x1da63b487f2813b 0x1b0c3608a2f1211 0x35862878d60945f 0x369a6cec1011b39))) (q (q (w 0x198c1e183cd079e 0x14c23f4da78cba 0x36f619983789b77 0x2672625c58b1895) (w 0x26c26dfc6291a46 0x370e5178dc18e42 0x264452f82091909 0x22fc2d0833f01aa)) (q (w 0x1b3c287883b0d7a 0x45c5128983111e 0x2f6c3ce8111023e 0x198c4848da7085e) (w 0x100418186610586 0x10be6cc893b1246 0x2ea44c18c771b61 0x248c4b9842f073e))))))) (q (q (q (q (q (q (w 0x26e449d8303101e 0x366451789b11b86 0x1c140d683f2885f 0x281c150817506a6) (w 0xb0c15d85e30206 0x1b9c35786ad1b32 0x1ca44da48bf8752 0x22fc642c9090d8e)) (q (w 0x371642588bf92e6 0x10be51789b1085e 0x22fe51788bf1361 0x22fc425854f1b61) (w 0xe7c37386cf1306 0x10be2178a2f1362 0x47c4b98da717b5 0x22fe6cc893b0606))) (q (q (w 0x37125edc42f1b41 0x1b9c3678983117e 0x17ec407829f1246 0x10bc4848bdb133a) (w 0x28bc4d88dc31372 0x2e6214fc6610cba 0x31dc42589730206 0x1abc36789911306)) (q (w 0x232437387350d5a 0x366449d82bb0606 0x17ec2fc80310992 0x25ca217c6610cba) (w 0x31dc407c9830a1e 0x1b8c35e87351322 0x10bc1d083451096 0x197433185fb0992)))) (q (q (q (w 0x366449d83030cc2 0x264463b801e885f 0xc0c42583ab0e6a 0x23b46cc893b06b6) (w 0x1b2448488bf8742 0x2d925ccc42f133a 0x25cc42585e3196e 0x1b3c4c889830a9e)) (q (w 0x2e6437387350d5a 0x10bc4ce86c91212 0x1fc249442f8576 0x1d3463b84611096) (w 0x1a9436789911306 0x24ec18186e70e6a 0x242445f874d9b32 0xaec198899d0d92))) (q (q (w 0x128c4d38267057e 0x22fe21788ed1b32 0x145c22484731941 0x1cd44c88c771306) (w 0xe8442586e30d7a 0x13243a68031068a 0x10bc45f85f90bf6 0x1974464866304ce)) (q (w 0x269c49d83030cc2 0xaec19888ed0946 0x3212198c2bf1b32 0x1b9c19889230712) (w 0xa7c19889230da2 0xcc61338abe853f 0x36ba217c7f30f26 0x25cc14f89b11a46))))) (q (q (q (q (w 0x26e46c48dc0853f 0x82421a429f853e 0x191c6d789b08947 0x1e5214fc29f0ca2) (w 0x132607780ff1a96 0xd423a6c6471b5d 0x1542f748bf8d5e 0x23262288dae8bdf)) (q (w 0x2afe330865d0bf5 0x47c2008a630e25 0x6b452b4b998b52 0x281c68d8c65176e) (w 0x1abc0818d2313fe 0x12b437389730d5a 0x2f6e64285d70e52 0xe84642c6c71211))) (q (q (w 0x36c439489b517b6 0x36d43048ad697b7 0x10045cc854f0b52 0x260c6d88d23823e) (w 0x1b4436789a71246 0x1c844dc86e70d9a 0x2f6c42587371276 0x1ca436289b49b43)) (q (w 0x1af4691880e9b4f 0x198c1c483451246 0x2f6c42587371276 0x22ec4d38da10dc6) (w 0x198439089b90cbe 0x32146d3899d157e 0x19446d88729136a 0x149c07e859c8cc7)))) (q (q (q (w 0x3f40b746e38a46 0x26766028436901f 0xd6435d8705140d 0x1cb422985f5176e) (w 0x298c51945f58206 0x3692531c401023e 0x1afc4d84abf8b52 0x366449d4bb78cc6)) (q (w 0x16b433c870c97b7 0xfd62c583f48cf3 0x144c19d813b1691 0x9a423288b69693) (w 0xa7c3a686a684d3 0x198c4d8865d0cbe 0x742598c368e9b 0x2f4149815b007a))) (q (q (w 0x16b418680610176 0x17842ef88230ab2 0x28943a684e70a16 0x1fc43b287790eae) (w 0x255c32c86e10fe6 0x82438e89b911da 0x1cbc4c8855317b6 0x198c4d88bb7136a)) (q (w 0x189c6c4401d9096 0x7633189b1003a 0x198c4d886551b11 0xfec387401d803a) (w 0x2f602f8744807b 0x1d1a259c5090bd5 0xd922d6c115023a 0x303c517474d84ce)))))) (q (q (q (q (q (w 0x47c01c83629097 0x100c1fd8780916f 0x26d639789b4945f 0xa4c092801b0e7d) (w 0xbb41b28b2d051e 0x1dec3ee867b1b02 0x1e4c4ab86590f5a 0x1ac057401b8ef2)) (q (w 0x12a415f823902d6 0x76c0c8801d073a 0x10a400e84ad15c6 0x26d2057c2bf0586) (w 0x64633189b10d7e 0x264211cc1071689 0x9841b241918322 0x191c26489468527))) (q (q (w 0x740988333070e 0x283c10588228993 0x198c4d884e70a16 0x17d44b9477b8322) (w 0xaec3bd86a70c8e 0x16a414f865d0cbe 0x153437087f1144a 0xe1c33189b10322)) (q (w 0x26e42eb873b003a 0x17d621686630322 0x5c050817f0f29 0x2b8c0ed886f1046) (w 0x78c101820b0e7a 0x6c33d84b10fba 0xc8c1318add099e 0x48444787690e26)))) (q (q (q (w 0x2fdc2008111024a 0x248c214842f16da 0xb0c15f842d0bea 0x12a42eb85d112ae) (w 0x1fcc2d4852d095a 0x28943f489f713ba 0x26e42a686e10fe2 0x23b433189b10322)) (q (w 0x1dec353401797b6 0xa7c32e865f0992 0x16a437087f1144a 0x26c40c8854d1372) (w 0x35fc3f4401b8cc6 0x198c4d8854d0dc2 0x195435341218322 0x6c0f185df09ce))) (q (q (w 0x197432f8121111e 0x1fc451285a9053e 0x6444dc854d0dc2 0x6e00b86631362) (w 0x12c46db830b1045 0x2b740f18213099e 0x1c4c19180af05da 0x1004088888f0ed2)) (q (w 0x6c4918b6d17ee 0x255c32c842d187a 0x12a42eb85d1003a 0x27742d4852d095a) (w 0x1fc451287e913ee 0x6444dc854d0dc2 0x6e00b86631362 0x6c49d829912e5))))) (q (q (q (q (w 0x6442eb801d002e 0x24243318d8a802f 0x132c5274017802e 0x5e38e80168037) (w 0x197432f877b1861 0x197c62140af853e 0x364a090c29f0cba 0x5e33189b1002e)) (q (w 0x98e17582ef0c19 0x5c215fcbaf0dc1 0x23245b542c38202 0x5c4c1801d12e6) (w 0x26c46ca86631362 0x139c24640178cc6 0xbbe6ce801c85d7 0x2d1a185c21f101d))) (q (q (w 0x82c12c44298676 0x12b602781d88953 0x5c31386d317e9 0x269c3178d8c8993) (w 0x198c4d889731b7e 0x14aa2fac0170c4e 0x13242b8848105de 0x82c4dc85e11ada)) (q (w 0x2bc27388230b52 0x197432f86a70242 0x1fc4512829f0cc2 0x25cc6df89a71096) (w 0x6442a680170c4e 0x198c4d885f511da 0x8540a740af9306 0xbbc0028a5702e2)))) (q (q (q (w 0x368c54682af04be 0x27414f82bb0106 0x198c4d88dbf134e 0xa641d180170c4e) (w 0x6442eb80af1276 0x744b985f511da 0x25cc6df89a71a92 0x198c4d880170c4e)) (q (w 0x28ba00bc65f0cc2 0x119429b401d87a2 0x1c3204ec5ad0e8e 0x11fa057c533099e) (w 0x123c06484dd0142 0x64603082948243 0x249c44983831741 0xaee1e68342853f))) (q (q (w 0x1f82177ca171115 0xf8c5e644c980da 0x29e22fac39901f6 0x246a32cc0fb070e) (w 0xe1c54542ef85de 0x17d610f85f48cbb 0x197e4df8417124d 0x188a330c0171709)) (q (w 0x8f4162466384fa 0xdec1be840f0826 0xe1c493473b802e 0xccc32e4747909e) (w 0x19fc2f68d6c8ef7 0x191c30047958c62 0x1c7448647dd8cce 0xe641ac480f921e)))))))) (q (q (q (q (q (q (q (w 0x1cbc39889329047 0x8fc11e83789097 0x17b433f8d9090df 0x4d43f0488f8da6) (w 0x8ec5c8812b1193 0xccc56d8b7f162e 0x268449389bf0e8e 0x23b600b890d109e)) (q (w 0x17e2177c2ef1085 0x18c42fc49098d62 0x24ee33982569247 0x67e0cf819b0861) (w 0x2804491c5ed1245 0xb124abc903120a 0x5c05142c5802e 0x25ce00b8ae68147))) (q (q (w 0x2c2a1efc01707bd 0x5c0764983802e 0x264600b8a7281db 0xf624d3c01714f9) (w 0x5c56c43d9802e 0x26d600b8b949363 0x29824dcc0171721 0x5c0044a61802e)) (q (w 0xc5e00b83168013 0x4a007c017001d 0x5c6474013802e 0xc6600b831894e7) (w 0x31a253ec0171969 0x5c68a4a8b802e 0x2b6e00b8d5495b3 0x2512573c01717ad)))) (q (q (q (w 0x5c63a4945802e 0x2cb600b8c609617 0x2c12208c0170821 0x4a43f04017802e) (w 0x24041778996960b 0x2d1600488fa85df 0x21d25a3c14106ed 0x2e1642e8853142e)) (q (w 0x245c8c0130fc1 0x2e5627d84ef128a 0x24009800f1151 0x2e86321848a9153) (w 0x2d16009800f1689 0x9245d7c66b0bf5 0x19241534bb78c92 0x924335860097af))) (q (q (w 0x4c3e14bdb8c92 0xfc1354bf58012 0x9ae3278cd6807f 0x2e4231bc6371a71) (w 0x1e025c8c009001e 0x1f121e2c3c50796 0x202a1e5c1410276 0x199c3004bf7840a)) (q (w 0x8ec1aa4c058c92 0x84c4054c0f847e 0x8744064c31841a 0x2212618cc3110a6) (w 0xab2621c011000e 0x2972630c32d0caa 0x297621189a71306 0xb1232ec2730cb9))))) (q (q (q (q (w 0xb12634c3150642 0x6f40db808b0302 0x93469b4c7587be 0x108420d82c4990b) (w 0x177c02c82ea991f 0x3c00a42eb82b6 0x9aa65ac0090026 0x41441e426b849a)) (q (w 0x197266bc82b01e6 0x2324493465d8666 0x345619d8d669193 0xb125fac00f17e9) (w 0xccc6b3440f881e 0x8ec61988d09a6f 0x50409d87d09867 0x26c4136842106ee))) (q (q (w 0x34e645288b31786 0x2a025a3c273168d 0x103a540c24d0c9e 0x192412f440f8826) (w 0x237a12fc2a5055a 0x29ea6a4c13b0282 0x1d041624d558842 0x10ec6214741991e)) (q (w 0x177a21dc00d047a 0x85c0b74c4389ce 0x4ec3fd4d678262 0xb3c4d34d6d8282) (w 0x35fe36b8379054a 0xccc58b873b1369 0x91c6c788be8e77 0x362635282ac9b03)))) (q (q (q (w 0x3440018135021d 0xd4c4d8878c9b17 0x9261248b1e9b1b 0x187a630c08118c1) (w 0x15fc4ac4d8f8d06 0x13dc28189589b23 0xb1457b841e9b27 0x2bde32a8d70883f)) (q (w 0xab250aca151a15 0x552685c31504de 0x17044ac4d71823e 0x19e0338c089b2b) (w 0x302633386490bf5 0x350c5b38b1f0589 0xaac15782f11362 0x4440f18a92963f))) (q (q (w 0x1fda6a1c17102ea 0x4a44464d998252 0x260c1ac4d9d8f8a 0x2a0c58f40fb81f6) (w 0x1b343204b1f849a 0xcd412382c48c83 0x260c6d0c35306b2 0x19e18f80669b47)) (q (w 0x303c1358bad0889 0xc7e02984ac84d7 0x112a256cc331149 0x2c7c604807700d6) (w 0x2c7e12686250c92 0x18025d6c58d1b21 0x3022619c669089e 0x5c6c74d918bda)))))) (q (q (q (q (q (w 0x11842994017858a 0x2c160978b049b1f 0x124424a84d308fd 0x369e33b86209b4b) (w 0x193c12784550c01 0x36c60bf87fa9b5f 0x36626dfc6ab0bf9 0x4a43f34d99825e)) (q (w 0x289c21b4dc1825e 0x2d2c2234a278bc2 0x370e17882849697 0x1f826e2c2af0556) (w 0x1b9a6e3c13b0282 0x10841c0464d8c9a 0x372e0f781549b93 0x118e23284631a01))) (q (q (w 0x34ea232c4611b4d 0x6740cc4d018c86 0x4a409787d08333 0x48604081209a77) (w 0x30226d3c1191b95 0x31e445d4dcb8476 0x3736181829498f3 0x88a57ec20715f9)) (q (w 0x19dc45d4223840e 0x374634086209b9f 0x31a6e9cb5b0589 0x2044174dd585aa) (w 0x17e449d85fc8103 0x115412a85fc905f 0x375e02886229277 0x226431781cd1179)))) (q (q (q (w 0x2266313823b0482 0x3642541c0831505 0x93c31b4d91849a 0x9ec6e9463788aa) (w 0x37426e9c6db0702 0x113c3384dd188da 0x376618a86a68ce3 0x34ca6e9cc8f1ba5)) (q (w 0x228c1624d338d02 0x376e0fd88689147 0x377637585850e11 0xb12232c26108c9) (w 0x377e35886ed16f2 0x31e2672c63119c9 0x323c4514c798d62 0x562339c7090ce6))) (q (q (w 0x9ec6e448a380b6 0x37866bc875c9b93 0x3722344c689113d 0x15ac28d4dc98db6) (w 0xce457583c101be 0x146e0158be881bf 0x361a16ec4c305b9 0x1b642fb44c38666)) (q (w 0x17de1998d828ad7 0x3662575c3851a6d 0x191c6194be98262 0x34de31d8dd09867) (w 0xfd2399c3990e65 0x9046e543f58422 0x2de636d8b789b07 0x1f7a699c63b1a65))))) (q (q (q (q (w 0x18b46cf47df8a9e 0x255e37b89569b0f 0x2afa3d3c4430f4d 0xe5c5404abf8a9e) (w 0x107e4c1841e9503 0x2c7a6cccc0f1b45 0xc946d04b1f873a 0x25ce60789729b3f)) (q (w 0x34e2528c35b14a1 0xe1452e44d189a2 0x118e221846294bb 0x138a4dacc0f1369) (w 0x303c6c644e3864e 0x2c0661d8b009a73 0xd4a04dc1e70135 0xfb408485931892))) (q (q (w 0x19e107806683cf 0x138a268c38509a1 0xf7c33944e389f2 0x13e61d08a0a87bf) (w 0x26c2339c21d02e9 0x26c43844c49847a 0x1bb412482c49b1b 0x3022124c3df0d62)) (q (w 0x192c4d14c09849a 0x36562dc8d949b43 0x2862484c9090e11 0x1b42494a198c8e) (w 0x323c5bb87409b47 0xdd61ba867a8e83 0x2dde1af87db0c21 0x76a6e5caa10eb9)))) (q (q (q (w 0x8244154dd18306 0x1642474de38406 0x2b541b24de582b2 0x20628580809bcf) (w 0x26c4634826d0559 0x367a6f4cbc307ba 0x18a44744deb9362 0x2632524ca4911ce)) (q (w 0x26b26f6c8e50c5a 0x1c4a6f7c8f30c5a 0x16a456e876908ca 0x11963f489f713ba) (w 0x1ae41bd4df18802 0x6242b74df38d56 0x268c31489ac8313 0x240c31489049beb))) (q (q (w 0xe041fb87129bef 0x188c31086b90cee 0x2b7429a84610222 0x16a436d89dd13ee) (w 0x37ee0a087e69bf3 0x37f64228629108d 0x233e04188cf1bd5 0x37fe45e86291181)) (q (w 0x90446a867f16dd 0x242254b6f847a 0x1802700c00f0026 0x380e642824d0e06) (w 0x242c702c6c9133d 0x27ac0aa4e078e52 0x23ea704c11513d7 0x33c2705c1410276))))))) (q (q (q (q (q (q (w 0x20bc16b8701005a 0x20be2288acf0bf2 0x286e2f686351435 0x381e703872912ea) (w 0x2fd62c0858f17e9 0x14aa706c44d1801 0x117459b8e0f805a 0x106020815a966f)) (q (w 0x23f2708c6c311ed 0x1b0c5e2895708a2 0x381c30189578d82 0x384e36487c49c0f) (w 0x385611f823d06f9 0x236a70bc5a91881 0x1b0c41a4e198e62 0x1cbc38e89969c37))) (q (q (w 0x72c59680c29c3b 0x29c0ef4b2d8306 0x2b3a710c5c11c3f 0x322711c5ed0c6a) (w 0x389605381df09aa 0x2562713c6c31201 0xb12714c5810b1e 0x225c43a42f385e6)) (q (w 0x38ae2b8859310d2 0x27c6225844713e1 0x84604482111659 0x2cb61e383d10f01) (w 0x34a2716c0f511f5 0x47c54844f789ee 0x4c2224e2f8b52 0x117422b84af001e)))) (q (q (q (w 0x38c613a8df888af 0x27c2719c209057d 0x154429a4e358276 0x4744514e378b52) (w 0x228e3e58c42823b 0x310e08f854f1af9 0x2b7259ac5a91669 0x12bc2234e398886)) (q (w 0x114c22685130a22 0x1254292846d08ea 0x112271dc63f0926 0x144c3118b63047a) (w 0x14ac01384830d6e 0x1b3431f8e3b0a4a 0x177c2b884e71c77 0x348429a4e3d8bb6))) (q (q (w 0xfec1654d218b52 0x390621b84311c7f 0x243a721c58f1689 0x16047214e458e3a) (w 0x16c62d885349c87 0x3452723c6431c61 0x30a68ac3910256 0x135c0074e498142)) (q (w 0x12fc29444b5896a 0x3ae3c180ea897f 0x11443238c1f1ab5 0x144429144d78cce) (w 0x22f260fc5810f07 0x20c54e4e4b8d82 0x1aec1bc4a9d8746 0x2b1c0ef4e4d8d5a))))) (q (q (q (q (w 0x2b1e0528e2503ae 0x2662712c6c11239 0x1b0444649998d82 0x394636089349c9f) (w 0x259a57ec11f15f9 0xf3442e4e5393be 0x33c3b54e559222 0x1dae3ed88aa819f)) (q (w 0x264c3edc6c11315 0x275e08189d69157 0x27aa72bc6c111cd 0x268a4f5c5b503ca) (w 0x13c42494e598d82 0x28561338a149cb7 0x112272ec0d10219 0x37846d34e5f895e))) (q (q (w 0x2cb41fc4da787fe 0x37862bb85e087f3 0xff4182c3050869 0x39c2d643f987f2) (w 0x39865968a8481cf 0x14940b685131999 0x4a42224e639b0a 0x3614731852b025e)) (q (w 0x39e07382229ccb 0x1034091874b0a69 0x39a61068e649ccf 0x2cb255ac1f71569) (w 0xc342548a8504c6 0x1fcc3cf87ab0e86 0x98e10187e9150e 0xbb4267837508d1)))) (q (q (q (w 0x1c4c1af8d030c12 0x16a46be8401024a 0x293c1e88bd4824b 0xdd662382ed8e86) (w 0x11a607e85931cc9 0x80c422888d10d6 0x22f40f1820903ee 0x394c3e58ab4899f)) (q (w 0x83407e8e62956b 0x27744fb812497ab 0xa2c56b412593be 0x36dc09287e90dc2) (w 0xdd26bec5a90802 0x289450784b10eb2 0x30f43f987f10f3e 0xc121bac5a913ee))) (q (q (w 0xc6c16243058806 0x39b608184d69cd7 0x35c2737c5511086 0x2f9c4404d7183fa) (w 0x8040f584e7102a 0x2f9e2ed85d903c6 0x2212221c4430a65 0x36141c682271a96)) (q (w 0x21fc406882d1a8a 0x353e6a789d6871b 0x22726e6c0591b99 0x311c3d54e71864a) (w 0x27dc51284b10eb2 0xc2451787e90fe2 0x153454282bf0dc2 0x4c439d4e738b52)))))) (q (q (q (q (q (w 0x128a73ac103070e 0x761018a85003a 0xdd42018c230945 0x14b438e88f30ea2) (w 0x1e7c47588dd0a9a 0x80c3f489f70fe6 0x15ee3d4857a8947 0x126c71b80e70e85)) (q (w 0x1d6425885df188e 0x39e2d4854d03fa 0x398a3a8c7311ca1 0xe646a847a98f62) (w 0x6740cd834291bb 0x67602f8bd28337 0x1fa44fb854d188d 0x39a25e9c7f1144a))) (q (q (w 0x38de43e885b113a 0x1ea2734cc3b136d 0xc340c847a981fa 0x4241f68bca8323) (w 0x1d646384bcb8b26 0x1e7c4fb8a25060a 0x1fa43f88bd307a2 0x15343708e730fe6)) (q (w 0x1cb2739c2030b52 0x240c6dc838708a6 0x80c6be891d0d86 0x268c3a88e570a9a) (w 0x2f526dcc6c10e3a 0x2a3c29a888d0222 0x16a445e87510a9a 0x21ac2c9871d1346)))) (q (q (q (w 0x27dc4ee86c11b72 0x2f562a686e10fd2 0x35f44ab86591239 0x21ac5ea862d099e) (w 0x1d4472b854d1b72 0x2f56360871d1346 0x27744fb875f01cd 0x100c17687970f36)) (q (w 0x1d0c1868db707f6 0x16a42a68759141e 0x16b43f142ed8412 0x67438685350cf6) (w 0x1d944ee89f7060a 0xbb43e987cb0f3e 0x18b410485a90a9a 0x1eec68142ed9ce6))) (q (q (w 0x283c62384c71006 0x2ba33dc5a90a9a 0x19ec3e589dd13ee 0xbb4057c5a90a9a) (w 0x207a33dc20905db 0x309410782430322 0x240c08483ed1796 0x1b843f987790d86)) (q (w 0x2234216854d0dbe 0x211433d886b1726 0x253c38e89a317aa 0x1b0472b87511336) (w 0x9f412887c48323 0x5fc1c08dc9058a 0x6ec0e381c50302 0x309436d8333174e))))) (q (q (q (q (w 0x4241f68bcb123a 0x6445248e071afa 0x223433d886b0b26 0x2f5442282091726) (w 0x10b472b854d0dbe 0x253c45e899b0ea2 0x646360871d1346 0x6ee1e88309086d)) (q (w 0x1fac370862d1602 0x1f2c3e6879f13ee 0x153410184b10fa6 0x374a0e2c4970b52) (w 0x44436d83331bbe 0x14d448e888d058e 0xfb46be8a8f1602 0x240c3138a490c5a))) (q (q (w 0x27dc3f586c30dc2 0x12c43e587cd13ba 0x125c0e2886b099e 0x1c744d185a90322) (w 0x22f43a88e570a9a 0x338429141918d82 0x191c24bcd85038f 0x6444e8819108a2)) (q (w 0x31042d485db0ae2 0x1b843f88a250dee 0x90c6e644cf8a9a 0x191c3ee86a7091e) (w 0x14cc33b846108a2 0x20e407387c7189a 0x176c2ef84e7099e 0x310449c85a917a6)))) (q (q (q (w 0x1bdc39886671872 0x1de43b28e190322 0x1fa44fb89dd0fe6 0x153437087f1144a) (w 0x16c04e87a681cf 0x14dc0aa815901ca 0x6743f489dd0b5a 0x126c02dc7f30eca)) (q (w 0x126e07e852a813b 0x28940738e170961 0x153437b86e10fe2 0x199c220893681cf) (w 0x189c267c62d0e62 0x39e0c88e1901ce 0xb3416a8be71801 0x95c42f8bfb0336))) (q (q (w 0x40c07e86b711ee 0x307c2fc8243005a 0x191c3ee84d70cce 0x31042d4873108a2) (w 0x1d3c07381910dee 0x1b843f88a250fe6 0x164c24d419b8a9a 0x16b643a849b88a2)) (q (w 0xf7c38481af1919 0x6be2fc86b118da 0x244433386470a16 0x164c4408451114a) (w 0xebc0f38e1087bf 0x2c8c40a83df06b6 0x1cc441c81f1040e 0x78c0c886df0336))))))))) (q (q (q (q (q (q (q (q (w 0x133c46d40e781ce 0x64407386270e62 0x66e132867c81cf 0x35ea01fc03f0a71) (w 0x3382132c5a30ae6 0x361467f89d10c8e 0x1fc45128d7b0ae2 0xaec52643df88a2)) (q (w 0x1f7426b824301c6 0xf7c2d4871d08a2 0x1fcc3a780e70322 0x16b215dc54d0dc2) (w 0xaec1ef85a90e3a 0xaee2a686e10322 0x98a1efc4a31065 0x39cc2f689ad099a))) (q (q (w 0x191c1ef8e690bf2 0x110c228871d0cce 0x27740c885df0962 0xaec3f489f7150e) (w 0x1b843f88a2504ca 0x272131c0e70a9a 0x14c46f2409d8b4e 0x66c30844a388c2)) (q (w 0x16c3f184a30c16 0x2742bb85e109ce 0x26dc2fc85ed135a 0x191c1ef896510a2) (w 0x1fcc3b2871d0cce 0x289413287e9150e 0x1b842d385a90fe2 0x64413184510a9a)))) (q (q (q (w 0x20d202dc0e70576 0xf0c1a7815b0686 0x31b402c870901c6 0x17e424782430d62) (w 0x118422886470fba 0x1d3c3b286670a66 0x15c43f489dd0fe6 0x28942ef84e71af6)) (q (w 0x6442a686e10fe2 0xd0c407409d8576 0x359407181090786 0x17e412186b118da) (w 0x164c22886470fba 0x1bdc38e866710ea 0x153437087f30e9e 0x64402d809d0b52))) (q (q (w 0x1b4271800e80b7 0x112c12b880b17f6 0x40c08080fd0d6e 0x1f7426b8c1f0bf2) (w 0x199c2288d450c8e 0x16c10582030322 0x6bc41b409d81ce 0x49422886470a16)) (q (w 0x1fa438e866710a2 0x2b2c0f1854d0dc2 0x164c10588091062 0x27410482031056) (w 0x16e073805b0322 0x64426b86c31481 0x6447368956813b 0x27604e805b0c5a))))) (q (q (q (q (w 0x28820cdc0fd12bd 0x55c2b887ff0c0a 0x33b46478df3069a 0x17b44748d2311b2) (w 0x17e412a82530d6e 0x21ec46b84510fba 0x23cc1048b930d86 0x189c073854d1066)) (q (w 0x1c7404e805b1132 0xbb20abc1910cce 0x211c43689a5038a 0x17e42f68def12a6) (w 0x378c316862708a2 0x27402d80e702ae 0x2760c886670e3a 0x41c08483ef04ad))) (q (q (w 0x17e43588c6d1aca 0x2742c984510fba 0x16c31381910cce 0x199c2208dee813b) (w 0x2742d486270e3a 0x5202dc19100b6 0xa645e2409d825e 0x10fa073c05b0bae)) (q (w 0xca403e8ac707b2 0x5cc0808be882af 0x7ac0418a5710fe 0x55a0c8c1e310ba) (w 0x363c24941578746 0x1fa44ee80830caa 0x28942ef84e700b6 0x6be2a686e10fe2)))) (q (q (q (w 0x164c07e808118e9 0x82c44a88751052 0x310446a8e530406 0x6bc0f186f70e3a) (w 0x153437087e900b6 0x3c42c08e62838b 0x11342228c011a76 0x125405380a108a6)) (q (w 0x80440a850b0f1e 0x20c32a846910be 0x78c09288a51102 0x16c0e28e67035e) (w 0x39c2a686e10fd2 0x98e38e8894838b 0x1c7446a846910e9 0x78c0fb820304c6))) (q (q (w 0x37a2131cc3f035e 0x20c32a82bb8206 0x29bc452891111ee 0x308c27642ed850e) (w 0x10242028ad30646 0x118401f43299876 0x19547238493120a 0x277414388f50106)) (q (w 0x13b4730403f950e 0x40c6078deb05c2 0x1eb43d58771007e 0x30ec0a887070eb2) (w 0x177c27384b117a6 0xa1c53787f1144a 0x71436182ed187a 0x1fa44fb805b01ce)))))) (q (q (q (q (q (w 0xfe131854d0dc2 0xfdc42e811114f5 0x303c0f38deb0a6a 0x28dc2bd8e370646) (w 0x29bc1768329007e 0x176c25885710d86 0xa1c37b8bd30bbe 0x1e7c0a8870700b6)) (q (w 0x1fc451289dd0fe6 0x98c61d81c501ce 0x153437087e913ee 0x365c08087d0807f) (w 0x24440418a571a96 0x214a131c287143e 0x2172176c8790f52 0x24aa194c8a108d2))) (q (q (w 0xca619483910262 0xca4429859305d9 0x78c13181f70406 0x277402d81c5007e) (w 0x39c2a686e10fd2 0x20c3d88170807f 0x716091853481cf 0x2294440846910bd)) (q (w 0x19242288d5c87b3 0x177c1f7c4e707bf 0x1cc4708443f80b6 0xfc02d8b1f0883) (w 0x10fa234c1af0406 0x27420c443f8a9a 0xe8c6a280831b0a 0x176204ec2ed0336)))) (q (q (q (w 0x32d21d1c57107de 0xf7c27f8c1f09e6 0x66c1f7c80b08a2 0x2741ec820b0337) (w 0x10fc0f181c50746 0x1fa44ee805b08d2 0x153437087f1144a 0x55c40841c5807e)) (q (w 0x218c08080f10876 0xe3407384150262 0xa1c50f81510a5a 0x6441d182630e3e) (w 0x175c0ca81eb0402 0x39e0f18287143e 0xe8c04e81f50335 0x2760f1826301ce))) (q (q (w 0x80c1d1832905d9 0x6bc0f1809d03ee 0x2774512803f038a 0x153437087e90fe2) (w 0x167c370403f80b6 0x39e2c78c00813b 0x1f9a0abc6b70ce1 0x92c57b41918202)) (q (w 0x5c4094812f0fce 0x243c526839d1bd6 0x2f6446a80830d86 0x16a402d852d0e3a) (w 0x15cc61b403f807e 0x176c2588539098e 0x13ac6f0419b8bbe 0x1d4c031819b1a9a))))) (q (q (q (q (w 0x64072873f0e7a 0x66e398883880c7 0x385c29a41af807e 0x47c37087e913ba) (w 0x6be2a686f7035e 0x1824423863d1be1 0x10043b487130a66 0x1c7402d88510b52)) (q (w 0x1b843f489f713ba 0x7162a6803f035e 0x243c1f68a7f1cb1 0x18c71588750d86) (w 0x56407189b7116e 0x82408f8d191886 0x1d944ee8a25038a 0x1fcc3f487f10f26))) (q (q (w 0x21c38e81af0dc2 0x15342eb86f706b6 0x123a031c05b050e 0x21120d7c64f08a2) (w 0x114460241c58d82 0x1b0442281f5849a 0xfc02d86c3106a 0x8061c281e6807f)) (q (w 0x72131c6c31209 0x9941ba87ab1846 0x110c4fb87f30f3e 0x289425887e913ba) (w 0x2bc2a686e10fe2 0x28046ec8248803b 0x1b0444e86f71206 0x216c3e38c4d0cee)))) (q (q (q (w 0x177c2738655003a 0x2bc47a85db0ae2 0x2e4c43e86f713ee 0x110c3f88a250962) (w 0x153437087e913ba 0x1c7473486c3121e 0x1fa44fb806300b6 0x153401f84410dc2)) (q (w 0x16a43618e44815f 0x18c61a40af815e 0x1b8454887e88493 0x2f5a194c54d05db) (w 0x9b43608935049a 0xe141ee89b118d2 0xdd637b84ad0e62 0x1cc41ba8c851ca1))) (q (q (w 0x926124805b015e 0x4241f68a7f1c49 0x18c494801d10ba 0x1fc451285db0ae2) (w 0x1b843f489f71cd2 0x2bc38e854d0492 0xdda00ec03f00b6 0x38cc1fb8a7b1892)) (q (w 0x1f121bac3850786 0x1b041568273190a 0x1c2402c86990d3a 0x3dc123866102b6) (w 0x2f0c581832501c6 0x1d941c284c306ea 0x74192c6e10fe6 0x176c19485710222))))))) (q (q (q (q (q (q (w 0x92437087f1144a 0x2bc01f805b0a9a 0x218c07b87e6803b 0x24a44a084c309a2) (w 0x2b3a124c71d17b2 0x4ec6fd43298c9e 0x12946478b46871b 0x2c0c5bd80f7048e)) (q (w 0xdd42c0858f1786 0xe14261838d064a 0x1c745ec88d51252 0x14b400e85a90492) (w 0xfc031805b0a9a 0x1cc449b401d815e 0x2060f1808080c7 0x28f4033869b1615))) (q (q (w 0x41c07a87d100e6 0x164c196808118ea 0x229442f8881102a 0x8240f1805b0e62) (w 0x7410381f103fa 0x1b0c487401d807e 0x15c4071895e807f 0x49445183de80e7)) (q (w 0x23d46fb890f0b52 0x110402d854d0d86 0x1c7470d801d0c06 0x31b42fc408192ae) (w 0x23d4691890e815f 0x204220871d0d86 0x1f72040ce0704c6 0x399c6ce412588a2)))) (q (q (q (w 0x342c4d1824b0b52 0x37ac38e817115ee 0x2474081839d0106 0x15340fa8845117a) (w 0x74314862700b6 0x16c0fa8c5c8493 0xc9600e862904c7 0x18a42a68d211345)) (q (w 0x7402d81f5023e 0x20438e8249064a 0xdd40fa8cac86eb 0x20400e805b0c06) (w 0x40c54188ce83eb 0x204360826286eb 0xe3672987e884c7 0x26621bac39d06e9))) (q (q (w 0x7121d1c847163e 0x74313805b06ea 0x20402d83a31b22 0x34844d643a383ea) (w 0xf6608f854d0e3a 0x268a20ac11f1a41 0x1c7420a86c11b22 0xf6602d854d07b2)) (q (w 0x247c3608d911239 0x7d413183a307b2 0x24d2040c08100b6 0x37da0fac9370c52) (w 0x3002131c01d0d86 0x1cc45fd8c1f09e2 0x1adc0cd845107be 0x7431384510bf2))))) (q (q (q (q (w 0x66e02d82630cce 0x2054196850b0241 0x81c22887311102 0x14b4131819b03e2) (w 0x78c00e862700b6 0x48419280628243 0x36443a840638102 0x18e02d80631c0e)) (q (w 0x1e3c249804f1975 0x37f441080830a16 0x126c1f741218c4e 0x4841018e1b00b6) (w 0x2040f182090416 0x18c296805b003a 0x92458f88468337 0x16c29681210336))) (q (q (w 0x82c10481e3003a 0x381c090c08100c6 0x71431383748337 0x824090819b1b22) (w 0x20400e805b00c6 0x3c0ab8bfa80c7 0x307c24884d308fe 0x206228808307be)) (q (w 0x48600e873103e9 0x4842288e030881 0x18c00e862700b6 0x361460f80e68243) (w 0x340446987d1189e 0x20c1ba8d37153a 0x9d431383911a2a 0x144c07b852481cf)))) (q (q (q (w 0xe14546814b02af 0x1a746c6414b95d6 0x2ae46ef814b062a 0xccc1bc87310e3a) (w 0x52e36d838504ea 0x15c40a581411c69 0x16a471887cb0bb6 0x217c41c894103fa)) (q (w 0x804256873115d6 0x1bdc0738e070986 0x74313854d0a5a 0x16c03181210e3a) (w 0x52e6c88e0681cf 0x39e02d812101ce 0xe4404182bb1789 0x37fc031862700b6))) (q (q (w 0x242244121803a 0x29ec0e98b8e8337 0x3dc09d80e11bd6 0x323a0e9c333070a) (w 0x1f145a3806f1b02 0xe14630823303a6 0x74e35682010986 0x9b41398c571bd5)) (q (w 0xdf20fac4c3070a 0x22340fa81d30796 0x1b0419984c3070a 0x2f1438e8df51726) (w 0x175c6ff81211bfa 0x10b4031801d00b6 0xa5c1c0412181ce 0x382c35c86ab1be6)))))) (q (q (q (q (q (w 0x20d45c9887d191e 0x17e438e803f0d86 0x2046d78bdb0fba 0x74313852d08a2) (w 0x360c33380e700c6 0xa9a01fc05b0242 0xf744d88c6904da 0xfc1c2824d190a)) (q (w 0x189c02d81211b06 0x381c01fc063003a 0x188434b82ac8103 0x2bac4f88053008a) (w 0x149a073c275070a 0x37a46f582710906 0x1b6c073851301ee 0x20472584c3070a))) (q (q (w 0x18c01f801d0c4e 0x16c01f814b00b6 0x8ec1208328803b 0x16e00e87da807f) (w 0x39bc71340638e5e 0x212c70e842f0dc2 0x26344728ded1236 0x2063978063003a)) (q (w 0x32da073c01d1c4d 0x40c6b5872d162e 0x38fa090c333070e 0x56c15f84371512) (w 0x1fcc3b2879f03f6 0x191c057414b8dc2 0x1f6c057c66708a2 0x252c0a588690212)))) (q (q (q (w 0x154470e88e5131e 0x52e00e884b1086 0x2a243a2811502a9 0x10dc1fd82cb022b) (w 0x1d943cf81fb057e 0x74e2a886e10fe6 0x42410780af1795 0x18440e81d310d2)) (q (w 0x252c36f814b00be 0x222c39888e5131e 0x387442588431726 0x191c48440af803a) (w 0xf0c02d866708a2 0x90c092405b815e 0x741348a9b1316 0x1fa454387f30ef2))) (q (q (w 0x16c057c5510dc2 0x16e00e88e51086 0xc140e981151659 0x16c71581fb033a) (w 0x1e7c3b28a25015e 0x154437087f30fe2 0x387407381211086 0x23946f6871d1096)) (q (w 0x744a5898f131a 0x2c4202dc72f0102 0x12424540818a22 0x293442840af892a) (w 0x4560a0838081cf 0x20f2090c5b51ccd 0x13f400441258216 0x894259414b89e2))))) (q (q (q (q (w 0x30141268e2683a7 0x125200ec01d08a2 0x1cbc00e41f58546 0x1f1200ec05b00c6) (w 0x9f408a405b8d82 0xe1436d8dbc822b 0x286c00e420184ea 0x82c405401d80c6)) (q (w 0x100446c40638406 0x101c388422591e6 0xc4c3dc82a48493 0x1c044824b01f6) (w 0x98e1ce807d043a 0x25c2134c1391451 0x190c31142719ad2 0x1df44b8427588e2))) (q (q (w 0x366c00f42a58dba 0x1b144cd42bb8712 0x1ecc03c82c2857f 0x241a161c37b0676) (w 0x114c53e43138d86 0x1afc4d943258f66 0xe460858b7e86eb 0x3c00480130f65)) (q (w 0x1c841ba89ae8747 0xdd64db871d136e 0x26ba1e5c313135d 0x143c2a043d98d7e) (w 0xf2a203c97107df 0x1b1c48343cb870e 0x294401784908833 0x18b44758d5f0106)))) (q (q (q (w 0x185430684610c4e 0x25c221dc1390cb6 0xdec35d85ef0586 0xb0e1ca81390dba) (w 0x189c38a8a0b1349 0x9841ca8ba90cb6 0x183a21fc2c307ee 0x189c30b89a502f6)) (q (w 0x16842a184610c32 0x98409c865b087e 0x10620bdc2c307ee 0x26cc0bd837d0666) (w 0x4e436e83950e52 0xb0e49083cb02f7 0xf2e0bd86c3135d 0x10ec4d28af912e1))) (q (q (w 0x98438788030fae 0xccc4e4837d07ee 0x26bc09c86dd0cb6 0xf2c483417b82f6) (w 0x5ee49082c302f6 0x260436e846b080d 0x1a041f342c39242 0xfbc52c83248797)) (q (w 0x25c4463850f0efa 0x26cc1ec86dd1a12 0xb0e16189211302 0x51c09f82710f65) (w 0xb0c4908981054a 0xe8c698897084e3 0x148c22b82be854b 0xa944d989710a1e)))))))) (q (q (q (q (q (q (q (w 0xa942c38970854b 0x9c42dd85b70746 0x51c3d942719302 0xaec47542a5827e) (w 0x151a15dc981148a 0x34c42c082a51516 0x1b744638861032e 0x26cc4b8899b0a1e)) (q (w 0xaec4d786bf0d82 0xa964c788491302 0xdd40bd82710626 0x26ca15dc9211302) (w 0xaec4d787290d8e 0x5ec13882a5120e 0x5ee490898106ea 0x11fa138c63f0c39))) (q (q (w 0x129c2ae84ab1a12 0x12542ce80490046 0x1a6c6ad85230916 0x30cc30082410d6e) (w 0xa962288e23159e 0x14442fc86690b39 0x11446ad852b0d6e 0x13f43468cd88577)) (q (w 0x32e215fc2b5093a 0x1a3466c850b0466 0xafc2ce84a70aba 0x33a414183811572) (w 0x34c29182b50cd6 0x95c005833b01a2 0xa94016810d19c2 0x114439086e70756)))) (q (q (q (w 0x19ac12b42a58576 0x1aac6df85f9005a 0xa9615d8451054a 0x158441d88c308fd) (w 0x148c2ce84a70aba 0x111c28980d101aa 0x122c24a807b0092 0xaec228869b0cd2)) (q (w 0x151201fc03f0e6a 0x13f4009847f0aba 0x344248849509a6 0x148c08682a30016) (w 0x1adc12686e7077a 0x33a42fc86010d56 0xaec228803f1b5e 0x279c440403f8e6a))) (q (q (w 0xd0c4a48e551282 0x21f45ab88fe81ab 0x27dc06a890f156e 0x17743e987cb0e9e) (w 0x240206acbd9063a 0x2b8c06a89950d8e 0x13c273850b0aba 0x124424a859d08e6)) (q (w 0x57c15a82bf0896 0xe54078816702d2 0x15c4152825702a2 0xb43738523069a) (w 0x180435586b70486 0x1cdc3908ce90bf2 0x1cd415d80e308a2 0x2524664403f807e))))) (q (q (q (q (w 0x13e49f8b0f1126 0x1994482845119d1 0x1fe41af86f904ce 0x10c43cb879913be) (w 0x356362890311fa 0x23dc06a84011699 0x2adc1d488d7074e 0x80c2bc83a102a2)) (q (w 0xe841d388f707aa 0x35439a890081ab 0x57e1d0885b121a 0x1b1c152c7351329) (w 0x17aa161c15f0577 0x13a189c5b90afa 0xb0c0af83a70d8e 0x1aa43578b5a809f))) (q (q (w 0x62e160818a82bf 0xb0e497801d1261 0x27aa0c5c0110315 0x7445643258232) (w 0x16ec235854086eb 0x151c2b285d4872b 0x160c04043a38a86 0x114432786008103)) (q (w 0x51c09f844487b3 0x56400c815487cf 0x101e20080dc8033 0x2c60ea84e10161) (w 0x18720eac55312e9 0x106636685ed0c66 0x14ac293855f0b39 0x10fe03f88128877)))) (q (q (q (w 0x1e440681291021 0x5d40b78cd500fe 0x1e5402a888e8883 0xc1e18387428887) (w 0x1502171c2e306bd 0x1f12234c6af0d76 0x126e36088ad08a2 0xf0c1ea8a3706a5)) (q (w 0x305421844a38682 0x12ce31985fc895b 0x1862263c72112f1 0x81455344cd8ca2) (w 0x134600e896a899f 0x138e1cb80ed1b3d 0x188a298c01f11c5 0x11c4299c23d0482))) (q (q (w 0x2d122afc8b50db2 0x23f22b2c5c90b86 0x350a2cfc8ff003a 0x32922d1c5710a3e) (w 0x1b2447d45ad8c8a 0xe8445783548bab 0x176611d800d047e 0x44003800d0baa)) (q (w 0x181636388d08bab 0x18122eac5d51199 0x22f432285fb0cce 0x23ec120823b0baa) (w 0x1c00688cd0bb2 0x176641885d58022 0x1c3a302c66719c9 0x18ec2af46098802)))))) (q (q (q (q (q (w 0x1afc46883750abf 0x230400680070022 0x183e35f88d08c17 0x1c008800d06ea) (w 0x126c5b243758bb2 0x22b428786c3113a 0x3400380110fea 0xdd641885d906ea)) (q (w 0x8ec24dc647159d 0x322c1aa45d98482 0x184611d800d047e 0xfca30ac58b0a55) (w 0xadc73883550212 0x2274160823b047e 0x9d636c8274847f 0xade366863f1961))) (q (q (w 0x1ef2160c5bb0f79 0x40429346178b6e 0x4b4374844a8c87 0x1adc35585450f7a) (w 0x105c0288b5c8cf7 0x1fd233ec3330706 0x197234cc0ef01fe 0x4d43fa465d826a)) (q (w 0x40c1a946e98256 0x1ac03b87f48e2b 0x1e643fc86f88e3f 0x1cf61058aa68df3) (w 0x1bf635a86fd06a5 0xe843a7ca39017d 0x149c35680be8ea3 0xe8466d80310ea7)))) (q (q (q (w 0x333a3a8c7510692 0xe843a88d5b0d5a 0xaf402882848ea3 0x37041f9823118c2) (w 0x357c39985e9035a 0x1ab451c8a0714ae 0xe8432086e70c32 0x1d4412582470ca6)) (q (w 0x243c4bc8a4d0e52 0x1c1436289be80a3 0x243c1268c80850b 0x32dc3a943f3937a) (w 0x26f4169834b069e 0x169e2d387aa869f 0x64000874507f1 0x1e5c3ae80cf1652))) (q (q (w 0x153c2d58d791b4e 0x17a608b8965136e 0x7a399c4770795 0x2ed42f48989159a) (w 0x23cc028885112f2 0x24a41cd8941069a 0x1f9a2f4c90f0712 0x115c5ee85cb14b2)) (q (w 0x1af437d856118ca 0x143c12a85270be6 0x262451f801f14be 0x13922f9c5d711e6) (w 0x19a400780ab08de 0x1f9c2d0869b0d1e 0x144c2888a930bf2 0x15c465b85270d6e))))) (q (q (q (q (w 0x954678811f0a9e 0x124a055c5f304a6 0x1b144d145f380b2 0x24a44df86e50156) (w 0x2cc41a2834d0712 0x14442885e9112a 0x332a055c979121e 0x277c55789ad19c6)) (q (w 0x1d3c07181550eba 0x243c4de811f0a9e 0x17c46d0434591e6 0x17a64c4801f1752) (w 0x17a41a28d531251 0xd3c05588f310a2 0x26f4487805107e6 0x122460540ab92f2))) (q (q (w 0x149c6ad8317090a 0xd4c37386bb066a 0x20a41cd81091472 0x7f4103894110ea) (w 0x235405581e30412 0x1441f9834f10a2 0x1464bc89bd121e 0x144055c735132d)) (q (w 0xc412e4051937a 0x71a18bc52b12be 0xb412e864b08a2 0x2cfc4de41c7862e) (w 0xd160188e0e862f 0xd3e6ad845119c1 0x12521f9c5c50759 0x153c6b844858296)))) (q (q (q (w 0x17a62e28b7a8913 0x142372c6c91345 0x19b45bd4051862e 0x1afc4df8c1f0b1e) (w 0x1444bc845110c2 0xbac62a8154862f 0x21d2175c55303fa 0x375c65846fb8b06)) (q (w 0x16442c180088ea3 0x1b6423b8afa8ea7 0x1dc62878a2c8ed3 0x39623c7c0310ff9) (w 0x6ca18bc051062e 0x64a3d3c0d101b2 0x144c1d841938ac6 0x1ea62be8cdc8763))) (q (q (w 0x1ec623a8069091d 0x1ec23d9c4510761 0x1afc4df47b18a16 0x25e418b8989003a) (w 0xb5428d405180a2 0xf540ff843685ab 0x146e2db83ac862f 0x243a259c5ed0965)) (q (w 0x21442f187c78d92 0x28fc567854f1346 0x14432886e70d56 0x114c32147cd92f2) (w 0x1f9419d87e70c87 0x9a62878c6b04d2 0x20c6af8dad0321 0x143c635813904d2))))))) (q (q (q (q (q (w 0x8c427885e88323 0x2ffc07e8da314e2 0x1f9c4958d5f08e6 0x20c6d6865515e2) (w 0x114c6b18dc484d3 0xcac19682690006 0x195404182ab055e 0x13f45bd41918322)) (q (w 0x148c246855d09e2 0x9a422886e484d3 0x1f9c07384730a86 0x143c5788dad02e2) (w 0x2f12073c85112f2 0x1b43f387a11a8a 0x143c0c8864301ce 0x154c2a688511312))) (q (q (w 0x25e402887cd137a 0x1a6c24a40e78bae 0x2c9472e80230323 0x15143de85410cf6) (w 0x19b45bd855d0b06 0x149c3558c3311aa 0x2b3c35b85230c02 0x25e422880510c8e)) (q (w 0x21440b4819084d3 0x180413489890a9e 0x2b3c22886b70a4e 0x1444bc80e70c8e) (w 0x17a62c1852484d3 0x26f442883a10f8d 0x268c073854d0a9e 0x9a4372467b84d2)))) (q (q (q (w 0x26f42a988508f8f 0x26f23e6c39f073a 0x21441d087e38d82 0x243c3e688f3003e) (w 0x9a44d1867b0f8e 0x1adc2fe40e781ce 0x9a6228864b1ab6 0x17aa30ac0fd0c29)) (q (w 0x9c5e0467b8b16 0x185466a81750a4a 0x962013c2210b16 0x4b42a3422183e6) (w 0x1274253859c8f8f 0xa36325828c8f9b 0x1f96545846b0011 0x157426a84b71689))) (q (q (w 0x15e451b85248fd7 0x2b5460947f98ae2 0x207e09688fa901f 0x207a410c7291219) (w 0x2b7c2ee481f826e 0x212623f8d129067 0x1f7e6bc87cb0fbd 0x1df42e287e50a8d)) (q (w 0x1df60a2850f1a62 0x1832425c0030219 0x14045a2460d8fae 0x1dac590450189ea) (w 0x1f5e35f890c8ed7 0x23d242ec47d1189 0x1c844854863828a 0x21b639b890a90d7))))) (q (q (q (w 0x1836387860d1005 0x1c42387c4510c29 0x159c35e44338866 0x1cce36c87328acf) (w 0x1f5a43cc6691245 0x2f14430866d1c86 0x223e2b289f290ff 0x152e0a286dd0a95)) (q (w 0x23f204ec09d0bc1 0x299244cc4f11c86 0x22643eb48a18b5e 0x24042be88fc9133) (w 0x20ca280c9010a02 0x23f2419c5af080a 0x82466948a38b06 0xeb2452c54f0b52))) (q (q (w 0x216a45bc6cf0266 0xfba451c2031146 0x34bc47a48c18d9e 0x230e36586d1121e) (w 0x782335c66b1245 0x4441fb80bb0132 0xc34030856310fa 0x2d1454788a50952)) (q (w 0x142c278890f1026 0x1d5c3cf87eb0e42 0x235c3e589f70fa6 0x178425b88f5148a) (w 0x82427385710a9e 0x21b447b890b0a02 0xbb9132 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,609136625549358421578226147490),(12,10330573015638421454853),(13,2251609936497483573855380341899308),(14,139102516093015),(15,8412530502476195242009),(16,7674638256168252850309),(19,68009936495049693761577108),(20,53198824209243672341971077),(30,1720444884026400827),(31,76171514177247416141127836),(32,36573843362444225194131464),(39,9298280511172259315865),(40,17047003262),(43,8265145769249180598430),(45,1026900988382969977),(49,702640713217089569),(51,6383334645262242160775),(57,125908376330261),(64,1148538315798208669),(67,1491011),(77,389300641935232441916208542080267184160785),(78,36573843403009611417649184),(81,4422080338314117699579800034803847),(85,139654687866976),(86,927826745524093071),(87,127557309071495),(88,1004407731942195343),(90,990910129817165977),(91,871539107576435612249766371343),(93,66800863083426837801893913),(94,122406174390860263425384454),(95,16712122552),(103,28412155085388391460806675),(106,75262458255437407633965085),(110,2398355985748178763798),(111,5071174397523272421231499501068471),(115,139646433239129),(116,1121523314164293729),(117,33551602663459632861003820),(118,869298644079460514),(124,828750302903738501),(125,55617266207344130883035289),(138,74357461157846294518292615),(142,84628054391816724827807751),(144,572005537026596895),(146,64381978300462753186365464),(147,212945636025492529259076435972),(165,14631444613),(171,120960574726291),(175,9113547359708362563741),(187,11806208974138932191257),(188,136904701681848),(189,7181353014),(194,9224371956933029240979),(196,75566055071195379099197599),(197,89620802142363),(198,127557241962632),(200,130307698753672),(201,995397782834733202),(203,118211795656837),(204,708130115659372115451963482134),(205,65894242622850079749456006),(206,84628054184646193965113349),(207,11806335077677747380245),(208,120410818699412),(213,62870636581021727692275848),(215,8449568166842102784136),(221,11806208965891655467037),(226,125354527105048),(227,9187469457735447543973),(228,67405731727066671241920652),(230,1139538264443338916),(233,1013431976714281105),(234,1117009262330716185),(243,1139527816062607517),(246,711654505246302225),(250,8560226106688281059493),(256,1040435979809628329),(264,557121078272726585324201902213),(272,11806208975237504294929),(273,84628386437713650757304337),(274,9371765736939972976680),(279,138553767493696),(282,106390084249003342497579037),(283,950360688592978068),(284,1031445275242373253),(287,9298118385435709562932),(290,11806488233050628382752),(292,1720444882952609847),(299,810742502202318980),(300,11806208975237504303121),(301,1026915284316102788),(302,1026919682362613892),(303,455616342612931225477283119236),(305,6678482549341814923397),(306,106389936675052402558369821),(308,1121522215592165524),(309,69217792390001096586739844),(312,9187586565073077551302),(314,1040455773166313638),(319,819750800968704134),(320,1035927981531660455),(321,1035923583082487942),(322,1144035814071582821),(324,9335097462319832539309),(326,1121522215592526022),(329,1396207697866973206),(332,8265100717857529208985),(333,833265998501306502),(335,623980117149097099099533393950),(338,138555176222816),(345,1751958533056086060),(347,75264155684695099590377606),(349,138555175993397),(351,9371990951015598104741),(352,9076811512392852299911),(353,1139528366354800704),(354,102266259734690),(357,14905446628855839596585),(362,108312969576589),(366,130302598054029),(369,1396149973036703791),(370,86441664311034065799340054),(371,1071986469256954001),(373,58491711421599386827939324010782990356),(374,4464580491881910820886),(375,67704494910301063121977368),(377,860289795288826018),(383,131401304367238),(384,1044961021927252132),(386,11806488200064071442464),(387,2150158271677774314969489882882095),(389,7859182271293958594710),(393,8302021238599640678559),(395,11806479192864883712017),(396,106115355779234),(398,711654512695975969),(399,8191250673024489439367),(401,1720444883154198590),(402,38386641791551661135831060),(404,1031448573777354916),(407,5152348602382944499075917903282326),(408,11437553339481809412137),(415,837769598330101906),(418,120960574595205),(419,837771247731761301),(423,70126147105799939059515524),(430,19647332212727234408218646),(441,8301827550826086908040),(442,1335320),(443,855785096552431766),(447,2892057),(454,1697904892637011999),(455,1121531562716111001),(456,8449568153646822473861),(458,1108009217821393103),(465,628947897159989211547749826710),(470,1108007568822427798),(472,117111143178387),(476,981889732597473426),(478,136905707823257),(479,1108009767241474203),(482,14905446628856040955950),(485,9076843046387611984070),(491,981897982155816976),(492,1062975420436390052),(495,1031441426616230041),(499,7932987261437885997188),(503,1108007568553976006),(504,1135012671898681500),(505,1108005919286091926),(506,8302003224201131188381),(508,1000352269719158940293994381341),(515,4685765761687045275670),(516,1720444882952609823),(519,869299743725289634),(520,477901681466873220910678270105),(522,38386973837479376276873241),(523,1148524020133961878),(524,1121527164602982598),(527,77075699505508196780597405),(532,63475357754257671850197139),(535,13909417045358889328681),(537,38386863053418398359093280),(541,76170591736445543856177300),(543,810732054760554512),(544,6789122479188066156560),(545,140203236565127),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(555,1031444175731146949),(559,1026937276964839556),(561,262474421489161483201370275844),(562,7647042894575060158912772199399479),(563,1468220762757849094),(564,122060220711091),(572,226507516346456),(575,1035945575865442438),(578,1044954973471834245),(580,84628386433217747979804692),(587,574473397349116151990498689177),(589,125909249728676),(591,923326993851793540),(593,55617266225352479594782781),(594,932334193106534532),(596,11806353092076256960529),(597,986377388634980484),(598,4685896368825488080928),(599,119860593524899),(600,12986944728738331992096),(601,1121523316177797284),(602,1076480171736342663),(607,8117526774615312072845),(609,959367338091946117),(611,16711843966),(612,9297848144166145523836),(614,16711606425),(615,11806208974137992618001),(616,1139533859148005463),(619,139103590588564),(620,5152341173534926836467689682354326),(625,7121258459653295325332),(630,17614096561584327188230061121174118446),(635,8302016734450324963473),(636,136904701288601),(640,995410428694364212),(653,1108009218089869462),(664,68916667739741308687400985),(665,1108013067185733795),(669,7563957791726800871560),(673,122060220711062),(676,123709488226454),(677,8191322758108935544991),(687,15503482966),(690,9408843898519966613556),(691,9076816020391130185906),(692,118211392823431),(693,130857387729111),(694,1139527817807241369),(701,307041169708493860410606764060),(717,1135030266232471708),(719,1139528365549494324),(721,36724244059270191606216949191303430231),(723,1002763471934474052089535889474),(726,75264081897717705106325636),(728,12618144953603694714902),(729,12617982822367774367769),(742,1044962120297414791),(745,16711843964),(746,10939998328),(748,15369674915),(753,9187523500931043066009),(756,986405430476644500),(759,1108003719927357575),(761,127557309087753),(762,68916889154720540321357977),(763,1031424932129742981),(770,139103724937380),(772,1720444884026400823),(773,10939736166),(774,4685968447862754230310),(775,16912769145),(776,959367887847710748),(778,1013427027301343385),(779,9076811514592211124359),(780,136904768413849),(781,1121531562716209305),(784,1071984270166769830),(786,1031423831812808851),(795,127008962322565),(800,136904701313193),(801,117112082473093),(806,1121531562514907305),(812,1139511323186667673),(814,9408663735840825090183),(815,76169447894168094276288566),(816,626473526762809314453939830934),(817,74357498236005667501957255),(821,127008962543789),(822,125908511531215),(824,1139538264443338957),(825,6789108968389184987272),(826,1135037413527748780),(828,1720444883556900943),(829,8302034749398522790045),(830,1148524020133961863),(836,9408884439714383716527),(838,1144045712428351662),(844,7896021699202881994838),(881,623989487689469876103349305497),(882,139653278580789),(884,7896030706402270937174),(890,1144052860663316666),(892,1445724207111176252),(893,9371941405372919562268),(894,1139548706783535252),(899,548888),(903,1031448024021442713),(906,7859159753297432559769),(907,138555311210687),(911,7895967656007152246870),(913,69277555032128),(917,1396185707164459033),(918,9335011875782152069273),(921,1044962122512654543),(925,628947895684105556716598509716),(926,11806353092076122742801),(927,1787965337157812228),(928,4503148070054836992469201363058833),(929,32039854998555396720312336),(930,1823994134176776196),(931,9297992278594801811480),(932,7748447747163028619411),(933,188574767759422),(934,11437445230550092947478),(935,1121499673657778324),(936,609136625549358428175966994583),(937,995412629462950021),(938,3318031),(940,106390158035981287140098077),(941,1148555359436914878),(943,3449113),(944,2109588490735310590562870363340808),(945,3514649),(946,3547417),(947,3318043),(948,1040455223410835663),(949,272377942209160293484603891737),(950,3547423),(951,118210789040275),(952,123709488275661),(954,3449129),(955,163285597749336),(956,3547433),(957,9408663735840623763606),(958,76473634857100590554824863),(959,1783483730447679532),(960,1819512527466643500),(961,120960977641668),(963,11252991316006586122306),(964,3416373),(965,8449437548707872874653),(966,623979815286658158755778363540),(967,968391028947189893),(968,123709487833223),(969,3547447),(970,140203236565190),(975,3547457),(976,959367887847751827),(977,3252569),(978,3318087),(979,6936696433976968110220),(980,1013430326977396884),(981,14942340130748496445506),(982,14610298737421724516418),(983,3318105),(984,1044962120297488519),(985,125908377051283),(986,127008492937429),(987,1044952224826982533),(988,53199193175658590463164552),(989,3449175),(990,1108007568553951367),(991,11806353092076257116189),(992,999917328669024391),(993,756685010740740136),(994,1026900988382969956),(995,9076766473646993776787),(996,954852191243387012),(998,1135030266232430748),(999,16711868600),(1000,864771401797632064),(1002,4990042272347147856988088550359193),(1003,138550545686580),(1004,3481959),(1005,125359358943328),(1006,139103590449316),(1007,29319845718411576177057817),(1008,1134987379439861884),(1009,139654620758117),(1010,981902929958592674),(1011,1143994578694602878),(1013,1004424226965717044),(1014,127558718603469),(1018,963850593599782998),(1019,819735405523927094),(1020,64383048216109430539526196),(1021,1116972980930379896),(1022,118211795779732),(1023,38387453493361539474456608),(1024,9408947493956987871391),(1031,14130777965446639697951),(1032,657604719426961424),(1035,846777897163571333),(1039,7932910683750807928884),(1040,136901278269492),(1041,7121289988698641997972),(1047,76473118411324070309560488),(1049,38386973855489926495469599),(1053,1121518367436087446),(1054,684627416702812184),(1060,569519219118942952499522371718),(1061,6641530511650192507015),(1066,11806488200064943783967),(1067,4685909892269961912351),(1070,1040449725718257799),(1072,125908847091925),(1073,7932910687049342173236),(1077,140199813120052),(1078,106114952658996),(1079,1107989974287311011),(1083,9371954918371362455710),(1084,127008962617540),(1087,968391029953601588),(1089,720660063086346375),(1090,711649014467035166),(1095,77076954046252389009375284),(1099,871548175516229443590220685337),(1100,995410428694569012),(1101,127008022667411),(1103,8781695141208258961583),(1104,38386973855489925824380959),(1105,66801232018313810289262625),(1107,118211795386501),(1108,1035947774888738918),(1109,136354744500320),(1110,116558031536260),(1111,99516071190662),(1113,824258248953725061),(1115,9187478468235585904793),(1117,9187550532977523703905),(1119,1112492474403037348),(1120,1121518367436087494),(1121,945861454759803814366654505012),(1122,968391031162069127),(1124,76167972019532010070442038),(1125,7932928714643804070023),(1134,7859182273494592520345),(1135,1008886589873487968),(1142,623966514704295407736429379608),(1149,810728206269186100),(1161,7933032305682778628231),(1162,9187509997278986576008),(1169,129757876101316),(1174,15436906723),(1181,1044961022799421573),(1186,123709689569415),(1187,68915560935102387431063700),(1188,1134992872366907445),(1190,125908377272456),(1192,125909182619784),(1194,68915560935102388437680265),(1196,1117012568181407864),(1197,125909182128261),(1201,7268841412844082880644),(1203,1396163717603188767),(1209,74355727132377067642077332),(1217,851279847053607069),(1224,105015844151461),(1230,240188780772721979183956623392),(1235,1148522920622260386),(1240,1139514621721690274),(1242,628947895979257966596365402260),(1244,77075810226509984157679766),(1248,11806208974138932191261),(1249,1008923978503233625),(1250,113260906021007),(1251,828761848849604741),(1252,9076653869361651949718),(1253,6936804533563372576901),(1254,1720444882952577055),(1255,11806479192864883712025),(1256,1031445275242569881),(1257,3579060201952221798408),(1258,12618009843414641926169),(1259,7859182273494592667801),(1260,232759326963731751916120752148),(1261,140202162667727),(1262,3383639),(1263,3383607),(1264,314463368375831114154378469384),(1265,154485544902678),(1266,26598655675502555197259796),(1267,1720444883153903647),(1268,1108003719927685270),(1270,8560329705973257527462),(1271,138003474981012),(1274,1148536116774953113),(1275,3383679),(1276,56826191963905616159858828),(1277,689133764974657566),(1278,117112082432133),(1279,117112082702469),(1281,130306355986532),(1282,66498779207020608142491780),(1283,990909030104211609),(1284,12654903335411828588576),(1285,16711999672),(1286,833250051756556328),(1287,106389936675054051826204704),(1288,968373436022988947),(1289,7932847631706153353351),(1290,257522661258232982507327135769),(1291,1148518522441425049),(1292,139103590695108),(1294,1062975421309026473),(1297,9076843046387410722982),(1298,3514721),(1299,240188176162202190482673893408),(1300,127008023134358),(1301,26598766387497142648471569),(1302,123709354033357),(1303,14905541226988472623148),(1304,122060220391559),(1305,1720444882952658999),(1306,2398346975798534316054),(1307,84122639171612),(1308,1112492474403037332),(1309,120960574922900),(1311,136905774579798),(1313,136904768422071),(1314,16711606441),(1315,1116976830227611700),(1317,9150242661430939549736),(1319,262470492037476332793191841836),(1321,846777897163399315),(1322,959370087072440467),(1323,828755250907390100),(1324,1121518367436087431),(1325,968383332164452484),(1326,631407152995754114171500994708),(1327,120960709206164),(1328,77075810226508334890238102),(1329,4685896380920317272089),(1331,5866771764703841648776),(1332,86321931657268),(1333,120960574455955),(1334,136903559987286),(1336,127557107761288),(1337,64382089111547529435299997),(1338,117111746961555),(1339,9408965508355497320607),(1340,9334881264245931221140),(1344,1031430429688012936),(1346,36573843362462369485029408),(1347,3383655),(1348,14942159953224739758086),(1351,1720444882482896927),(1353,29319919527920164950769686),(1354,113260906135695),(1355,869294244422164616),(1356,7932928714643804045462),(1357,89464348038143194538647559),(1358,106114214838425),(1359,4685765761687045324832),(1360,227052842434582),(1361,792356888670508195455361802272),(1362,1121489226686472340),(1364,9076816019291618558130),(1365,117111746961556),(1366,136901278498840),(1368,7895855029177391915049),(1369,720660063086346385),(1370,29319845722928920371060767),(1371,1121498015665127448),(1373,1121512867863363608),(1374,1121523316177813670),(1375,103367843486942513972305945),(1376,16711843904),(1377,936857587298787463),(1378,963857191877664901),(1380,69824827285535),(1381,711652310518341665),(1382,125908511531156),(1383,1044961022799683748),(1384,9076816018191502762162),(1386,3137847),(1387,572008833883758630),(1388,9187519004480523124904),(1389,9187519006129790566568),(1390,12618144956902229598278),(1391,194072325898302),(1392,623990997887383082222459519124),(1393,5152281742740121736583994464714894),(1394,12617996333166656430099),(1395,77075699519013497903227025),(1396,9408663734191356371094),(1398,2810167),(1399,1044949475913769093),(1401,5132058759699407531524040141357188),(1402,66497856833787026402869393),(1404,127008023158934),(1406,693275741697957409080779939857),(1407,9076816018191838306482),(1408,115457101705610652683870252),(1409,846777897297813668),(1410,9297875169613139968124),(1411,1121496924677243028),(1412,1121499673590669445),(1413,76473265944715673285705885),(1414,66498484090639526938181777),(1415,16711139452),(1417,10330793722806957973524),(1418,9150553435095270719608),(1419,828761849185280148),(1420,1121499673590669476),(1421,10367507069172064059424),(1422,1121500773102297238),(1425,864776896871931929),(1426,7859209291242790887558),(1427,12987512183940916641824),(1429,66498779337645340180627590),(1430,14905446628856040898589),(1431,9187347846801680384148),(1432,16980582526),(1433,869298644079460476),(1434,124524045330201274516955168),(1435,8560320698775479427205),(1436,217897094172621145327458762760),(1437,1121531562716225717),(1438,62870636653085369849487502),(1440,7674624745369370738828),(1441,9224480046622218576019),(1442,981897982156111924),(1443,7010591510957722427527),(1444,959367336615452819),(1445,609126650177158998776142250116),(1446,136901278285876),(1447,6789217058628868120709),(1448,71937838568131166416920721),(1449,828754151395762311),(1450,6789217068524942598277),(1451,1720444882482815007),(1452,8523251547150365376687),(1454,9408708773487305965734),(1455,846777897163235461),(1456,16913170553),(1457,9076843046387410083975),(1458,959382182505652377),(1459,1022420481855627428),(1460,1022418282630906004),(1461,968391031027835033),(1462,1860056469454905366),(1463,127558852305022),(1464,1013430327111630998),(1465,74355727132375417770549383),(1466,8523224525002509566087),(1467,3837386676580274069542),(1468,1044962122311065775),(1469,1144034165945630846),(1470,9298023808193663434908),(1471,8449437547608159715461),(1472,9076874545743393079471),(1473,9076626847213997645974),(1474,54709649410832983379918876),(1475,8523251547150365401238),(1476,1044962121102721159),(1477,963870386419851397),(1478,140202162692303),(1480,1135026966690889852),(1481,4686017978110256078873),(1482,1135030815786934396),(1483,8781650092015765151889),(1484,38387453493357689371549721),(1485,6494006103054195196039),(1486,954848893111279751),(1487,959382179284066437),(1488,1040445876421034153),(1489,7896021713497137275014),(1490,1720444882482872351),(1491,125355601207437),(1492,136904768676024),(1493,11437373174605322436639),(1494,9150598491985956544632),(1495,1044961022799356068),(1496,123708347064456),(1497,15302557817),(1498,1144014365272825887),(1499,125909249401001),(1500,8301904129062719357064),(1501,810733703222796349),(1502,138553766936697),(1503,16913301625),(1506,15302295673),(1507,4361173682034490242070852326752391),(1508,1144052860663341242),(1510,4624934140076169162931527503552660),(1511,7822234725107067043972),(1512,1139540462862303411),(1516,1144031963700273247),(1517,125907236135081),(1518,968373436358566035),(1519,1396149973036507155),(1520,16913301716),(1521,1026918033095172228),(1522,869298094457921700),(1525,37887338766183215169531390530234810400),(1526,990909030104211613),(1527,1139527817807437981),(1528,8523395679379461947524),(1529,76170185763930494244798588),(1530,9335047913926496157736),(1531,5756032705080064180249),(1532,959372835784401053),(1534,138555109081189),(1536,981897982156210240),(1537,1108007568553951255),(1539,122060220211335),(1540,1139536614974202025),(1542,127557309087877),(1543,101167217795220),(1544,117112082899092),(1545,11437553330685045162015),(1547,981902380337037398),(1548,1108003719927292039),(1549,968387732626989206),(1550,36573843362444225194147860),(1551,139102919499972),(1552,176475777458198),(1553,1720444882952527919),(1555,869298094457921684),(1556,8117535783463230546077),(1557,1139542110049312935),(1558,999917329071923359),(1559,9298127387684947132540),(1560,725163654659670032),(1561,15369609380),(1570,959381083127947397),(1571,115465402853035462605004832),(1573,1013428127954018461),(1575,108312969494662),(1576,12987449133546267705376),(1577,74356870862035935812698271),(1580,125358687854678),(1581,136354743689336),(1583,999917329071923353),(1585,959366237774938265),(1586,76170591758968490734878868),(1587,7637744768021773295756),(1589,118211594346631),(1591,140204376555640),(1592,519972560299795235629690440237428496515116),(1593,84628054292732034997731336),(1595,38386973832963681350451225),(1596,945862059296734858826667008094),(1597,136354073288824),(1598,1400689309610598431),(1599,4685909874125201203225),(1601,9187446939737377726492),(1602,1031427681043259561),(1603,106390084249006641569603613),(1604,240188780625111979652970348552),(1605,959366236432547868),(1606,7674633752569565028492),(1607,860288145685758111),(1608,4624854909797813294788254985568404),(1609,7674633752568625479820),(1610,84628054391829918900232200),(1611,8560316187478465282246),(1612,125358687887446),(1613,1108003719927685279),(1614,7895918079571503816727),(1615,138553767673942),(1616,127556637565063),(1617,1044949476047986823),(1619,15938423779432348647456),(1620,1612345848116158543),(1621,4685909879624235745311),(1623,74356059178275094828277929),(1625,140202431144134),(1626,981897982155915292),(1627,959375034069352613),(1630,1724914395572043808),(1631,828761847977156741),(1632,8560320698775009042565),(1633,74355727132375417971966087),(1634,9297915671219567656989),(1635,7010591510958125006983),(1638,7785255666367503343748),(1639,136905708314808),(1640,6789122482486937452679),(1642,828750302635262087),(1643,6678405983748827086872),(1644,1071984268623061157),(1645,68915560935102388437680260),(1646,990912328840544404),(1647,1044961022799421613),(1648,70126147096801536703266948),(1651,127558449922184),(1652,1121526065091354820),(1653,52896666541324006669254792),(1655,1108003720128938134),(1657,609136019573626447386241253544),(1658,38386973864503724363726880),(1659,1121527164602982497),(1660,1008926177124515936),(1661,1044962121573073092),(1662,120960709206212),(1663,125908847075538),(1666,1035925232349929606),(1667,8449437547608159789189),(1668,122060220588179),(1669,8560118008751278063751),(1670,9224480049372071608498),(1671,120960574963845),(1672,716156463458975889),(1673,995408230879887496),(1675,7268863942938726662278),(1676,84628386437726844896854036),(1677,9187325324955051303060),(1678,9076622342514455814294),(1679,4685936917165254303785),(1680,38386973837479376276873238),(1681,38387195238940657437827097),(1682,120960574529669),(1683,869294244623491205),(1684,119860996194508),(1685,9371954918370355814558),(1686,125908376780947),(1687,14093884482798926438455),(1688,139102651064525),(1689,135255434215631),(1690,1148545463832297679),(1691,15503843494),(1692,475426708082689692630238068884),(1694,720660062951104521),(1695,11806488200064943972400),(1696,1044962121103302852),(1698,125908376821907),(1699,1396185707835744278),(1700,8264965591174996852832),(1701,828762947488784519),(1703,7859195787042723635353),(1704,7859159753297432412313),(1706,6789226074075533926550),(1707,1040449725517054102),(1708,8818588628804915822788),(1709,125908377288852),(1711,828755250437603476),(1712,1139534415213011140),(1713,1044962121572974728),(1714,9335178530960543547549),(1715,8301863596116719902868),(1717,7859141737249454194841),(1718,9150409306713055330424),(1719,6789122482486937550995),(1721,711647912471830561),(1722,981897982155882520),(1723,959366236768223379),(1727,42372976196676532995588376372647837832),(1730,120960574496901),(1731,89464975227449398050234376),(1732,8560230603689764896904),(1733,7822243731756700311687),(1737,9150598490336890331256),(1738,9150598493085333971064),(1740,6789217066326523355284),(1741,136904567349432),(1745,1044949476048052359),(1746,8560325195776425787526),(1747,26599578057754881734942740),(1748,5050909320894186727920939218616524),(1749,819750800968704151),(1752,74959267587872811111186552),(1753,7342691439533838475398),(1754,314466089676631053209595994134),(1755,4685896368825487982624),(1757,1035945575865442455),(1759,1112516666678870180),(1761,1035927981732978822),(1763,9297983259302731743356),(1764,8523220018653901873302),(1765,154485075001366),(1767,9187523510829667180641),(1768,67103463518288104782012566),(1770,62870636653088118829883534),(1773,8264843959344669401113),(1774,1139540462795194525),(1777,702645111263600673),(1779,1724912745834659862),(1782,8486511172590022500448),(1788,8377209640308586640280944152084567),(1792,124809201172684),(1794,136354743648309),(1795,16980435124),(1796,28413003779731519931842579),(1798,8043739796120914100288),(1801,1026900988382969909),(1802,1107986675685154966),(1807,67103020796430335752716433),(1808,68009715161141307633746065),(1809,127008962683044),(1810,125356540370998),(1812,9335169515514951745656),(1814,64381941429492603098791988),(1815,124826276785102732720005145),(1817,299612925157436709689281183769),(1820,12618144956902229598275),(1821,9187519001181854236820),(1822,7140024744448277170912644798545952),(1824,1000352270494106844473351020576),(1825,9335047913926496256052),(1828,62870046294216368882516103),(1829,15302156409),(1830,950363987329343654),(1831,125354929758238),(1833,1860034479222349855),(1835,125355600846888),(1836,139653278580857),(1837,127557241979016),(1838,6641530511650326749316),(1839,65894242622850078675615876),(1842,66498779121451116113633428),(1844,210023767433310),(1845,837766849014022289),(1850,628947896754016712991752577177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec41a86a10c31 0x2ee44c890b11ea 0x201451288a30bb9 0x2d342b885a91a5e) (w 0x140425b84e7168a 0x226443688f71216 0x165a05dc4f10176 0x12dc25384d31182)) (q (w 0x101c431887c83c3 0x2eec08882031066 0x15c42c1883b10b6 0x139c47e8b4d1042) (w 0x1bdc2eb81e1168a 0x2ec47f84b71042 0x242c43688f70a02 0x1d3205dc7eb1132))) (q (q (w 0x1a6c38441e187fe 0x16bc20287128a03 0x21843368e428e9b 0x1bdc410890b0b3e) (w 0x1e4666459f91fa 0x1fae24e8d2a8eaf 0x2084485859f1789 0x18c4399459f8dee)) (q (w 0x20ce16c80968e67 0x355a431ca3702d5 0x4fc1be447d88fa 0x6ba44cc6dd0676) (w 0x242a0d7c06f08de 0x151c451c6cf0d7e 0x11cc2cf890d114b 0x228c48648c78a1e)))) (q (q (q (w 0x2dc04f48a38b3e 0x6424c855b0aaa 0x1d9c3d7874502fa 0xf4c17287810eaa) (w 0x2f7c0e181c107aa 0x1db42188435048a 0x201c3cb875d0f26 0x7bc5198b6d15be)) (q (w 0x103435f886d11ee 0x2434296890711f2 0x31ac47a80350b3e 0x50c43e8111106a) (w 0x228c3de85a1118e 0x2ec29140358a1e 0x243c2b2844d091a 0x11445187bd006a))) (q (q (w 0xd62878473118e 0x11cc01a81371149 0xd6287859f121a 0x2e7a04fc59f0fad) (w 0x1e440f40b78202 0x3c424187fc82fb 0x2dc2a3804911f6 0x143c04f890b0d9e)) (q (w 0x404453417d82fa 0xd422341c1903e 0x216c51b8a66848b 0x404078824485cb) (w 0x2274487888f1822 0x143c0e086cf0a8e 0x1492080c09f1216 0x91651b82e510ee))))) (q (q (q (q (w 0x1c2c12280d5017d 0x1cd44f489010202 0x242c41086cf1076 0x143c0be81c1013e) (w 0x41e0838e2c8203 0x20840bec6c51205 0x39742ae83ac8383 0x125426080230b3a)) (q (w 0xd408380bb007e 0x404566886108a2 0x1cd441086f70d9e 0x34422340358c8a) (w 0xfe4608a591076 0x242a01ac0350381 0x212a01ac03510fe 0x36cc2b741018016))) (q (q (w 0x100471941078a46 0x1fcc3c98d468383 0x28406342458dc2 0x126620084a885cb) (w 0x2be22aac4010869 0x220a2adc45307ce 0xea44274565826e 0x120c259459f91e2)) (q (w 0x192c14e82a30c46 0x311a241c6cd0bda 0x4ac45644b393ee 0xb3c1794755826a) (w 0x1cbc4b542f38766 0x213a3c0c9770ecf 0x26844ca88730e1e 0x1c3e3608781003a)))) (q (q (q (w 0x1b044b38a8f11d9 0x1e063cb89df13ee 0x198e36d84750cc5 0x13042b08d331721) (w 0x3dc5a185f90a52 0x1f8436d84510a26 0x1ebe2f686631276 0x25da3ebc5191551)) (q (w 0x2b423d7c6350f5e 0xdac3a4481f8a32 0xe0241dc33306a6 0x1b6c13d889f05fa) (w 0x136c3f680129097 0x14642f689ed0fdb 0xecc1b4835290ef 0x34cc00943b38666))) (q (q (w 0x12f62fe85fb097a 0x1b6c06f8b870696 0x145c28986b30bda 0x187a06fc51901b6) (w 0x35c06f83b310ee 0x187a06bc5ed0db6 0x1af437989ed0fda 0x1b6c2f6833301ae)) (q (w 0x2e1c1a684bc81bf 0xeec06f883b01a2 0x1af41df83b70de6 0xccc2f686db01ae) (w 0x37e35f897481af 0xd5c58c80f70f5e 0x94c14485fb05b6 0xccc2f6827b058a)))))) (q (q (q (q (q (w 0x2eba144c0d70022 0x212c1be82c5069a 0x35c008833301a2 0xd2e36d85ed0512) (w 0x94c2fd82db06ad 0x19c4375801285b7 0x2cac06f89768767 0x36c35e83b31792)) (q (w 0x1a245c0884b0712 0x136c1a582db058a 0x35c14489ed0c3e 0x17b436d800b0022) (w 0x17b433140d78666 0x17b449d80d7115a 0x9f449d844681b7 0x1b6c30f861d047a))) (q (q (w 0x122a144c0d70bda 0x114422385f90d22 0x176414486631276 0x35e06b85ed01b6) (w 0x36e12a845b0bfd 0x45206bc63501ad 0x7bc42941158db6 0xb6e09a8b748513)) (q (w 0xccc58b8a611369 0x20740f9888a8697 0xeee22b85f88767 0x149c29185830201) (w 0x1afc47843bf8a22 0x22ec35b852688af 0x142c34a80850046 0x116e31d848b0922)))) (q (q (q (w 0xc5a092c0f70249 0x285c73a4317861a 0x17f6228866a897b 0x111c222863b0921) (w 0x113427e84948bff 0x67408e873e8c3f 0x19ae2ec8e4a8cc7 0x1a2633386470bf5)) (q (w 0x32ba335c66b1161 0x161c4ac438b8716 0x6040ee46918afa 0x2c617d80b08d67) (w 0x186a17dc60b0ba9 0x4e437445d58d9e 0x1ba62df8c2c8c17 0x4923d7c5c5116d))) (q (q (w 0x86c71041258206 0x9c636682708437 0x185a1e5c6310795 0x18ec3d846178a2a) (w 0x145e28b87c68f63 0x2bf23e3c6dd18a5 0x196c07547ed8a9e 0x196e607873a81d7)) (q (w 0xd2a39dc20f0e81 0x102c171434b981e 0xac6158830685c7 0x38ba0e0c5530381) (w 0xac427643078a9e 0x102e22788788563 0x23c2276c66b134d 0x1392317c9a10c5e))))) (q (q (q (q (w 0xad45be44e589ea 0x1c3e38789ba89eb 0x103e1c1840f06f1 0x1b642f686351445) (w 0x20ee07f88228e83 0x1124007847b0795 0x149c1d884c10a22 0x16f43de43cb8a56)) (q (w 0x32f4304447b8daa 0x29aa304c1fb0802 0x7fc12c484b81ea 0x21de1cf864084b3) (w 0x25ba43cc50d1925 0x74470487d803a 0x102c5c8487f91e2 0x175c15248838dde))) (q (q (w 0x1841028760911f 0x227e2c58d24913b 0x2efc4bb845d0ff9 0x25da451c88f1376) (w 0x2b344bb48a593fe 0x15fc2b748a7977e 0x1adc24d457f8306 0xec43f089ff04aa)) (q (w 0x15f467f449b88a2 0x25444bb48b78a22 0x233e361890c918f 0x25dc46380490936) (w 0x26ec5df888f1376 0x2efc4dd449b911e 0x122a469c88f118f 0x114445b8b950c8e)))) (q (q (q (w 0x126e4bb849b11a6 0xd8e1b189df08f1 0x1c62469c32b054d 0x16842d489bf0d1e) (w 0x27741b0853507ee 0x1b843f987e90f26 0xf641948dbf0d62 0x99c478824d0c9e)) (q (w 0x2efc486845106c6 0xd864bb89950d86 0xd8e1cb824d11a5 0x1b0c5df824d1219) (w 0x209c109817487ef 0x1c6610b81748a6b 0x234e4868255177d 0xd641e1873d0a69))) (q (q (w 0x1fcc3cf88f111a6 0x1cf229ac0ff0682 0x1c45af88270786 0x1fcc3cf88f10a6a) (w 0x25dc0cb89868a6b 0x1f4c25948d38a9a 0xaba46cc75d0eca 0x1e4264424f849e)) (q (w 0x232609588c891d3 0xcb435348eb9166 0x2c1434682310a16 0x251c52b86750f9a) (w 0x91c1258c11140e 0x178c27a86ad0d5e 0x1c84570874f071e 0x190444782990ca6))))))) (q (q (q (q (q (q (w 0x249a1c7c977073a 0x2b845df468d91d6 0xe3c4dd839d11d7 0xa640418bb891db) (w 0x23b64bb88ed073a 0xe440368d450fc1 0x23e60b8897712aa 0x1aec19b80b70991)) (q (w 0x23b44bb817111f2 0x23e639b89ba8993 0x1144503857117d5 0x1c546138d4f0d76) (w 0x23e42a681e30a5a 0x25dc10a88930b56 0x2efa47dc22b132a 0x14aa482c9771ab6))) (q (q (w 0x1aec1aa8cb70b46 0x58447d83e1120a 0x224c2d588f90a9a 0x25dc47684c9042a) (w 0x2d52264c22b132a 0x2c1405bc0b70d76 0x232646489268b47 0x1e8465f8cd50fc1)) (q (w 0x23b44bb84c911f7 0x1f843d982568993 0x1ec42fe8e2300ea 0x18b44d5862f08a2) (w 0x282455f47b191e2 0x7f436989bf0b52 0x158419b88731a1a 0x249c3f085710b06)))) (q (q (q (w 0x35c49d8b2519ba 0x118422885ed11a2 0x1ec424a45618a22 0x142c317862708a2) (w 0xb46ad47b192ee 0x11d45c887e10a22 0x23a424a849109e2 0x102c2288e231a8a)) (q (w 0x114434d89228f67 0x23c431689ab12ee 0x29dc19f49058c5e 0x224c00285c71002) (w 0x14444e982571a1a 0x220c5c884610ac2 0x1b4c22187950cfe 0x17f471185ed1a6a))) (q (q (w 0x1ec441380610816 0x25dc3d9884f0aa2 0x18bc478862d1356 0xc1c3ae433f8c4e) (w 0x144468644438fda 0xb145c883390de6 0x234436d8b791a66 0x17f620585fd0bda)) (q (w 0x209c19f8443137d 0x249c3d9884f0f62 0x18b44d589770bfa 0xcfe313862f11e2) (w 0x265445b8d411721 0x11442058905067e 0x26ac317862712ee 0x1d4219fc8f10c5a))))) (q (q (q (q (w 0x11c42f68af90bfa 0x261c221c9770db2 0x18bc31689ab067e 0x25da19fc8f10c4e) (w 0x1dcc14845fd8bfa 0x98424780591542 0x11e2247cd3709e2 0x2e4445b8995060e)) (q (w 0x213c2a8811f091e 0x11443d9840b0486 0x110c4c389771c46 0x1e544df85fd124e) (w 0x233a221c33f11e2 0x154445b89950ac2 0x1ecc205884f1722 0x11b423a898712ee))) (q (q (w 0x2f92221c44308e2 0x4b43f044799666 0x1534370412d826e 0x8a44dd8995067e) (w 0x27041e18d510e9e 0x277c41387970fd2 0xffc1ae8365061a 0x23b4478897703d2)) (q (w 0xe343704365832a 0x110a1c6c33f0a9a 0x26ec221cbbf0c62 0xd9413389ab1416) (w 0x23c458288930222 0x654096898711da 0xb541ab43659192 0x12c3f08ba30762)))) (q (q (q (w 0xc0c28683730196 0x96421a83c3104e 0xe3461089951382 0x58c0b283a11376) (w 0x23b44bb88f106ca 0xffc0f4812d130e 0x4444648b051126 0x8a455940cb832a)) (q (w 0xffc3c08259104e 0x5443a3834111e2 0x388a1b2c399127e 0xa545df89ab0486) (w 0x3442247c7751b0e 0x1a8c1b945618206 0x31145c88ce709ba 0x5946c2858708a6))) (q (q (w 0x14342b08313160a 0x34f42474313842e 0x100412c879b1842 0x1c942c589bf10e6) (w 0xc3410b88d11cca 0x5443a38313104e 0xcfc4788399127e 0xe844dd8103073a)) (q (w 0x14442be8a0684b3 0x161c0818a3a8627 0x2c5c4768cb6891f 0x14ac46880271ad6) (w 0x9e50386bb0206 0x40c1b2c0cb06c9 0xe6449f80b5130e 0x224c44789bb073a)))))) (q (q (q (q (q (w 0x261c387802704b2 0x26540a8888f016a 0x9c22e8bbe804f 0x223c4dd81030a56) (w 0x256c5df4027932a 0x40c1b2888f1376 0x224c44789bb073a 0x21cc1cc893f04b2)) (q (w 0xd964ca80270b16 0x4b226ec26716ed 0x137423085431146 0x1da42dd85619356) (w 0xffc1b289870a1e 0x24fc478833f1126 0x1d1c1cc839d04b2 0x223c4dd810302a2))) (q (q (w 0x2654189848f1722 0xd96392899484b3 0x85c38c85a302dd 0x168e12c89950206) (w 0x964317c10311f5 0x1da42b089268cff 0x1e044c38c5f0a1e 0x24fc41384050442)) (q (w 0x19fc11582290bca 0x23c419f8365137e 0x26ec081834102a2 0xc4c2478b91111e) (w 0x168c4498027132a 0x26ec11588ea8443 0x9641108a57111e 0x40c4ca80270b16)))) (q (q (q (w 0x886631862e804f 0x1d240c3817f18c9 0x40c0b688e90a26 0x12320b6c0270bae) (w 0x277429b84610296 0x261c37085110fd2 0x4cc469845313fe 0x5b40888165160a)) (q (w 0x26ec631833f004e 0x261a0b2c2210742 0x594449838d114e 0xe641d0893f1376) (w 0x54463182210e8e 0x229a0b2c0270206 0x1e84474416d8206 0x61e08181711abe))) (q (q (w 0x9c1c6816d130d 0xe844dd8399127e 0x5440c38747073a 0x234c542416d9126) (w 0xc0c50589bb067e 0x33cc05984b7018a 0x1e3427a843b127e 0x1f3435684c90462)) (q (w 0x2e9c1a28527035a 0x261c6b58c4f0786 0x4ac09a85f7102e 0x1a3446481390666) (w 0x9c2eb8103124e 0x5b40b0816303c6 0xf0c68b40b382ca 0x261c2188b6b026e))))) (q (q (q (q (w 0x9c081838d1842 0x88649f83ff0222 0x4b65b584530259 0xc341ae422982da) (w 0x26ac10e8267104e 0x2e2c0658a0b10e6 0xffc11089bb0452 0x224c0f18103127e)) (q (w 0x5940b681630222 0x32e47880b306b6 0x2a5c264812d130d 0x5840b181030196) (w 0x2efa065c16502da 0x2ad42b8852b08a2 0x40c09689870a9a 0x32c14c893f02da))) (q (q (w 0x2cc44980270bae 0x342c0d68a04825b 0x40c6cc86570e9e 0x26ec1148b8b071e) (w 0x2cc1ad80cb025a 0x23440b6816302c2 0x10ea059c1650206 0x114c50587cd1092)) (q (w 0x4bc01385d71b0a 0x4cc582816102c6 0x594059820d0206 0x234c29a86e08197) (w 0x23b406589bb067e 0x9c0818163160a 0x2cc10a893f041a 0x4b60c380cb82ca)))) (q (q (q (w 0x283c2ac85770b4d 0x1b843f88a25013a 0x99452741638a9a 0xff40b184eb09d2) (w 0x1e7c51284a907f2 0xf441e387f30fe2 0xcfc2a68a850dc2 0x26cc09683a11376)) (q (w 0x21cc0f1802712c2 0x40c47688f1061a 0x209c10a893f041a 0x58e0b280b30426) (w 0x5440b18747030d 0xcfc26e41638196 0x1004096839d11e2 0x1b6449384611356))) (q (q (w 0xfcc4dd8c5f0a86 0x31944df87af0aba 0x261c05a850f13ea 0x85449f80cb02c6) (w 0x40c0b280b3041a 0x9e4bb80270bae 0x3072059c3331531 0xfe43a28a890226)) (q (w 0x1fcc3b2819d0f3e 0xc3a065c1fb0dc2 0x2a243c2804100ba 0xb8c59682b30e8a) (w 0x44c3cf87930aaa 0x1fcc1e383d10236 0x82437081c1048a 0x2b3c4bb405d8aa6)))))))) (q (q (q (q (q (q (q (w 0x32c02e411387ee 0x21c2a982450236 0x164c614405d86b6 0x46e18687608197) (w 0x21aa01ac03511f9 0x11d4651412d813e 0x59631f8cfa82c7 0x14aa0b6c5a914c5)) (q (w 0xc9c735418788b2 0x7dc2d78cf48443 0x1e7c24c4229880a 0x129c2cb4245900e) (w 0x1e0c5a24259893a 0x204c05d84d309fe 0x16403084950922 0xc02159c65111fa))) (q (q (w 0x33820e3c523038e 0x2d32171c6b71982 0x21b447b88f502da 0x23fc39a89010dbe) (w 0x12ca180ca45006a 0xc4e3cb879d144a 0x2b721b2c6c51041 0x243c47f89dd0a9e)) (q (w 0x1cd448080350e42 0x114405d81c6871b 0x19141c68461051a 0xc0447e83651206) (w 0x56c03985da871b 0x8241c6875d0f96 0x1c8448785a90a9e 0x23dc47e83651206)))) (q (q (q (w 0x1cd448086df10da 0xaca039c03511fe 0xd94481807308a2 0x1ce18088d711fa) (w 0x125c29186ad0779 0x192c22884950176 0x2ee0be8073106a 0x28dc339417d9042)) (q (w 0x15e451342b390b6 0x23f2180c20307aa 0x914697417d82fa 0x914096890e848b) (w 0x23dc39a8901087e 0xd447f8ab710da 0x1b7c0398835141a 0x10fc159412d82fa))) (q (q (w 0x186447a82451026 0x240436f886d11ee 0x194403988350e6a 0x23fc0968721121e) (w 0x2ec47e412d806a 0x208409688d70106 0x1efa05dc073106a 0x23d4487879f0802)) (q (w 0x230c36886cb100e 0xf5401a88ff017e 0x2ec36f886d11ee 0x35439a89011042) (w 0x20d439a89010176 0x2d0201ac82100e6 0x27c48540738116 0x642314035806a))))) (q (q (q (q (w 0x7c44ea811915ca 0x1ec127409f8b56 0x35608c85388177 0x2c02096c4af0fc9) (w 0xb2400d417d8b4a 0xc8c20484b10bbe 0x289442a874d1846 0x1fa43f8879f13ee)) (q (w 0x10140fb8db70fe6 0x93e2698c168037 0x3b401a42b38972 0xe361f2803486cb) (w 0xe3e20082670c19 0x2fca1b1c64f06c5 0x234407684e314aa 0xd8c5df43e5872e))) (q (q (w 0x745df4363803a 0x9ac07b844a87ef 0xfdc32781130176 0xe5c00e831104de) (w 0x11c54040bb86c6 0x7405d83e507ee 0x2e5424640bb86c6 0x32a43a14113916e)) (q (w 0x177c3ac84b10fb2 0x1fc43f78061144a 0x16a40fe86e10082 0x94c65b8113132a) (w 0x2fe443989611366 0x213c2a888f1067e 0x309c0718479004e 0x11c02a867d137e)))) (q (q (q (w 0x205c3f0827d1356 0x23440768a550666 0xa7a089cbbf0706 0x9ae49388931b8e) (w 0x19f44df8113064a 0x309c40b80e30fc2 0xe0c46880ed14aa 0x249c5fc88730666)) (q (w 0x3b6013884f0aa2 0xbb2089c5510649 0x2efc1c8826b0b6a 0x2d741bb89bf0222) (w 0x154449383330706 0xa42135c027109e 0x34b43f042918eee 0xccc0718bbf0722))) (q (q (w 0xa214fc9270706 0x9e414f40298432 0xcfc493841304d6 0x984148421981da) (w 0xa7e3d087e08523 0xa441342ed8706 0xa4402c806105da 0x9c42788f10486)) (q (w 0xbc417b8279067e 0xa4607b8bf28053 0x9e4148802906a9 0xbb2014c3830666) (w 0x224c089865f158a 0x9ac13c82190052 0xcfc2a880ed0826 0x2fe44398027109e)))))) (q (q (q (q (q (w 0xa647c852d124e 0x30bc148878f06a9 0x3b64c38333028e 0xdf432d85ef0521) (w 0x143c36e80ed082e 0xe0c1998029130e 0x1e444494029924e 0x5540fe81e5132a)) (q (w 0x22943f040ed93c6 0x2ef2089c6bb066e 0x44e14f81130722 0x86630b82c1001d) (w 0x213c2a987391329 0x254466d426b804e 0x2784076805901c6 0x224c08b81e5081a))) (q (q (w 0xc013884f0f22 0x11ec4df8c4b10e6 0x26ac13386af0a1e 0x9ac01488f10db2) (w 0x103407641e58226 0x304444980e3022e 0x7943de82190b7e 0x312c23d8873137e)) (q (w 0x44c0148027109e 0xbaa076c50f04d6 0x11cc2288765144a 0x21cc37087f30fe2) (w 0x265400f80e30212 0x2b34013884f0a5a 0x14b40768995003e 0xcfc013884f11e2)))) (q (q (q (w 0xd82076c26b0226 0x110c4d54113823e 0x9c427833f0226 0x9ac07689870936) (w 0x18c466f40ed8052 0x69c64641138bda 0x796052820f03ba 0xd2a135c01d12d9)) (q (w 0x2efa14fc6ad070e 0x82406e42c184d6 0xbae09b847c81bb 0x35aa05bc161016d) (w 0x3002176c333070e 0x42455585250a22 0x14ac2888e0c8623 0x1b466843258a4a))) (q (q (w 0xd8e3d2846686c3 0x10f4597815d1391 0x1b441d383330872 0xe9e36380348723) (w 0x356c567802d0b59 0x223a1fcc65108a2 0x31f439543fd8d8e 0x104e2d48a928813)) (q (w 0x15fa20bc0610081 0x61452d44398b72 0x27320c2c6ef0b86 0x28ea21ec72b15aa) (w 0x11bc245443f8b0e 0x116668b87fc8887 0x19d2231c5cb0a95 0x11c460644678982))))) (q (q (q (q (w 0x18440c44798c76 0x11f62a8896888f7 0xdda247c6bf1721 0x213a24dc047008a) (w 0x146c3f244a98d7e 0x132636e813f0ede 0x14940ab83450891 0x25dc05d80ec868b)) (q (w 0xf944bb40bb930e 0x1b7419988cb0716 0x25da05dc3830176 0x1afc1ad80bb0052) (w 0x9c4274029806a 0x3b6128883a8177 0x26521c1c57910c9 0x1cc4014438b8d7e))) (q (q (w 0xf962a9883e8053 0x15ea271c0230949 0x21f44bf44e98962 0x1346268897a89eb) (w 0x249a27fc6dd0ef9 0xe7c01a87290d8e 0xe9c493453582f2 0xd341e58ce88a6f)) (q (w 0x1b3471184511276 0xf2e0bc86330bda 0xd3429285110775 0x1ffc2fd8571122e) (w 0x82433b868f0d02 0x246c2d488bb0a9e 0x244439087351252 0x14dc1a0839b156e)))) (q (q (q (w 0x5e431985ed1232 0x14d6394853515b6 0x390229bc5a90ffd 0x17f21e2c305078a) (w 0x207c009454b8c66 0x1566266883e8aab 0x1ca42a580d7074d 0x14441fc45358a6a)) (q (w 0x152e2e38dd087f3 0x198a29cca090a71 0x1b2401a456195ca 0x108e2118b588af7) (w 0x6ca2bfc01f0069 0x1adc51445978326 0x169639482ba8b47 0x58c46f845315dd))) (q (q (w 0x171e1c48a0a8b4f 0x169648d85a5006a 0x16922f2c6c512d9 0x260c0de45a58e6a) (w 0x1836362891c8bfb 0x5a41d546178a6a 0x249a317c049164a 0x185e30b86318e52)) (q (w 0x16162c285951a51 0x14d42cac6c51269 0x195e39b8729127e 0x197e4328105179d) (w 0x21022e3c5c70c2d 0x14d45f046738c32 0x156c22d46758e52 0x14b4238885d0abe))))))) (q (q (q (q (q (q (w 0x1b9c1c986190b4a 0x19f630b86cd0c72 0x1ca433fc6c7130d 0x19d433e85c7006a) (w 0x124c0718b128cfb 0x1d743e586951c7a 0x9f423a8df90c42 0x16a431c86750c2e)) (q (w 0x19f42a786570412 0x2f41e2427d8b4a 0x15ec4a7899b11ce 0x56c7048155006e) (w 0x1d743e58e3d01c6 0xd429a8df90f2e 0x19d437383930b8e 0x16a430b86cd0c72))) (q (q (w 0x19f42a786570412 0x17cc0ad40bd8b4a 0x38f42ef80e309ce 0x18e42d2875d0f96) (w 0xf0416f82c4878b 0x3d406983f10126 0x24c0d080e08127 0x142c352869b0026)) (q (w 0x224a049c51309e2 0x1d945a48c950d8e 0x38f40d087d318ca 0x144c01a85d701c2) (w 0x31e4049849300b2 0x8242a783c513ee 0x111433e85a90cae 0x114c226853504ba)))) (q (q (q (w 0x186413e839308b6 0x1b9c1b4836b06ce 0x8f430b827b0d9a 0x3a439487370b8e) (w 0x19d431c85a5017a 0x5f41fd82b081c3 0xb1c21884370962 0x2364162879d0fa6)) (q (w 0x25241e087630eca 0x34c0ad8c8907e2 0x16407080e301ea 0x39a463c80930926) (w 0xf144ee89f71c72 0x114c226825d088a 0xda41b5836708b6 0x2f411e827b01d2))) (q (q (w 0x180c104854f04fa 0x1c8439b87290a6a 0x18642e380350cae 0x18e433a86e70726) (w 0x16942d486170d9a 0x171c55640938cfa 0x24c30b86390c32 0x1b9c1c4857a8127)) (q (w 0x268c30b86390d9a 0x24e04987210a6a 0x11c05ec6950925 0x24c1ad8abd056e) (w 0x21dc2bd40d38bda 0x25e40288e231346 0x113425b8ba081c3 0x5f639b83aa81d3))))) (q (q (q (q (w 0xd6c0ab852501e2 0xc3459c425d8a26 0x1a5c310406180c2 0xa1412e427b8536) (w 0x1b3431f86e701c2 0x14471189a30126 0x3dc1ab425d92f2 0x388c372427d866e)) (q (w 0x14412e827d006a 0x1a43f3425d92f2 0x11d4650428580ea 0x142c24a429b8c7e) (w 0x235414d85ff08a6 0xa6e12e89790c7e 0x3614295810b0755 0x265c07383008563))) (q (q (w 0x26fc2f382df89ce 0x12dc43a8b7b183e 0x11b42ff82b10ea6 0x235424a849108ea) (w 0x25044798829061a 0x2dec16f86fa8603 0x179c4a089bf09e2 0x20a418683679662)) (q (w 0x124c226894111e6 0xc0422985ff08ea 0x1b9c07087370536 0x974049835b0d9a) (w 0xda64bc863f11aa 0x149407e81090755 0x2dec16f851110ea 0xc3439489bf09e2)))) (q (q (q (w 0x11344a088f31052 0x114c2ff84750926 0x38439b829b0602 0x24c1ad86cd0dce) (w 0x25e431f88d504ba 0x112214dc73506d2 0x148c15886b716c6 0x18fc373809306b6)) (q (w 0x12dc1b342df8d9a 0x25e446a848705be 0xa6c1428829061a 0x250407088f304ba) (w 0x153c03043018e6e 0xd5c2c383c3132e 0xeac5bd811f040a 0x1e435d851110a2))) (q (q (w 0x11b431787e70a4e 0x594245898908ea 0x2354049835b05be 0x1b3431f86e700a2) (w 0x250407088f312f2 0xa6c14288290e6e 0x2aa0b2c30104ba 0xd5c1e180610a9e)) (q (w 0xeac47980510a42 0x1ae437380e106b6 0x814366863f16c6 0x1cdc4a082851052) (w 0x11457c8989023e 0x114c3f3806d10a2 0xa6c12e897902ca 0x273c58740618126)))))) (q (q (q (q (q (w 0x54c43a87630f3a 0x18471d80e30212 0x2be41028989023e 0x1b402288510756) (w 0xc040b284530fce 0x1641428829061a 0x97439b89410536 0x18fc37380e111e6)) (q (w 0x25e4049835b0d9a 0x3861d2864080c3 0x61a0b2c72100c1 0x124a0c3c0090ea6) (w 0xe7c1d3425d896a 0xa14394859e850b 0x1cd44214285850e 0xa161428a0a8537))) (q (q (w 0x4443898ad51a8d 0x10042a085470b42 0x1b3423886210cee 0x186c1d342df8126) (w 0xa6e31c829b0d9a 0xa92180c61b0069 0xa6e14d83678e52 0xd21b4c4f90069)) (q (w 0x4cc60d436b88b2 0x10340f58cf4874b 0x14442f443a78b5e 0x20fc1ba83ca8783) (w 0x1b1442286c7006a 0xf143638368878b 0xf165b18b8886d3 0xa4a1f8cd1b0069)))) (q (q (q (w 0xa4e2a386210222 0x24c1ad85a315b1 0xda4394884e886f 0x2e444178d2888b3) (w 0x33dc06984db0816 0xda414d82850bda 0x1ca44d0429b8c7e 0x186c14d845b86d2)) (q (w 0xa6e22c86cd0c7e 0x1b3430d83f90ba5 0xa6c22c8369050a 0xa1622d86330bda) (w 0x15ea14dc59310cd 0x1ca4142884f004e 0x5b4497428586d2 0x29421381dc86d3))) (q (q (w 0x6cc045841e83bb 0xda40b243f983ba 0xe6c142809306d3 0xd4366863f0dce) (w 0x34c20c442792d2 0x18fc64b80d38c7e 0x109c39a896a88b3 0x237c0a58478884f)) (q (w 0x50e0a1813d0b8a 0x201c34a87930525 0x1843f58a3308b2 0x222c1ff85a10c7e) (w 0x2b6435b85410286 0x10dc366847106b6 0x50e39080931266 0x14b4142801f11c1))))) (q (q (q (q (w 0x21dc049835b15b6 0x52c39a81428297 0x1b9c1cd8877084e 0x50e01a86cd0c7e) (w 0x66a0a5c11f1939 0x66e27d84ef128a 0x109e23a8b630921 0x18fc27e86951b51)) (q (w 0x116e0048e5e88b3 0x101c498854f0ffd 0x2b8c1e1814b17b2 0x9411982ff06ae) (w 0x1840a8835b00ea 0xa1459186770126 0x1f440b687f48297 0x18fc45d86830296))) (q (q (w 0x544049835b029a 0x101a0a5c061050a 0x21a408f83d503f6 0x52c152897b1266) (w 0x116424a845b0b22 0x1ca439080610ba2 0x147421382b708da 0x144428785130a3e)) (q (w 0x24c1ad86bb0d6e 0x1b9c1cd8877050a 0x52e2b886cd0c7e 0x2dbc08f854f1b69) (w 0x5363e888df0fea 0x118429383b1164a 0x11840a684468467 0x153c6da8164829b)))) (q (q (q (w 0x14c408882850126 0x59217fc28510ee 0x24c42a785390b52 0xe6c1428b2305fe) (w 0x444366863f0dce 0xa94362898a85ff 0x158c6bb82ff084f 0x53400985810b06)) (q (w 0x11d4119844d08a2 0x24c230846d08e2 0x18fc373839b050a 0x52c4ff85710d9a) (w 0x160436282a48467 0x116639487cc85ff 0x11444c582ff0026 0x32da23cc3b1089a))) (q (q (w 0x13c4340827d19b2 0x24c0b284070786 0x18fc373839b1266 0x101e1d888770d9a) (w 0x324413d81b118cd 0x814445881d02fe 0x11e420381e303de 0x8cc142809306b6)) (q (w 0x4c07b83370016 0x21dc228898b05fe 0x18fc373839b1266 0x9ee1d8844d0d9a) (w 0x44408f843712f5 0x21dc142809304f6 0x92416480ea84f7 0xd7454f82e10e9a))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c130827f100e 0x137c14980610c42 0x4c1ff84c513b6 0x4f42d0855d10f6) (w 0x82421b87b50222 0x180c00f88db11c6 0x21dc142809306b6 0x1b3431f86e70736)) (q (w 0xec4228844d0016 0x824209816481d7 0xa142a7811f0ae2 0x324459142498126) (w 0x14dc030429383c6 0x188433b82930e42 0x9f465b82b51b56 0x1b3431f86e70736))) (q (q (w 0xec422880f7066e 0x153c049887706b6 0x8ba06cc0d9050a 0xe6c12480d90e0a) (w 0x15c4366863f0dce 0x220206cc3b108a2 0x8240f88b2302fe 0x153c1838b3483e3)) (q (w 0x9f415a8cb6845f 0x319431081a904fe 0x8bc030871b0d0e 0x1d240d0801303e2) (w 0x113413d80eb01b2 0xd6c00583b101ee 0xe6c43b82850126 0x15c4366863f0dce)))) (q (q (q (w 0x59206cc2330296 0x15c41428093045e 0x188412e8d6281d7 0x1ed42f780450aba) (w 0x7c47187c3086e 0x27fc43b828501a6 0x58a069c63f0d9a 0x164440a8c0109e6)) (q (w 0x81c3e881090782 0x34c07582091646 0x18fc373839b050a 0x8cc0a589ff0d9a) (w 0xd40a1873501b2 0x3ae278800e81a7 0x34dc00741a9896e 0x124c226804703e3))) (q (q (w 0x6a631f81a90916 0x6a417f83cb1315 0x14cc06c80d311be 0x18fc0a589ff0466) (w 0x1cd40a180350d9a 0x1d7c08f815281a7 0xc5c21b879b12f6 0x124c40e8059008a)) (q (w 0x18fc142809302c6 0x25ea06cc47511ca 0x28ac219835d0a5e 0x188420082610bde) (w 0x1c8434a830d00c2 0xa1404986cd103a 0x18fc1ea80d91942 0x21a41b3847511ca))))) (q (q (q (q (w 0x149422280e30212 0x55c288878313fe 0x1b9c1cd89331172 0x36643b86cd0c7e) (w 0x1adc291844d03e1 0x18fc06c86cd0c46 0x124c53880ea8297 0x36431f814b008e)) (q (w 0x237c35b89fe81b3 0x24c1ad80d9056e 0xac206cc15710ee 0xf0400740eb88a6) (w 0x42455585a709e6 0x7ec1028869103a 0x24cc46f847501b2 0xe6c0758157050a))) (q (q (w 0x21dc366863f0dce 0x38ea06cc09306b6 0x424188881509e6 0xa141048b23040e) (w 0x1b3431f86e70736 0x1f4c11a87228297 0x12243ae8765060e 0xd34711801f0a9e)) (q (w 0xc44192885f01c6 0x24c36f88db09e2 0x1b9c1cd8877050a 0x139c0a586cd0c7e) (w 0x1d74183816482a7 0x47c0718d190353 0x7c6142854f0126 0x1adc28884b50c39)))) (q (q (q (w 0x7a103c5250a56 0x33120f8c28503e2 0x1f4c03085e10e36 0x12243ae8765060e) (w 0x8ce14280930a9e 0x2704403876d0331 0x2b7c3cb87130bba 0x1841128b6d0cee)) (q (w 0x4442d0887b0c42 0x1ed460c85ef0e42 0x8cc471850f086e 0x42471181f110b2) (w 0x54c10380e3069a 0x21dc049835b09ce 0x18fc366814b0dce 0x54e5cc81648297))) (q (q (w 0x666142809311c6 0x24c0cc8153003d 0x7e33b8877050a 0x205449881a90fd9) (w 0x10dc310801f11b6 0x58c2498045008e 0xa14049814b051a 0x18fc373839b10ee)) (q (w 0xada00fc0d90d9a 0x3ac0ab801f0896 0x1b3431f86e70736 0x7e049835b10ee) (w 0x7c23884750299 0x1cd4069815701d6 0x18fc373839b0286 0xa14049835b0d9a)))))) (q (q (q (q (q (w 0x219a00fc03510ee 0x25a069c93107aa 0x25e06480c305a2 0x116a06cc11718e5) (w 0x5b44b440eb801e 0x15ac24180bc8287 0x24c1ad847115b6 0x33a20a5c1790c7e)) (q (w 0xeac241863f0322 0xd04049835b0e6e 0x5e41428151003e 0x120434a841882c7) (w 0x66619e85548323 0x124c0a68011002e 0x2edc0b18191078a 0x34cc1d584830c6e))) (q (q (w 0x5e40a587370816 0x5441ad86cd0bda 0xa14049801f0682 0x2c8c11740178c7e) (w 0x14942b88427193e 0x1ca414280930782 0x52e39080610e6e 0x47c2d4854f13b1)) (q (w 0xaec0b1cc9f1646 0x11c40a580e301ea 0xa14049801f08c2 0x1cdc28c80170e52) (w 0x2f20a5c72100c2 0x52c1388623053a 0x24c1ad87370756 0x7c1a0828502a2)))) (q (q (q (w 0x117c31f86cd0dce 0x160098005002e 0x148c29383470fad 0x1b34373809306b6) (w 0x24ba05ec5190c7e 0x24c03089691732 0x358a0a5c721050a 0x5e631f8275053a)) (q (w 0x52e4b58dcf0295 0x24c1ad83ab02f2 0x7c1a0828502a2 0x1405e87370c7e) (w 0x1b3437380130332 0x1a5464b40058c7e 0x52a05ec63f04e2 0x1cdc00b80bd08e2))) (q (q (w 0x22ec21340bd8c7e 0x1ec22984950d2a 0x1ca42388475029a 0x1cdc1d58005002e) (w 0x7c1a0809306b6 0x54431f86cd0dce 0x17fa0a5c0bd050a 0x188c13b829d0f6e)) (q (w 0xeac05e814b0a66 0x24c1ad80050e6e 0x7c1a0828502a2 0x34cc31f86cd0dce) (w 0xa1c0be40058d9a 0x7c1a0815106b6 0x238205ec2850126 0xda44b540e181c2))))) (q (q (q (q (w 0xa1404980bd01c2 0x25a431f86cd0dce 0x18421e8886817b 0x24c6948cb30b8a) (w 0x325c26a85a1050a 0x1b3405e84710a82 0x1435b80170c7e 0x124c14e817c817b)) (q (w 0xd6c26f84d50c42 0x24c00f834102a2 0x150431f86e7050a 0x2202070c6cd08e2) (w 0x11142f782df0e6e 0x33f4687843d01a2 0x17142ae806114be 0x16840708e011966))) (q (q (w 0x1b342388a290a82 0x90431f82850126 0x1b1c00f40618d6e 0x24fc690816481c3) (w 0x261c08f854f0e6e 0x2f403080e1054a 0x1ca41428093000a 0x11c40b18164800b)) (q (w 0x38c074859108c2 0xa140498c110a46 0x113439482a5002e 0x19dc0a94005800a) (w 0x1adc28788bb130e 0x18fc1428093000a 0x25dc394893f054a 0xeac37340058e52)))) (q (q (q (w 0x24c1ad86cd000a 0x7c1a0828502a2 0x7c36387370c7e 0x1600f872907fa) (w 0x2fda00bc39f0069 0x7d4619401f83f6 0xd3a030c4fd089e 0x1d5c30d8da50006)) (q (w 0x192c00285270d5a 0x3492049cd4508a2 0x88401040bd8b26 0x14542e2818881c3) (w 0x52e1f1803481d3 0x11fa0a6c3b70de9 0x143c1ca4153863e 0x354401a41638d9e))) (q (q (w 0x5e635f887e82cb 0x238a0bec8170069 0x173c70f417982f2 0x64623583a48313) (w 0x150a0cccbf508ad 0x11ac489413d827a 0x6e2d7801a8353 0x6620f8c451092d)) (q (w 0x5e472b88610cda 0x666625803482f3 0x239a0fac1090069 0x2c7401a42078d8a) (w 0x8be19b8034844b 0x17f2119cb090069 0xe6401a41098212 0x197c0508b3c846b))))))) (q (q (q (q (q (q (w 0x140c27b424190ca 0x97646e80348493 0xab2138c13715f1 0x307213ac2a9069a) (w 0xfa401a427b9646 0x9461288034850b 0xd2123c2470069 0xd4401a42938742)) (q (w 0xaa61aa8034853b 0xd2158c9c70069 0xd4c01a42b79392 0xb461c480348577) (w 0xd216fc3e10069 0xd5c01a41038206 0xbfe1ac803485c3 0xd2183c9f90069))) (q (q (w 0xd0408643119396 0x4160828034821b 0xd2079c0f30069 0x3dc01a40ef81de) (w 0x3fe07f803481ef 0xd2085c10b0069 0xe5c01a4317869a 0xc961ce8034863f)) (q (w 0xd2125c24b0069 0xe1c01a4337870a 0xcce1998034867b 0xd21a3c3490069) (w 0xf6c01a4335866a 0xd361ee80348693 0xd2126c24d0069 0x95401a425384a6)))) (q (q (q (w 0x95e1a0825684ab 0xd21a8c3ed0069 0x281c01a435387d6 0xd5e53c803486ab) (w 0xd21accb030069 0x25cc01a435d9632 0xda648a803486cf 0xd21c2c9830069)) (q (w 0x2d7c01a4387960e 0xe5e50b80348713 0xd21cccb650069 0x2c5c01a439b96d6) (w 0xe7e3c68034873b 0xd21d0c9b10069 0x2e0c01a43a59372 0xede5bf80348757))) (q (q (w 0xd21e2cb670069 0x2fbc01a43cb96d2 0xf765ee803487b7 0xd21f0c8b30069) (w 0x27fc01a43e392aa 0xfae615803487d3 0xd21f6ca730069 0xcbc01a43fd9916)) (q (w 0x101e5e68034865f 0xd220cccbf0069 0x274401a44279906 0x10f63c58034886f) (w 0xd222bc72d0069 0x341c01a445b9422 0x11e6457803488eb 0xd2240cd6b0069))))) (q (q (q (q (w 0x35dc01a4483928e 0x125e1a08ce0890f 0xd20cbc1970069 0x189401a40b5816a) (w 0x13165738034896b 0xd226acb2b0069 0xa6401a44ef8bc6 0x13ce5a780348533)) (q (w 0xd227bcb250069 0x130c01a44f99a4e 0x13ee45f80348987 0xd228acd1d0069) (w 0x198401a45198bee 0x147e32c80348a3b 0xd2297c5f50069 0x196c01a45318ef6))) (q (q (w 0x14d65c380348a67 0x97a29bccd70069 0x107c01a425f8682 0x14e669c8034883f) (w 0xd22aaca530069 0x297401a457b990a 0x168e5c280348b3f 0xd22d2ca390069)) (q (w 0x79c01a40fb81f6 0x169e49d803483cf 0xd22e3cc090069 0xd0470345d193ae) (w 0x80610080348bbb 0xd22f1cd4f0069 0x128c01a426384c6 0x16b61a085ac8947)))) (q (q (q (w 0x39722f4c6110069 0x208c01a45ef8682 0x17562ea80348be7 0xd22fac7150069) (w 0x197401a415782ae 0x17f666d80348bef 0xd2308c6fd0069 0x295401a43b18762)) (q (w 0xd2e1a580348c2f 0xd225ec4bd0069 0xd041df40db81b6 0x4960928034877f) (w 0xd2080c3410201 0x103c01a40d781ae 0x2ce0598034881f 0xd2013c0270069))) (q (q (w 0xd040e340cb8196 0xb8e1a082e2838f 0xd211bc2370069 0xe4401a42ed85da) (w 0x186659d80348723 0xd205dc0bb0069 0xa7c01a461b8d32 0x9f613e8034853f)) (q (w 0xd2076c0ed0069 0xa4401a40b7816e 0x187632f80348523 0xd3a1a2c3450069) (w 0x44c01a434f8682 0xfe61fc80348227 0x7c2310cbed0069 0x42401a41f18682)))))) (q (q (q (q (q (w 0x90612080348213 0x25ba01ac2750069 0x186a13ac975000a 0xd060b7817300da) (w 0x221a30dccd50fe9 0x2bd420f4623803a 0x167c1004625870a 0xcd41a482e08403)) (q (w 0x63e2b1818e8693 0xe1204fc54f013d 0x2a7a0eec3f903ba 0x1d7c2b043f984ce) (w 0x15863cb879b13ba 0x15843df81bb145d 0x16a410187ab0f5a 0x15ce2bb85730a9e))) (q (q (w 0x47439f8a891c11 0x6741fd8a2f0efe 0x23643df81bb060a 0x16a410185730626) (w 0x12c4638411d8a9e 0x27dc3e98759033b 0x6ec3ae876511b2 0x3947044573860a)) (q (w 0x26f46438c6e81cb 0x198c3b285730fa6 0x3944ae89af0ac2 0x2a3c44845618a9e) (w 0x13222b9c9f71ada 0x26ea264c0110ee2 0x143c68745778d8e 0x1b1439787e08b3f)))) (q (q (q (w 0x31ac430859f0f8a 0x33ba264c4c90a1e 0x41c009459f9586 0x4342a485430022) (w 0x143c3548d0f0bde 0xb5414e41078ee2 0xebc35180c51066 0x150c5d88ca10096)) (q (w 0x8642398c070d5e 0x151a16ac7390a0e 0x8640a4851b025a 0x16dc2b7412d872a) (w 0x11142a4818b095e 0x62e09686a90292 0x11cc2a48b71001d 0x1ce416a822c8433))) (q (q (w 0x1dc426485070bd6 0x14fc28785231a1e 0x148c086818b0432 0x143c09686cf1a1e) (w 0xeb20c5c7710992 0x152400985b7020e 0x1dc4005815701a2 0x1cbc35f8290845b)) (q (w 0x1b3c0838d0f0ff6 0x62c2df87910a1e 0x1b141484107845a 0x21840cb8af30f8a) (w 0x143c1ca87910ee2 0x432148c5bf07de 0x62c08382911a1e 0x862083c50f045a))))) (q (q (q (q (w 0xdd42918445026e 0x143c0a88d8501e2 0x139400740f18ee2 0x124c0d186930ade) (w 0x11402585070bd6 0x143c23982190a7e 0x1aa407881070ee2 0x66469288611c26)) (q (w 0x62e078810701ea 0x62c096850707e9 0x143c078810701ea 0x143c29287710992) (w 0x41e361857681e3 0x26ec0688acd18b5 0x4c0b185490b12 0x2efc07885870afa))) (q (q (w 0x15240688acd0b12 0x3c42c3857d0026 0x123460384e281a3 0x1afc4d4412d8a42) (w 0x1cd407885891356 0xeba0b1c50f0ed2 0x268c36485fd0e72 0x23bc206876a8317)) (q (w 0x2efc492899f1122 0x2efc426418b8316 0x1140968bb10316 0x16240a4800d0006) (w 0x1cd428380d101e2 0x16ec2a4866d171a 0xe5436e86af08d6 0x12920a4c1630a1e)))) (q (q (q (w 0x11ac287812d13fa 0x4b42c4860e825b 0x141c2dd81490f22 0x4b446680f101a2) (w 0x34407881490f22 0x5262dd87350a0e 0x4b445e86c511a1 0x52433b84e50096)) (q (w 0x141c06880f10b12 0x19b423585bb0a92 0x1f041ba812c8097 0x3c42dd804b02a2) (w 0x1a42025c50701a2 0x161c39a804b091e 0x12e07885890afa 0x34607f832505fd))) (q (q (w 0xb7c16e80db0129 0xcc1e5821f044e 0x13e403c84550be6 0xaa203cc23504aa) (w 0x165c0de40db8d5e 0x19a432385f881e3 0x2a94049412d889e 0x78c101886701fa)) (q (w 0x20c6c44149916a 0x99c47183df0752 0x144bf8a9f04c2 0x25a453681490c96) (w 0xb416b82568293 0x1ab46df85f90a4e 0xa6c4c341638d56 0x33620c5c3cf079a)))))))) (q (q (q (q (q (q (w 0x133c40d850b1ab2 0x95c1a187890f32 0x19fa0d1c8e30486 0x192c30082198e02) (w 0x68a116c96908a2 0x14071822d005a 0x192c22881c70316 0x946d241a392d2)) (q (w 0x68c1a782690006 0x25a4228864b000a 0x13c4237828c8347 0x17e43fa84c1001e) (w 0x14ac35b851104aa 0xec43258d5b04d2 0xfe2116c96908a2 0x2464380898701a6))) (q (q (w 0x1b4451f85f90a46 0x25fc37386ab0d5a 0x1144325842d000a 0x21040fa886703f6) (w 0xa364b4822d0206 0x261c06986f91545 0x199429185710e02 0x246456786010d6e)) (q (w 0x7ec14682d1062e 0x7d408188671082 0x1144325842d045a 0x864291422d92d2) (w 0x11443008acf0d6e 0x93a10cc64b12d2 0x125424883bf096e 0x141de82a31b4a)))) (q (q (q (w 0x179c4bd424f8dce 0x5a448c84950292 0x93c0d188410ce6 0x1b9c39b89310316) (w 0x52610c896908a2 0x125424882b30bf1 0x1e0c29182a30d6e 0x1b9c10c8149038e)) (q (w 0x21020a4c96908a2 0x14ac12781a30126 0x24c445a814904d2 0x5264b484510e6e) (w 0x52400b822d11c5 0x52637387371262 0x5a6327824d0c01 0x62e15d86bb1ab5))) (q (q (w 0x24c411a81a38206 0x14c689843a838f 0x1fd43ab81711772 0x10dc6a280791ab6) (w 0x71c0a5838d08a2 0x24c445a8103046a 0x1e6323848480a7 0x26120a5c7371261)) (q (w 0x1cdc4c241c78e6a 0x12d438f83688433 0x1b9a116c9850d8e 0x194c1d4822d0d56) (w 0x261a116cc99130a 0x2614116824f8e52 0x261c3948984845b 0xa36390898484d3))))) (q (q (q (q (w 0x2ac2148c6c704d1 0xf0c5d38433018a 0x70c11983870132 0x444305815d02c2) (w 0x191435086a3065e 0x1c44403876d0602 0x238c1c88931080a 0x6fc5ec81e3045a)) (q (w 0x71c4bd828d1312 0x2664c286d10522 0x2a7c40d821d01a5 0x1e7c10c89310932) (w 0x246413389e7100e 0x9a414689890132 0x25ec4c2800512fe 0x78c11688e3038e))) (q (q (w 0x1b1c25e89688133 0x22244c286d1116a 0xfe453640c58132 0x34c0f1800512fe) (w 0x8340628919130a 0x854498822d11c6 0x261412780991112 0x279c1338de68133)) (q (w 0x182c4fd8919080a 0xd0420c89890222 0x25ec002897f051a 0x26411688e3038e) (w 0x52c4c282910526 0x8dc6ad4099930a 0x186a069c103018b 0x40c06982551a8a)))) (q (q (q (w 0x135c205843a8297 0xa54316897f08a2 0x1cf4186879b0eea 0x84c02c897b1036) (w 0x5bc0b88217041a 0xf0c04c80530206 0x90c12a89fb0346 0x31608180c51112)) (q (w 0x238c12683cb0651 0x2462062c103018a 0x5c40888cc3146a 0x57412a87f482bb) (w 0x6b4356875710ce 0xd1c6a284371ab6 0x40c45a83c301a6 0x62c062814b00a6))) (q (q (w 0x2efc029c9690206 0x31604c82350e62 0x21042a9850712f5 0x52e62c898481a7) (w 0x25320aec0fd1ab5 0x5866a285d90eae 0x7c20c5c4b70b39 0x5840cd818b0c8e)) (q (w 0x66e2ec8d450a22 0x144435683bd18f5 0x24c63d41a382c2 0x17640b0819b01fa) (w 0x24e0d1850f0a22 0x24a07ec4d30011 0x134c07540938d86 0x193c50e84910972)))))) (q (q (q (q (q (w 0x1d5c28886b708a2 0x66e0b08d450bb2 0x124424b867101f9 0x114404986470d6e) (w 0x14442ec81610eae 0x3aa049c19b1a8a 0x24c21b84b709e2 0x24e6a2851102c2)) (q (w 0x111a07ec6350b99 0x58624a848b00da 0x112c24880830b59 0x35142ec84470ff6) (w 0x24c32184510732 0x1a9412f419b8c8e 0x13a0d1cbdb0752 0x58c373816702a6))) (q (q (w 0x356c0ae83990346 0x16042b1855d01fa 0x58427884b7001e 0x33fc2ec8d450c86) (w 0x124402a84730126 0x15dc228864700da 0xe640cd800f0b02 0x5842788cff096e)) (q (w 0x351404986430c8e 0xc72027c5d908a2 0x13a07ec1e302a6 0x114404983990d86) (w 0x380433383ba809f 0x1a6c50e40938b3a 0x333c2bb415388a2 0x57634d83d90546)))) (q (q (q (w 0x5720a4c1491309 0x2140a986ab0d86 0x14442c08d5b0046 0x141c28584f10126) (w 0x1144248848b096e 0x24a042c647009e 0x191c2288d31183e 0xb8c6ad41538cda)) (q (w 0x576228807b0046 0x18020b0c2a104ad 0x8c01684950d36 0x8e566864708a2) (w 0x1764011803f0aed 0x18412b4023959a 0x191c39086e7057e 0x125401285771866))) (q (q (w 0x14f42ce818b1866 0x11c40a980230aba 0x21432384510096 0x58435340238d86) (w 0xb426d8da519b2 0x199c71485dd18f6 0x11440838c1f09ae 0x8c36180850c8e)) (q (w 0xb43ee8576805b 0x1162016c6c308a2 0xb4002847f0e6a 0x1672011c0850046) (w 0x1adc037812d12a2 0xefc6ad84d7069e 0x114401180030202 0x432011c647009e))))) (q (q (w 0x14ac35b8513166e 0x13c22880230a46 0x63400740238c8e 0x125c224812d00de) (w 0x8e442586b70a22 0x191c22885d90a46 0x13c40d7402d8046 0x144c07584970892)) (w 0xfe32384510bb2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949194611137382822494212),(2,2040039),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,136901614182452),(12,10330573015638421454853),(13,933445176927096132923457806367),(14,139102516093015),(15,702640711069343769),(16,7674638256168252850309),(17,125908376846389),(19,138548733771828),(20,106115153993780),(22,125908847075381),(26,70124191552762044386181172),(30,1720444884026400827),(31,69219046912736390414368821),(32,36573843362444225194131464),(37,15101255893),(39,15369674905),(40,17047003262),(41,8449572657244570042420),(43,8265145769249180598430),(45,1026900988382969977),(46,2576165633193640785307732891901977),(49,702640713217089569),(51,6383334645262242160775),(57,7674624745370176069774),(60,1031444174589722757),(64,1148538315798208669),(67,1491011),(73,4706086072293180583723310083834012),(75,515044717463179285298995593348),(76,117658012811350),(77,389300641935232441916208542080267184160785),(78,36573843403009611417649184),(79,56830176156968597781785874137180528665),(81,4422080338314117699579800034803847),(85,139654687866976),(86,927826745524093071),(87,127557309071495),(88,122608365469839),(89,7932928714642998607924),(90,990910129816936500),(91,64382088985431893978685492),(93,138546787024920),(94,139102516387973),(95,16712122552),(98,963876433397727284),(101,9335020892328060756020),(103,28412155085388391460806675),(104,6936736970222039244852),(105,7896147799440813138006),(106,103366625961301252495368217),(107,127008962437172),(108,84628054292745229539942408),(109,1112490274037334068),(110,29318849481640505665331222),(111,16644735101),(112,62871005538427247334113413),(114,28413003779731520200318995),(115,139646433239129),(116,9224362949183750496415),(117,981900731069595794),(118,7121289984299857125428),(119,84122639949876),(120,465521675725584822268471689356),(121,86321663205428),(123,117107988783156),(124,828750302903738501),(125,55617007907890002828402740),(126,38219808103648945853178267882499088417),(127,84122639835188),(129,117108257234996),(130,86321663090740),(132,544757999005658408721193205812),(133,117107988668468),(134,5756068780064155664437),(137,127008962355252),(138,8523251546600273862791),(141,17281748958193625693593963363058196488),(142,172881056634404904272801227475779668123673),(144,572005537026596895),(146,959348643239198744),(147,212945636025492529259076435972),(150,15369781453),(158,999917328065093779),(161,64685353340880397049192473),(164,9076843045287093010518),(165,136354744418390),(166,1144052860663316669),(171,120960574447668),(174,8560320691623083155509),(175,9113547359708362563741),(178,7859159753296023068724),(180,1062975419295539252),(182,4685909891719199383577),(187,11806208974138932191257),(188,117109263638568),(189,7181353014),(190,846777896961876020),(194,631415919036265032420110344324),(195,8043739796118229385349),(196,77076658808251026444042385),(197,9298167940976811319452),(199,995397782834741403),(200,118211392823449),(201,995397782834733202),(203,118211795263540),(204,1013428127953821748),(206,285878490687990212167215241034982370857372148870512672),(207,11806335077677747380245),(208,120410818699412),(212,968387732492722311),(213,62870636581021727692275848),(221,11806208965891655467037),(224,314473343821889584590508974105),(226,125354527105048),(228,67405731727066671241920652),(230,1139538264443338916),(233,1013431976714281105),(234,1117009262330716185),(238,42373645461717139747662525823989194804),(240,93695551342177160307925014),(242,549708248595942827329437540497),(243,1139527816062410804),(246,711654505246302225),(250,117108525670452),(256,631419242253896213419093295156),(259,125355600879656),(264,557121078272726585324201902213),(269,8301967182756440096913),(272,102266460979345),(273,84628386437713650757304337),(274,1121500773102043188),(276,4685909894469522038815),(279,12013690932),(282,106115288473652),(287,9298118385435709562932),(288,35228761065305015953225515453150298140),(290,38386973832963681350393873),(291,95119098552372),(292,1013429777154580625),(293,92919806599220),(294,125905424130100),(295,136903559970902),(296,95118829854772),(297,125905692565556),(298,125905155432500),(300,1135030266232471759),(301,1026915284316102788),(302,7859182273493183176756),(305,6235706646177697013812),(306,106389936675052402558369821),(309,1139536058171293783),(312,1040449725718012039),(314,14228062310),(317,3894608917767221163051048939733012),(318,959370085729984564),(319,819750800968704134),(320,1035927981531660455),(321,1035923583082487942),(322,103915459944500),(324,5829873724570430832665),(329,136901614051380),(332,8265100717856723771444),(334,846777896962129972),(335,63777921358638847949439028),(338,138555176222816),(340,828760198978109492),(344,828757449729155124),(347,9076653869361651695668),(349,846777896961998900),(352,125352446558295),(353,1139528366354800704),(354,102266259734690),(357,14905446628855839596585),(360,136901614297140),(365,8523224525002509590663),(367,106115557072948),(368,846774597487591476),(370,62870636594538024132509831),(371,1071986469256954001),(373,1040449725516685447),(374,959367336950964276),(375,67704494910301063121977368),(377,105016045478050),(381,10939998310),(383,846777896022474804),(386,11806488200064071442464),(387,56825417196149820548546612),(389,7859182271293958594710),(392,6936804526965497307188),(393,11843381705806428364832),(395,101715899752500),(396,106115355779234),(398,711654512695975969),(399,106115288604724),(401,1720444883154198590),(402,101716168220724),(408,11437553339481809412137),(409,12282388532),(410,12550823988),(411,101717107875892),(414,101717107744820),(415,1134999473396588649),(418,66498779134963013769019444),(420,842263300809064500),(421,74356022284786945529905204),(422,139100906020916),(424,139100905775156),(425,139100905906228),(426,990909030103982132),(427,9334881264244320534580),(428,846777897297674292),(430,1121499673590530100),(432,828750303037956231),(433,1824005133320118278),(434,869298643609600052),(435,74355727132364972410175540),(437,64987621964039613358063668),(441,8301827550826086908040),(442,1335320),(443,855785096552431766),(447,2892057),(449,954848891298914397),(450,851275997957562420),(452,846777894210412596),(453,138553498476640),(454,139101174472756),(455,38387453524891682856165417),(459,1148518520964980788),(460,959382182505422900),(461,968391031027605556),(462,828760199582089268),(463,623979815286658157105034461236),(464,1139514621251829812),(465,628947897159989211547749826710),(466,77075810226505035684167732),(467,38386973855494323870883869),(469,9076626847213594787892),(472,117111142899764),(473,8264852992934283845665),(475,8449437545956878884916),(476,981889732597473426),(480,120410818715796),(482,1022420481855488052),(485,1022418281489924148),(491,981897982155816976),(493,1139527817807241268),(494,968361341596360756),(496,824251650474549300),(497,68915560921586090655162420),(498,954846692007223385),(499,7932987261437885997188),(500,117112082309172),(501,1139542110049198132),(502,64382089098034530724585524),(504,9187325323304106098740),(505,1108005919286091926),(507,125358620745815),(508,38387195094810625283792928),(510,959348643239198748),(515,4624934140076169104380334099824692),(516,572010482681241625),(517,15504023757),(519,609124836751513567388557918260),(520,477901681466873220910678270105),(521,38386973855494326018375702),(522,38386973837479376276873241),(523,299612924825183629035597627409),(524,828750302635139124),(527,77075441242078467832651828),(529,9408879910273146044591),(531,9187446939735900454940),(532,63475357754257671850197139),(535,13909417045358889328681),(540,9224385467181551575197),(542,8449437548707335872564),(543,123709353992340),(544,6789122479188066156560),(545,1044949476652384391),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(555,9335011875782151839796),(557,968358592548855860),(559,1026937276964839556),(561,7933045821429597528223),(562,7647042894575060158912772199399479),(563,1135037413527888044),(564,122060220711091),(570,8449437545957482864692),(572,84122639843380),(573,954842288591413257),(574,963886876610732057),(576,7859141735599247138868),(577,68915560921577844452261940),(579,959351393092788276),(580,84628386433217747979804692),(588,96718751479049957876768785),(589,855785096552194183),(591,923326993851793540),(593,55617155432282649463857204),(594,932334193106534532),(596,138548666638360),(597,986377388634980484),(598,4685896368825488080928),(599,119860593524899),(600,12986944728738331992096),(601,124834577955048838708977696),(607,8117526774615312072845),(609,959367337286344756),(610,77075551877505264414498868),(611,16711843966),(614,16711606425),(615,11806208974137992618001),(616,1139533865389334624),(618,66498779337645338905329716),(620,5152341173534926836467689682354326),(622,3837386676580274069545),(628,3925099952609621029030692009565788943832842268),(630,1148522920622260345),(631,9187523500929902125108),(633,6789122479187865673780),(634,1139537163924217958),(635,7859209280796557885492),(637,1112492474402897972),(639,9335020892327188381855),(640,1139548159443869884),(650,9076622339214444511284),(651,1108003719121936531),(652,1031424930250530868),(654,626473526762809309505466318900),(655,1139511321576022068),(663,68916889154713392757547060),(664,9408663727593414115380),(665,76775866172376164510892084),(666,8523251547150365147188),(667,5608481308422950846488),(668,475426708082676179631124676660),(669,7563957791726800871560),(673,122060220711062),(677,77077101530108795473338518),(682,846777895552704564),(684,136903426236440),(685,8523364153084907806882),(687,15503482966),(688,540409607172448953590687496436646177644569),(690,968361891083747463),(691,9076816020391130185906),(692,118211392823431),(693,130857387729111),(694,1139527817807241369),(697,8377249239881553192331087629180993),(701,1031427681043161140),(703,8412152194057900466201),(706,1139532215988371613),(714,125357211492416),(717,1135030266232471708),(719,74356870965632472479989895),(721,47153752236140336288874524),(722,1112492474402766900),(723,1044961022799028276),(728,12618144953603694714902),(729,12617982822367774367769),(739,1139536614974103604),(744,7859182273494391136308),(745,16711843964),(746,1121523864993734708),(748,15369674915),(753,7859195787042723405876),(754,15302557821),(756,959367886638841884),(761,7121289979352054923316),(762,7859159753297231028276),(763,9408663729242681434164),(767,8523125425466923597956),(770,139103724937380),(772,38387453349227657217417241),(773,824242854582845526),(774,125356540403766),(776,1139548706783264820),(778,1013427027301343385),(779,959370087072161844),(780,1121531562716225588),(782,954845043611828252),(783,127557644689544),(784,990909030104014900),(785,1139497575264215070),(786,42373604926609097886983108837594243124),(792,136901412487222),(806,1121531562514907305),(817,65968618583419216146528560072083316754),(821,1335417),(828,1720444883556900943),(829,8302034749398522790045),(836,139103590695076),(857,67102393593621030745907342),(881,623989487689469876103349305497),(884,1013428127954034847),(890,1144052860663316666),(899,548888),(907,138555311210687),(921,127008962699471),(925,549700692145365843257385468049),(928,127008962699430),(933,188574767759422),(937,995412629462950021),(938,954863736585379972),(941,1148555359436914878),(943,3449113),(946,3547417),(947,16980279392),(950,3547423),(951,118210789040275),(956,3547433),(959,1783483730447679532),(963,11252991316006586122306),(969,3547447),(975,3547457),(977,3252569),(979,6936696433976968110220),(980,1013430326977396884),(982,14610298737421724516418),(986,127008492937429),(988,53199193175658590463164552),(989,3449175),(990,1108007568553951367),(992,999917328669024391),(994,1026900988382969956),(995,7932955736241568268447),(996,954852191243387012),(998,1135030266232430748),(999,16711868600),(1000,864771401797632064),(1002,4990042272347147856988088550359193),(1003,9076816019291618295955),(1005,125359358943328),(1006,139103590449316),(1007,29319845718411576177057817),(1008,1134987379439861884),(1009,139654620758117),(1010,981902929958592674),(1011,1143994578694602878),(1013,1144037465621373086),(1018,963850593599782998),(1019,819735405523927094),(1020,64383048216109430539526196),(1021,1116972980930379896),(1022,118211795779732),(1031,14130777965446639697951),(1032,657604719426961424),(1054,684627416702812184),(1067,4685909892269961912351),(1070,1040449725718257799),(1073,55616491349509744580001820),(1079,1107989974287311011),(1084,8301823051074750234764),(1086,1139537157682937943),(1090,711649014467035166),(1099,871548175516229443590220685337),(1100,968375087236694163),(1101,127008022667411),(1102,2109588495873503591856173706559505),(1103,123709353599109),(1104,38386973855489925824380959),(1108,1035947774888738918),(1109,136354744500320),(1110,116558031536260),(1115,125909182669013),(1120,1121518367436087494),(1122,968391031162069127),(1123,138555109965948),(1135,1008886589873487968),(1174,15436906723),(1196,1117012568181407864),(1201,7268841412844082880644),(1224,105015844151461),(1230,240188780772721979183956623392),(1235,1148522920622260386),(1249,1008923978503233625),(1250,113260906021007),(1263,3383607),(1266,26598655675502555197259796),(1267,1720444883153903647),(1268,1108003719927685270),(1271,138003474981012),(1275,3383679),(1281,130306355986532),(1287,106389936675054051826204704),(1289,7932847631706153353351),(1290,257522661258232982507327135769),(1292,139103590695108),(1298,3514721),(1301,26598766387497142648471569),(1302,123709354033357),(1304,122060220391559),(1305,1720444882952658999),(1307,84122639171612),(1313,136904768422071),(1315,1116976830227611700),(1317,9150242661430939549736),(1325,968383332164452484),(1327,120960709206164),(1332,86321931657268),(1338,117111746961555),(1347,3383655),(1351,1720444882482896927),(1353,29319919527920164950769686),(1354,113260906135695),(1357,89464348038143194538647559),(1358,106114214838425),(1365,117111746961556),(1371,1121498015665127448),(1373,1121512867863363608),(1376,16711843904),(1380,69824827285535),(1381,711652310518341665),(1386,3137847),(1387,572008833883758630),(1391,194072325898302),(1396,9408663734191356371094),(1398,2810167),(1404,127008023158934),(1407,9076816018191838306482),(1413,76473265944715673285705885),(1414,66498484090639526938181777),(1418,9150553435095270719608),(1421,10367507069172064059424),(1427,12987512183940916641824),(1443,7010591510957722427527),(1444,959367336615452819),(1445,609126650177158998776142250116),(1448,71937838568131166416920721),(1449,828754151395762311),(1451,1720444882482815007),(1456,16913170553),(1462,1860056469454905366),(1465,74355727132375417770549383),(1478,140202162692303),(1481,4686017978110256078873),(1483,8781650092015765151889),(1484,38387453493357689371549721),(1485,6494006103054195196039),(1486,954848893111279751),(1490,1720444882482872351),(1491,125355601207437),(1492,136904768676024),(1493,11437373174605322436639),(1494,9150598491985956544632),(1497,15302557817),(1498,1144014365272825887),(1503,16913301625),(1507,4361173682034490242070852326752391),(1512,1139540462862303411),(1516,1144031963700273247),(1521,1026918033095172228),(1528,8523395679379461947524),(1534,138555109081189),(1537,1108007568553951255),(1539,122060220211335),(1542,127557309087877),(1544,117112082899092),(1545,11437553330685045162015),(1548,1108003719927292039),(1550,36573843362444225194147860),(1551,139102919499972),(1560,725163654659670032),(1561,15369609380),(1575,108312969494662),(1576,12987449133546267705376),(1580,125358687854678),(1581,136354743689336),(1586,76170591758968490734878868),(1587,7637744768021773295756),(1589,118211594346631),(1591,140204376555640),(1595,38386973832963681350451225),(1597,136354073288824),(1599,4685909874125201203225),(1604,240188780625111979652970348552),(1606,7674633752569565028492),(1607,860288145685758111),(1613,1108003719927685279),(1616,127556637565063),(1619,15938423779432348647456),(1621,4685909879624235745311),(1625,140202431144134),(1626,981897982155915292),(1627,959375034069352613),(1630,1724914395572043808),(1635,7010591510958125006983),(1639,136905708314808),(1642,828750302635262087),(1653,52896666541324006669254792),(1655,1108003720128938134),(1657,609136019573626447386241253544),(1658,38386973864503724363726880),(1660,1008926177124515936),(1666,1035925232349929606),(1668,122060220588179),(1679,4685936917165254303785),(1681,38387195238940657437827097),(1682,120960574529669),(1684,119860996194508),(1687,14093884482798926438455),(1688,139102651064525),(1689,135255434215631),(1691,15503843494),(1695,11806488200064943972400),(1700,8264965591174996852832),(1701,828762947488784519),(1706,6789226074075533926550),(1709,125908377288852),(1712,1139534415213011140),(1714,9335178530960543547549),(1715,8301863596116719902868),(1718,9150409306713055330424),(1719,6789122482486937550995),(1721,711647912471830561),(1722,981897982155882520),(1727,42372976196676532995588376372647837832),(1733,7822243731756700311687),(1737,9150598490336890331256),(1738,9150598493085333971064),(1741,136904567349432),(1745,1044949476048052359),(1747,26599578057754881734942740),(1752,74959267587872811111186552),(1755,4685896368825487982624),(1757,1035945575865442455),(1761,1035927981732978822),(1764,8523220018653901873302),(1765,154485075001366),(1770,62870636653088118829883534),(1773,8264843959344669401113),(1774,1139540462795194525),(1777,702645111263600673),(1782,8486511172590022500448),(1792,124809201172684),(1794,136354743648309),(1801,1026900988382969909),(1802,1107986675685154966),(1810,125356540370998),(1812,9335169515514951745656),(1828,62870046294216368882516103),(1830,950363987329343654),(1831,125354929758238),(1833,1860034479222349855),(1836,139653278580857),(1837,127557241979016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18600784f10885 0x122c042c69b0bf1 0x356c07a84470896 0x160c03085d9007e) (w 0x191c011802d0b22 0x57403c403f88a2 0x8c0168583007e 0x1292011c64708a2)) (q (w 0x1adc07580610b4e 0x7d45558d5b0782 0x8c1d886470bb2 0x141c049402d88a2) (w 0x1294224848b0a46 0x191c2ec8447093e 0xb422880230762 0x18427e80ae807f))) (q (q (w 0x169c35b83e880c3 0x1144030803e80f3 0xfe323802300f2 0x154c04e86bf067d) (w 0x7e420b406181fa 0x21a440e88e51bda 0x1544069406180c2 0x139c25480610127)) (q (w 0x17841bf848880c3 0x264c492854f03fa 0x13c0a48871109a 0x180418b8b4b00c2) (w 0x129c016804f0d36 0x356c0718c1f116e 0x142c27385630ae2 0x1ef42f686b9015e)))) (q (q (q (w 0x191c03c84ab0d56 0x148c2ae83b10bb2 0xfc28884510046 0x1a6c18b860080c3) (w 0x1a7c01a409d8dce 0x12402a806102d2 0x12ac05786ab013a 0x356c1d885d900f2)) (q (w 0x191c011803f0a22 0xc7440e403588a2 0x1860f181d903da 0x1043b28ca71bd9) (w 0x12a4030809302b6 0x2c6c111409389ce 0x264c412854f00c2 0x24c0a48a4b109a))) (q (q (w 0x16403780450086 0x1ef404e80350922 0xb402786ab0bda 0x356c0718c1f116e) (w 0x148c2b1855d0ae2 0x2bc28584e70a22 0x176403c803f0956 0x114432380230762)) (q (w 0xfc25580af010a 0x176401183b100f2 0x3aa011c64708a2 0x1a9a016c5130a22) (w 0x16cc04f40358d0a 0x141c33d403f8a9e 0x11612882e08087 0x186262808918cd))))) (q (q (q (q (w 0x32f203cc5911619 0x23ba042ca8f080a 0x23c2049c1790e52 0x24e0118093040e) (w 0x6f204ec6d10c31 0xb8204fc089020a 0x192c2ea40af84aa 0x24e04988e081a7)) (q (w 0x1fea075c6eb0e11 0x35541c2855502fa 0xcdc5a38333119a 0x35b408283e081eb) (w 0x7441f40f581ea 0x4fc57c40fd8952 0x4060cb885d107a 0x11142c087e50edd))) (q (q (w 0x1ff41a28c1108a6 0x143c199883105c2 0x41e09280fd1082 0x27a4496845d07cd) (w 0x160437f8d750d7a 0x20c43fe85251822 0x494083850f0dba 0x3f442081010666)) (q (w 0x4042878c6a8203 0x2132080c0fd1082 0x15ec04941078d7e 0x127425385988293) (w 0x56e011896882a7 0x576029833d1231 0x16720b0c15b18b1 0x33bc2ae85a5071a)))) (q (q (q (w 0xc2c1158049180e 0x8d409b8cd502e2 0x2d41cd84bb0206 0x59e157809282c7) (w 0xaea0b4c24d0125 0x8bc15441798d76 0xb7c076418d81de 0x66e2af85fe81db)) (q (w 0x8d4081816306d5 0x68e398802682c7 0x58c4ba41ad8d7e 0x25d20b1c027071a) (w 0x6be0d6899f0046 0x58a0e1c1390a29 0x6bc0d680c50d8a 0x5e42a340c58e6e))) (q (q (w 0x12609b81710092 0x9740b1ccd51159 0x104410a80ed045e 0x17442f9823b046a) (w 0x8d410a8be302c6 0xcac20840ed8be6 0x17cc11d8235048e 0x104419a831882c7)) (q (w 0x8d407682530576 0x35bc0b185f30476 0x5d2076c235042a 0x8d410a80ed0712) (w 0x58e35a82ba81db 0x5e60d981930a5d 0x9a0d7c5f512e9 0x193404941c78d7e)))))) (q (q (q (q (q (w 0x17cc5d3817883db 0x48448d4179843e 0x15e41d341f19116 0x7e6492889110e2) (w 0x7c606281f1132d 0x221c48b880f13cd 0x31454e829904c2 0x81e39380ed03e2)) (q (w 0x4864438121122d 0xcd40bc86bf03f1 0x48430b85d1009e 0x3b40f88235040e) (w 0x14406287270e6e 0x6ba090c7270be6 0x484014c3330052 0xa2090c737046a))) (q (q (w 0x13ac04d4029846a 0xb1c4508871104a 0x87c113876d0ff2 0x201c35d8cb703c6) (w 0xa642e885e302ca 0x25d45ab840d0246 0x39c4d78891124a 0x544383854d17b2)) (q (w 0xa4062852d046a 0x2b2448d409b8e6e 0xa404d89971116 0x3b406285f30242) (w 0x1ce40d187270e6e 0xa41c681c68053 0x316011896a8137 0x25d43628023133d)))) (q (q (q (w 0xa41c680270136 0x15644ba40278e6e 0x1cdc0d68a468053 0x1ac0494027804e) (w 0x26e155809280d7 0x3b6296889b0335 0x262a090c4d10715 0x2846d84123818a)) (q (w 0xe120b2c1df03b6 0xccc437837904da 0x1c40604179866e 0x4ac17b88850112) (w 0x5e43ea8379026a 0xe1427683a50337 0xe5c36b8333050a 0x17d444341a3867a))) (q (q (w 0x203419e83330346 0x269c0cd41a3872e 0xfc41ce834b070a 0x203453481a31122) (w 0xd6c1cb833d0b46 0xdd436b870b0666 0xbc428280c68337 0x4262c88109014a)) (q (w 0x6246ba808d107e 0x1b5c19983810a96 0x61a0d1c42506ea 0x6b60408b510d16) (w 0x6be2e787530391 0x20fc0408061030d 0x4ec29b883d030f 0x20246f181a30282))))) (q (q (q (q (w 0x7dc105819b1596 0x10b41ba81e30406 0x66c39288428337 0x22c3d380f08347) (w 0x221a078c2b9050a 0x120407d886503d2 0xcf419982b5048e 0x7262798884838f)) (q (w 0x4ac2fb81e303d2 0xcf41cb81c7074a 0x21920edc1a306ea 0x2a541b941f184c6) (w 0x1f446f84a5065a 0x7e426181f083f3 0xe941bc812b03b6 0x1b5c19981c7134e))) (q (q (w 0xcf41cb819b06ea 0x21920e3c1a30bee 0x5ac6bf836f02f2 0x92c261807701a2) (w 0x1b5c0f1833301fe 0x7cc44240d1867a 0xcf41a541db9022 0x76c09580ef0dae)) (q (w 0x17dc1cb842d01a2 0x7fc0f4880c81a3 0xdd40e380d103b7 0xa0a068c1a3072e) (w 0x1b5c28a853116a6 0x4ac0e441c7867a 0x7a440681c7026a 0xcf41cb81e303fe)))) (q (q (q (w 0x22120e4c0d10346 0x71c09a812b01f2 0x3e619e839710a6 0x544b186150ea9) (w 0x20620e3c12b026a 0x5d40e384f3016e 0x7cc1ba833d146e 0x78c06881c901f2)) (q (w 0x1ee467941f18346 0x1c44d387d506f2 0x237c534808901e2 0x4ac0f88869103a) (w 0xdd436b8333026a 0x3e40f9833d072e 0x66c0d180d10392 0x11c43140f183c6))) (q (q (w 0x3c428a85310506 0x68c19e80d10392 0x25aa068c6d703c6 0x62467c808d0212) (w 0x222c2128ae90a96 0x1c9443488b9103a 0x82410281e30666 0x3c606881fb03de)) (q (w 0xa0c05280750181 0x352404481411a0a 0x41426281ac8183 0x107c1c2804481f3) (w 0xccc060896b01f2 0x1166a481051172 0x11419b81790621 0x20744458d49084a))))))) (q (q (q (q (q (q (w 0x3c439286d710d2 0x81410481ef03f6 0x221a022c1e301a2 0xff430e40c18332) (w 0x7ec0f4882c81a3 0x3c4144882a81e3 0x222c0f7884281e3 0x4e40a280f99596)) (q (w 0x3842828cf88213 0x77437881cb00c2 0x25ac04081af0eb6 0x22e46a48089020a) (w 0x78c1028209103a 0x11439280f9084a 0x82c0c3880880c3 0xdd441e853705de))) (q (q (w 0x109408a813b00c2 0xccc1ad80f9037e 0x1c94022870b03c6 0x10740c94061832a) (w 0x2e9c02b81b30eb6 0x3ec0b1840704b2 0x108c100838507da 0xbec095851f14d2)) (q (w 0xccc0308397067a 0x11406b860303c6 0x214a02bc7250212 0x21a2030c20303ee) (w 0xe5c03082ef03d2 0x1c94385835b02a2 0x376c421408180ae 0x15c04081099bc6)))) (q (q (q (w 0x1c9408440578e4a 0x35d42c8883e8103 0x82c40481890c4a 0x152c0ca88430a6e) (w 0x25aa0b1c0f903c6 0xc1c46f810500f2 0x20740c4808b19f2 0xe140b182050412)) (q (w 0x2ba42a5823d083e 0x3e421281151b92 0x78c19980810e4a 0x5ba03cc04500ae) (w 0x2212040c33d14d2 0x3fc077801503d2 0xb6c040834b022b 0x15c03c8397067a))) (q (q (w 0x10b419986d7008a 0x1c4406404583c6 0x15e429888503fe 0x7cc00a80711015) (w 0x5d4095805703d2 0x560f1816f19aa 0x5cc03281db10c9 0x5408181151b16)) (q (w 0x352a00ac33d03c6 0x359a02bc33d03c6 0xcf400a805708f2 0x29a419e8d66802b) (w 0xe746474057802a 0x221a032c3330936 0x5ba03cc81903e6 0x29a419e808183c6))))) (q (q (q (q (w 0x2dc03c4115802a 0xcf408a81c700e2 0x540ca815106ea 0x29a40f1817500ae) (w 0x221200ac33d002a 0xeca02bc8df03ee 0x15c27980799ae6 0x78c09881350256)) (q (w 0x21a202bc015067a 0x3ec031881d03fe 0x1c401280db0a2a 0xcf40f180ff02d6) (w 0x15c00a815106ea 0x19421488de80c7 0xcf4534816b053e 0x14ca032c15106ea))) (q (q (w 0x1fc0b540718da2 0x7fc40e833d00ff 0x15c031806510d2 0x18e00a842d03c6) (w 0x222c031810312d5 0x80c51b4063802a 0xcf402b80630102 0x21a4534807e80c7)) (q (w 0x6fc0f481f700f2 0xcf400a805700c6 0x66441f401583c6 0x6fc07c80fd1082) (w 0x221a02bc1ef002a 0x15c35f889303ce 0x313c0a08cc680af 0x2d2429480db0842)))) (q (q (q (w 0x162c0fa85e907da 0x18e35681950666 0x15c031835716c1 0x1e60a0861c80cb) (w 0x392203fc0fd1081 0x75c00781a50a06 0x10e41b880470436 0x20605086ad0d52)) (q (w 0x13ec4c882490481 0xddc647841b050a 0x3410288190102 0x19403c861d00fe) (w 0x1ab436e843900c6 0x65400a81e30d52 0x2dcc724406380ae 0x22c18388ad0282))) (q (q (w 0x19619982b1050a 0x2241c482110365 0x20464683848103 0x4ec30e88ad0112) (w 0x19464782b70282 0x3922032c1951162 0x143403240b7808e 0x18c02b81e31032)) (q (w 0x19600a807f040a 0xaa41b381410689 0x1942c581f50bd2 0x18c02b81950666) (w 0xac45a5854280cb 0xf7470a82b7191e 0x18c03281450b7e 0x207202bc33300ae)))))) (q (q (q (q (q (w 0x210a031c8090412 0x2f1a032c2050416 0x36e199883d064e 0x22c06d820912d5) (w 0xeac64783ed0562 0x5141ee8e15056e 0x3e40f183330dba 0x5402b806500c6)) (q (w 0x1fc104812081b7 0x15e02b801501b6 0x237c1ae89911735 0x41407983850116) (w 0xdf41d58c8f0836 0x264c368822500e2 0xd7206dc3331172 0x22c0338b9b17c6))) (q (q (w 0x41429b8385087a 0x1c41be83ab191e 0xdd442686d1044a 0x78c19980db0412) (w 0x3e402b8195008a 0x19e00a806500c6 0xe140128ceb06f1 0xaec1548089191e)) (q (w 0x20f43688025873a 0xccc1ba884d0a6e 0x41401240db832a 0x22e44c98d490da2) (w 0x50409d80db0412 0x3e4032806300ce 0x15c00a81e30666 0x2942848020804b)))) (q (q (q (w 0x8439a8d6c8043 0xf8c061406385e2 0x3d408283b70112 0x1b4421c8d6d1b26) (w 0x18c1bc8e4d0d52 0x18e1998421014a 0xe143e481050101 0x4ec0a0833307da)) (q (w 0x19439a88cc80cb 0x7bc426406380c6 0x18c39a80659122 0x5402b81e3004a) (w 0x5439a884c80c7 0x2092033c02500ae 0x18c03382050e6a 0x2062031c02500ae))) (q (q (w 0x814412807103ea 0x2060318057008a 0x213403881f50ab1 0x15c00a80450102) (w 0x1cd4012407180c6 0x36540468e488103 0x1cc647873b0936 0x22628688cd0142)) (q (w 0x10e4646808d12b1 0x3d435486ad0506 0xadc29a83770436 0x1fea061c0890a1a) (w 0x323c1c282b10aaa 0x233404480c30842 0x19c0f780811122 0x15c012806300e2))))) (q (q (q (q (w 0x7ec426402583c6 0x26441ac405790e2 0x170465a808f018e 0x50400583b903b2) (w 0x28420d800d191e 0x13ec1668dd480c7 0x128404b804706fa 0x504001833300c6)) (q (w 0x18e050800d191e 0x18c16782d9018d 0x7ec00f80a10a1a 0x34647810903c6) (w 0x7e00a802501e2 0x1fc3748b9d0739 0x323c0848333003e 0x5401280f1001a))) (q (q (w 0x7c39a8056803f 0x7e00a80250212 0x16e44328a2d1969 0x1fc0ef81fb0b82) (w 0x1ab436e8057009a 0x7c15b822506ee 0x42407881e30282 0x219200fc015004a)) (q (w 0xada026c867003a 0x21cc02686dd028a 0x5401280f10d7e 0x1ba4432406383f6) (w 0x1341fe839e80cf 0x7ec031806710ca 0x424078842d0666 0x7e00f8015004a)))) (q (q (q (w 0x18e03f86e9107d 0x9408480f1003e 0x1cd4084401f802a 0x54012801f00ae) (w 0xb4435f8056803f 0x132012c015003e 0x7ec012887300ce 0x7c16880570212)) (q (w 0x42402b8063002a 0x9600f82d1002a 0x5400f82d1020d 0x2ec080883e809b) (w 0xb4400a884d009a 0xa1404f404d803e 0x1fea02bc1650e76 0x32341c2809f016e))) (q (q (w 0x2eb402b8d95011a 0x143419983810436 0x73c5d681b880af 0x22c193807318ce) (w 0x14342108c8f070a 0x23464682c480c7 0x15c6ca807302be 0x1fec6b681650142)) (q (w 0x15e031850d013e 0x29443c808d1b29 0x19e286838503ca 0x29c6b686b301c1) (w 0x16345d68d950436 0x3cc0db40718a1a 0x1c402b807382fe 0x15e412806300ce)))))))) (q (q (q (q (q (q (q (w 0x187403c80a103ad 0x18e0ca81b703ea 0x7d430e81a505c9 0x86c0074067832a) (w 0x14a445640718282 0x23403884450892 0x6041108067037a 0x27c28680630306)) (q (w 0x19c0dc406380e6 0x323c0458327037a 0x1af2031c50d00c6 0x75c009844906da) (w 0x2340078e01029a 0x842e085b9034e 0xc6c0f280a510f2 0xccc1428385191e))) (q (q (w 0x162c5b040218a1a 0x15c397802100c6 0xb44012804d040a 0x8602281e3003e) (w 0xf5a022c5c10085 0x6d4048802b0f52 0x162c0a080ad1022 0x12fa015cb4903ea)) (q (w 0xf5c1c081b50d5a 0x10c2dc80b103a2 0x162c19989c50056 0x10841c2402b83ea) (w 0xf5a021c1b703ae 0x78c0218183087e 0x81401281f50b16 0x227c4084043809a)))) (q (q (q (w 0x11401580430282 0x78c01088191692 0x860268205004a 0x10fc33d85b9095d) (w 0x74a015c8b103ea 0x22c42c5802b0b82 0x1c00688110a1a 0x940f180210022)) (q (w 0x264a010c04d040a 0x8400f82d10d82 0x84091804d0412 0x192010c04d0412) (w 0x7c16880210d7e 0x3044444025802a 0x7bc01288930c46 0x3e40788065009a))) (q (q (w 0x5400f82d10042 0x7e2c98584802b 0x1fea010c6c50f89 0x1ca446840258cd6) (w 0x111402d88cd0042 0x92010c8ad08a2 0x15fa012c7e10e52 0x1cc43f0402b9432)) (q (w 0x842258a188087 0x841cc87e11c26 0x2562022c0250892 0x127c3f0801d0e52) (w 0x13601284a50956 0x15e29185930219 0x4445128b270a85 0x154c370827b0fe2))))) (q (q (q (q (w 0x16842738c8880b7 0x17fc3da848b00b2 0x16c31386291152 0xac04985c70f8a) (w 0x1ff429180e30ae2 0x12ac25284470896 0x1fec2a98209093e 0x1124022883d0e52)) (q (w 0x1f446b088df004a 0x1f8401080cb0086 0x1ff2015c04d0fea 0x1343fa802b00ae) (w 0x11243f08021008a 0x127c2558d29004a 0x24a012c025094a 0x1bcc074402b8caa))) (q (q (w 0x11627a82748087 0x128a026c333081d 0x100406e4057879e 0x18e316838e80b7) (w 0x24a032c6530125 0x91c04940678642 0x1ce324809280e3 0x24a03cc63d0125)) (q (w 0xc7c049407f8726 0x22619680928103 0x24a045c3150125 0x20c049407d80fa) (w 0x1de03b80928107 0x24a037c06f0125 0xcdc049408d8496 0x2461368092811f)))) (q (q (q (w 0x24a04bc26f0125 0x1ec049409f84ee 0x28614b809280f7 0x24a052c2a30125) (w 0xc9404940ad84e6 0x5e00b80928163 0x24a05bc2a70125 0xa1c1404093855a)) (q (w 0x30e143827e8183 0x96a063c2870505 0xa1c1d740cb850e 0x376104856081b7) (w 0x1242070c0231159 0x13c49740e98106 0x290c3fb404f926a 0x237c3e887e702da))) (q (q (w 0x1fd439a87370e42 0x1fec03280a11752 0x3c635f80248143 0x3ce199833d0be9) (w 0x8439a86e31159 0x127c22480250dee 0x3c43fd83750956 0x1b1c012402182a2)) (q (w 0x1c840b687e681eb 0x8441e87370fa2 0x3fe39a88de81f3 0x31c05040f981f2) (w 0x5341bc82bd06ba 0x12ac35e87170dea 0x1cdc390823f0892 0x1fdc19986d105a2)))))) (q (q (q (q (q (w 0x1bdc22588ad01f2 0x14010883d004a 0x2ea2012c0f50ff6 0x1fd407a8065002e) (w 0x3fa050c7fb004a 0x9405080e10afe 0x3d4010883d0ff6 0x25da012c0f10043)) (q (w 0x24a050cbbf0046 0x2b401240e18106 0x19c04582c481e3 0x20c015849281eb) (w 0x25ac01187da81f3 0x65c1d888de81ff 0xcec2b387e48203 0x151446f8cef125a))) (q (q (w 0x114c22683e70ab6 0x143c63586dd1172 0x41e3a98d24820b 0x41c65985830309) (w 0x4a40124109971a 0x234176410d825e 0x5bc03e8230822b 0x414080407d82e2)) (q (w 0x41607f89928203 0x48639486c51329 0x48e0b3869d0bf5 0x4a65a588c50041) (w 0x8c090c1211315 0x194373412f92d6 0x41609781048263 0x143c63580230201)))) (q (q (q (w 0x4be03f81308203 0x31a0a6c33d0a65 0x4fc44c837b05ea 0x1b44097415f8676) (w 0x59c6e1809a825f 0x19e033816682c7 0x8609a812b0041 0x2da070c02b01c1)) (q (w 0x13209ac37905e6 0x13616f83650122 0x11c162807102cd 0x8c4d04047812e) (w 0x5a4300416592ee 0x11c05b416b80e6 0x3c0048024808f 0x1c41ac40098026))) (q (q (w 0x4ac077834a801f 0x2b40a380b28027 0xd4c00740b3811e 0x1dc012400f811e) (w 0xd24045804702ce 0x6340398a6901f6 0x14a05bc1690162 0x29c00440fb8162)) (q (w 0x19e0388066814f 0x992038c08b02cd 0x1c745b0412b8406 0x26c02a8162828f) (w 0x3a422a80ec80ab 0x27c23880790106 0x78441c40798e82 0xcd457f409f908e))))) (q (q (q (q (w 0x24d4013884481d3 0x1c14024836a81db 0x22024c0b50206 0x3401241738b02) (w 0x1f92003c011000e 0x41c0848a5b14ea 0x3192006c007171a 0x3426a822f0fae)) (q (w 0x15044968a5b09ee 0x1b5401181970f7a 0x1b0c003871d0a1e 0x12c0a387b5028e) (w 0x40c608400d828e 0x20c30f40118a1e 0x7ac44041098056 0x920bcc06110be))) (q (q (w 0x7d40c58a5b0b3e 0x113460885230762 0x1b5436181971a62 0x242de81470a1e) (w 0x1c00685c90b86 0x14ec05380c8801b 0x8c70240a7841e 0xce41bd40c992ea)) (q (w 0x5fe0038c8f058a 0x3020c0c5c50011 0x1ca40b2418385e2 0x57a0b2c6c70d92) (w 0x2e36780050016 0x57e2c885830011 0x31ac64d81070049 0x41e28786dd1692)))) (q (q (q (w 0xb120c2c3f30011 0x1c1d04187800e 0x62e00383ec8313 0x2fc20c9c0070fc9) (w 0x1c5854199800e 0x68e00384f68337 0x323a0d2c0070a39 0x1c5a541a7800e)) (q (w 0x6be0038220835b 0x296a0d9c00709fd 0x1c05b41b5800e 0x4a60038128816f) (w 0x11a07ac00701e9 0x1c0264047800e 0x1e0038134809b 0x267a09ac7a30efd))) (q (q (w 0x11ac07c41b797fa 0x1fc0f641b989e2 0x6f6266891680ff 0x3220dfc4091101) (w 0x11bc6d140c982ca 0xb60158109005a 0x1fa0b2c0991081 0x13a42ed407f8da2)) (q (w 0x1ec0378024838f 0x7260de883e80f7 0x3220e5c54f0209 0x51c4bc40c98d86) (w 0x746161893e839f 0x1020b9c58f02e5 0x1fcc3b28155006e 0x344be40378dc2))))))) (q (q (q (q (q (q (w 0x69c3e3400d9346 0x240c9846282ab 0x74e0e68c330d6e 0x920ebc5cb0301) (w 0x64c2e58569027a 0x149c2c0817308a6 0x61209ec50f14be 0x20620c2c1330322)) (q (w 0x64648b892f0932 0xdec37682790855 0x7665e8870906fa 0x137c0d4856b08bd) (w 0x9c40cc83a30fd6 0x11c436c8003026e 0x4f6698813c8007 0x920cccc310881))) (q (q (w 0x1b6417584770a2e 0x4e609c814c8353 0x53606483511ac9 0x3a60c380c901d1) (w 0xb820edc5530829 0x7d41a883db0d76 0x27bc0a641dd8192 0x2c094414d8b26)) (q (w 0x3240fa814c8017 0x32407d88408253 0xf5410183f881f7 0x8bc07b82a8829b) (w 0x57442041df8192 0x40c09c415d8192 0x13a09cc0c90dba 0x324013c5f1004e)))) (q (q (q (w 0x3240258100809f 0x1b4436f800a8097 0x2e06482d10666 0x32401180b1107d) (w 0x94077883e8203 0xd34017808b008e 0x5ac1e283cb0312 0x5a40118667039a)) (q (w 0x8c2023c0c900e6 0x328407a8b530086 0x59c04d81630012 0x1e40418c3300aa) (w 0x2dc03981690372 0x1dc0b140438192 0x166c0214055804a 0x175c2168023016e))) (q (q (w 0x11c011883f0192 0x25d2021c0fb0202 0xc0124047828e 0x102c44d85a7030a) (w 0x32432385ed0db2 0x150c09988868007 0x118456b85a10b5e 0x1004316826709ba)) (q (w 0xc011897912de 0x25d401189170bae 0x8c02380430046 0x8c41f802312d2) (w 0x8c027883e8007 0x11e011892e8087 0x20fc0648003004d 0x1c40c440038046))))) (q (q (q (q (w 0x73402a83c500d6 0x5a40c680730c0a 0x8c0808b610192 0x10bc232887c804f) (w 0x13e200854d0dc2 0x34fc43283c31bb9 0x36dc3cf8d290406 0x98414588071a6e)) (q (w 0x21f42058ad71466 0x16a4323804f0c5a 0x1afc4bb86670802 0x25e401189170046) (w 0xc0118147004e 0x8c4ba800301fa 0x181c30440038086 0x21943cb89df06be))) (q (q (w 0xf0c1a881c10862 0x1afc4bb84010412 0x9e064814712f2 0x33d42d08c0313c9) (w 0xb8438480e30ae2 0x1ac435c86b7004e 0x18140e6896f0d56 0x1afc20089771406)) (q (w 0x51c2f8896912f2 0x1cc0b482090046 0x245c01181d50192 0x25e2013c0030046) (w 0x10e48b814703b6 0x142c0d780690355 0x28ac0cd88190152 0xa7407180d104a6)))) (q (q (q (w 0x1c245e886ed0c22 0x324011819506a2 0xfac0758008809f 0x1ccc3a0856b0816) (w 0x219402e862d12de 0x25dc2008971009e 0x221c2f886bf1406 0x8c0a389790812)) (q (w 0x2e5c0c8404f8192 0x19dc3f984610f3e 0x18b403186e109ba 0x1024443873312de) (w 0x13c2b88cf50b42 0x9c21680db12d2 0x10040ea82090086 0x544011814712f2))) (q (q (w 0x3a400440558006 0x44c2b5840b0d06 0x18b44b785ed0db2 0x15400f886500ba) (w 0x25c435f8977009e 0x51c0ea896912f2 0x8c021802701b6 0x3240018151085a)) (q (w 0x2d82001c023122e 0x7e011892f0e62 0x2bc01240038006 0x8c0018974804f) (w 0xc01185d28007 0x5a404181228087 0x28dc0cc404f8192 0x99c122814d1826)))))) (q (q (q (q (q (w 0x34bc4038793009e 0x333c02989790d56 0x20fc55d80d30e42 0x8c13a8ac10392) (w 0x13e064864b0dbe 0x9451885690301 0x14e064812d0b4e 0x13e021804f0005)) (q (w 0x1c846cd814312f1 0x1560648023002e 0x1adc60c80d1004d 0xfe402983c30d72) (w 0x219444386cf07ba 0x5b40a68c7f12d2 0x15413382090c8a 0x32436f802304ea))) (q (q (w 0x1cdc011892f098e 0xc0278023122e 0x1d401240038086 0x324154402780d2) (w 0x13e06482e08087 0x7d2029c0c905fd 0x32407740558192 0x18e06480f680bb)) (q (w 0xcca034c0c90215 0x324129406b8192 0x1d6064835080e3 0xd5203bc0c906a5) (w 0x32452340798192 0x2be06483588153 0x89205bc0c91575 0x3241b340d18192)))) (q (q (q (w 0x36e0648ab681a7 0x622074c0c90739 0x3241d540eb8192 0x3d606483e881df) (w 0x15fa000c0c90001 0x3240c540f78192 0x406064841881f7 0x109a085c0c902f9)) (q (w 0x32421e41138192 0x4b606484568247 0x11d2099c0c908b5 0x32424141438192) (w 0x5460648486828f 0x2d20b3c0c9032d 0x32427740b58192 0x5f606481a282d7))) (q (q (w 0x14620c0c0c909f5 0x3240d241858192 0x62e064851e8313 0x16920c6c0c90a71) (w 0x3240ab41918192 0x65e06487f882af 0xd2a0ccc0c90c2d 0x324092419b8192)) (q (w 0x35e06480d6824b 0x2720d1c0c905d9 0x32405d409d8192 0x696064827c8177) (w 0x79a0d5c0c90c41 0x32419e41c18192 0x75606482d08393 0x40a0f0c0c90525))))) (q (q (q (q (w 0x3241a441038192 0x5e064801683c7 0x2c20b4c0c902d1 0x32404040b18192) (w 0x236064808c8103 0x23a00ac0c90029 0x3240e1408f8192 0x52606481488387)) (q (w 0x4a079c0c901e5 0x32400740138192 0x19e0648066801f 0x132059c0c90165) (w 0x32408a404d8192 0x3b606480ec822b 0x42024c0c90091 0x1740b740118192))) (q (q (w 0xd84080810d004a 0xe00180c480bb 0x316011872f12ed 0x8c06f40c98006) (w 0x32400187350203 0x32615289ba8007 0x1a0b7c1cf12e9 0x73407586ab0122)) (q (w 0x1ac011897700e6 0xc0a4808f02d2 0x1afc03f8974800f 0x1e00380030046) (w 0x5fc0ec81530745 0x6b407580af00e2 0x182c00981c3004a 0x1ac0c281c90316)))) (q (q (q (w 0xc36e852d085a 0x33408740138046 0x74c093802f1bba 0xdc02f86470fba) (w 0x13c0718041183a 0x250c296806b06b6 0x35c4b780070c5a 0x8c443883f0006)) (q (w 0x19e41b182ca805f 0x1a9c33b803d0c26 0xc3440c850b0c8e 0x554130828f0606) (w 0x1ac12180711536 0x18b41ad852d02f6 0x35c011896f000e 0x191c17340378006))) (q (q (w 0x55417882f91032 0xf0c03b80eb099e 0x27dc4438037005e 0x6c3cf8779150e) (w 0xf9437087f30fd2 0x1ac4b58013107e 0xd6c296817b002a 0x18b438e89791286)) (q (w 0x35c011896f000e 0x17c4501872f0006 0x25d2009c02312ee 0x8c4bb80130e52) (w 0x366a009c02301be 0x4e001801303aa 0x69c06381231739 0x6c370402f81de))))))))) (q (q (q (q (q (q (q (w 0x25c40b7862d1386 0x8c4bb804512ea 0xc383800701ae 0xa200dc013020a) (w 0x6c00180230d7e 0x31400180230ab2 0x72402b80848037 0x1ac011883f02de)) (q (w 0xd6c009815d002a 0x156200dc01b0006 0x6e00d80030046 0x8c4b48b9312e9) (w 0x8c0b7801b0026 0x1d943dd803e806f 0x33d440388030aea 0x1cd45d2896b0396))) (q (q (w 0x25bc4b485b50ba6 0x5406b802312e2 0xc01b801b0026 0x8c263401b880a) (w 0x6e01b801b007b 0x3441be802f01a5 0x1c06b806b0046 0xbe00181d50da2)) (q (w 0x270a01bc01302b5 0x67201fc0230e5e 0x27dc2d484b30256 0x289418281bb0ece) (w 0x1fcc3f487f10f3e 0x62c432803f0dc2 0x25c401b8013002a 0x35c4b780070c5a)))) (q (q (q (w 0x5bc5b080030046 0xc0118029107e 0x11ec14a40298e0e 0x1a9c1218303035e) (w 0x1ac437686770d12 0x1c01187090e1a 0x474432403f8c8e 0x139c01f83c300ea)) (q (w 0x16a444b8a0f0ae2 0x1de400a894312e2 0x28943f489f70fe6 0x4c23e86e10fe2) (w 0x35c011896f0c5a 0x280c3b380070006 0x25d40b785f112ee 0x40401480370046))) (q (q (w 0x50c1c18a92800f 0x25ac0e580250b52 0x1cd408881410276 0xf4443802f0ba6) (w 0xd6c0118559037a 0xdc00d801500d6 0xe001800703aa 0x1e0118975003e)) (q (w 0x1c39b8003008d 0x60c15a80a28007 0x1b450982310182 0x32c0d240078aca) (w 0x4cc0c782b9076a 0x1a009c003016a 0x9409b87c109c2 0x40c0b384f10026))))) (q (q (q (q (w 0x16040b980078022 0x7144264011816a 0x2d40dc81728027 0x4d42ab40118022) (w 0x1e7c18286bf135e 0x1c441e983c9100e 0x7dc5da85af1956 0x1b14446401b8e16)) (q (w 0x6e00d801f8006 0x8e49a86c11279 0x6c11440298006 0x2ec00dc029003e) (w 0x15c40588593003f 0x59c0d44029816a 0x1604058850f000e 0xa400f80b502e6))) (q (q (w 0x4c05a80b10ae2 0x6e40af40078006 0x11a402b401f816a 0xa66558167036a) (w 0xa444686c11121 0x6842ae81330006 0x40c287817918ca 0x6c00f4029816a)) (q (w 0x8a00dc0b50ae2 0xc05d801b0052 0x4436c80488037 0x4c287801b0ada) (w 0x22003c003000e 0x5840b240119a66 0x1e00188ab000e 0x25b4009c6c112e9)))) (q (q (q (w 0x1e00180070037 0x7e4498409124d 0xc011c6bf18b5 0xc2048e248053) (w 0x1402017c0031c9e 0x292c2498c7b0dd6 0xac0b38157036a 0x2940d28a4a806f)) (q (w 0x38a4278846b0926 0xf0c0b3802b006e 0x45c5b6879702ee 0x7c01789251122) (w 0x6fc488403d8052 0x292c72d8e28807f 0x59c0158037036a 0x1e5c0bb83c30332))) (q (q (w 0x45c0148b6d003e 0xf401789251122 0x2222017c00301ee 0x221a01bc9190812) (w 0xdc01789170812 0xc4558007007e 0x59c5188024800f 0xde0018bbe805f)) (q (w 0xca01ec6bf0175 0x43404a808d08a6 0x5c4033820d0426 0x20c015810900ba) (w 0x75c01740338206 0xbe09e8d3100c6 0xbc5fe4037806e 0x1c01b8003133e)))))) (q (q (q (q (q (w 0xc0a580030036 0x4fc26c8d08800f 0x31ac09280250a4a 0x143c38586dd02ce) (w 0x6640858024805f 0xf0c6558e4e807f 0x3dc04780b3007e 0xc00a806b005e)) (q (w 0x319200ac0031766 0x6cc0838c1902fa 0x51436e83f319de 0xc00a8bb30a1e) (w 0x1a40468042802b 0x94031819a805f 0x23c059802f162a 0x25d409c884d01ee))) (q (q (w 0x1c03586dd002a 0xfa00ac0030e16 0xddc04880ad01d6 0x23c035800f034e) (w 0xc00a814a8083 0x18c09f819a802b 0x23c059802f004a 0x25ea021c6dd00d6)) (q (w 0x1c00a896b0096 0x10c07b8838802b 0x24bc49989310272 0xc3858007002a) (w 0x56058807c800f 0x177c21a80b902b1 0x2db456f87970eba 0x14a021c2090802)))) (q (q (q (w 0x13401f4045811a 0x20403586dd0166 0x11e36080ec807f 0x7a024c003085a) (w 0x11200fc03f0e62 0x7a012c02500d2 0x7e0038049006e 0x1c00f873112ed)) (q (w 0x664012401f8d7e 0xc00f87da804b 0x10b407b8046803f 0x3fc00f8003000e) (w 0x6da00fc00318b2 0x1c398801f0006 0x19400b8ba8800f 0x1b14127401f800e))) (q (q (w 0x7c003800312fa 0x28cc56a809e803f 0x3dc41c80db105a 0x1f3c001800503c2) (w 0x44c0c988c10b42 0x30441e08195003e 0x57c4f4811100aa 0x1c367850f0356)) (q (w 0x20ac0a68836806f 0x3dc41c80bb108e 0x1f3c001800503c2 0x1c00f81670016) (w 0x1c39b80370e52 0x7c07b80b68017 0x2fc00180070016 0x1a005c0070d9e))))) (q (q (q (q (w 0x2e001800b0242 0x1b7c04c80f71081 0x2c00f897b000e 0x9ac01e40078006) (w 0x2132005c003133e 0xb200fc0b101fa 0x55c288814f18f6 0x40c296801500f2)) (q (w 0x9404480a2805b 0x5d427887050462 0x4240b9858100ce 0xd6c016802b0106) (w 0x7400f81c10206 0x1c00f8033000e 0x2ec009801d109a 0x2c36280070016))) (q (q (w 0x76c0e8400b800e 0x132c3c340138a5a 0x177c18784b10b62 0xb241748adf0e96) (w 0x1004104805b0086 0x26bc49e8c771732 0x47c1ad80870b52 0x7c35f8012803f)) (q (w 0x2e003800b0396 0xc009c6c104d5 0x10400a401f8176 0x24940c581150042) (w 0x7c42689750152 0x5600580070176 0x24404580b101c1 0xddc0a880f0803f)))) (q (q (q (w 0x61c07d818d076a 0x3cc0748021003e 0x1ac0588103022a 0x1afc492884d12ea) (w 0x28200ac00b002a 0x24a009c0030026 0x94384806f0d3a 0x9200fc02b01d6)) (q (w 0x24c353806f0e06 0xac00f808b05fa 0x3c0c4897506ee 0x3ac0124021811e) (w 0x960478091015a 0x104c27385710041 0x104448811910ae 0x9449e82090396))) (q (q (w 0x7a010c00712ea 0x1ea00fc1870dda 0x7c045809302ae 0x1f2c2ed85710056) (w 0x72c2d480210ae6 0xbc007893d0412 0x25d4012808f00d6 0x4c4dd8925000e)) (q (w 0x2e00380150016 0xc0058c5b0d7e 0x3e39480ba8017 0x348c4d540138016) (w 0x4c00ac729127e 0x4e0058005000e 0x4c394812f124d 0x13c401a40138016))))))) (q (q (q (q (q (q (w 0x3a4045815f08ce 0xc02a80fb0356 0x15e40cb882a803f 0x3e43e68dba8043) (w 0xc0818079028e 0xc3628844804b 0x940308c508057 0x2014512802b0066)) (q (w 0x1c2d4852d1466 0x1abc00f8021000a 0x5c37386ad0dee 0x2c001859500ca) (w 0x5b42ca401f8026 0x4c003801f0006 0x8600185e4803f 0x183200fc013003e))) (q (q (w 0x1832012c003025e 0x94005402b8006 0x347a005c01f0026 0xad406540138b52) (w 0x368c38280c3009e 0x34dc23684f1003f 0x1abc29280f502e6 0x32a012c0030d5a)) (q (w 0x2f409481dd0cde 0x1134008402d8006 0x1e429586b70a22 0x1ae4606801e8023) (w 0x34dc2368d3309e2 0xc012801102e6 0x2a400989a90c76 0x461ad8007003a)))) (q (q (q (w 0x68c01881c90259 0x7240d180e90196 0x2a4008892500d6 0x2ec00e893d109a) (w 0x4600180070016 0x12c40e386630f59 0xc46340138412 0xf4408e899c803f)) (q (w 0x9610485a90612 0xbe20183fb0efd 0x4a018c3c70959 0x27dc3af8a250646) (w 0x1e5c3cd879d0626 0x394018877f060a 0xbc01282090b52 0x25742d480dd004a))) (q (q (w 0xb44384013935e 0x72c00f801d0026 0x7449f4013800e 0x1c0088013127a) (w 0xa4001801b0016 0x52007c00f0023 0x194404e8631000a 0x3e0088007001e)) (q (w 0x4e0f081910dcd 0x32a00ac331108d 0x4c35682d301ea 0x40c0f086e702d6) (w 0x6e32880138006 0x28cc4038793002a 0x4c41b4015800a 0x16a400a8651013a))))) (q (q (q (q (w 0x2e008800b000e 0x272009c16d0055 0x1c00980158ca2 0x1e00780110016) (w 0x3c00380030b29 0x1c01085d2800f 0x1cc400f40078022 0x1cdc0018023000e)) (q (w 0x2682003c105000e 0x1afc00180070e5e 0x267c39a80068017 0x1b04005c0030016) (w 0x175c39780c8801f 0x2c3628007001e 0xc160800c800f 0x2e001899f000e))) (q (q (w 0x31bc4de400d8d82 0x67a006c007001a 0x1f7c7298da70f2e 0x2007c3ff0a9e) (w 0x369c3ae80cf0032 0x47c2d5800f1ca6 0x32000c54f0412 0x2eaa005c00b0d8a)) (q (w 0x1c72c400d95da 0x1c745fe400f8006 0xe400680d48023 0x394c3ae80d90076) (w 0x62a785ab0002 0x26c0c0809701d5 0x194098807b02c6 0x26fc00b81df000a)))) (q (q (q (w 0x14436280070016 0xc00389791346 0x2aa006c00b0e42 0x4bc0054013800e) (w 0x6c3f1400b801a 0xc4d1885112f2 0x2ea006c00b000e 0x5ba00bc00d0e3a)) (q (w 0x5a00cc0070e42 0x3600687210052 0x69200bc01912f1 0x9c63381570362) (w 0xf0455580a70012 0x78c0d7820f0a16 0x46c414401980aa 0x13c4249801900b2))) (q (q (w 0x40048461112a 0x18ac1338a150412 0x26b44a083c11556 0x26f400287370ca2) (w 0x268c4b28055001e 0x3dc08f80e700a2 0xc003800b001a 0x2c186889c8003)) (q (w 0x1646e581588013 0x24414850b0926 0x18ac1338a1508c2 0x1cdc32889ad1282) (w 0x7f400789bd000a 0x3dc08f800110ea 0x1c07389a3001a 0x26f2000c0030016)))))) (q (q (w 0x4494800f002a 0x4c4de4001800e 0x60038001001e 0x2c00683f701ed) (w 0x1600187db0006 0x43908011133d 0x2001c0050006 0x1c00b80030e4a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h28 h36 h42 h56 h58 h59 h64 h100 h108 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z792,Z1560,(R Z2593 u122 122)⟩,⟨⟨(R u100 Z186 100),Z3966,(R u100 Z186 100),(R u100 Z186 100)⟩,Z984,(R u100 Z1845 100),(R u120 Z2838 120)⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,Z1180,(R u120 Z2051 120),(R u128 Z3198 128)⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,Z1393,Z2361,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,Z816,Z1596,Z2643⟩,⟨⟨Z331,Z3986,Z331,Z331⟩,Z1027,(R u101 Z1891 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,(R u120 Z1221 120),Z2161,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z695,Z4146,Z695,Z695⟩,Z1436,Z2382,Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z875 65) 85),Z1659,Z2682⟩,⟨⟨Z400,Z4004,Z400,Z400⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z555,Z4078,Z555,Z555⟩,Z1288,(R Z2217 u108 108),Z3322⟩,⟨Z747,Z1496,Z2417,Z3724⟩⟩,⟨⟨⟨Z158,Z3947,Z158,Z158⟩,Z936,Z1765,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z455,(R Z4023 u42 42),Z455,Z455⟩,Z1129,(R u101 Z1999 101),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z596,Z4099,Z596,Z596⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2310 101),Z3436⟩,⟨Z776,Z1537,(R Z2461 u64 64),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,Z796,Z1569,Z2613⟩,⟨⟨Z284,Z3971,Z284,Z284⟩,Z995,(R u100 Z1860 100),Z2850⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,Z1193,(R u100 Z2055 100),(R Z3209 u122 122)⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,Z1424,Z2367,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,Z1601,Z2649⟩,⟨⟨Z343,Z3990,Z343,Z343⟩,Z1038,(R u101 Z1896 101),(R u121 Z2935 121)⟩,⟨⟨Z539,Z4064,Z539,Z539⟩,Z1225,(R Z2168 u122 122),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z707,Z4151,Z707,Z707⟩,Z1440,Z2388,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,(R u101 (R u65 Z1703 65) 101),(R u120 Z2686 120)⟩,⟨⟨Z404,Z4008,Z404,Z404⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z559,Z4084,Z559,Z559⟩,Z1319,(R Z2221 u108 108),Z3328⟩,⟨Z757,Z1504,Z2425,Z3756⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3952,(R u100 Z174 100),(R u100 Z174 100)⟩,Z946,(R Z1788 u36 36),(R u120 Z2791 120)⟩,⟨⟨Z471,Z4027,Z471,Z471⟩,(R u21 Z1133 21),Z2020,(R u121 Z3132 121)⟩,⟨⟨Z605,(R Z4114 u42 42),Z605,Z605⟩,Z1372,(R u101 Z2317 101),Z3458⟩,⟨Z780,Z1543,(R u128 Z2477 128),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z807,Z1582,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z291,Z3978,Z291,Z291⟩,(R Z1013 u28 28),(R (R u100 Z1868 100) u108 108),(R u120 Z2888 120)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,Z1213,(R u121 Z2096 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1428,Z2373,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3921,(R u65 Z71 65),(R u65 Z71 65)⟩,Z827,(R (R Z1629 u28 28) u64 64),(R u120 Z2674 120)⟩,⟨⟨(R Z350 u69 69),(R Z3996 u42 42),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1052 21),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z544,Z4069,Z544,Z544⟩,Z1229,Z2188,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z717,Z4157,Z717,Z717⟩,(R u21 Z1449 21),Z2394,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,(R u100 Z1752 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z434 65),Z4014,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1105 85),(R u37 Z1972 37),(R u121 Z3029 121)⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,(R Z1336 u122 122),Z2233,Z3341⟩,⟨Z765,Z1514,Z2429,Z3763⟩⟩,⟨⟨⟨Z178,Z3958,Z178,Z178⟩,Z969,(R u100 Z1799 100),Z2796⟩,⟨⟨Z489,Z4032,Z489,Z489⟩,(R u85 Z1156 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z3144 121)⟩,⟨⟨(R Z615 u108 108),(R Z4118 u42 42),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1385,Z2329,Z3501⟩,⟨Z784,Z1549,Z2541,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3907 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,Z811,Z1587,Z2636⟩,⟨⟨Z300,Z3982,Z300,Z300⟩,Z1018,(R u37 Z1879 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z519,Z4055,Z519,Z519⟩,(R u120 Z1217 120),(R u121 Z2109 121),Z3263⟩,⟨⟨Z681,Z4141,Z681,Z681⟩,Z1432,Z2377,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z842 1) 21),(R u128 Z1642 128),(R u120 Z2678 120)⟩,⟨⟨Z372,Z4000,Z372,Z372⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z548,Z4073,Z548,Z548⟩,(R u121 Z1274 121),(R Z2195 u59 59),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z721,Z4161,Z721,Z721⟩,(R u85 Z1487 85),Z2412,Z3716⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z931,Z1756,Z2700⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨⟨(R Z590 u28 28),Z4093,(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1340 u122 122),(R u37 Z2278 37),Z3417⟩,⟨Z772,Z1530,(R Z2456 u64 64),Z3789⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3962,(R u100 Z182 100),(R u100 Z182 100)⟩,Z979,Z1809,Z2823⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,(R u85 Z1168 85),(R u120 Z2047 120),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z621,(R Z4123 u42 42),Z621,Z621⟩,Z1389,Z2345,Z3515⟩,⟨Z788,Z1554,(R Z2588 u122 122),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,Z793,Z1562,Z2594⟩,⟨⟨(R u100 Z187 100),Z3967,(R u100 Z187 100),(R u100 Z187 100)⟩,Z985,(R u100 Z1848 100),(R u120 Z2839 120)⟩,⟨⟨Z501,Z4042,Z501,Z501⟩,Z1182,Z2052,(R u128 Z3199 128)⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,Z1421,Z2362,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,Z817,Z1597,Z2644⟩,⟨⟨Z333,Z3987,Z333,Z333⟩,Z1029,(R u101 Z1892 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z531,Z4060,Z531,Z531⟩,Z1222,(R (R Z2164 u108 108) u122 122),(R u128 Z3297 128)⟩,⟨⟨Z698,Z4147,Z698,Z698⟩,Z1437,Z2383,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,Z883,(R u37 (R u1 Z1672 1) 37),(R u100 Z2683 100)⟩,⟨⟨Z401,Z4005,Z401,Z401⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z556,(R Z4081 u42 42),Z556,Z556⟩,(R (R Z1309 u25 25) u28 28),(R Z2218 u108 108),Z3323⟩,⟨Z749,Z1500,Z2420,Z3727⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3948,(R Z164 u36 36),(R Z164 u36 36)⟩,Z941,Z1782,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u128 Z3085 128)⟩,⟨⟨Z597,Z4100,Z597,Z597⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2311 101),Z3437⟩,⟨Z777,Z1538,Z2463,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z797,Z1571,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z287,Z3972,Z287,Z287⟩,Z996,(R (R u100 Z1865 100) u108 108),Z2852⟩,⟨⟨Z505,Z4047,Z505,Z505⟩,Z1196,(R u120 (R u100 Z2056 100) 120),Z3211⟩,⟨⟨(R Z665 u69 69),Z4133,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1425,Z2368,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,Z822,Z1603,Z2651⟩,⟨⟨Z344,Z3991,Z344,Z344⟩,Z1039,(R u101 Z1898 101),(R u121 Z2936 121)⟩,⟨⟨Z541,Z4065,Z541,Z541⟩,(R u120 Z1226 120),(R (R Z2169 u108 108) u122 122),(R u128 Z3302 128)⟩,⟨⟨Z708,Z4152,Z708,Z708⟩,Z1441,Z2389,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,Z923,(R u101 (R u65 Z1704 65) 101),(R u100 Z2687 100)⟩,⟨⟨Z405,Z4011,Z405,Z405⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u121 Z3026 121)⟩,⟨⟨Z560,Z4085,Z560,Z560⟩,Z1325,Z2222,Z3333⟩,⟨Z761,Z1511,Z2426,Z3758⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,Z957,(R u100 Z1796 100),(R u120 Z2792 120)⟩,⟨⟨(R Z484 u42 42),Z4028,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1140 21),Z2026,(R u121 Z3137 121)⟩,⟨⟨Z612,(R Z4115 u42 42),Z612,Z612⟩,Z1375,(R u101 Z2320 101),Z3465⟩,⟨Z781,Z1544,(R Z2483 u108 108),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z808,Z1584,(R Z2619 u59 59)⟩,⟨⟨(R Z295 u69 69),Z3979,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1014 u28 28),(R (R u100 Z1869 100) u108 108),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z515,Z4051,Z515,Z515⟩,Z1214,(R u121 Z2100 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4138,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1429,Z2374,Z3579⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,Z829,(R Z1630 u64 64),Z2675⟩,⟨⟨(R Z352 u69 69),Z3997,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),(R u121 Z2940 121)⟩,⟨⟨Z545,Z4070,Z545,Z545⟩,(R u121 Z1265 121),(R (R Z2191 u41 41) u59 59),(R u128 Z3306 128)⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,(R u85 Z1475 85),Z2395,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,Z927,(R u100 Z1753 100),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨⟨(R Z586 u28 28),Z4089,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1337 u122 122),Z2242,Z3352⟩,⟨Z766,Z1515,Z2430,Z3764⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,Z970,(R u100 Z1800 100),Z2797⟩,⟨⟨Z491,Z4033,Z491,Z491⟩,(R u85 Z1157 85),(R u100 Z2044 100),(R u121 Z3150 121)⟩,⟨⟨(R Z616 u108 108),(R Z4119 u42 42),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1386,Z2333,Z3508⟩,⟨Z785,Z1550,Z2577,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,Z812,Z1591,Z2639⟩,⟨⟨Z308,Z3983,Z308,Z308⟩,Z1020,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z520,Z4056,Z520,Z520⟩,(R u120 Z1218 120),Z2112,(R u128 Z3291 128)⟩,⟨⟨Z684,Z4142,Z684,Z684⟩,Z1433,Z2378,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R u65 Z862 65) 85),Z1646,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z378,Z4001,Z378,Z378⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z550,Z4074,Z550,Z550⟩,(R u121 Z1277 121),(R (R Z2196 u41 41) u59 59),(R u128 Z3313 128)⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u85 Z1488 85),Z2413,Z3719⟩⟩,⟨⟨⟨Z149,Z3944,Z149,Z149⟩,Z932,Z1757,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨⟨(R Z591 u28 28),Z4094,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1341,(R u37 Z2285 37),Z3427⟩,⟨Z773,Z1532,(R Z2458 u64 64),Z3792⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3963,(R u100 Z183 100),(R u100 Z183 100)⟩,Z980,Z1810,(R Z2829 u56 56)⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,(R u85 Z1169 85),(R u100 Z2048 100),(R u128 Z3187 128)⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,Z1390,(R Z2354 u42 42),Z3517⟩,⟨Z789,Z1557,(R Z2589 u122 122),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1563,Z2600⟩,⟨⟨Z188,Z3968,Z188,Z188⟩,Z988,(R u100 Z1856 100),(R u120 Z2842 120)⟩,⟨⟨Z502,Z4043,Z502,Z502⟩,Z1187,(R u120 Z2053 120),(R u128 Z3200 128)⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1422,Z2365,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z818,Z1598,Z2645⟩,⟨⟨Z334,Z3988,Z334,Z334⟩,Z1036,(R u101 Z1894 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,(R u120 Z1223 120),(R (R Z2166 u108 108) u122 122),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,Z1438,Z2385,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,Z908,(R u101 (R u65 Z1692 65) 101),(R u120 Z2684 120)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z557,(R Z4082 u42 42),Z557,Z557⟩,Z1316,(R Z2219 u108 108),Z3325⟩,⟨Z751,Z1501,Z2421,Z3730⟩⟩,⟨⟨⟨Z172,(R Z3950 u42 42),Z172,Z172⟩,Z943,Z1785,Z2753⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R u21 Z1131 21),Z2009,(R u128 Z3096 128)⟩,⟨⟨Z599,Z4101,Z599,Z599⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2313 101),Z3439⟩,⟨Z778,Z1539,Z2465,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,Z1572,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z288,Z3973,Z288,Z288⟩,Z999,(R (R u100 Z1866 100) u108 108),Z2858⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,Z1199,(R u120 Z2057 120),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4134,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1426,Z2370,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z824,Z1606,Z2656⟩,⟨⟨(R Z348 u69 69),Z3992,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1040,(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨Z542,Z4066,Z542,Z542⟩,(R u120 Z1227 120),Z2170,(R u128 Z3303 128)⟩,⟨⟨Z713,Z4153,Z713,Z713⟩,Z1442,Z2390,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,(R u100 Z1749 100),Z2688⟩,⟨⟨Z406,Z4012,Z406,Z406⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R u121 Z3027 121)⟩,⟨⟨Z562,Z4086,Z562,Z562⟩,Z1328,Z2229,Z3337⟩,⟨Z763,Z1512,Z2427,Z3760⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3954,(R u100 Z176 100),(R u100 Z176 100)⟩,Z967,(R u100 Z1797 100),(R u120 Z2793 120)⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,(R u21 Z1142 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3138 121)⟩,⟨⟨(R Z613 u108 108),(R Z4116 u42 42),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1377,(R u101 Z2322 101),Z3467⟩,⟨Z782,Z1545,(R u121 Z2516 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z809,Z1585,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z297 u69 69),Z3980,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1015 u28 28),(R (R u100 Z1870 100) u108 108),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,Z1430,Z2375,Z3613⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z830,(R (R Z1631 u28 28) u64 64),(R u100 Z2676 100)⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z546,Z4071,Z546,Z546⟩,(R u121 Z1268 121),(R (R Z2193 u41 41) u59 59),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,(R u85 Z1481 85),Z2401,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3941,(R u65 Z130 65),(R u65 Z130 65)⟩,Z929,(R u100 Z1754 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨⟨(R Z588 u28 28),Z4090,(R Z588 u28 28),(R Z588 u28 28)⟩,(R Z1338 u122 122),(R (R Z2244 u36 36) u42 42),Z3388⟩,⟨Z770,Z1516,Z2432,Z3784⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3960,(R u100 Z180 100),(R u100 Z180 100)⟩,Z971,(R u100 Z1801 100),Z2804⟩,⟨⟨Z492,Z4034,Z492,Z492⟩,(R u85 Z1166 85),(R u120 Z2045 120),Z3155⟩,⟨⟨(R Z617 u108 108),(R Z4121 u42 42),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1387,Z2343,Z3510⟩,⟨Z786,Z1552,Z2583,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3909,(R u1 Z40 1),(R u1 Z40 1)⟩,Z814,Z1592,Z2641⟩,⟨⟨Z309,Z3984,Z309,Z309⟩,Z1023,(R u101 Z1889 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z521,Z4057,Z521,Z521⟩,Z1219,Z2148,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z687,Z4143,Z687,Z687⟩,Z1434,Z2379,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3927,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 (R u65 Z868 65) 85),(R u128 Z1648 128),(R u120 Z2680 120)⟩,⟨⟨Z379,Z4002,Z379,Z379⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z551,Z4076,Z551,Z551⟩,(R u121 Z1280 121),Z2213,Z3319⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R u85 Z1490 85),Z2414,Z3721⟩⟩,⟨⟨⟨Z152,Z3945,Z152,Z152⟩,Z933,Z1758,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z3041 121)⟩,⟨⟨Z592,Z4097,Z592,Z592⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2304 101),Z3432⟩,⟨Z774,Z1533,(R Z2459 u64 64),Z3820⟩⟩,⟨⟨⟨Z184,Z3964,Z184,Z184⟩,Z982,Z1811,(R Z2830 u56 56)⟩,⟨⟨Z498,(R Z4039 u42 42),Z498,Z498⟩,(R u85 Z1170 85),(R u120 (R u100 Z2049 100) 120),(R u128 Z3188 128)⟩,⟨⟨(R Z643 u5 5),Z4125,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1391,Z2356,Z3519⟩,⟨Z790,Z1558,(R Z2591 u122 122),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,Z1566,Z2601⟩,⟨⟨Z247,(R Z3970 u42 42),Z247,Z247⟩,Z989,(R u100 Z1857 100),Z2849⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,Z1190,(R u120 (R u100 Z2054 100) 120),Z3204⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,Z1423,Z2366,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z820,Z1599,Z2647⟩,⟨⟨Z335,Z3989,Z335,Z335⟩,Z1037,(R u101 Z1895 101),(R u120 Z2908 120)⟩,⟨⟨Z538,Z4063,Z538,Z538⟩,(R u120 Z1224 120),(R (R Z2167 u108 108) u122 122),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z705,Z4149,Z705,Z705⟩,Z1439,Z2387,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,Z920,(R u101 (R u65 Z1698 65) 101),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z403,Z4007,Z403,Z403⟩,Z1076,(R u37 Z1959 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z558,Z4083,Z558,Z558⟩,Z1317,(R Z2220 u108 108),Z3327⟩,⟨Z753,Z1503,Z2424,Z3746⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,Z945,(R Z1787 u36 36),(R u120 Z2790 120)⟩,⟨⟨Z470,Z4026,Z470,Z470⟩,(R u21 Z1132 21),Z2011,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z603,Z4102,Z603,Z603⟩,Z1369,(R u101 Z2316 101),Z3447⟩,⟨Z779,Z1541,(R u128 Z2475 128),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z805,Z1580,(R Z2617 u49 49)⟩,⟨⟨Z289,Z3976,Z289,Z289⟩,(R Z1011 u28 28),(R u100 Z1867 100),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z507,Z4049,Z507,Z507⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4135,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1427,Z2372,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z826,(R (R Z1628 u28 28) u64 64),Z2662⟩,⟨⟨(R Z349 u69 69),(R Z3995 u42 42),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1041,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨Z543,(R Z4068 u42 42),Z543,Z543⟩,(R u120 Z1228 120),Z2177,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z714,Z4156,Z714,Z714⟩,Z1445,Z2392,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,Z925,(R u100 Z1750 100),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z411 1),Z4013,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u121 Z3028 121)⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,Z1331,Z2230,Z3339⟩,⟨Z764,Z1513,Z2428,Z3762⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3956,(R u100 Z177 100),(R u100 Z177 100)⟩,Z968,(R u100 Z1798 100),(R u120 Z2794 120)⟩,⟨⟨Z488,Z4031,Z488,Z488⟩,(R u21 Z1144 21),(R u100 Z2042 100),(R u121 Z3143 121)⟩,⟨⟨(R Z614 u108 108),(R Z4117 u42 42),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1384,Z2325,Z3488⟩,⟨Z783,Z1546,Z2537,Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,Z810,Z1586,Z2630⟩,⟨⟨(R Z298 u69 69),Z3981,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1017,(R u37 Z1873 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z518,(R Z4054 u42 42),Z518,Z518⟩,Z1216,(R u121 Z2106 121),(R u128 Z3241 128)⟩,⟨⟨Z677,Z4140,Z677,Z677⟩,Z1431,Z2376,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1632 u28 28) u64 64),Z2677⟩,⟨⟨Z363,Z3999,Z363,Z363⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z547,Z4072,Z547,Z547⟩,(R u121 Z1271 121),(R (R Z2194 u41 41) u59 59),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,(R u85 Z1482 85),Z2409,Z3690⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z930,Z1755,(R u100 Z2693 100)⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z3038 121)⟩,⟨⟨(R Z589 u28 28),Z4092,(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1339 u122 122),(R (R Z2247 u36 36) u42 42),Z3399⟩,⟨Z771,Z1527,Z2435,Z3787⟩⟩,⟨⟨⟨Z181,Z3961,Z181,Z181⟩,Z972,Z1808,Z2806⟩,⟨⟨Z495,Z4035,Z495,Z495⟩,(R u85 Z1167 85),Z2046,Z3158⟩,⟨⟨Z618,(R Z4122 u42 42),Z618,Z618⟩,Z1388,Z2344,Z3512⟩,⟨Z787,Z1553,Z2586,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z815,Z1595,Z2642⟩,⟨⟨(R Z323 u5 5),Z3985,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1026,(R u101 Z1890 101),(R u120 Z2901 120)⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,Z1220,Z2150,(R u128 Z3294 128)⟩,⟨⟨Z690,Z4145,Z690,Z690⟩,Z1435,Z2381,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3929 u42 42),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z873 65) 85),Z1653,(R u100 Z2681 100)⟩,⟨⟨Z396,Z4003,Z396,Z396⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z554,Z4077,Z554,Z554⟩,Z1282,Z2215,Z3321⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,(R u85 Z1493 85),Z2415,Z3722⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,Z934,Z1763,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4021,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1128,(R u101 Z1998 101),Z3052⟩,⟨⟨Z594,Z4098,Z594,Z594⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2307 101),Z3434⟩,⟨Z775,Z1536,(R Z2460 u64 64),Z3821⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3965,(R u100 Z185 100),(R u100 Z185 100)⟩,Z983,Z1817,(R u120 Z2837 120)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,(R u85 Z1171 85),(R u100 Z2050 100),Z3194⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,Z1392,Z2359,Z3521⟩,⟨Z791,Z1559,(R Z2592 u122 122),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
