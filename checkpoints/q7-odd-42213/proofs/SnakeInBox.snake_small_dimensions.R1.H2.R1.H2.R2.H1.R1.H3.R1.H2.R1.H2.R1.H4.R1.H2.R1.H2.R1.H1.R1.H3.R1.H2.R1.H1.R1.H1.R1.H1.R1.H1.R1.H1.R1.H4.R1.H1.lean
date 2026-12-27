import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s801694 : Store4 := (node (node (node (node (node (lf 57349) (lf 1396149973036613654) (lf 9076870068535266164902) (lf 3162467)) (node (lf 2080563207) (lf 35738356211759) (lf 1974385) (lf 98966650126366)) (node (lf 55528357437477) (lf 99135754527527676485861384) (lf 3162371) (lf 55528357437477)) (node (lf 12684992653) (lf 8120901657) (lf 3473717) (lf 12684992653))) (node (node (lf 11208302727) (lf 12953493657) (lf 66528037642281) (lf 3342701)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 2023651) (lf 109963242962996)) (node (lf 56628003282983) (lf 5436448837) (lf 3244301) (lf 56628003282983)) (node (lf 16040452263) (lf 6241755165) (lf 3522881) (lf 16040452263))) (node (node (lf 25840603766799) (lf 4228341811) (lf 136905372803273) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 4362575905) (lf 8523833435) (lf 131954281152576)) (node (lf 10920940892388331929636) (lf 7449731143) (lf 3326235) (lf 10920940892388331929636)) (node (lf 132503030849681) (lf 1859683) (lf 3490121) (lf 132503030849681))) (node (node (lf 3556974613) (lf 11658630518499585654812) (lf 62129856897071) (lf 105563317338136)) (node (lf 35736342749213) (lf 5302198343) (lf 8523833439) (lf 131956831289446)) (node (lf 12483674284) (lf 186923151458372) (lf 3375401) (lf 12483674284)) (node (lf 33538661834773) (lf 1062977070778040484) (lf 3490135) (lf 33538661834773)))) (node (node (node (lf 1106053) (lf 9076653868811560468630) (lf 57731273498665) (lf 3391845)) (node (lf 100615985504407) (lf 69823350956079) (lf 132507192107241) (lf 136350046027806)) (node (lf 55528894341157) (lf 8560262142083443769540) (lf 3252619) (lf 55528894341157)) (node (lf 4228259887) (lf 16644776088) (lf 3408183) (lf 4228259887))) (node (node (lf 40134925950983) (lf 16711590041) (lf 136904835916005) (lf 3457393)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 1859763) (lf 131953475846196)) (node (lf 56628540203047) (lf 5167947789) (lf 3522833) (lf 56628540203047)) (node (lf 35737416622121) (lf 121510666272924) (lf 3260741) (lf 35737416622121))) (node (node (lf 82209907429028706310520840) (lf 8254873627) (lf 62129722662957) (lf 3277179)) (node (lf 52229017165847) (lf 1613893) (lf 2089211) (lf 126457259802696)) (node (lf 97318121824421) (lf 14966972615) (lf 3211553) (lf 97318121824421)) (node (lf 132504104607913) (lf 15436906723) (lf 3293515) (lf 132504104607913))) (node (node (lf 83417800140907063963435012) (lf 12685107357) (lf 13503584177088541343790) (lf 126454038577176)) (node (lf 18143888220177) (lf 6912794631) (lf 14093884496544365527102) (lf 18143888220177)) (node (lf 7315267629) (lf 186923151294484) (lf 3162411) (lf 7315267629)) (node (lf 1387141674136125460) (lf 1892455) (lf 3178845) (lf 1387141674136125460)))) (node (node (node (lf 4630683653) (lf 16711606453) (lf 66527500754985) (lf 3359079)) (node (lf 18143619768329) (lf 69823216672815) (lf 1085498367919390896) (lf 105564391079976)) (node (lf 125905692598437) (lf 647245) (lf 3326211) (lf 125905692598437)) (node (lf 7449468967) (lf 8255168603) (lf 3359035) (lf 7449468967))) (node (node (lf 40134926082057) (lf 16711491737) (lf 132506789404873) (lf 3506547)) (node (lf 120407194837147) (lf 140200551768223) (lf 16712130743) (lf 109963377180726)) (node (lf 127005875364007) (lf 14832738501) (lf 3227927) (lf 127005875364007)) (node (lf 26941055115281) (lf 8523604047) (lf 3211591) (lf 26941055115281))) (node (node (lf 10109040946669330530323) (lf 1548349) (lf 132507057823917) (lf 3359103)) (node (lf 52231030431767) (lf 6778626117) (lf 16846266589) (lf 1867876)) (node (lf 11342749833) (lf 62127843434569) (lf 3227941) (lf 11342749833)) (node (lf 3557187603) (lf 55531981545509) (lf 3375445) (lf 3557187603))) (node (node (lf 1677910035) (lf 103915996946589) (lf 132507192058031) (lf 100066027552796)) (node (lf 10625612834976808796184) (lf 1646665) (lf 1148555359906676926) (lf 10625612834976808796184)) (node (lf 4094009357) (lf 188022797303830) (lf 3309867) (lf 4094009357)) (node (lf 846776247694688404) (lf 13208337187768711561254) (lf 3293533) (lf 846776247694688404)))) (node (node (node (lf 4764803079) (lf 12282306713) (lf 66527500738633) (lf 3539303)) (node (lf 10330573015638421454856) (lf 96114251522628260181950494) (lf 1007667) (lf 126455112319016)) (node (lf 125906229436549) (lf 1695949) (lf 3383707) (lf 125906229436549)) (node (lf 11879702695) (lf 14967070931) (lf 3211583) (lf 11879702695))) (node (node (lf 110512261243017) (lf 1116998272785121432) (lf 132506789388489) (lf 3408249)) (node (lf 51131384569883) (lf 35738356260897) (lf 2039929) (lf 131953610063926)) (node (lf 22542605918217) (lf 1695823) (lf 3490073) (lf 22542605918217)) (node (lf 62125695639569) (lf 140202699612319) (lf 3342663) (lf 62125695639569))) (node (node (lf 3556941843) (lf 35738221977645) (lf 15906676909) (lf 1179664)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 16779018428) (lf 2080894)) (node (lf 483375) (lf 132505178579145) (lf 3211559) (lf 483375)) (node (lf 12282405043) (lf 13134550210374361710628) (lf 3539285) (lf 12282405043))) (node (node (lf 1677910023) (lf 7084401006900703232156) (lf 140203773452495) (lf 125354795368476)) (node (lf 106113677910169) (lf 57729259970569) (lf 8523817025) (lf 106113677910169)) (node (lf 12685025453) (lf 991321) (lf 3309875) (lf 12685025453)) (node (lf 34638307581975) (lf 9076870068535266394310) (lf 3277151) (lf 34638307581975))))) (node (node (node (node (lf 155653) (lf 11437260579116744491030) (lf 1908841) (lf 3309923)) (node (lf 3691241495) (lf 35738356211743) (lf 62129856946225) (lf 100066161770526)) (node (lf 29139809902597) (lf 119310502125765) (lf 3187075) (lf 29139809902597)) (node (lf 15906349229) (lf 136903761928345) (lf 3506485) (lf 15906349229))) (node (node (lf 13356032135) (lf 16711688373) (lf 62129453998121) (lf 3244399)) (node (lf 17044376608787) (lf 140200686117023) (lf 2023603) (lf 1474612)) (node (lf 30239321546759) (lf 6241787981) (lf 3211535) (lf 30239321546759)) (node (lf 12819226767) (lf 1567303803656044572) (lf 3547567) (lf 12819226767))) (node (node (lf 9961593105863934074886) (lf 4228341787) (lf 132506789159081) (lf 3187075)) (node (lf 8117288054694580748428) (lf 4362477601) (lf 8523833403) (lf 139650862661696)) (node (lf 10920940888539839889416) (lf 5302181903) (lf 3522845) (lf 10920940888539839889416)) (node (lf 106114751766697) (lf 6913040483) (lf 3162443) (lf 106114751766697))) (node (node (lf 1946329093) (lf 12953559227) (lf 69826438291535) (lf 109961363914776)) (node (lf 18144022437905) (lf 6912811079) (lf 8523604031) (lf 139653412798566)) (node (lf 1417261) (lf 1531274456746983444) (lf 3408169) (lf 1417261)) (node (lf 29140480991253) (lf 1044961022799544484) (lf 3539287) (lf 29140480991253)))) (node (node (node (lf 1409359877) (lf 12953510069) (lf 66528037642343) (lf 3457381)) (node (lf 1253401) (lf 34638576148511) (lf 132507192107217) (lf 139648580960286)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 3260675) (lf 55528894275589)) (node (lf 7449485359) (lf 1794139) (lf 3473719) (lf 7449485359))) (node (node (lf 22541666164741) (lf 12953395353) (lf 128108608659657) (lf 3482023)) (node (lf 10404369013426501156891) (lf 105015642808479) (lf 1126035161941164210) (lf 136351522422836)) (node (lf 56628540137479) (lf 7315628109) (lf 3490067) (lf 56628540137479)) (node (lf 26941189333009) (lf 1826911) (lf 3293509) (lf 26941189333009))) (node (node (lf 82209907429036952849072140) (lf 94905178124558541550665754) (lf 1639371844329504812) (lf 3309947)) (node (lf 52231030448159) (lf 5167980613) (lf 2056411) (lf 131954818023496)) (node (lf 11879653543) (lf 13893165199) (lf 3244321) (lf 11879653543)) (node (lf 1466419) (lf 1876069) (lf 3342667) (lf 1466419))) (node (node (lf 1237015) (lf 12953559221) (lf 13503584176538181550126) (lf 131951596797976)) (node (lf 35736342732825) (lf 12027736546106405347334) (lf 1148555360443678942) (lf 35736342732825)) (node (lf 4094009381) (lf 6375923735) (lf 3195179) (lf 4094009381)) (node (lf 1387137825643986964) (lf 61029808136231) (lf 3195229) (lf 1387137825643986964)))) (node (node (node (lf 4630814725) (lf 12953510057) (lf 57731273269289) (lf 3408231)) (node (lf 18143619751945) (lf 69823216672799) (lf 1085498367650955440) (lf 109962437656616)) (node (lf 125906229469349) (lf 745549) (lf 3350935) (lf 125906229469349)) (node (lf 4228243471) (lf 8255135771) (lf 3178813) (lf 4228243471))) (node (node (lf 79791760533807327459983364) (lf 864791196094234776) (lf 132506789404841) (lf 3539315)) (node (lf 1286173) (lf 7084410014100092207262) (lf 17114783975) (lf 1490998)) (node (lf 819750800968704134) (lf 15906480325) (lf 3293463) (lf 819750800968704134)) (node (lf 62125695672361) (lf 6375989279) (lf 3227975) (lf 62125695672361))) (node (node (lf 1220629) (lf 35738222026805) (lf 16175177933) (lf 3383707)) (node (lf 86441664369572614550798350) (lf 5167947781) (lf 15906611389) (lf 1884262)) (node (lf 15637749897) (lf 62127843418185) (lf 3260709) (lf 15637749897)) (node (lf 3959873587) (lf 57731139018789) (lf 3391829) (lf 3959873587))) (node (node (lf 30238650343447) (lf 12685058221) (lf 140203907735759) (lf 105563585773596)) (node (lf 10625612834976808796176) (lf 44535120453701) (lf 1148553160883421374) (lf 10625612834976808796176)) (node (lf 7315365933) (lf 188022394503190) (lf 3326251) (lf 7315365933)) (node (lf 1499191) (lf 13208364209916567142438) (lf 3342685) (lf 1499191)))) (node (node (node (lf 2617434119) (lf 16711606441) (lf 66527500738601) (lf 3178861)) (node (lf 10330573015638421438472) (lf 140200686117051) (lf 811059) (lf 131952670539816)) (node (lf 810742502202318980) (lf 1794255) (lf 3178761) (lf 810742502202318980)) (node (lf 12819243183) (lf 14967070875) (lf 3277119) (lf 12819243183))) (node (node (lf 24740957921293) (lf 4228358203) (lf 132506789388457) (lf 3449251)) (node (lf 51129505521685) (lf 35738356162593) (lf 206716307046488) (lf 139650191573046)) (node (lf 57727112241189) (lf 5436465223) (lf 3522841) (lf 57727112241189)) (node (lf 106114751783081) (lf 140202699514015) (lf 3375433) (lf 106114751783081))) (node (node (lf 29139004497941) (lf 35738221977629) (lf 1080994217999302828) (lf 85772107743256)) (node (lf 8191210140627843072142) (lf 112163609419908) (lf 137454792966332) (lf 126459138850916)) (node (lf 163831125229612) (lf 132505178546321) (lf 3227943) (lf 163831125229612)) (node (lf 12550840499) (lf 13134568224772871192612) (lf 3359063) (lf 12550840499))) (node (node (lf 3691192343) (lf 1564735) (lf 140203773452463) (lf 126454307012636)) (node (lf 106113677893785) (lf 99135754527527676485877828) (lf 8523751489) (lf 106113677893785)) (node (lf 15906250925) (lf 729113) (lf 3375413) (lf 15906250925)) (node (lf 1396149973036711974) (lf 9076870068535266394278) (lf 3318163) (lf 1396149973036711974))))) (node (node (node (node (lf 155655) (lf 12819292327) (lf 66527500755045) (lf 3342691)) (node (lf 3691175943) (lf 69823350956087) (lf 7584194609) (lf 1294366)) (node (lf 55528894308389) (lf 119311039013063) (lf 3195139) (lf 55528894308389)) (node (lf 1433647) (lf 16644776136) (lf 3522869) (lf 1433647))) (node (node (lf 1122313) (lf 12148088985) (lf 66527500509225) (lf 3285391)) (node (lf 32437673631771) (lf 105015911309471) (lf 2056419) (lf 125356405981236)) (node (lf 56628540153895) (lf 6241755205) (lf 3244303) (lf 56628540153895)) (node (lf 16040583343) (lf 14832853149) (lf 3178821) (lf 16040583343))) (node (node (lf 9961593105864873598982) (lf 8254906427) (lf 9150666052579047833768) (lf 3219847)) (node (lf 8117414157133615939732) (lf 11806208975238779502624) (lf 8255135803) (lf 1638472)) (node (lf 10920940892388331929608) (lf 7449862223) (lf 3522847) (lf 10920940892388331929608)) (node (lf 132503030833321) (lf 194620404039779) (lf 3195211) (lf 132503030833321))) (node (node (lf 3557007381) (lf 103916399665309) (lf 13503584177088541540430) (lf 1245208)) (node (lf 35736342749209) (lf 4899528711) (lf 69827243532351) (lf 139654083887216)) (node (lf 3288703013) (lf 186923151458324) (lf 3457321) (lf 3288703013)) (node (lf 33538661720085) (lf 1062975421309026468) (lf 3359067) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 12282405033) (lf 62129454243881) (lf 3506533)) (node (lf 18143619768341) (lf 69823216705591) (lf 1085498367919587536) (lf 98967321215016)) (node (lf 10773348923201055662084) (lf 8560262138234951729288) (lf 3293443) (lf 10773348923201055662084)) (node (lf 4228243495) (lf 6376104027) (lf 3506487) (lf 4228243495))) (node (node (lf 22541666230281) (lf 16711688361) (lf 128108608659625) (lf 3359091)) (node (lf 10404369013426501148690) (lf 140200551833775) (lf 17114800375) (lf 139650057355316)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 3178773) (lf 10847144912193109417990)) (node (lf 62125695688745) (lf 8523604059) (lf 3342661) (lf 62125695688745))) (node (node (lf 1543675923) (lf 12819341499) (lf 1639370194458083372) (lf 3342715)) (node (lf 34636696870935) (lf 6778593349) (lf 2056379) (lf 136352864600136)) (node (lf 11342766217) (lf 16040845519) (lf 3178789) (lf 11342766217)) (node (lf 3691421747) (lf 57731139264549) (lf 3211601) (lf 3691421747))) (node (node (lf 17044108140563) (lf 12953559213) (lf 140203907735783) (lf 139648178307096)) (node (lf 35736342732817) (lf 127007486189767) (lf 1148555360443678910) (lf 35736342732817)) (node (lf 3020201997) (lf 188022797303878) (lf 3244331) (lf 3020201997)) (node (lf 1387141674136010772) (lf 13208364209916567371846) (lf 3244381) (lf 1387141674136010772)))) (node (node (node (lf 13221798021) (lf 12953510041) (lf 66528037642341) (lf 3457383)) (node (lf 10330573015638421454868) (lf 69823216607263) (lf 1085497268139327664) (lf 1376296)) (node (lf 125905424130181) (lf 745551) (lf 3416479) (lf 125905424130181)) (node (lf 7449600047) (lf 12765696389844770185242) (lf 3244349) (lf 7449600047))) (node (node (lf 79791760605864921497911300) (lf 1116992775226982552) (lf 136904835915977) (lf 3252619)) (node (lf 33537051025429) (lf 9371810785588751483038) (lf 17114783927) (lf 125356540198966)) (node (lf 1384489) (lf 15906611405) (lf 3375385) (lf 1384489)) (node (lf 35737416572945) (lf 8523603999) (lf 3260743) (lf 35737416572945))) (node (node (lf 1677893651) (lf 35738222026781) (lf 16175177901) (lf 3506559)) (node (lf 7010483411371519295630) (lf 6778560517) (lf 16779149532) (lf 1966192)) (node (lf 385069) (lf 12396716465226540220432) (lf 3309861) (lf 385069)) (node (lf 3691405331) (lf 13134568226422340206660) (lf 3473749) (lf 3691405331))) (node (node (lf 2080579607) (lf 12685058205) (lf 140203907735727) (lf 109961632350236)) (node (lf 88521357631641) (lf 40136939708425) (lf 9408965512754617893054) (lf 88521357631641)) (node (lf 90673421238059478307602444) (lf 1777753) (lf 3391789) (lf 90673421238059478307602444)) (node (lf 34638307680279) (lf 128108608413863) (lf 3162463) (lf 34638307680279)))) (node (node (node (lf 4764917767) (lf 16711606425) (lf 57731139051561) (lf 3244397)) (node (lf 14563877015) (lf 106115691372703) (lf 203417839222834) (lf 139649252048936)) (node (lf 1368103) (lf 14631420108) (lf 3326217) (lf 1368103)) (node (lf 16040468655) (lf 1810525) (lf 3350935) (lf 16040468655))) (node (node (lf 9887797121270329483268) (lf 4094124083) (lf 136904835899593) (lf 3473785)) (node (lf 51131384602653) (lf 4362592305) (lf 136905708339416) (lf 1572928)) (node (lf 57727112241161) (lf 6376005711) (lf 3244315) (lf 57727112241161)) (node (lf 132503030849705) (lf 139652943790286) (lf 3408201) (lf 132503030849705))) (node (node (lf 1946361877) (lf 35738221912093) (lf 1957999) (lf 92369177608216)) (node (lf 1318945) (lf 125358017388676) (lf 15839494332) (lf 131956697071716)) (node (lf 1433773) (lf 5973254165) (lf 3309863) (lf 1433773)) (node (lf 12550856883) (lf 13134568226422339960868) (lf 3408215) (lf 12550856883))) (node (node (lf 2080563219) (lf 35738356244535) (lf 140203773255855) (lf 131951865233436)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 8121098305) (lf 1351717)) (node (lf 12684992677) (lf 8120901657) (lf 3391797) (lf 12684992677)) (node (lf 1396149973036711958) (lf 8781695141208057757862) (lf 3342687) (lf 1396149973036711958))))) (node (node (node (node (lf 141838207991812) (lf 12282290327) (lf 57731273498697) (lf 3375461)) (node (lf 84022336846697872777953286) (lf 35738356146207) (lf 111225344864161882050265136) (lf 126454441230366)) (node (lf 55528088969221) (lf 119311039013061) (lf 3227907) (lf 55528088969221)) (node (lf 3288719399) (lf 14564262040) (lf 3359031) (lf 3288719399))) (node (node (lf 22541666164743) (lf 16711590057) (lf 132506789404901) (lf 3342703)) (node (lf 50029859676187) (lf 140200551866551) (lf 2056371) (lf 126455917625396)) (node (lf 56627600613383) (lf 7315497029) (lf 3326223) (lf 56627600613383)) (node (lf 1450033) (lf 14832738461) (lf 3227973) (lf 1450033))) (node (node (lf 113811198828687) (lf 3959840795) (lf 1941613) (lf 3244411)) (node (lf 1302559) (lf 869299194305052832) (lf 1702429936633724986) (lf 125357748158536)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 3178785) (lf 10920940892388331913224)) (node (lf 132504104607917) (lf 15504023779) (lf 3244363) (lf 132504104607917))) (node (node (lf 3556941829) (lf 12685107381) (lf 13503521126143398363182) (lf 125354526933016)) (node (lf 35736342749201) (lf 6912860231) (lf 69826438225983) (lf 139654620758136)) (node (lf 4094042157) (lf 186922882859028) (lf 3522857) (lf 4094042157)) (node (lf 1387141674136125476) (lf 1062977070777794724) (lf 3391835) (lf 1387141674136125476)))) (node (node (node (lf 2483200005) (lf 12282405017) (lf 66527500755017) (lf 3539301)) (node (lf 13745439023113) (lf 34638307647519) (lf 1085498367919587504) (lf 100066832859176)) (node (lf 10773348927599370608644) (lf 8560262142083443753096) (lf 3318163) (lf 10773348927599370608644)) (node (lf 3154436111) (lf 8255152219) (lf 3522871) (lf 3154436111))) (node (node (lf 40134926016521) (lf 16711688345) (lf 136905372803303) (lf 3391859)) (node (lf 102815008792731) (lf 140200551833759) (lf 16712130791) (lf 105565330604086)) (node (lf 127005875314855) (lf 15906513101) (lf 3211543) (lf 127005875314855)) (node (lf 35737416605737) (lf 6376087583) (lf 3162439) (lf 35737416605737))) (node (node (lf 3422740499) (lf 9224227824150620029082) (lf 16175177957) (lf 3416479)) (node (lf 34636696838159) (lf 4899512325) (lf 17114816699) (lf 139651399532616)) (node (lf 15637749927) (lf 1712209) (lf 3195173) (lf 15637749927)) (node (lf 3959857203) (lf 59930162520133) (lf 3342673) (lf 3959857203))) (node (node (lf 30238247673875) (lf 12953559197) (lf 132507192058063) (lf 98966515908636)) (node (lf 35736342700049) (lf 113263121064070) (lf 1148555360443547838) (lf 35736342700049)) (node (lf 7315234853) (lf 1540282755513368598) (lf 3260715) (lf 7315234853)) (node (lf 12685058213) (lf 13208364209916567371814) (lf 3277149) (lf 12685058213)))) (node (node (node (lf 1543577607) (lf 16711688375) (lf 62129454227497) (lf 3506535)) (node (lf 10330573011789929414664) (lf 96114251527134608856825886) (lf 1007715) (lf 125355600674856)) (node (lf 125906229502117) (lf 181425459019852) (lf 3547567) (lf 125906229502117)) (node (lf 91277957943850287122137102) (lf 14967087323) (lf 3277117) (lf 91277957943850287122137102))) (node (node (lf 110512261177481) (lf 1116998272919339160) (lf 136905372803301) (lf 3375481)) (node (lf 51129237069845) (lf 1581121) (lf 16577781943) (lf 126456051843126)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 3408153) (lf 26940786663461)) (node (lf 62126769446953) (lf 12913288357382577569822) (lf 3293511) (lf 62126769446953))) (node (node (lf 1946329107) (lf 33539064504349) (lf 15906676941) (lf 3342721)) (node (lf 8191075032088930599054) (lf 11953940561512800755716) (lf 16779149500) (lf 2031736)) (node (lf 483373) (lf 132505178595529) (lf 3326245) (lf 483373)) (node (lf 11289668611578937106450) (lf 13134568226422340206628) (lf 3490133) (lf 11289668611578937106450))) (node (node (lf 30238247673863) (lf 12684992669) (lf 132507191861423) (lf 1277980)) (node (lf 88521357598865) (lf 57729259986953) (lf 8523817073) (lf 88521357598865)) (node (lf 11879686309) (lf 729161) (lf 3522863) (lf 11879686309)) (node (lf 30239992635415) (lf 131407143297191) (lf 3211615) (lf 30239992635415)))) (node (node (node (lf 4765048839) (lf 12953493673) (lf 66528037642313) (lf 3309933)) (node (lf 14563877001) (lf 140200686117047) (lf 2056439) (lf 105565196386356)) (node (lf 30239724216359) (lf 1679437) (lf 3178765) (lf 30239724216359)) (node (lf 12819226791) (lf 6241869853) (lf 3440961) (lf 12819226791))) (node (node (lf 9887797121271134789636) (lf 8254890043) (lf 128108474212521) (lf 3506553)) (node (lf 51131384569877) (lf 4362575921) (lf 2056315) (lf 125357211287616)) (node (lf 26940786647049) (lf 6375989319) (lf 3277083) (lf 26940786647049)) (node (lf 132504104607919) (lf 122610177917086) (lf 3457353) (lf 132504104607919))) (node (node (lf 1677893637) (lf 11658630518499585720348) (lf 69826572574823) (lf 98966247473176)) (node (lf 18144022470681) (lf 1630279) (lf 2089087) (lf 139653278580836)) (node (lf 1532077) (lf 6241689621) (lf 3326247) (lf 1532077)) (node (lf 1482805) (lf 1062977070778040516) (lf 3473751) (lf 1482805))) (node (node (lf 3691175955) (lf 35738356244511) (lf 1080995317645164718) (lf 139648446742556)) (node (lf 29140078370853) (lf 99135754527527676485877768) (lf 211114689167424) (lf 29140078370853)) (node (lf 15906218149) (lf 5973286937) (lf 3424565) (lf 15906218149)) (node (lf 1396146124410372118) (lf 9076843046387410583718) (lf 3514795) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba635b840b0d71 0xa6e14d82a102c1 0x7a2150c64f0c11 0x176a304c1cd00c2) (w 0x194c2c346eb8ca6 0xa4408f81fa8ddb 0x15342b6810d02b6 0x140428385030a12)) (q (w 0xdec04a46ef800e 0x1bac29a46f180f6 0x7f237ac3710de7 0x135237bc083039a) (w 0xddc1b246f98992 0x194632986508df7 0xdca0a8c15103e1 0x1a9237ec3770106))) (q (q (w 0x1a4237fc6a9089e 0xfb2348c2250442 0xe0c36247018786 0x1994382c6d70e07) (w 0x1c2626484d88e0f 0x1c2e2ed86530ba1 0x1c22386c0f90d09 0x1c2c1b3470f84d6)) (q (w 0x1272388c37906da 0x582316c5190c5a 0x10d425e47138562 0x1b4c36286d7095e) (w 0x15fe31d857e8e2b 0x18ee30a862b0bbd 0x2b238bc64f0ba5 0x7aa124c3930492)))) (q (q (q (w 0x19821c9c5150afa 0x1986348865d043e 0x1b4238cc4c909ad 0x14bc043471b880a) (w 0x167c2bf81ec8a5f 0x70c0b0457f858a 0x1a841c186aa8387 0x64c0c781fa8b3f)) (q (w 0x35e07a80d68327 0x7aa2c3c58703f5 0x113c26e471d839a 0x143e28785328e3f) (w 0x1a4434f822b0d19 0x15c42fd85c88a67 0x582348c15b062e 0x11d4247472188ea))) (q (q (w 0x1c9613584d88e47 0x15ce0ad85130ae5 0x1362393c49b07b1 0x13340b0472984ea) (w 0x14c631a85308e57 0x1372396c64f0af9 0x160a397c3a708a6 0x7ac398c5d70bfe)) (q (w 0x175239ac3670e67 0xd9c39bc60b0c56 0x1324394473987b2 0xa9e15381608e77) (w 0x175a39ec4ad0979 0x3ec35e473f8bfe 0x1d0607a868481f7 0x18423a1c44709b9))))) (q (q (q (q (w 0x15c40ad46118ca6 0x14642ed83708ae3 0x7f428a85888e8b 0x1d1e38e81cd0afa) (w 0x3541a4839b0779 0x3f40a040d581b6 0xef626484ea8737 0x15b43a4c6350a0d)) (q (w 0x9cc0b0474b800e 0x1d242e3474d84ce 0x171a3a4c317000e 0x7340fd474f8c6a) (w 0x9a413b81608ea3 0x1d4e08283d884d3 0xd82288c5130a21 0x1782289c5150ba6))) (q (q (w 0x174e2c685158bfe 0x1d5620b81050281 0xf623abc2850ea1 0x4ca3acc105083a) (w 0x5820a5c1990296 0x174c0ff4199899e 0x1ec0e6836f0eb7 0x17062ff85c086df)) (q (w 0xd8229dc5170a75 0x174337475d859a 0x142428380068cdf 0x142628c85868a0f) (w 0x146635a82cd0d61 0x163a2b3c5170acd 0x18438e45878a2e 0x145e28b85848b1f)))) (q (q (q (w 0x56a2c2c74b02b5 0x171c18b456d8ada 0x9c413281608b8f 0x9c6315862884cb) (w 0x15f62be864f0a6d 0x1d52314c2a10b79 0xa842b1474b836e 0x1d8603081ea8ebf)) (q (w 0x19ba2dfc62b0b7d 0x72c0f8466f80c2 0x1d9622c83e08ec7 0x14da039c0730401) (w 0x140400347678e2e 0x18ac2b245018a06 0x1bc437983728a07 0x1d6c1b9456580f6))) (q (q (w 0xd943b380948de7 0x1de03b80988ed3 0x13b23b5c2830401 0xaa427a476d8992) (w 0x17fc30683dc89eb 0x1dc61c184bc8edf 0x13d2177c38305dd 0x174c1b944cf899e)) (q (w 0xbbc25e42038406 0x4ca177c4f30692 0xbbc0cf821d0462 0x1db2177c0230db2) (w 0x8e0118133033e 0x1acc351837b06dd 0x132427583ab0cca 0x8c11382df023a)))))) (q (q (q (q (q (w 0x1db2011c4af07ee 0xfdc2578023040a 0x4ce25784bc8047 0x12bc17780230db1) (w 0x502011c3f707ea 0x194c30342058ace 0x7ac24d83d685df 0xdbe1bd85648693)) (q (w 0xfd61f6849709d1 0x29e05280a70d21 0x12bc21483c707fd 0xdc43858364892f) (w 0x17fc30b83f089eb 0xdcc10185e10936 0x159639b83d48407 0x175a2f0c62b0c29))) (q (q (w 0x18ac30545d78ede 0x185637586368c17 0x2bc127461786e2 0x109420886c8815f) (w 0x18ae22784d6849f 0xdcc1ec82ef0bb5 0xbbe1e182e3059a 0x1a2edc4b307fd)) (q (w 0x106c36e45118a22 0xab4153470b8842 0x1cde1e183ee854f 0xfc22d0c5a30b41) (w 0x1dce171876f8786 0x5823bac19909d9 0xdb23bbc26d04c6 0x168c2a2477985c6)))) (q (q (q (w 0x175e2eb83608a8b 0x13cc27784750331 0xc5c3a785a68ef7 0x13f437245a785ae) (w 0x1c4c3bd474f89f2 0x133e259846d099e 0x1c4e26a84a507c9 0x6640b082a909dd)) (q (w 0x13c424f84f28efb 0x13ce203877289e3 0x1a3b5c0830ed5 0x1414003450d8a1a) (w 0x1e28580068a0b 0x56a028c52b00a1 0x15ac0ad450b8ad2 0x56e2b7815a8a57))) (q (q (w 0x65a0bac57502e9 0x15e40eb41978aee 0x92e2c8824a83af 0xc5a2b4c5c3062d) (w 0x172418b456b8b8a 0xc5e2e583168adf 0xe522bac5e50729 0x18141e243958bce)) (q (w 0x15e630183c48aef 0x12721e2c6010789 0x18cc24e45918c5e 0x1276318849c8b87) (w 0x131a2e2c649098d 0x192c26345c98c9a 0x131e32384c68b97 0x15d2125c6530495))))) (q (q (q (q (w 0x193c0ba45758ca6 0xe56327839482eb 0x14e22c8c64f0b21 0x17fc02845398bfe) (w 0x150e2d1854280a3 0x65a294c5a30a51 0x190c2d741978b46 0x16be32185f48b47)) (q (w 0x15a2285c6430a15 0x190c1e245698c86 0x153e322854e878b 0x14122f2c6450bd5) (w 0x191429545058c8a 0x15ae322856a8a57 0x156a2a8c6350aa1 0x18d42d9455b8c6a))) (q (q (w 0x154e31285528b67 0x16d22d4c6250b51 0x189400345b58c4a 0x56e312815a800f) (w 0x16da2d5c5fb0b55 0x17ec2f845b78bf6 0x14362fd850c8bcf 0x149a2b7c5fb0add)) (q (w 0x16742ab45278b3a 0x15062ce85408aaf 0x14722afc59d0abd 0x101c177451d8b3a) (w 0xd26082834885df 0x79a203c10507b9 0x1b1a2cec1050e4e 0x16122f5c4250836)))) (q (q (q (w 0x40c2f8c1d1039e 0x16722fac1ed03d2 0x7f22cec72d0542 0xffa2fdc2830106) (w 0x7f2097c12f096e 0x60c26c45ff8b0e 0xb8c353460188b6 0x11b424746038d42)) (q (w 0xaca312c4330c0b 0x13241de84ef034a 0x1aa420a86a48c5f 0x1b7c20a86e48c63) (w 0x1ad420a86b88c67 0x1b3c20c86de8c6b 0x19161bc83708c87 0x1a92300c60109a9))) (q (q (w 0x116a323c6a10832 0xd9a0bfc3a702fe 0x5ec39546498e2e 0x16120bdc4dd09b2) (w 0x13ba325c121024e 0x49439b464d8992 0x194e0ed80ae8c9f 0x1bc393c1d503f9)) (q (w 0x1cae1ce874280df 0x1a0e35d82a30d05 0x1a0c14e829f0d15 0x1540368094853b) (w 0x1a0e07e81f080db 0x1362345c3ab0779 0xb341804743866a 0x48c0ff47738062))))))) (q (q (q (q (q (q (w 0xa5c0ad859a8eff 0x9ec16347818476 0x43c28685548f07 0x15a430d844a8f0b) (w 0x1e260b4844a8f0f 0x1d8a3c5c2af0c99 0x741f8476381fa 0x62c0c387368f1b)) (q (w 0xac02f809a8f1f 0xf5c305863c8f23 0xfb23c9c3c30976 0x1e323cac33f068a) (w 0x14ec320478d8036 0x1e6613d81fa8f2f 0x1e6e192832b07b9 0x1e762e380550a0d))) (q (q (w 0x1e7e0f884a709b1 0x13523d0c32b07a9 0xc417f47a3888e 0x1de01380768f4b) (w 0x144a3d3c03d0181 0x115438c45138642 0x474104427384e6 0x6a40d785708f53)) (q (w 0x9cc15384ee8f57 0xa6c3ba47ad8992 0xfc23bac1c7037e 0xf0c204864f0682) (w 0x6840b047af824a 0x129426683ff07f2 0x68626e84d908aa 0x135a3d8c4cd09ad)))) (q (q (q (w 0x1ece0b0874d08aa 0x1cba284c5090ac1 0x6fc0b047b584ea 0x69423f41bf838e) (w 0x11fe3a18718838f 0x1d0e23a82b109d9 0x1836306873f06c1 0x4a6140812903f5)) (q (w 0xd8e16a805f06c5 0x137c1fc802307f5 0x12d43b64023895a 0x1ee622784d48f6f) (w 0x1dd6259846d0ee9 0x1eee34b84150d35 0x1a623dec0830c89 0xb5a3dfc693081e))) (q (q (w 0x175a3e0c5010b4a 0xf1c1f045d7859a 0x10a41e383de8f87 0x1f1e03d83708f8b) (w 0x1f2603880790a21 0x19323e5c31706e2 0x1bac1b947cd895a 0x15962b283668f9f)) (q (w 0xdca3e8c38d06c9 0x16c04a47d380f6 0x1f5602e836e80b7 0x12ea3ebc73103d1) (w 0xfe23ecc6eb0c6e 0x11c06d47db85da 0x12cc23684ea808f 0x1f7603281e881b7))))) (q (q (q (q (w 0x12ea3efc26f09b9 0x1f643e947e186f2 0x132413684d68fb3 0x17fc2f147e388b2) (w 0x1f9626487428bff 0x1f9e316857b03d1 0x12f21b4c39d06d1 0xf823f4c4af085e)) (q (w 0x71c27747eb83de 0x1c220e3c4ad09d6 0x13243dc44eb873a 0x1fbe20d84ba8fdb) (w 0xf8a3d8c44f0f61 0x1f5c1b347f1878e 0x1fce12886088faf 0x1fd626482750c55))) (q (q (w 0xf9a3fbc3570925 0xbc41c247f981fa 0xf541ce87a28ff7 0x1ffe0f185908ffb) (w 0x822400c6390fc1 0x1bc2401c4b5055e 0xaa4329480580c2 0x9f402685848ca7)) (q (w 0x201e0fd812903fe 0xbf20ddc1bb0385 0x70e27982e30272 0x202623684b30801) (w 0x18433987290d3d 0x5408d467380ba 0xf841ef817d0237 0x1c7c26a84a51017)))) (q (q (q (w 0xf1c097480d889e 0x1640338510825f 0x1ede15387b6901f 0x5823e3c6eb0f8d) (w 0x13540c18811849a 0x37c02d418389b2 0x37e216812e80b7 0x4be252826f09ad)) (q (w 0x1544042877f0219 0x15462b8856d0a1a 0x1bac0ff801f06e5 0x21432086370b0e) (w 0xcee19d82ea8eff 0x1e5e04a87970975 0x2002187c35b061d 0xdc2400c3650e2e))) (q (q (w 0x45c3b2475b8eb6 0x1d96259876c822f 0x12cc277481388da 0xc0e18183e2902b) (w 0x8a3fbc4730fed 0x145c30c481788da 0xe4e1c985628c33 0xd9240cc1dd015d)) (q (w 0x10bc40b481b8e62 0x2076128872a902f 0x1eda40fc01505b5 0x208e22a882188da) (w 0x1e4a3b7c4050edd 0x132423f4793880a 0xbbe1bb82ee88ff 0x1eb23b9c41d0ee5)))))) (q (q (q (q (q (w 0x128420047ad896a 0x102432743fd87fa 0x193e1bf87728803 0x13d2289c3230a25) (w 0x10dc406477386f2 0x104420d86da901b 0x1d4e1e18752904b 0xd9a127c24f0f7d)) (q (w 0x207420347bf8ffe 0x1c5c150859d0eba 0x1ffe20c84bb0c72 0x8ec026878d0b09) (w 0x5040f581e70312 0x159c28b875103fe 0x161609281cd0b0e 0x16140a0816703cd))) (q (q (w 0x4940e685670a2e 0x65428481408b0b 0x100409284090f1e 0x1e34026850c8a13) (w 0x7ac1ec81ff0022 0x158439682a10dda 0x4141e181cd0ac6 0x7aa413c1250812)) (q (w 0x73428b85850016 0xc9c24187888b0b 0x161430783d907ae 0x186c41381430282) (w 0x49420485710a16 0x4140e685090786 0x13142e145098802 0x170c19387868b87)))) (q (q (q (w 0xf5c24181690a12 0x1ebc2c2860f07b2 0x10240a181410802 0x11a20b4c3c3024a) (w 0x120e311856d0892 0x7aa2c2c5770c59 0x1cc40f6410b8216 0x135c1ce825106ca)) (q (w 0x1ec27a45c389aa 0x132c1d287288c37 0x209e183848c8c47 0x16fc30581c307b1) (w 0x1d742e885d50c22 0x13720e1c3c306ee 0xcc440f43338666 0x12d43c545bf87c2))) (q (q (w 0x1bd637a80948f17 0x8ee11d823d03f5 0x1a52414c2e307d9 0x20ae35986d30802) (w 0x25a414c3c31051 0x132440a482d80f6 0x132425a84aa905f 0x20c620d869c8957)) (q (w 0x1c4419c2e70e91 0xeda41ac37106da 0xdca41bc56b0bee 0x7540ff483985c6) (w 0x14b4034483b80fe 0xcf417f40698a02 0x43a296c2e106da 0x1543c2483d82ca))))) (q (q (q (q (w 0x25c0b2805f00c2 0xc41bf81450286 0x1ec30b87ee82cb 0x18543f0437d86fa) (w 0x214034437f8c8a 0xd2230ac07b00fe 0x190431c85170542 0xe061c080610976)) (q (w 0x3140d181811021 0x30e06c80d70186 0x31603a83af06e1 0x35e28885b905d5) (w 0x26404a801900be 0xb4c1b340d980da 0x16c42b5850500be 0x804037801f05d6))) (q (q (w 0x1bac3e980d90196 0xebc2c3853b0e2e 0xdfc32086390c6e 0x1a4206cc0750fc2) (w 0x13520d1c3ad0762 0x262169c60108b2 0x112a30bc07501ca 0xf0c3a983d7064e)) (q (w 0x140428d4785820a 0x204625683bc8a37 0x17441fc07b0de9 0x13ee27d86d49083) (w 0xd6424648438db2 0xe9418e484588a6 0xfba424c3a7108f 0x18440ff884b8936)))) (q (q (q (w 0xcc4199484d8b0e 0x213e1bd83708667 0xb8c172880f0aed 0x14be282852e90a3) (w 0x1bd607280750de9 0x1f72429c04d00d1 0xb2c3a447dd84b6 0x73403d81fc90ab)) (q (w 0x216621383fa90af 0x16ce2e385b305d5 0x8163f782050c81 0x1ca42dc1250ea1) (w 0x1844004073824a 0x217e29d809690bb 0x1422430c1250289 0x216c0f3828d02e6))) (q (q (w 0x1844376872d039a 0x158c15083d70ac2 0x142620483c3020a 0xf7a431c07b06fd) (w 0x802432c3e10236 0xf5a433c76f06d6 0x822434c16b02e6 0x146c01942b5856a)) (q (w 0x494433837c8067 0x18dc30886410b0e 0x146e325814086fb 0xbea433c0fd03d9) (w 0xfc2314c3d50c52 0x6bc0a3486b8c96 0xb541ec486d8202 0xba43b7486f820e)))))))) (q (q (q (q (q (q (q (w 0xec418b4871824e 0x21d6018830090e7 0x144243bc0190fa5 0x90c0554879803e) (w 0x5040e587a88157 0x90e28b856703ce 0x1ea613d811d0ea1 0x15a443dc5e90745)) (q (w 0x9c03c809690fb 0x220600f814490ff 0x214a441c2eb0032 0xde41bf836d003a) (w 0x22163f086370dd6 0x221e07280750f2d 0x220c444c3150745 0x22362dc85f31117))) (q (q (w 0xdca447c7c106c1 0x22463e4851105d2 0xc5c16b838d06c1 0x91c2ba48938b5a) (w 0x13141ea862d06be 0x18841e188350896 0x1bac02a805f1122 0xb443d08360848f)) (q (w 0x514123864a87ab 0x1bac1b8808f10da 0x1f3a123c05500be 0x171c16282e7011a) (w 0xe442638245047e 0x1e863d686d8898f 0x5141b983eb1056 0x8f41628093011a)))) (q (q (q (w 0x131c31681d70482 0x159c2d082470756 0xf540ef86eb0c82 0x18e438b82a10786) (w 0x17c283850d06f2 0x1f8431b861110e2 0x24e02a84f90da6 0x1cdc3b7834108d1)) (q (w 0x189c3c48793026e 0x13e409bc78f0c42 0x18dc30886eb1122 0xf0c1ea805500be) (w 0x1f8431c87170542 0x200c342423d86f2 0x47441582418db2 0x75c0ac84690e6e))) (q (q (w 0xc541c7862d0396 0x14342f986270746 0x77c30886eb1122 0x17a2123c4f90786) (w 0xcfc1d183b70b5e 0x1c442783730fa2 0x18dc37584f9048e 0xb541b28325110e)) (q (w 0x1f8431c871706ce 0xe3c316424786f2 0x1844438824687d7 0x20d2123c7e10c6e) (w 0x1e5c3e483170f2a 0x21c412380eb073e 0x18dc30886eb0786 0xd9c16a8365064a))))) (q (q (q (q (w 0xde43f086390e2e 0x13f436a42478902 0x91e3698247098f 0x1f442d7c5f30745) (w 0x1bac1b9836d0f92 0xd941b383250c6e 0xc323b7c6390e2e 0x12cc1de47898712)) (q (w 0xc3c32c478f88da 0x3ac04d802d0712 0x12e43c482df0ede 0xb24320853b0116) (w 0x1f8431c871706ce 0x1dba187c43106f2 0x3ac2dc85f31116 0x9404b809b0f92))) (q (q (w 0x19042b3853b061e 0xde41b28367064a 0xfa43f086390e2e 0x1c5c1b382d5059a) (w 0x131c1bc87e10c72 0x1dbe3d086b2861f 0x1e2416f836d0756 0x13e4161809b004a)) (q (w 0x14ec218808b0972 0xb2431b86eb0c82 0x1f8431c871706ce 0xc3c0db86d506f2) (w 0xb343624247848e 0xde431c871706ce 0x15a2123c2470fc2 0xc3e192887b067e)))) (q (q (q (w 0x1c5c3e8836706ca 0x3ac1bc87e10c72 0x1ac42783730f2e 0x1f8431b86eb048e) (w 0x24c123c69506f2 0x120411e83e90902 0x2202049c4c7048e 0x1f242888373004e)) (q (w 0x1b4c1578812847b 0x13e435986850db2 0x1dba123c37f00ea 0x91e12383ab09f2) (w 0xb94289838d0f39 0x18e438b864f0eba 0xcfc02f863f0b82 0x24c12384c68a27))) (q (q (w 0xb441b040938d2a 0x49441d8748848f 0xb5443b85b30c9f 0x20b43e88325059a) (w 0x14ec2c3836506ce 0xcfc31c87170c82 0x1ec42783790fa6 0x1dbe3f086370dd6)) (q (w 0x120c2b681010f25 0x141c13e8281050a 0x1844438837d0802 0x144c06b44838c6e) (w 0x144e02a805f067e 0x9c10082bb0289 0x120c28980770246 0x161c3b7805f00aa)))))) (q (q (q (q (q (w 0xcfc32085670a76 0x1ec42783790fa6 0x1a543f086370dd6 0x82c35e40778126) (w 0x1aca049c0770d66 0x61c09642bb8416 0x50a241c143028e 0x9c1b98793803e)) (q (w 0x31414b479580f2 0x139c18b81d30b32 0xf540ff8505032a 0x21c41be84011122) (w 0x19042c383c3024a 0x184431c82a10e2e 0x213c1bc87d3067e 0x1f8431b86eb00f6))) (q (q (w 0xdf63b7805500be 0x14ac0d18599052d 0x40406c818907aa 0x80424d81d3028a) (w 0x1dfc013879505ca 0x161c1be85130246 0xa8438b86410ace 0x1f4c19f876f0c72)) (q (w 0x1bac03d884f06f2 0x1dc04987e10c6e 0x38c055805080ef 0xd403781d501d2) (w 0xc5c2a0851d0a22 0xc9416682d510ee 0xd9c378882d0fa2 0xde43e9833f06ca)))) (q (q (q (w 0x20ba01ac07b109e 0x1dc34a406f8546 0x43c0ab81d680ef 0x15541c784830c5a) (w 0xc417087cb0ab2 0x1f04282850d0aee 0x1e4038807b0f92 0x24e19286eb06da)) (q (w 0x902071c11d07fd 0x1fd435d40e983b2 0x75e35a86710d72 0xb0c0a340e981d2) (w 0x1f0400680130f22 0x3ac1d1424185c6 0x17942db82eb062a 0x1e4424185590aba))) (q (q (w 0x24c167800d0026 0xd9c19286bd0482 0x159c29d81df06ca 0xdb431c87170c82) (w 0x1f8431b86eb06f2 0xdfc03c807100f6 0x5140aa812c8483 0xdf6241883d021e)) (q (w 0x5540b582990589 0xa6641e810f02ae 0xa640a1811d01d1 0x155435e84fd09f2) (w 0x23c282850d0b32 0x90402e805f011a 0x159c2d0807703be 0x1c403d806b0c82))))) (q (q (q (q (w 0x1f841bf807500f2 0xdfc03d82ba81d3 0x24c17187c08483 0x1bac1b6807900e2) (w 0x9040744093864a 0x1e9419e831681d3 0xdac03887c90f82 0x51c16186bc8483)) (q (w 0x1e4400685670026 0x1f4443f83250482 0x1dc31f85c106ce 0xde41b286410a76) (w 0x3a43f086390e2e 0x169a1ffc07b0576 0x25c19f80310056 0x1f4419283ff06e6))) (q (q (w 0x1dc1bc836506ce 0x18e438b86410a76 0x3a43f086370dd6 0x17a402e83a287ff) (w 0x1e402f80550a02 0x13e435e4513871a 0xc442dbc3b70a3b 0x1d4074838d0a26)) (q (w 0x17c02a85050bee 0xd52289c07907fe 0xa640a381b5036e 0xc541d687a50d7a) (w 0xdac03a82410f82 0x14342aa85cd0b32 0x77c03d80790a0a 0x17dc03a85b68533)))) (q (q (q (w 0xc4418980790a0a 0xde428983610532 0x19042b385a100ee 0x18fc2e086390e2e) (w 0x15402f80e90fc2 0xaec1ff808f011a 0x20f43ca408d80f6 0x23e2ab823d0a22)) (q (w 0x15404785fd0b6d 0x1dc320856700be 0x2341b9833f03be 0x3a41c686370dd6) (w 0x8f61bc87e107fe 0x1ee413a84c90cfd 0x13f436a86d10e3e 0xed41ce805d0d7a))) (q (q (w 0x1dc1ff80e9047a 0x15642aa837c847b 0xb9414cc5050a1a 0xc4c449803105c6) (w 0x18e438b84f9076e 0x23c2fe8373067e 0x18dc375805f00aa 0xde43f086410ace)) (q (w 0x144c0f982368a27 0x3a404584b90d7a 0x77c03b83ff011a 0x1e5441e8882846f) (w 0x165c280855305d2 0x144e04785b90b26 0x494430883d0285 0x154e28680d70aaa))))))) (q (q (q (q (q (q (w 0x1ac22cbc4390f11 0x1b4436c85970f5a 0x18b22cbc4b90daa 0x22c2cb45998b92) (w 0xd8401282c905be 0xdcc27e86390e2e 0x185c01886370dd6 0xde43f086410a76)) (q (w 0x165c092876a8b2f 0x185c018802701ae 0x8f411b83b50d7a 0x190429d858700ee) (w 0xffc02a805f0756 0xde40468373067e 0x3a43f086370dd6 0x1dfc3b18794804f))) (q (q (w 0x18dc37586410ace 0x7fc273884a846f 0x8dc06b81250402 0x161c11ec2bb04d6) (w 0xcfc1c683b70c22 0x1bac04785fd06e6 0x1f8432085670c6e 0x16ba2cbc37903be)) (q (w 0xe342cb88750646 0x14c31f85c106be 0x17c02a808f00ba 0x19042b386370dd6) (w 0x165e1bc81df0fc2 0xb5c189823d076d 0xdcc19f86110b0e 0x1bac04785fd0b5a)))) (q (q (q (w 0x77c32085670c6e 0x1f8431c871706c2 0xeb418b423d86f2 0x51c0b680488b5f) (w 0x18b40e985710362 0x1142d783b70722 0x1554079837d023e 0x59429185490ab2)) (q (w 0x2642bb85050a1a 0xb8c16582f305ca 0x165c1b0823d0062 0x18e438b85290a76) (w 0xdcc19f805d00a6 0x17c02a808f0bfa 0x19042b386370dd6 0xadc1bc81df0fc2))) (q (q (w 0x6c638786ba82cb 0x3f423481b30281 0x126c2b881f107de 0x7fc147828b0396) (w 0x364286812500e6 0x9ac10581b1046e 0x23c31386110b0e 0xde40ef86410ace)) (q (w 0xe743f086370dd6 0x141c19185c68363 0xd7c0d882e510ea 0x17c029863f0b82) (w 0xde4062837300aa 0x6c63f086370dd6 0x82e0a1883d0289 0x9ac12f868302e9))))) (q (q (q (q (w 0x15c41f784690366 0xa3c14581cb0936 0x494039850d03fe 0xca415d80d905d2) (w 0x161c16b8513064e 0x189c2d683730c22 0x159c31b86eb011e 0xd8415b81df0c82)) (q (w 0xde43f086390e2e 0x8dc1658316846f 0xed406281b106c2 0x14c31c871702ca) (w 0x23c1b9833f00ba 0x18dc375805f00aa 0x77c3f086410ace 0xffc046802706f2))) (q (q (w 0x9e34a807701d2 0x1de00682f50f81 0xcfc00682f50b4d 0x1f44046c373012e) (w 0xd941b38325109e 0x316325874a811f 0x1a8a074c1910289 0x9c11c416580c2)) (q (w 0x13720d8c4b90116 0x4140f6844704a2 0x8de28b86a30702 0xde41b2839d0c82) (w 0x8e63f086390e2e 0x6ac0a2818f0091 0xe3c31681cf0ae2 0x1261d1803f01e6)))) (q (q (q (w 0x3fc024839f0f95 0xbcc17085790906 0x1dc3e0809b05c6 0x159c29d82390126) (w 0x1d403d86410a52 0x1f242f9850d056e 0x147c28285590a92 0x1bac1b680710a02)) (q (w 0xc941bf80790c6e 0x1c5c1bc836506ce 0x1260b287e10c72 0x59c130850b0b25) (w 0x1d840f681cf017a 0x51c0c382b70d46 0xd941b380130286 0x12402f802b0f22))) (q (q (w 0x159c29d83790362 0x18e438b86410a2e 0x232024c0270fc2 0x1f4443f86eb0482) (w 0x2361b28367064a 0x2341b2839d046d 0x18e438b863f0b82 0x1f8431b86410a76)) (q (w 0x594024802706f2 0x9c351408d804e 0x15641f68482804f 0x61c348852b068a) (w 0x73c0b38143028e 0x9c3b081ed0936 0xc94009836b028e 0xd9c3e8882d012e)))))) (q (q (q (q (q (w 0x402f802b06ca 0x14ec1bc8049011a 0x1c5c32085170ace 0x1f8431b86110c72) (w 0xae2188788804f 0x1b62024c0270d29 0x2361ce86770e76 0x1992049c39f0d46)) (q (w 0x83c35940f38092 0xc5c288807f0357 0xb5400e8365064a 0x1f8431c871706ce) (w 0x1d0c3a641b186f2 0x132427e84d90daa 0x1acc3de8685046f 0x1b6436984b3041e))) (q (q (w 0xdfc0d882e70d7a 0xe7431b86eb06da 0x1c5c1b2851d0126 0x3cc1bc87e10c72) (w 0x88435140938d46 0x24c02481b18cca 0x15342ad837c8127 0x82a11cc5690b8e)) (q (w 0xdf211ec62d03ee 0xf142bb854d0abe 0x1fc0d586a28483 0x97e00e83250f82) (w 0x904316838f0471 0x8f2027c299009e 0xc5c2bb8555071e 0x13c03f85110a1a)))) (q (q (q (w 0x97c17082f505c6 0x75a027c01d064a 0x34a0ebc39f041e 0x10c07080a704fe) (w 0x14c429383a3010e 0x171c18b86910bd2 0x29406940438ad2 0xe8c04380e104fe)) (q (w 0x15742f2852b0a1e 0xd0c17384830ab2 0x61c00e81d70086 0x6dc0d781b50286) (w 0x10ac4044043828e 0x1b1436c86d30daa 0x1a8c02181250da2 0x50c08e86bd036e))) (q (q (w 0xb3c0068013028e 0x159c1bf804f0006 0xb7c19286410a8a 0x1f8431b86eb06da) (w 0x50a021c51d06f2 0xb8c09287c10026 0xb843a4404f80ee 0x10c1b34087859e)) (q (w 0x1f8431c871706ca 0x124049866506f2 0x1b54135871e8087 0xe7427b86a30da2) (w 0x1a8c38786d8814f 0x29e1ce80a703af 0x8e621583c70bb5 0x1c5c1b280a70085))))) (q (q (q (q (w 0x24c1bc87e10c72 0xb9c09086908087 0x1fb439486788127 0x8e437040a78992) (w 0x1b52090c6dd0d96 0x1d2211cc4f70e3e 0x8f6031839f0742 0x20220d5c1ab0cc9)) (q (w 0x1b5436282418862 0x404173857684bf 0x504316823d0ada 0xa040fa81f90b96) (w 0x2fc05d82c504fa 0x14342838511073e 0x2ee00e804d00c6 0x8dc05fc4b30da5))) (q (q (w 0x1b64342823d05ce 0x7402687bd073a 0x18dc1bc86eb06da 0x6ac046837f0fc2) (w 0x10c024851d0d7a 0x13a427b8466811b 0x3ca11bc3150982 0x7b2145c51d0442)) (q (w 0x1a8a147c0ff04b2 0x59c0f6428b8516 0xa3411b429981fe 0x13c377808702b2) (w 0x41407f86270f82 0x73403f871d0a22 0x190428b85670b0e 0x1bac1b6801d0ca2)))) (q (q (q (w 0xd9c192837f0c6e 0x18e438b837906ca 0x130431642378fc2 0xb34165808710a2) (w 0xd04233437d80b2 0x130c0fd84e9024a 0xe060ac828d03a6 0xf9c1e384390c05)) (q (w 0x5cc22543c587ca 0x4141a481ed02e7 0x1c74081823687df 0x13a40c580e8846f) (w 0x18b40e7856d052a 0x120c2bb838f01fe 0x1f0403b82e3010e 0x145c2b384f707de))) (q (q (w 0xc9432882a10c82 0x18e438b836506ce 0x156428886210a0e 0x1bac1b6801d0a0a) (w 0xdfc1bc87e10c6e 0x1bac1b6801d0a5e 0xdfc1bc87e10c6e 0x101c40e859c81d3)) (q (w 0xb8c241418b86c2 0x12c019429585ea 0x59c0b8814707ff 0xa3426184e882e3) (w 0xd041a1817104c2 0x141c2ca833b01ae 0x3fc0b881e6880f 0xa44146856d008a))))))))) (q (q (q (q (q (q (q (q (w 0xc4419080d710b6 0x203c2d6837d05ae 0x16403385070a4a 0x13dc1c0437d839a) (w 0x73407f86ee8703 0x7ac0e880e88857 0x190428b810505aa 0x1f8431c871706ce)) (q (w 0x94411c446786f2 0x3a40e881e90473 0xe7432085170206 0x18e438b837906ca) (w 0x3a623386d10fc2 0x1b44074823903d9 0xe74320851708ce 0x18e438b837906ca))) (q (q (w 0x190428b82370fc2 0x85435940e98fc2 0x41421542378cca 0x2843fd84068473) (w 0x51c0a08025024a 0x8e40f3826102ce 0x1ef40e6838101e2 0x3ec2a58595046e)) (q (w 0x19dc28385b90c4e 0x1940338059101e 0xa2c33280e900a6 0x12425c851d056e) (w 0x145c2b3858700d6 0x7432886410a52 0x1f8431b86eb06da 0x982074c37f06f2)))) (q (q (q (w 0x156c24140fb873e 0x24e0a1856d0126 0x1aec28c87ed0d71 0x1b7441186f88517) (w 0x1b521c0c6df0db6 0xa2c1c08713089e 0x644243428b8592 0xa2c0c8c1ad028a)) (q (w 0x18b422681cf0ae2 0x21c1798579071e 0x1dc3e082f105c6 0x18dc07e810501fe) (w 0x18f413886410ace 0x1434192839d0fc2 0x34a03bc5110c42 0x63c0c680bd0172))) (q (q (w 0x12143aa857104c2 0xd241f7886909fa 0xa5424d81cf0f82 0x156403b81eb03da) (w 0x141428686210b2a 0x159c29785110a0e 0xa8432085170a8a 0x1c5c1b28367064a)) (q (w 0x1bac1b6801d0c72 0xdfc1bc87e10c6e 0x136426486d880ef 0x7440f48251017b) (w 0x164c07d428b873a 0x61c15f850b0126 0x50c0a381cf0532 0x40c00681eb03da))))) (q (q (q (q (w 0xa2c00e832500ee 0xd9c31b86eb06da 0xde431c871706ca 0x1f8432085670a2e) (w 0xb8416b407786fe 0x17a42f785690b52 0x10a049c3250746 0x1de074804900ee)) (q (w 0xa1c01980e70589 0x141c3d5856d028a 0xe0435a40fb8a1a 0x3ee32580fa830f) (w 0x1b5436887ed0db1 0x13f41ce81050517 0x133415a86ba8533 0x1b543dc87ed093e))) (q (q (w 0x61427e82b7030e 0x1eac0a0811d025a 0x17220c3c1cb039e 0x79c3168253071e) (w 0x18dc1718851030e 0x1f8432085170ace 0x14142ac850d101e 0x61e1ce805900ce)) (q (w 0x1fb424f82090d75 0x12d412142b58f72 0x90e27e874f0d72 0x9ec12182b50da1) (w 0xcc08e80e7058a 0x7843d581470282 0x159c2d081cb039e 0xc4444642438a1a)))) (q (q (q (w 0x94c0a0864b01ae 0x90c0f382bf04b2 0x1640338065030e 0x1f8432085170ace) (w 0x31e1ce80c7101e 0x1e6c1ee81730b39 0xa840358299018e 0x19c29787e10c72)) (q (w 0x74407862100b2 0x121a063c4fd06be 0x564180846b027e 0xe8c2e4832b0646) (w 0x2144316838f09fe 0x17cc03282e105c6 0x78c1af86570c4e 0x5ce25a8208827f))) (q (q (w 0x61e338826f0d5d 0x136433b826f0d79 0x194121c6d90992 0x6b42b64299873a) (w 0x31c14c42b58366 0xf1c134867a818f 0xa66227862b07ca 0x13f416486d10daa)) (q (w 0x12fc262856d030a 0x214416585c70c5a 0x18dc03282e105c6 0x78c07f80fd0fc2) (w 0x113c21c83e68703 0x1b4436286d507bb 0x164283838101fa 0xd84164801d00ce)))))) (q (q (q (q (q (w 0x1f8431c8717018e 0x3ea1c0c4fd06f2 0x73c0f087ab02ea 0x94c28d40fb8a1a) (w 0x3ec0f382bf04b2 0xc44193832901ae 0x16841c082950f82 0x14bc32085170ace)) (q (w 0x19c00e85050ab2 0x1c5c063836100b2 0x3ee1bc87e10c72 0xb1418b80cd0729) (w 0xcc09680e705ce 0x112c0a3814102aa 0x73c0f083d70f56 0x159c2d084990936))) (q (q (w 0x1884286852f0c82 0x41400e85050ab2 0x12a073c6390542 0x15b4019833b031e) (w 0x51c0a08785007e 0xafc160825904a6 0xb3416880e703ce 0x19427e80fb020a)) (q (w 0x190429485170ace 0x203c31085b90542 0x16400e85070a42 0xdb4063836100ce) (w 0x1c5c1bf86370dd6 0xfe1bc87e10c72 0x13fc22681910ad9 0xb2c2e3862d098a)))) (q (q (q (w 0xb8417a82f310a2 0x121a063c1e301fe 0x39e15a856d08c2 0xfe01f82370d79) (w 0x120a07dc29f0d79 0x12401f412d8066 0x1a8a01fc07701d2 0x3340604175811a)) (q (w 0x9740b680cd858a 0x646070810f107a 0xb1412e82550c95 0x504019804b019e) (w 0x302025c0e1028e 0x12c15f87ab014a 0xc44190832901ae 0x15540c882950f82))) (q (q (w 0x141428680e10ab2 0xd8400888530a5e 0xadc01f804902ea 0x159c2d08077009a) (w 0x1c5c32085290a86 0x1bac1b6801d0c72 0xdfc1bc87e10c6e 0x1a9c13d88128097)) (q (w 0x1aa41a182e701a6 0x23405b823d0d5a 0x19042a2804d01d2 0x18dc375836d003a) (w 0x2361bf83790fc2 0x2de13f82870ad9 0x1040c780330289 0x95405a856d01a6))))) (q (q (q (q (w 0x141c05b80e1058a 0x6d405287a68083 0xb4402082bf0f56 0x148404683610eba) (w 0x14bc283850d01c2 0x124007810110a6 0x13427e82b7007e 0x15142b385a100ee)) (q (w 0x18e438b86410a86 0x18dc375836d003a 0x12c1bf83790fc2 0xadc01f8174801f) (w 0x97401d80cc811b 0x1340a380410066 0x4dc096403b81c2 0x14142ac803b036a))) (q (q (w 0xb44429852f0a22 0x2341b0875d0022 0xdb400e804b001e 0x150c38b86eb0c22) (w 0x1342d085670a8a 0xdfc32086390c6e 0x1241bc84fd0fc2 0x3e01f807701d2)) (q (w 0xfc35e82bb0d45 0xc44444400f801e 0xfe1ff81448077 0xd7c3a9803b01ad) (w 0x17cc03380650542 0x13143164041901e 0x21c2bc83ea8097 0xd941b38105064a)))) (q (q (q (w 0xb8c0e683790e3a 0x1d4409c830080ef 0xe8c13e8323011b 0x2144316838f0b92) (w 0xd7c2f981cd020a 0x50408f856c814b 0xafc12c8253016f 0x65a066c1cd03ce)) (q (w 0x1eac140811f0326 0xb2c04384c50aa2 0x29442883610c5a 0xb84171846500ee) (w 0x18e438b858706f2 0x143431b863f0b82 0x145c3ee85110c4e 0x4140e687e10c82))) (q (q (w 0xc943e040a581fe 0x201a067c36506ce 0xec44740d3824a 0x4b606b80e18622) (w 0x3fc05280cf01a6 0x13f43ee80cd020a 0x145c2b3858706f2 0x73431c87170c82)) (q (w 0x14442f985070fc2 0x336082813e814b 0xe3c09bc23f0b91 0x18b43ff8850827f) (w 0xd7c06681e7027e 0x1704320851706f2 0x73431e82710c7e 0x15b2066c7e10c6e))))))) (q (q (q (q (q (q (w 0x18b408f8167047e 0x15e40a1814703ce 0xd843ae82f5018e 0xde41718077019a) (w 0x1c5c32085170ace 0x73431e82710c72 0x143428387e10c6e 0x29428886570c42)) (q (w 0x1c7408280ce818f 0x3e413782c6819b 0x3e611a86850cee 0x194052839d0485) (w 0x18e438b80c7019a 0xde43f086410a2e 0x64626983e4831f 0xfc0d380f90d79))) (q (q (w 0x13fc0738159008a 0x149428886570972 0x9ec283854b01e2 0xca406b812510b6) (w 0x1f041888321064e 0x41407f818f06c2 0x159c2c3808303e6 0x77c31e82710a52)) (q (w 0x31c0668065014a 0x190428b86390e2e 0x12403f80850fc2 0xad40a0403f86f2) (w 0x49409640e78476 0x17cc28384ff01ce 0x1a12073c5110cae 0xb1c36c80f98546)))) (q (q (q (w 0x121c0d382350e1a 0x98411f862d079e 0x5c412884ff0d7a 0x35c19d83410686) (w 0x39c020816906c2 0x194078803f03ce 0x165405280c7019a 0x141c2dc86570a96)) (q (w 0x1241bc84b90a22 0x214041807f03e6 0x14a428b85670b0e 0x184431c87170c82) (w 0x7340ef863d04e2 0x1c7201fc7e10c6e 0x2da020c0670206 0x79c12c82530f56))) (q (q (w 0x4e43a840a5839a 0xc8c122808c816f 0xd7c1c783a30b92 0x512046c0650be6) (w 0x154408f87510312 0xbd41658317098a 0x73407f808d06c2 0xbd40a3408d85c2)) (q (w 0x4fc130836102ce 0x73404681e7047e 0x734428862d00ca 0x17cc070408d8b2a) (w 0x10401f40c78a22 0xfe3f086410a2e 0xf1c3a687e50d0d 0x113c1e281910942))))) (q (q (q (q (w 0x1b6436a86d10c56 0x7dc31684bf0516 0xbd41798145090e 0x11ac11e83610592) (w 0x43c41e815502de 0x20c31b837901fa 0x18e438b86410ace 0x189c3f0863d04e2)) (q (w 0x15e417085550a22 0xb8c042807f0a1a 0xbd411e8360819b 0x92431640e1828e) (w 0x50c01e81f70182 0x5d41b082f50596 0xadc15f81b50586 0x14f429085430106))) (q (q (w 0xb8c28685790a0e 0x221417080cd01c2 0xdb4074803f0086 0x159c31c87170dd6) (w 0x18dc03f80850c82 0x124007837f0fc2 0x131418b403d86f2 0xd840e982cb0c5a)) (q (w 0x13fc0d6823d0ada 0x144432b8507007a 0x384171850d0af2 0x10c44282e1019a) (w 0x1bac1b680e9007e 0x19042b386390e2e 0x1f8431b807f010a 0xde4024800f06fe)))) (q (q (q (w 0x6bc0d984fe807b 0x159c06680e1007a 0x221431c87170c82 0x195c074803f0086) (w 0x1fc02480850a22 0x1bac1b682e106fe 0xde400787e10c6e 0xf411e875c807b)) (q (w 0x1c5c042807f05c2 0x10c02488850c72 0x18dc375836d007e 0x3a41bf83790fc2) (w 0x2ec27f403d801e 0x1f042268361090e 0x35c19d83110682 0x16e40878141024a))) (q (q (w 0x155428886570c42 0x336042807f0a1a 0x2b401980ed0181 0x1f0418883130aa6) (w 0x18dc1bc80bb06c2 0x150c2b385a10106 0x1f8431c87170c82 0x21403f85070a7a)) (q (w 0x3060d886bc815b 0x55c0b5816d015a 0x1bac1b68885019a 0x18e438b863d04e2) (w 0x18dc32085a10ace 0x2b61bc837f0fc2 0x35c2bc83150b31 0x2b40a0812503ee)))))) (q (q (q (q (q (w 0x159c2d080cd02ae 0x9c431c87170c82 0x18dc375836d0c7a 0x144444283790fc2) (w 0xdfc042807f0a1a 0x6d40dc84fe815b 0x38615b8174819b 0x18dc375836d007e)) (q (w 0x3c1bf83790fc2 0x75c35e40e781d2 0x1f041b0839d01ce 0x33401985530622) (w 0x1c5c3208567015a 0xdb401f80430c72 0xde43f086370dd6 0x1fc288865701d2))) (q (q (w 0x3c1bf80850092 0x2d416240ad807a 0x3b424c81f50aea 0x74c02540b581a6) (w 0x2d427f84610ada 0xcc080823d062e 0xf0c430820507aa 0x184406b81250802)) (q (w 0x12e28886570a0e 0x7d40fb81970ad9 0x97c41540b583a6 0x3360fd811d0db2) (w 0xb7c0f985c9048a 0xc5403f80850a22 0x39e1bc836d0682 0x3b42b682550589)))) (q (q (q (w 0x504019811f03f2 0x39c31683d1028e 0xd042838611016a 0xf4056804b0686) (w 0x1fc04285870542 0x159c05d836109fa 0x10c44286410b42 0x18dc375836d007e)) (q (w 0x1c5c02480e906fe 0xde400787e10c72 0x7e407682c48097 0x97443681410066) (w 0x21403f804b0202 0x221432085670b42 0xdb401f80430092 0xde43f086370dd6))) (q (q (w 0xf400780e906fe 0x1240604033815a 0x18dc375836d007e 0x3c3f080e906fe) (w 0x1002019c03306f2 0x144431380d708d2 0x1eac0e980cc8097 0xaf40d4804b0682)) (q (w 0x19042c381f309fa 0x1bac1b682df0c22 0x14341bc87e10c6e 0x21401980ad007a) (w 0x3a4007837f00fe 0x1bac1b6803f0182 0x3a41bc87e10c6e 0xce007837f0092))))) (q (q (q (q (w 0xcc00880e106c1 0x1bac1b6803f0086 0x1c5c074837f0c6e 0xde400787e10c72) (w 0xdb401f80490182 0x3a41bf86370dd6 0x3e1bc800f0fc2 0x1b0c019c2150d75)) (q (w 0x29c090403d8cda 0xce019866c807f 0x116425a82a70c99 0x13243dc84d50d72) (w 0xeac056c6d10087 0xe7405640b5873a 0x1c5c05a8364815b 0x2ee1bc87e10c72))) (q (q (w 0x1c7c12888670e25 0x2ec36c40cd889e 0x1b1407e83dc8177 0xc5c0e782cb03ce) (w 0xb14288850d0f56 0x19c06480d10102 0xebc1d982c900b2 0xb2c17280868193)) (q (w 0xef4126872081a3 0xf7c0be84a10ef6 0x18ac227843907ba 0x3441b940e18992) (w 0x32602c83af0192 0x117423a83ed0531 0xd3c1f284910782 0x50c17f81a701fa)))) (q (q (q (w 0x14bc00d8017028a 0x39e22784c906d6 0x18b42ac81e30529 0x214417283910a0a) (w 0x324073837301a2 0x18ac12880e10d8a 0x19c30886eb0756 0x19416484c900b2)) (q (w 0x2d41b086d10daa 0xdcc040880e816b 0x16416580d1062e 0x2d2064c3b3075e) (w 0x145c2b385a106f2 0x18dc31c87170c82 0x2ec3f0863f0b82 0x2d636c8049001e))) (q (q (w 0x96c30f85e70075 0x7b43cd844b0f0e 0xd941a487d1051e 0x1e2c34240bb820a) (w 0x643c940e78d66 0x203c040837301d3 0x39c1d983af062e 0x3b608283ab05a2)) (q (w 0x3b415087170315 0x19042b3863906f2 0x3b63f086370dd6 0x2ea087c0170285) (w 0x18e438b82a101da 0x3c3f086410a2e 0x6c08740bb86f2 0x1b62074c0e906e6)))))))) (q (q (q (q (q (q (w 0x11a05ac0b50176 0x2c4134831d0556 0x3d404480c309b6 0xc2c04f8308808f) (w 0x11c1d2831d06ae 0x3a4297837305be 0xf741ef80fd094a 0x1a14362844f0872)) (q (w 0x199435986d10cee 0x11e164831f0596 0x91a044c4f90169 0x1b4204fc3170f36) (w 0x2d616480b1819a 0x2d436e80430dc9 0xeac1b28367073a 0x1c6425a81868087))) (q (q (w 0xa74019844f0c9a 0xca05ac6bd0da2 0x1b4435e86c501c2 0x1941d580b50192) (w 0x2b41b040338592 0xf41d586d50066 0x1b52019c6eb0086 0xd9c1ce82c90162)) (q (w 0x113c3ef404386ca 0x2b636886bd0cee 0xf1c097878d0cf5 0x3a407e83e50782) (w 0x169c068880f06e6 0x1b4435e844f062e 0xb2402c806700ca 0x2b41ce8361008e)))) (q (q (q (w 0x164033806500a6 0xeb41d880430daa 0x1bac1d58033076a 0x141c30e40338c22) (w 0x1e6c16a81d107de 0x4141b2836703d6 0x10c076803c8087 0xcc375810501d2)) (q (w 0x3c31b85670112 0x145c31c87170542 0xde402487e10c82 0xeb41d8809e807b) (w 0x3a4021880f007a 0xde40448033020a 0x145c2b3800f0092 0x18e415087170c82))) (q (q (w 0xce3f086370dd6 0xca01ec0e70db1 0xa7c326404389fa 0x3ec3264047896a) (w 0xeac36c86b3096a 0xcc27b8043001e 0xdcc03f85008067 0xc941d180930bd2)) (q (w 0x22603f80508087 0x18b41a283f30af1 0x171403b8317023e 0x33c28882390aa2) (w 0x2e404480070a1a 0x18442c3863f04ae 0x1f443bf86370082 0xd9c19281cd03d2))))) (q (q (q (q (w 0x18e438b837906ca 0x190428b871d01fe 0xd9c3e880430fc2 0x1bac31c871706ca) (w 0x18dc32085170082 0xde43f081cd0efe 0x9f405b82fe8087 0x172419f833d018e)) (q (w 0x13e41c885fd076e 0x3fc06985770c5a 0x159c2c385fb014a 0x18fc2e086390e2e) (w 0x143440780650c6e 0x1dfc02180590a0e 0x145c0208379039a 0x35a03bc7e10c82))) (q (q (w 0xdcc0ff809f824a 0x73404183b30192 0x65423440ad80b2 0x15e4092885b07e6) (w 0xe44449862d10a2 0x73430883150626 0x9142e440b18c4e 0x1d441f985770c5a)) (q (w 0x18b205ac1cd0c22 0x4e42bb81e7026e 0x31c17f80b5024a 0xedc19f833d068a) (w 0x1b7a05ac5fd039a 0x79c07e84f107c6 0x117423082970476 0x216c22283f304f6)))) (q (q (q (w 0xf042bc83e9024a 0x18b424082f110a2 0xc4c1c880b11126 0x18441d580b5062a) (w 0x166c286880f00ca 0x2b41648059000e 0x92a058c6eb039a 0x794377828d0986)) (q (w 0xfca05bc1cd01fe 0x2e6092885b09ce 0x9840aa804502e1 0x2e42bb862d047e) (w 0xc8405b81e7008b 0xec405483170596 0x3c4058837d075a 0x73430886eb015a))) (q (q (w 0x164c2a3880f00ca 0x148c003853f0a02 0x27a058c0590a0a 0x20c1b981ff011a) (w 0x1940e686eb016a 0x23602c8507101e 0x7f409284e50b09 0xbec022409f83fe)) (q (w 0x2dc0f3809f06d6 0x2341da80f10152 0xe341d1803b0646 0x12e403b80b106c2) (w 0x1c5c29485670b0e 0x18fc2e086110c72 0x203c2f980650c6e 0x14fc28085930a8e)))))) (q (q (q (q (q (w 0x1642828523000e 0x145c020800f0086 0x1f840e6877f0c82 0x1e024803306f2) (w 0x3e426480bf09dd 0x73408281690db2 0x2b41d586bd0c22 0xe341d140438dd6)) (q (w 0xeb443940458f36 0x1141b082d10086 0x203c2f98065020a 0x1642868507014a) (w 0x1dfc00381050e3a 0xde401981cd0082 0x159c2c38637001e 0xa8438b86410a2e))) (q (q (w 0x2162003c7e10c72 0xce25983c708da 0x106172802905f9 0xf2021c12507e5) (w 0x1de1d583b10766 0x146051807d00a1 0x82c16b85ab0aa9 0xdcc00b801b05fe)) (q (w 0x5e000833f067a 0xa4105801b06e5 0x15bc2d3855505ca 0x220a000c001002e) (w 0x20441e837305d2 0x18c11e80e90082 0x21f42aa85b100ae 0x6e1af856f0ad6)))) (q (q (q (w 0xebc1d980010e91 0x1f60d586a280c7 0xf7a040c4a507bd 0x15c11e408d8942) (w 0x1c024807c8147 0x75404385b280fb 0x1dac2fd8373024a 0x142043c0830766)) (q (w 0x1462e0806303aa 0xbaa031c4e50c59 0x16c400182cf009e 0x443e856b00a2) (w 0x159c04183b306e6 0x170431b86eb0c82 0xd9c19287d10c7e 0x18e438b837906ca))) (q (q (w 0x1ee436a40038fc2 0xf7a027c4c90da2 0xf1c028c44f084e 0x13c36f86e30dca) (w 0xcfc1a2804309fa 0x1fc39340a5906e 0x184427c80a48153 0x1af2052c2c90c6e)) (q (w 0x2a2056c6d90e1e 0x1b02031c1d500c6 0x1c9426a86bf089e 0xbac0fb83728163) (w 0x4c167800d0286 0x15e4031862d0a22 0x50a05ac3b10dd6 0x20ec2888013001a))))) (q (q (w 0x51c0d980b0816f 0x14440d18013001a 0x2d403184bf0986 0x2dc08f81250af2) (w 0x15bc2b583170b62 0x2b41d886eb0002 0x159c2c386a3014a 0x18fc2e086370c82)) (w 0xd9c192839d0fa2 0x18e438b837906ca 0xc0030fc2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,299612925268148693830700703764),(3,756671264831479849),(7,756671264831815721),(11,31243255223072213325611515376004772611381981945863),(13,255944746787407571563368974095504107945748809067520021),(17,9408961004756541432034),(19,756671264831381529),(21,614091105789481492201461710984),(25,1148550411634647206),(26,583981373029937081151914284000925689520148),(29,191321265004572),(30,122054246842398),(31,42373604986035962391473760983568678940),(32,99135754527523827859398663),(33,108202919607636518030991401),(34,881518488354874911593370779676),(35,140202632290487),(36,92367097757721),(37,32702504234689743690298814987715279128515596828676),(39,140202497409124),(40,1085494519159079108),(45,84628054238688839737745430),(49,124833028428547197332021267),(52,15717068780756244143063044),(54,10330573015638824132627),(55,1148544913472233631),(57,93695551328666361425813529),(59,6375989302),(62,756671264831488041),(64,1130533264413204676),(67,3813849394870126605607926100950002027133657094),(68,15827554140711836352531),(70,1112518865903722692),(71,846853755896494441131126472724),(73,30226576990126443101126660),(79,68629671273075783261677231825687486486),(81,418877648245268486),(83,9408924966060494192668),(84,170428463505427),(85,10404369016175280226331),(87,75564874335441879278280861),(91,8296273140182238024193367358095366),(92,59489240672820323180530519413730222121),(94,14765490302),(96,4295393304),(98,402913099869169875388582631721283182804996),(103,841829453106500179803148173316),(104,405364103403053074),(106,76774132205442189797539982),(107,30830486416546749686530052),(108,2454429084400878858845170304278553),(109,1148555360108077278),(111,1040457421293019305),(113,9076843046387410583591),(121,92369178271848),(133,11363649242107861958661),(139,1044961022799421613),(141,887308094182588581),(148,11437445232199360462895),(153,136904768807128),(159,1837537925454864445),(165,100067437764742),(168,6936791021115222950025),(173,220455974060076),(178,12079800341),(180,7261835529744121302002566739337252),(185,9408695262138332397718),(189,120958896971950),(191,8855504633851429560477),(193,137453718986926),(204,140204578291884),(208,74357830281905344156844220),(221,106115355779241),(223,132504104681649),(225,31435871794173687508795433),(227,77078245493997728710770894),(257,257522661258156416915615301654),(261,6004316231099598000573751083728900),(286,3431445694425239535622),(288,9408924972109151125670),(295,1035937876733272169),(306,103915996954781),(308,12685000861),(312,3481969),(313,140203907260589),(325,120954735689828),(327,11363487112520941248532),(333,140200686117036),(336,3416421),(339,140200551833772),(361,1126031863003578541),(375,463926291855605782),(385,70126147164367077395456164),(391,3505300258252948807708),(395,224306412503116),(409,13758931132),(420,881506399244266231986032812052),(433,12544240884268300181509),(436,186931808337940),(439,315282212633387028),(447,66527433572374),(457,1337598229742911508),(461,10921215642752396894246),(478,140204243271902),(490,107606942200102012205072461),(503,60487095108637490171915278097915912212),(506,7748766872050519959116362566647870),(510,1071984270166769830),(575,17114439868),(587,1121523316177813670),(590,235303676428338),(597,1148542163887775922),(611,16107118657),(615,9408924972110560198815),(629,17114300509),(632,140203706269886),(633,1612345298226061350),(634,423388948413464596),(637,16107167809),(641,3481897),(642,216055242866692),(643,218254266122244),(644,89767428043307229095829545),(646,222652312633348),(648,224851335888900),(650,3514711),(651,3547445),(652,1026930678417629238),(662,103375259109585892963590152),(663,16321605477540953080250372),(665,84116934918184),(668,3514649),(669,3547417),(672,3350811),(679,3219749),(680,51509613221243524374070328495995764740),(683,3350821),(690,32644834507279763644121108),(691,3547433),(696,222105241501740),(697,224854020571180),(699,224307217989731),(700,222108194734179),(702,2531609),(703,160950945671151468505186172948),(706,15238848140609112014898),(707,3547447),(711,1387138925356941337),(712,229256362475570),(718,126034354072493372836585513),(719,8006697660043565269044),(720,3547457),(721,3187015),(729,30830929165428868883472390),(730,3285319),(735,71335183677961896854094021),(736,3514697),(737,9224434934748903931924),(739,217709342736460),(745,2810167),(747,32644834507276465109278756),(752,3481959),(757,1026930674324283433),(760,1955584580685928644612),(762,762589200042650530363560067078),(765,1396151622304153631),(767,1544768760739938326),(768,1126031863540580556),(770,9408924974860010840240),(772,1387141674270367769),(773,3481957),(774,196269000294468),(776,3383655),(778,2029376050683380408324),(780,2941237),(781,3468402265405316603924),(785,14698324125),(786,9408924974859943280809),(788,2190757759251544668352068463411268),(789,137455128584380),(790,227057339220018),(791,77078097798421557863170206),(792,8855464075059792781364),(793,9372026978707803414633),(794,8855464076159304409142),(797,2941271),(801,9371972920119112179817),(802,188024609292310),(803,8412616116501197168692),(804,229254080528404),(805,31131979875570177766735876),(806,140204243140798),(807,6287802019983819595468743240630276),(809,77078245219249011094184093),(816,99510097608728),(823,98966515687445),(825,9224362934330208755733),(833,846776247694557221),(837,140204243271775),(884,8855473083358559150134),(885,3383639),(886,3383607),(888,1261038134381191188),(889,3246942239186722537494),(890,3468384238360812789780),(891,1396149973036736543),(893,186923151335444),(894,1540271209433194527),(895,1067452075250319412),(896,13208364209916567396422),(897,136903761535048),(898,119307280253000),(899,119305065267224),(900,17114562748),(901,1080989263015518249),(903,140202498072757),(904,544987236656513044),(906,118755309699144),(907,3416405),(908,17114693820),(909,125352446599271),(910,1387138925356941332),(913,9408924974860010389679),(916,137453718904989),(917,12617359453),(918,3416373),(919,132504910004381),(920,2793781),(921,1535756613347213332),(922,3246933230887956152340),(923,13208364209916567396390),(924,31435797993684394429415444),(925,140202497974429),(926,140204444549336),(927,3514709),(928,88521223381022),(929,9408965512754818834591),(930,227055460089878),(931,2287643992258964013076),(933,89464680070542517336350758),(934,12685058222),(937,107598235332395619655786537),(939,11437553318590417379366),(940,107598124629397786098835497),(941,3468384232864529825814),(942,1531279404817907785),(943,2924841),(944,1387137825643986969),(946,140203706343614),(947,2793753),(948,3394597243923630047252),(949,1396151622304055327),(950,140204243271870),(952,1121531562716373145),(953,544987238132531220),(954,1148550411634352305),(955,12953559214),(956,1540287703718494281),(958,9408947485157673500831),(959,1697905441721696263),(960,38083524784862568542208030),(961,869298093987987519),(962,7383678542890939560975766636560425),(964,74961961010689599970934920),(965,140202632208543),(967,140203907670238),(972,1396220891536703526),(973,13134550210374026240036),(975,990895284262568084),(977,16779018349),(980,1396220899052937269),(981,1819489987478298665),(982,1148550411030290613),(983,13208332683068297371689),(984,132506520617147),(985,1126032410477502638),(986,132504909947037),(987,140203705950380),(988,137455128584412),(989,8855464068462723014696),(991,1032544755960121347877407989797),(992,30225949719762040749342724),(993,1062977070912282788),(994,1121526065091354820),(995,1860038329056550937),(998,140204444467390),(1000,1531276106215915540),(1001,1540279455770402841),(1002,315282212633419801),(1003,3246933234736448290836),(1004,4464580488582167715865),(1005,74357719601440902302261449),(1006,1387144422915194909),(1008,25233924200),(1009,140203102052525),(1010,1148553161084362911),(1011,4501446939737518915604),(1012,136905372786904),(1013,8707908163813707849909),(1014,140203907653852),(1015,1693419987123503145),(1016,1044962122512498852),(1017,1387212592770359321),(1018,1148550411500036253),(1019,9408924972659309617328),(1020,1062977070777794597),(1022,107603621786168744485822532),(1024,544992735691210772),(1026,1261038135790534681),(1027,51509674085803495879067913687473897476),(1028,9408924972660920205478),(1029,71335183677961894706446504),(1030,9187564042126399799464),(1031,224853684822022),(1032,140204444598494),(1033,140203907670206),(1034,1148555359436914878),(1035,1148554810352263394),(1036,75564874335441879613825181),(1037,169880721227796),(1039,112163609419941),(1040,1148550411634270380),(1041,1148550412037316791),(1042,1035953266741813289),(1043,72846562344937563495145669),(1044,13208364209916567396425),(1045,13208904684757167489125),(1046,10330573028282805157896),(1048,9371702663459204046949),(1049,31133160611322574518927364),(1051,4649007398022665568286),(1052,1540287703315718166),(1053,170427993604115),(1055,3468384232863321759764),(1056,3468384232863321792537),(1057,17047617601),(1058,1085498367650930889),(1059,121509860966557),(1060,14832746653),(1062,1072180899670766655730818007062),(1063,188022796787734),(1066,27203708962205362278154244),(1067,1396149973036736537),(1069,11437445230550093045801),(1070,4464580490782398914585),(1071,15975276698345052209160),(1073,544992735825158169),(1074,71335183677961894102401192),(1077,59485062437019034444343754795411193860),(1079,13134550210374361489413),(1080,13208413748962577948679),(1083,12617969293422789468167),(1084,1842011282874712068),(1086,418884248603820060),(1087,10330573020586223763463),(1096,123625283092461392255664132),(1097,8276064947743246359656797374578692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s801694,get4 s801694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s801694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab435380330d51 0x34406b40038d4a 0x2c18040a58022 0xc8c36c8069007e) (w 0xd841ce801b0146 0x49427e8003014a 0x1dac054811d0246 0x19042b385870506)) (q (w 0x18fc2e086390e2e 0xde4041837305be 0x3043f086370dd6 0xebc1d983b50002) (w 0x2e00c820a8007 0x2c1b9401b8246 0x153c28280850246 0xfe00386a28017))) (q (q (w 0x2dc2d1812505d5 0xb5c2ab85a50036 0x1b9200dc3131126 0x1b7c1e384fd00a2) (w 0x9cc26740518dc6 0x1b4c051c4fd0daa 0x6c41c80510d0a 0x161c1d5837906d6)) (q (w 0x18e438b86410ace 0xb243f086370dd6 0x13f4027401b8022 0x126c3cc84f0809f) (w 0x49402183f108ba 0x1eac1cd83e48087 0xf1c0e981f708ae 0x13c369862d0752)))) (q (q (q (w 0xeac36880430aee 0x19042b38587001e 0x143428882c90c22 0x13400386150166) (w 0x1bac1bc8373010a 0x1b6400887e10c6e 0x3c1c583910036 0xb2c175401b800e)) (q (w 0x20ec1b98125106e 0x2c2da800500fe 0x6c1db85f70bf2 0x161c003800f06f2) (w 0x18dc37586410ace 0x282002c0110fc2 0x1a141c2865901ee 0x14b4012802f0cca))) (q (q (w 0x1ac02687c105e2 0xc4419f801706e6 0xde425c8011000a 0x18dc37586410ace) (w 0x14c3f0863f0b82 0x1c03e80030002 0x601f8049001e 0xd841ce84fd0515)) (q (w 0x1f841bc86390e2e 0x1c06084f90002 0x1a9a000c135004e 0x1a0434f86ad00de) (w 0x16026852e8007 0x21c41ea886f0c9d 0x19042c383c30f5e 0x184431c82a10e2e))))) (q (q (q (q (w 0x41bc87ef0c6e 0x9c00380c08017 0x1eb42634017826a 0xeac00b86b30db2) (w 0x1c3518135001e 0x6e00b84f9026a 0x20dc2d981230ed5 0x6c32085870016)) (q (w 0x1c5c1b082d10eba 0xde400b87e10c72 0x4d4007833f0002 0x9f40ad85f8807f) (w 0x17ec0fe83b70502 0x4041b3849b0c2a 0x1e6c16883d5020e 0x4003837910fa))) (q (q (w 0xa8438b86410b0e 0x6c00b87e10c72 0x12609a800f071a 0x20c026c0a30d09) (w 0x2c01f86d306e6 0x18dc375800f0756 0xde400b87e10036 0x1b6409a80070d46)) (q (w 0x21c441d8068807f 0x11e41de4051824a 0xc7402886d30966 0x1a8c33b873b074e) (w 0x21c4025804280a3 0x133c3a686d3030a 0x1b5413987090087 0x1c62025c6d909fa)))) (q (q (q (w 0x13f436a82730086 0x15c02583a9066a 0xebc34280510166 0x1b6401f83150716) (w 0xeac01380070d46 0x18443208587001e 0x1d741b2801b0c6e 0x18e438b836105aa)) (q (w 0xde409a80170fc2 0xeac02640018002 0x21c1b340278db2 0x2a409183a1047a) (w 0xecc141876b0092 0x1c5c320858706f2 0x1f8431b86eb0c72 0x41c6801b002e))) (q (q (w 0x1b4a01fc135001e 0x2c01f86a3004e 0x3c0038001071a 0x13e400d8135002e) (w 0x224418b4001802e 0xd941b0805505a2 0x1d7406c837906c6 0x18e431b87170dd6)) (q (w 0x19b2003c3790fc2 0x1dfa005c6ad10ba 0x5e407800f839a 0xf9a00dc6f70d65) (w 0x9e21d811108a2 0xeda01fc5870ded 0x1a021c3110626 0x87c0b24007875e)))))) (q (q (q (q (q (w 0x3cc1bc88010cca 0x12e00086948093 0x1df2024c0490456 0xf0c1eb404d8e86) (w 0x12602486bc80a3 0xdca00bc379002d 0x83407940578032 0x21e41b94069841e)) (q (w 0xa0c041876b0152 0xf8a037c837062e 0x1fc203ec1f10952 0x5943324087885a) (w 0x128c0a887888147 0x19dc026844304ea 0x9cc26486c50d0a 0x1f4c16f833f000e))) (q (q (w 0x3cc1d584b90d66 0x14c3ae86370dd6 0xd84164836500ba 0xde43f086390e2e) (w 0x12433284c70db2 0x9d421f807c800f 0x1b4433b86c50226 0xd9402980d100fb)) (q (w 0x18e438b83610592 0x1642052c3790fc2 0x7c428685790396 0x44c13a82e505c6) (w 0xe44368867700fa 0x1f4c05283790fa6 0x14c31b86eb0d66 0xd9402a805d0022)))) (q (q (q (w 0x18e438b83610592 0x1c33283790fc2 0x12a003c06901e6 0x1e0038011844a) (w 0x19bc32d80650cbd 0x1a94030866680fb 0x1b543c786d2814b 0xcfc1a28701015b)) (q (w 0xf0c05640b18756 0x2c441b83910b22 0x184427e85fb0756 0x5c2fe80430c6e) (w 0xde431c871706ca 0x161c35981cd0bf6 0x1b4402487e10c82 0x19da021c0070d46))) (q (q (w 0x1c35140ad80ca 0x2d63a086768163 0x10ec013808d0099 0x1a1426486d5089e) (w 0x17ec02584fd004f 0x1acc02180b1039a 0xb2432085870756 0x1f8431c871706c2)) (q (w 0x10e36c83790092 0x1154397884709b9 0x19dc153847304d2 0xd9403282ad0daa) (w 0x1a8c3f086390e2e 0x12d41bc83bd0c9a 0x13f41d580070086 0x86400540498092))))) (q (q (q (q (w 0x1c02180490d3a 0x1f62003c00106f2 0x21dc288400b86f2 0x1bc404c806d00be) (w 0x23a021c08306f2 0x7c283805f006a 0x10c06580a90402 0x161c29d87170dd6)) (q (w 0x190431c86370c7e 0x41bc800b0fc2 0xe7439440438106 0x1992024c4c9000e) (w 0xe8441b833f0016 0xe3435980490cee 0xf54053400b800e 0x19cc2fd849b098e))) (q (q (w 0x161c38b82a106ce 0xc943f086410c72 0xe341bc866510fa 0x1c1ce870f0992) (w 0x10c33240498766 0x1241d085c7062e 0xe3400583b30d66 0x1a8c0348011000e)) (q (w 0x6f40e281608017 0x2a405580888087 0x7ac1b380130a0e 0xde400781cd002e) (w 0x190428b85870c7e 0x5e2a086390e2e 0xde401a807b011d 0xe3403b887c806b)))) (q (q (q (w 0x1bac01a8367064a 0x14ec31c87170c6e 0x12ec31f86410b0e 0xf2024c00106f2) (w 0x1d402d404d8756 0xd4024804d00b7 0x161c29d87170dd6 0x190431c86370c7e)) (q (w 0xde433280a30976 0x2c0ef80070002 0x1a5410c86b28093 0x1b6024804d8002) (w 0xc942fe880f06cd 0x1de1c68837076e 0xec2f980170bd9 0xde4007838d00ee))) (q (q (w 0x1af2007c6390e2e 0x3c2fd80178456 0x3e3208587039a 0x145c00787dd002d) (w 0x1b425d81cd0c82 0x41bc80490d2a 0x582003c00b000e 0x1b62005c2ab054a)) (q (w 0x19c0024007800e 0x1db41a683be800b 0x4fc316400f8c9a 0x1d32024c51107a2) (w 0x211426b8495033a 0xc72036c45306b2 0x124203bc3b90776 0x99c3a6804308ea))))))) (q (q (q (q (q (q (w 0x114c26a84d7065a 0x42c02440898992 0x1261b381eb03d2 0x23612087a91025) (w 0x1a635180690d65 0x1c03488630cc9 0x1af2008c6a30022 0x434a80698426)) (q (w 0x2ae00980ce814f 0x5cc36881cb0091 0x1962058c14f087e 0x9401b809b01de) (w 0xd9c16480b1061a 0x1b4c06f86d0806f 0xdc36282e3059a 0x1a1416f82af014e))) (q (q (w 0x1e4038836706da 0x1c5c375806b00ea 0xdfc359853b0a2e 0x218c32086390c6e) (w 0x199405184bb10ba 0x1c1bc84b90712 0x434a801103be 0x400b8694806f)) (q (w 0x7ac02480aa80e3 0xda053c36706ca 0x13142b8404d809a 0xf0c09483170b22) (w 0x4240f340ab85ce 0x23426340b184b2 0xb4405880ab0da6 0x190428b85870c72)))) (q (q (q (w 0x203c0e682df0fc2 0xc72046c0670a1a 0x1b5401383570772 0xc7c18584fd0d0a) (w 0x23436887c1087e 0xb7c00086950592 0x2aa013c2f100ce 0xde405883c307aa)) (q (w 0x1c5c32085170b0e 0x7343f086390542 0xe7401d80d7009e 0xbc401c802706c2) (w 0x1c5c000869506f2 0x145c0e687dd0c72 0x19c28687e10c82 0x131a013c80f0be6))) (q (q (w 0x54c0a686d31012 0xe1436280a105c6 0x1a5425c8053004e 0x1f7405a82df0002) (w 0x1f843208517039a 0xe3c2888584804f 0x29c068801305c6 0xd941b3871d0092)) (q (w 0x734041807f004e 0x1bac1b6801d009a 0x18dc03585170e2e 0x1f841bf86410c72) (w 0x1c1bc803700e2 0x71424740078022 0x1aea008c43308da 0x1c36c40278426))))) (q (q (q (q (w 0xde02e8664800f 0x12c351821f0d79 0x12616788548073 0xa8438b83c307a9) (w 0x1c27c80388097 0x1c27c80688073 0x5ac086404d8d66 0x40268694809f)) (q (w 0x1a5400b8664809b 0x215c000c4f90002 0x19042c3800709c6 0xe41bc804d0976) (w 0x218c0008006802f 0x13ca000c04d002e 0x19da003c8390c76 0x436b4017806e))) (q (q (w 0xe623883fa806f 0x1360b081990ca5 0x1a61b387670de1 0x1da2038c2d110f9) (w 0x1454047407f81d6 0x16242c687170a72 0x113c21d83e0811b 0x29e22c81608143)) (q (w 0x2ae23f845b0e31 0x7f2058c60d07b1 0x217c2f140b78b12 0x17407580688177) (w 0x1bb40318510817f 0xec429a82e9062e 0x1bc41b78769071a 0x18e03d80eb107e)))) (q (q (q (w 0xe7c37686eb00dd 0xdbc3b4853505ce 0x1ec07586f1107e 0xb44195856480df) (w 0x30e1bd86648183 0x802063c7fd06c1 0x19541fa401f803e 0xdb42ef85150bc2)) (q (w 0x32617383b108c6 0x18aa066c21b0d65 0xe5c1d440cf8e9a 0x36625686d881a7) (w 0x1efa06fc3770d89 0x20e417785dd0e2e 0x3861e182cd06ee 0x16441b381e307b1))) (q (q (w 0x16ca073c7170542 0x213c1b983b10032 0x6629b85dd012e 0x1bac29c873f011d) (w 0x1824047c57b0b06 0x12841f140e980f6 0x3c639887dc81db 0x1da42ec80cb007d)) (q (w 0x1d4030836509ea 0x2560728094807f 0xc2a079c3ab06e1 0x174c2fd40f585be) (w 0x18407440f78dfa 0x6340b5878081d3 0xba441940f983fe 0xd9c038836481f7)))))) (q (q (q (q (q (w 0x1c639687170fba 0xd941b980130125 0x14543ee81eb06ce 0x16242c6872d0e2e) (w 0xdc2009c1cd03fa 0x15c04b40938bfe 0x15e03c85370bba 0xeb41428071016d)) (q (w 0x1bca038c1cd0762 0x1da03cc12b05d2 0x132406d846d108a 0x11ec158876c816f) (w 0xa1400941018966 0x206c3ee4013875a 0x116438c410780ca 0x4361da86f48213))) (q (q (w 0x12a40ee803902c1 0x43e25b800b0412 0x115c16c808109a9 0x178c28b86088103) (w 0x20fc42780930572 0x44603d81cd00c2 0x3ac3ee857d1009 0x1c40094121839a)) (q (w 0xd4c43e401380f6 0x17442dd82fb06c2 0x4e009811080e3 0x31a091c2310cc9) (w 0x177425f87170542 0xf0c166883901c2 0x39c25f80c681c3 0x252063c7170542)))) (q (q (q (w 0x11741de409580ea 0x184c1b688290756 0xf0c16680c70bba 0x1a2073c2e3095a) (w 0xc3c3e940698592 0x14541b383650fa2 0x215c2c4858d0e2e 0x1b64256864d04f6)) (q (w 0x44608881210756 0x31e1e182cd018d 0x178c26c85170fe5 0x18427a8371073a) (w 0x4b611686bc8257 0x15ec097c61102d1 0x734082850903d6 0x1e60428078826f))) (q (q (w 0xdb2042c49f0c55 0x1bb437586110172 0x41416687348173 0x50e3998364827f) (w 0xfe408e82df0de5 0x8bc332414d87f6 0x12bc21a8770829f 0x53e0a786bc82a3)) (q (w 0x183c3038567025d 0x7341e1810507ae 0x54e3f1829a825f 0x4ba0aac4470691) (w 0x126c09f4157888e 0x56e08281598e72 0x1324276834d0c99 0x4e41e8869682cf))))) (q (q (q (q (w 0x1c5c04b858f06ce 0x145424e853b0a2e 0x1d6c25f85e30bba 0x1ec0e6812b06e2) (w 0x5b6359816b80c2 0x1ac20b7c49b0e71 0x56e35a851902b6 0xd9a0b8c06102d6)) (q (w 0x1cb439f801905a2 0x163a0b9c58f0b06 0x1624046872d020a 0x18403d885702eb) (w 0x41409f817282fb 0x4fe0e6807b00c2 0x3fc29a8573013d 0x23c018858f012e))) (q (q (w 0xa4409f86c7011a 0x1ec0e6817d051a 0x1840ad83ad00c2 0xb1c0ce817a82b7) (w 0x9ec06e8251073a 0x20fc07484f5029a 0x1acc03d81cd02fa 0x4e404b414d80c2)) (q (w 0x1d6c2f1858f0a76 0x1ec0e68371011e 0x2ec1b8417380c2 0xf2c1e3814c8177) (w 0x4fc368414d82da 0x125a09fc3ad0d66 0x163c08e80fd0606 0x734046808f03fe)))) (q (q (q (w 0xf2c03086b300f6 0x27c29a416d878e 0x3fc09c8573012e 0xa3414881ff0b1e) (w 0x7340be808d011e 0xe1a04fc06100f6 0x12f40a6813f02da 0x5c209cc3e90116)) (q (w 0x4e421a842902b6 0x56209cc69507d2 0x4e209fc105059a 0x27c0b94139842e) (w 0x18435986d3026e 0x85c34a8139013f 0x4e611186a2826f 0x4de0a7812d026e))) (q (q (w 0x4dc25884af013d 0x27e0968695029e 0x4de1da82930125 0xd2204fc09f0271) (w 0x17642ea85170c16 0x5661cb831c829b 0x5ac1d5864d0db1 0x32c16f836e82b7)) (q (w 0x47c3718781092e 0x193407f811d024a 0x2341d5858f03fe 0xf2c0748173011e) (w 0x7340be827b02b6 0x53c030809f00f6 0x85c359411f825a 0x7fa08fc139023e)))))))) (q (q (q (q (q (q (q (w 0x56e03d81cd02ea 0x1a5404f80d9023d 0xa840aa409f825a 0x178c2ee84dd0a2e) (w 0x47e27a8371073a 0x9442f1851703d9 0x47e082811f06e2 0x112439b81cf0c95)) (q (w 0x17440a686110c5a 0x4243be412d8786 0x42632682b10e9a 0x1af20aac06102b5) (w 0x11bc1fe409f813e 0x8416e830a82b7 0x115414d40098012 0x2be05781608043))) (q (q (w 0x1c5c2c783d306cd 0xdc42f185dd0a2e 0x25a0b5c06100f6 0x41409e858f0afa) (w 0x1ec09c806102aa 0x25e04f82170d66 0x554047813b0b1d 0x85c359806100f6)) (q (w 0x8bc3328695012e 0x88c351809f045a 0x11bc24940978d7a 0x4e6237848c813f) (w 0x42e033881b0215 0x4da06bc2d501ad 0x9b419941378106 0xf8400a811b05b6)))) (q (q (q (w 0xf1c227842707be 0xde04b80368237 0x42a09bc1cd026d 0x42e03382d502de) (w 0x123a09dc0970dad 0x1dd423688130042 0x4f619982da8043 0x106c34a41198232)) (q (w 0xd5c24a41558da2 0x132c0df82d9063a 0x18ac3d8816d87be 0x100c0aa83c7089e) (w 0x1a4c08d85ea82df 0x4ec0ef816f02e3 0x113c0aa416f806e 0x6fc2388403091e))) (q (q (w 0x5bc131877702e7 0x1eea0b7c13b006e 0x108434a41758e16 0x4ec0b7817b8daa) (w 0x5be332822b006e 0x18ac3d884a502d9 0x5bc369416d889e 0x8441886de82df)) (q (w 0x5c6201817102da 0x5f634e84210dc9 0x54c326816702b1 0x12cc3848719066a) (w 0x5c40ba817d02b3 0x123c22786de82e3 0x1ddc34e84710836 0x98c20181bf0042))))) (q (q (q (q (w 0x62623d8764830f 0x5d40be81530eee 0x24a0b8c171030e 0x6fc391417d8106) (w 0x113c31582630eee 0x100c41284210dc2 0x106c33341878992 0x100c331865d02da)) (q (w 0x14cc20d86a48317 0x106c346418d8442 0x464350418f8d4a 0x113c0b683e107be) (w 0x100c0c5818d078e 0x62e0b7813b006e 0x63635484210d19 0x4ec01b818b02f5))) (q (q (w 0x6fc238848e8317 0x63c0c68777089e 0x100c0c5826304d6 0x62e0b7813b006e) (w 0x4d40b786610d45 0x1b7a0b7c6d30316 0x1b3c34e816d0836 0x1a620c5c4030042)) (q (w 0x4620c3c6e3030e 0x46c1f083df04d6 0x1a6c34b83c7089e 0xf7a08cc403049e) (w 0x2842278115027a 0x100c3688115878e 0x4f6115866a8237 0x87c354411b8236)))) (q (q (q (w 0x8408a8642831b 0x8ac334418f8806 0x106408c811b0323 0x46e1788425083e) (w 0x123c227822b0ccd 0x4f40e4877708e2 0x106408c811b0322 0x5bc1788425083e)) (q (w 0xde09d80370806 0x46e34c84210dc1 0x162c28185e102d1 0x1a5a09ec1cd020a) (w 0x5be349869b02da 0x1044332822b0d29 0xde01b813b0002 0xa841b2872b0691))) (q (q (w 0x820c8c72d0e2e 0xa6c0c441938862 0x2ba0c4c77704da 0x2be25b82090262) (w 0x1742098c43902d9 0x5b61b285d9109a 0x170a095c07b0255 0x4c435a4195820a)) (q (w 0x1b420cbc6b10d72 0x1b540ccc6c50262 0x4210841b033b 0x5c60b881868347) (w 0x98c36981730da9 0x10440d180010eee 0x4d600081350842 0x84c35941a38d2a)))))) (q (q (q (q (q (w 0x674000816b0357 0x68a0d6c6a30346 0x68e27b81ad043e 0x5bc0c58405030d) (w 0x8435641878806 0x64c35b418b8d4e 0x84c0c9c6bb0d62 0x10140c5816b035b)) (q (w 0x1b3a0d7c0010806 0x1e0a098c6df0262 0x73441f809301ba 0x65c35280a500f6) (w 0x4c426482130c56 0x87c0e4808b035e 0x632049c001030e 0x132410986b90256))) (q (q (w 0x24e049869b0dca 0x13e2c7804f0c11 0x155c02787090d59 0xe7419282d70b5a) (w 0x2ec3b98367001a 0x177428b871702ca 0x105403d86450bc6 0x18d2006c0010126)) (q (w 0x84c35d86e902b2 0x12040b8800d009f 0x3600080930816 0x34049c21f0d29) (w 0x1642006c1350346 0x215c3a38589079a 0x73403d84e309c2 0x594052c6a30002)))) (q (q (q (w 0x6ac34a40dd801a 0x674049813501ba 0x8d2049c4f7026a 0x4d4045869d008e) (w 0x4ec049800d0756 0x1b4a023c097006e 0x100c36a86d90042 0x105420280370126)) (q (w 0x664010c13b0002 0x163c07c8856812f 0x1ec047808d01d2 0xe00180dd839a) (w 0x3f40658069010d 0x18cc371858f10ae 0xfa034c0010d5a 0x54c40a403f89d6))) (q (q (w 0x132401f86310d4e 0x23c046800300d2 0xdc03d83ab0002 0x1aa401f80dc80d3) (w 0x25c034840b0dca 0x24c006800102ca 0x8402380370276 0x23e0d6804e810f)) (q (w 0x23a04bc213032d 0x8404380970816 0xdc09d80930002 0x61c0ba4021808e) (w 0x410f84150796 0x54c40a811a808f 0x1a5c26484810816 0x87c201869d02de))))) (q (q (q (q (w 0x841d58001008e 0x4ec09a800d0126 0x5cc34c400d806e 0x8620283cb02ea) (w 0x1acc000816b0d45 0x29435940478426 0x40108213008e 0x84c35a40218cde)) (q (w 0x6ac07486a2808f 0x9443bb80210d2a 0x4d4135826f04c6 0x100c0c586308043) (w 0xd2043c4050796 0x1bb437585390e7e 0xd6304857b0b06 0x21c01a81930c69))) (q (q (w 0xf2c20281710426 0xd435140878002 0x944135826f0cde 0x1edc23a869a811f) (w 0x1a740b8868f0816 0x123c23a80268127 0x6243744027889e 0x11c01382130d76)) (q (w 0x21c04780930376 0x4d400084030eee 0x19bc131826d04a2 0x34010826b04de) (w 0x4fa006c0370276 0xbdc3884021883a 0x1ec00080bb05f2 0x138c0468856804f)))) (q (q (q (w 0x420c8061004e 0x11c43bb404780f6 0x724043c115091e 0x191c35486a70dfe) (w 0x113c043408f8806 0x21e0e486b50d6e 0x4049c4030426 0x25c10986b8812f)) (q (w 0x10642128119081e 0x11c1788001083e 0x10642078119011e 0x4ec0008425083e) (w 0x11e00682f1006e 0x1094178821f0231 0x4ec0008419083e 0x1b8a023c00d008e))) (q (q (w 0x1a4001818f007e 0x23c03080270756 0x10642128119081e 0x11c09d8001083e) (w 0xe01b800d05e2 0x103c0018093009d 0x109402384190232 0x400682f1083e)) (q (w 0x18401a40038276 0x84c04386b8804f 0x23c0018251004e 0x4642078403006e) (w 0xbc420f84250832 0x87c09d8001001a 0x109420f84190232 0x34178813b0002))))))) (q (q (q (q (q (q (w 0x36237831c8007 0x56a001c0030d79 0x1154008402785da 0xd61ab809e8023) (w 0x1c6201bc1510465 0x544332403f9046 0x13e1d284d8808f 0x9a023c0470dad)) (q (w 0xe94057831d040e 0x7b40e5825b0cee 0xd942ec85170ec2 0x2c229839d09a2) (w 0xbb418e400b88aa 0x2c26c81a10996 0xd5c09c400b88a6 0x96c33b872f063a))) (q (q (w 0xd942ec851703da 0x137426b839d0996 0x41408686850016 0x12bc01b86a30146) (w 0x1b5c001808b056e 0xdc01f86d88017 0x1da201fc003056e 0x1a241ce807501ca)) (q (w 0x18426480b709b2 0x2c01f86ab0dce 0xe1a005c003008e 0xaa40b0403f8116) (w 0x1c64409810108aa 0x4cc01f8706808f 0x1b32005c00b0d9a 0x1b4201fc42f0862)))) (q (q (q (w 0x652005c03f0016 0x11b400686ad0996 0x19bc24a848f06b2 0x3622a827702f2) (w 0x3600688210db1 0xc2a034c3050925 0x1ac012810f07ee 0xe2c07580190136)) (q (w 0x122c134831d0cee 0x1a141f4847108de 0x114c22a8003021a 0x15fc271836c8033) (w 0x124c18581a705be 0x94016865906b6 0x14e42bd86eb0136 0x124a016c1ed0b06))) (q (q (w 0x19dc1ad82690382 0xb407780eb0cb2 0x60419b402d84a2 0x133418e827906b2) (w 0x6413485c30996 0xe74016847108de 0xd9c1b282c905a2 0x160c39685390e7e)) (q (w 0x1a8c051810503da 0x94400182b7001a 0x4cc01b870702a2 0x3601f8003056e) (w 0x6622a8179091d 0x2c368800d0dad 0x3638282328017 0x4cc016c21d070d))))) (q (q (q (q (w 0x2c3668133001a 0x2e01f8003056e 0x582006c46f0fb5 0x132415787e51032) (w 0xdc153800e806f 0x132426c84b1074a 0x1ac201bc71908aa 0x115424487b7025e)) (q (w 0x1b243678719088e 0xfe20184410d8e 0x1b441a484090da5 0x17642ea85170c16) (w 0x1364223839d06ca 0x18436c84c90e32 0x21e25884bd0e0e 0x1cf4047c7030465))) (q (q (w 0xfc04380938db2 0xfe0058003056e 0xa9c1d483970f99 0x167c22a8233006e) (w 0x1cf438c847f09b2 0x1a8435684410992 0xde00182b7007e 0x182c448862107dd)) (q (w 0x17642ea81d10a2e 0xb4416a83650286 0x18408283c30e72 0xa3c2f8403f8812) (w 0x181c0c285170c5a 0x13341eb81610c1e 0x13642238455097e 0xb5401f839d09ba)))) (q (q (q (w 0x64439c85dd00ae 0x1b4c08284090786 0x18400184810da2 0x21e25884bd0e0e) (w 0x21c04bc4410d89 0x4f442d40878016 0x8ca04fc2850137 0x27c35840a58706)) (q (w 0x1aca057c6c70d92 0x111c3698409025e 0x23c25e40b789ae 0x127c05b86d0811f) (w 0x21c0578441011e 0xdc0058003056e 0x11d43db40378d46 0x142043c26904ee))) (q (q (w 0x111c30580518812 0x4140f685c30b02 0x15fa05bc4c9015f 0x1ac048820904f6) (w 0x9e40598045023e 0x51c0a08163023a 0x17cc31087ab0f0a 0x73c01f88910a1a)) (q (w 0x140c305805703a2 0x1cb416a87e70dd6 0x12fc266857b0b02 0x2bc0f68739094e) (w 0xadc08284090786 0xfe030800304a2 0x12c438386d30da2 0x1b2401f8662808b)))))) (q (q (q (q (q (w 0x12f4220821d0d8e 0x2c24084b1008a 0xadc0494037806e 0x1aca01fc0970006) (w 0x1b4400186d3013e 0x1a8c0058037007e 0xde24487b68017 0x1252005c00b0dad)) (q (w 0x21941f0830702ee 0x10dc1e387c5007f 0xf1c3e281330b7e 0x202c3154045886e) (w 0x10dc227849f0942 0x21c069803c80af 0x170c07e83e70662 0x113c36c84c90e32))) (q (q (w 0xf7a035c1f3086e 0x19da01fc437007e 0xa2413482c501d6 0x9442fa81850352) (w 0x113c01f84a50c56 0xa3c21b8057097a 0x25443f806b0d8a 0x168429d85170e0e)) (q (w 0x20341ce83650bb2 0xc21b8057097a 0x11dc134406b8016 0xd5c252848d0c56) (w 0x1f43318849007e 0x113c10e806b00c2 0x10dc02b84bd101a 0x9f42a8403f8016)))) (q (q (q (w 0x161c42d81291076 0x50c2ec80ff0206 0x1ae09281cd06ca 0x132438c874304d1) (w 0xfc0474091889e 0x10dc02b8003056e 0xf82005c6a30016 0x1b5a01fc86502ee)) (q (w 0x12f2005c6950016 0xda016c4b1005a 0x73c435403788aa 0x175a049c49b03a2) (w 0x18a204bc41d020a 0x20241a7844705be 0x66c0cf8493091e 0xf0400c824d02c2))) (q (q (w 0x10bc40b846d1026 0x1b6401b87188033 0xb201bc2f1005a 0xed400240af85e2) (w 0x16f42ee804106da 0x1b4c17180e1018e 0xb3403080af085e 0x1b440f9841d027e)) (q (w 0xc8c1aa4005806e 0xbf417d803b005e 0x10bc36982e30386 0x203c2e785f3015e) (w 0x167403285bd0082 0x120420e813f059a 0x1600286d104a2 0x1364223839d012d))))) (q (q (q (q (w 0x1232017c4c90e32 0xf0423783f9068e 0x25c058831d088e 0x41420e839d074a) (w 0x67c06a4037859a 0xc740b0834b0072 0x129426584cd08aa 0xdc26c84dd0342)) (q (w 0xbc2578133013a 0x4fc03286770e5e 0x26c369842f083a 0xa1409b8685016a) (w 0xbc36c86b30146 0xc20e813f00ca 0x643694037800a 0xdc16686d901ce))) (q (q (w 0xe200cc00b083a 0x12bc21787590782 0x4742c086d30c16 0x1d5c13481e702d2) (w 0x4143598677039a 0x167430985630b12 0xdc00c841d04a2 0x107409f82cd00ca)) (q (w 0x1b4400580050006 0xccc40f40058d46 0x18ac25283df07c2 0x79a00cc437089e) (w 0xf0407e83f10c32 0xb201bc3df07ce 0x2e42e84039886e 0x19dc04883610db2)))) (q (q (q (w 0xdc03286850592 0x734092806b01ee 0x1b4c359841305c6 0xe741e580030072) (w 0x10dc227880d008a 0xbc400c825100ae 0x1a5400580050d46 0x109c3e140058dae)) (q (w 0x1b7c20b814c8017 0x11e418e40378dca 0xde2578037077a 0x1d2c21a82ed01c5) (w 0x1b7c367831d094a 0x111c38c84d70dca 0x17642b384af006e 0xdb41d584fb006f))) (q (q (w 0xe62e886eb0006 0xc741ed833901ad 0x4140a1849b03a2 0x1b441b285d50c16) (w 0x744218719088e 0xc01b83ab09ea 0x13ec1b2803907d2 0x1c1c38a401d8006)) (q (w 0x28a01cc3e9006f 0xe201dc6c502a2 0x414368403980c2 0x1764128851703da) (w 0x7601c8365003a 0x10637280c50dc5 0xf5c02884170dc1 0x126c0208719088e))))))))) (q (q (q (q (q (q (q (w 0x4140f6814304a6 0xa3c2ea860b0ace 0x1061b285d90a2e 0x42c20b84090dc1) (w 0x4140a181d10082 0x12640e8812c8083 0x104085814308be 0x1b44369840d020a)) (q (w 0x1061b280030daa 0xfc40c282e90be9 0x1b6c3258269081a 0x126c0e881cf0dba) (w 0x7b40f48103020a 0x1844147804104a2 0xd942ec85d10a2e 0x112440340418006))) (q (q (w 0x1460ab86b2808b 0x25e335821d0d71 0x1acc0b3827b0135 0x28c36c821d095a) (w 0x7402086d3063a 0x141ce83a5074e 0xc00284fb0da2 0x1edc23d8268803b)) (q (w 0x73408286b50dbe 0x94413b81e903da 0x136426488428083 0x25408086848137) (w 0x14e401b86d904d2 0xc04d80410b06 0xc00284fb07d2 0x2dc36c4041803a)))) (q (q (q (w 0x27605e82510da6 0x1402084fb0da2 0x4ba020c01d0006 0x25c26484090f46) (w 0x135204bc6e50dc2 0x1b64264821d00a2 0x25c20b86d30146 0x74020803900c2)) (q (w 0x1427d86d1000a 0x111c0a6401d8006 0x19f433f84170e32 0x4140f6825104b6) (w 0xe636885d90a2e 0xeac19780f506d9 0x132401e84d50c02 0x19dc21a8121012a))) (q (q (w 0x9436280370db2 0x1bac2818539028e 0x7b42bd85810b06 0x41404d841704a2) (w 0xb241b2839d07d2 0xe436a81b706ce 0x1427d86d10006 0x27201ec01d0006)) (q (w 0xe41b286d1073a 0xf400184fb0006 0x11201cc01d000a 0x4f4092812f00f2) (w 0x87433d8671039a 0x19d433c841702a2 0x194033807d0cfa 0xc002801d0072))))) (q (q (q (q (w 0x1fe42e1401d8d2a 0xe604084570662 0x1e2a01ec4cd014d 0x3cc3e6404180ee) (w 0x1bac1ce82d3054e 0x1d407285350ed2 0xe40208685012a 0x10f436c84c90466)) (q (w 0x1b140458003056e 0x10f406c84bc808b 0x114028c7070d8a 0x12f2022c01d000a) (w 0x1352033c43d014a 0x7203ac457074e 0x76022806100a2 0x1400e84fb0005))) (q (q (w 0x84368401d8d46 0x9a4027831c808b 0x11ec23c84c900ea 0x13e21483c70046) (w 0xdb422382f3090d 0xb2437582710f8a 0x1f743eb857b0b02 0x19dc359825b039a)) (q (w 0x13c21482f1005a 0x10a41e3802308ba 0xc0db8423008a 0x1a1413d801a808b) (w 0x4042c4876d0f6e 0x9a413b859d08f6 0x1b44166802f04a2 0x6e0328677095e)))) (q (q (q (w 0x19400d804f0ced 0x1b6436a8423008a 0x1b4400d8020808b 0x73407886fa8037) (w 0xb40c186b3073a 0x132400182f10cee 0x12bc1de847b0f9a 0x13c0568429009e)) (q (w 0x1b6402283ab0036 0x137200dc6d50846 0xb613484d9007a 0x17d401481270289) (w 0xb426c818504a2 0x1c5c14786fb073a 0x178c2ee85670a2e 0x116415386b28053))) (q (q (w 0x9a41ce871900d6 0xef43e681a50306 0xb8c014836d0756 0x132400186d10da6) (w 0x108c0db8021095a 0x24a010c0030daa 0x178414787dd059e 0x17742ef85170c92)) (q (w 0xea40c140298bc6 0x71c0d283190636 0xdb41d583bd0f9a 0x1b4c21182e30052) (w 0x132400186d50cee 0x1aca010c021095a 0xa613d885b043a 0x121c1a8804900e1)))))) (q (q (q (q (q (w 0xfcc26a8127088e 0xc7422e838b074a 0x1d401481670eda 0x31c2f082710da2) (w 0x17742ef86eb0b0e 0x108c25684c90bc6 0xb8c00186d5036e 0x1a1404186b28053)) (q (w 0x1b4422c877d054e 0x11f4134802f0e32 0xeac1de87cd038e 0x1b4c01487791072) (w 0x19425684c90146 0x19433b802100b2 0x1a5400d86d90042 0x74351800309f6))) (q (q (w 0x6e36b8005800a 0x1d4a010c431004d 0x10c400640278812 0xa6132804c801b) (w 0x20fa016c37b1081 0xdec37a402f86f6 0x1161088004807b 0x84004c0090295)) (q (w 0xefc1ab82ed0fee 0x1cf406d8387008e 0xe5c23f84c9085e 0x11e26480db09b2) (w 0x67c0cd80691011 0x204c1c380470e9a 0x8a4217873d08da 0x11e434584f4808f)))) (q (q (q (w 0x1acc332831d00f6 0x188c394847f073a 0x8a426484af04ea 0x199403d807e8093) (w 0x13641ce86b30cee 0x2042026c4c90006 0xb43a683ab08f6 0x1acc33b866501d6)) (q (w 0xc1148049009a 0xc4416402d8db2 0x14022802c8093 0xeac22e8810805b) (w 0x49403d861b02da 0x2fc16a806e809b 0xe7406087290cee 0xc1e18409009a))) (q (q (w 0x11d4067404f8992 0xeac20688110daa 0x136264861b009a 0xeac028c1090c5d) (w 0x99c33b80eb005e 0x1341ce84d90e52 0xadc369804f0da2 0x1acc26484ad0006)) (q (w 0x11436c86950cca 0x1eca016c005005a 0x8a4016404d8552 0x8a4332402d800a) (w 0x113c3f5862a809f 0x84004803480b3 0x1ed418e835705da 0x16ca004c4350c46))))) (q (q (q (q (w 0x14d41d686ed003e 0x1bc4017833f05a2 0xa1407587d5017e 0x24421401f80f6) (w 0x137c368801f0cee 0xc7200fc00307d2 0x343e284cb05b2 0x10d4257844f00b2)) (q (w 0x137c00f8843078e 0x21f2006c0030d66 0x21bc0318371071a 0xa84025851506ca) (w 0x3242c4858d0e2e 0x4941e184090402 0x1ec14286d30da2 0x234100401f8006))) (q (q (w 0x1ec14286d3024a 0x3400f83cb0006 0x11402786c50d66 0x3634a8005005a) (w 0xd9a00fc2110d65 0x1bac05487d301a2 0x14d41d687170dda 0x1ec02480bb0a6e)) (q (w 0xc018801f050a 0xb40068695009e 0x7e066800d800a 0x199400181110d45) (w 0x8600f800d0462 0x48c00180130d45 0x89c0068021003e 0xe4c3a5400d801a)))) (q (q (q (w 0x4940e686d5020a 0x19c35984410da2 0x1994256821d011e 0x1b6436280370d46) (w 0xdec1bb82b70d2a 0x4cc3694013801a 0xdd410e86b3013e 0x210a00fc37b0cca)) (q (w 0x1b1426f801f0882 0x10f4099401f86ee 0x136416483688043 0x3f425e849f01da) (w 0x1c5c0f481eb04a2 0x1b4c42d85890e5a 0x1acc14281cd0042 0x7c368821d087a))) (q (q (w 0x1a5436286a30cca 0x4c1bd837706ea 0x8bc35e4013801a 0xdec009814e803f) (w 0x30c0064013801a 0x4e0098229001b 0x1b5c00982310019 0x734141817c801b)) (q (w 0x40402688128027 0x84400e40218992 0x11dc0b0402d85e2 0xbe252848d022e) (w 0x145407d83ad06e1 0x8042c4858d0096 0x1b4c09284090406 0xc14286d10012))))))) (q (q (q (q (q (q (w 0x18ac3d8802e8013 0xc741ab8009089e 0x1ec13a87b50c46 0x1a5436c805f00aa) (w 0xdd433286b3002e 0xe743cf402f8882 0xb2416e8361002a 0xb40178842802b)) (q (w 0x341ba8003003a 0x21425e402f85e2 0x9d435984410012 0x17c02a807b1086) (w 0x5c34a86d90d66 0xbc00e802d0cca 0x30c001800d05e2 0x1b4c09280068013))) (q (q (w 0x1b1400c87e90da2 0x1acc13a807b1086 0x84433280170d2a 0xc0048005070e) (w 0x874003c00d0186 0x1611480048013 0x15c35e809f0da1 0xec25e86d3045e)) (q (w 0x1a541c182f10882 0x210c00f40198d46 0x8a436c86b30032 0x26003800d0012) (w 0x1c00480df0009 0x1f9401440058dae 0x209a003c273095a 0x1ecc1f3838708ea)))) (q (q (q (w 0x10dc13381ef097a 0x12b4264844f0c56 0x6625680508013 0x1324394817f0e31) (w 0xe5c278401d84ea 0x1b424783a90336 0x1fd43dc844f0872 0x1324315874d08ea)) (q (w 0x15841cd81f0803f 0xa63ad87450396 0x161c03980470da5 0x20441d5884f0bc6) (w 0x3c342847304f6 0x188c3da8007063a 0x12b4332801700f6 0x84434a82290d66))) (q (q (w 0x117423c882a800f 0xeec2c588110bc2 0x72c159827b03fa 0x7c40ae815f02ce) (w 0x7423f80ab063a 0x5c03d82750c46 0x1b4425680530cca 0x1c11482110d66)) (q (w 0x1400d86d7001a 0x22003c003056e 0x11e401140098452 0x1a0a007c3c70852) (w 0x140c00c814103b6 0x804014858b0756 0x3c3698125081a 0x1d418e816704f6))))) (q (q (q (q (w 0x5c03d82750c46 0x12b426480530cca 0x1b540db86b3056e 0x84411480030012) (w 0x1a54006801b000e 0x1d2a003c0050dae 0x1b4409280270ebe 0x110421e86b30daa)) (q (w 0x1c5410e86a30d7a 0x8a406f822f097a 0xdd41bb835d0186 0x1b5c34a84ad000e) (w 0x32002c00d000a 0x89c00282310146 0x1b4a002c6d7000a 0x2003c6950822))) (q (q (w 0x2004c00502aa 0x181436c400d82f6 0x140008403007e 0x3e00483c7089e) (w 0x1a5400f84250d89 0x14000800f0db2 0x1400080070012 0x141bc800309f2)) (q (w 0xa9a003c005001a 0x1a12004c8130022 0x1acc422801300ee 0x36c00486c50756) (w 0x1b6420c84c908da 0x420186a30da2 0x141bc8003000e 0x1b7c20286e2801b)))) (q (q (q (w 0x4638d86d2801f 0x13e400680050002 0x3600283790006 0x2c01981490c49) (w 0x1c00686d9089e 0x141bc800309f2 0x86400b80388017 0x1c6402080870d8a)) (q (w 0x1b4c36c840f0992 0x3422780010806 0x141bc800b000e 0x79c39883608017) (w 0x2841ef80fd0592 0x41c33b4017889e 0x94400b84a10122 0x1fb438c81cd073a))) (q (q (w 0x100c00586d90d66 0x1c006844f0002 0x2e00283790006 0x14ec02d82190cc9) (w 0x19dc03283650bb2 0x1fb438c8087073a 0x3422786d90d0a 0x2c0028379000e)) (q (w 0x18bc126864c8033 0x94400b83ab0942 0x1c640e68013073a 0x1b6435986850fda) (w 0x4201800b0032 0x141bc8003056e 0x1a8c006844f000e 0x141bc800309f2)))))) (q (q (q (w 0x2600486d88017 0x1edc1a683990639 0x12ac13987ad0112 0x76400483c9001e) (w 0xf401086848013 0x2c00283790006 0x199426480db0756 0x1b640058007044a)) (q (w 0x94176802a801b 0x174404c8015077e 0x9d431186c50a6a 0x10643e3807b01ca) (w 0x1b4435986850cee 0x2c00084b900ba 0xde400183ab00a6 0x841128665000a))) (q (q (w 0x36c00580070112 0x2400686d90992 0x1400080070016 0x13e400280010022) (w 0x2600283790006 0x100c24784750db1 0x10c3a6844f0002 0x284252862b04ce)) (q (w 0x2400580050226 0xde400184f9000e 0x131c0014001800a 0x800506f2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h42 h43 h48 h58 h59 h62 h64 h92 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u126 := (R (R (R Z4139 u48 48) u62 62) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801694 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1366 u28 28) u59 59),Z2645,Z3765⟩,⟨(R u43 Z530 43),Z1558,Z2859,Z3964⟩,⟨Z896,Z1844,Z3317,Z896⟩,⟨(R u85 Z1110 85),(R u42 Z2239 42),Z3568,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1432 92),Z2665,Z3817⟩,⟨Z613,Z1588,(R u121 Z2936 121),Z4038⟩,⟨Z943,(R u37 Z1906 37),Z3375,Z943⟩,⟨(R u85 Z1168 85),(R u42 Z2347 42),Z3619,(R u85 Z1168 85)⟩⟩,⟨⟨Z308,(R u21 Z1458 21),Z2690,Z3864⟩,⟨Z695,(R u64 Z1622 64),(R u57 Z3117 57),Z4075⟩,⟨(R Z1011 u28 28),(R u37 Z1970 37),Z3449,(R Z1011 u28 28)⟩,⟨Z1218,Z2488,Z3658,Z1218⟩⟩,⟨⟨(R u42 Z475 42),(R Z1524 u62 62),Z2813,Z3925⟩,⟨Z780,(R u43 Z1770 43),(R u64 Z3214 64),Z4150⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3508,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1294,(R Z2589 u122 122),Z3722,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1393,Z2651,Z3776⟩,⟨Z544,Z1562,Z2886,Z3978⟩,⟨Z901,Z1865,Z3322,Z901⟩,⟨(R u21 Z1131 21),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3574,(R u21 Z1131 21)⟩⟩,⟨⟨Z151,(R u92 Z1436 92),Z2675,Z3829⟩,⟨(R Z640 u5 5),Z1595,(R u121 Z2943 121),Z4046⟩,⟨Z954,(R u37 Z1912 37),Z3399,Z954⟩,⟨Z1187,(R (R Z2377 u106 106) u112 112),Z3637,Z1187⟩⟩,⟨⟨Z376,(R u21 Z1467 21),Z2766,Z3870⟩,⟨Z731,Z1712,(R u126 (R u121 Z3132 121) 126),Z4107⟩,⟨Z1016,(R u101 Z1995 101),Z3470,Z1016⟩,⟨Z1226,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668,Z1226⟩⟩,⟨⟨Z480,(R u126 Z1536 126),(R Z2830 u53 53),Z3933⟩,⟨Z788,(R u43 Z1785 43),(R Z3237 u59 59),Z788⟩,⟨(R u21 Z1080 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3517,(R u21 Z1080 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2594,Z3742,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 Z1424 92),Z2656,Z3784⟩,⟨Z570,Z1571,(R Z2909 u128 128),Z4019⟩,⟨Z922,(R u37 Z1873 37),Z3327,Z922⟩,⟨(R u21 Z1142 21),(R u37 Z2290 37),Z3589,(R u21 Z1142 21)⟩⟩,⟨⟨Z161,(R u92 Z1440 92),Z2679,Z3840⟩,⟨Z648,Z1599,(R u121 Z3029 121),Z4053⟩,⟨Z980,(R u101 Z1936 101),Z3425,Z980⟩,⟨Z1194,(R u43 Z2399 43),Z3644,Z1194⟩⟩,⟨⟨(R Z429 u41 41),Z1500,Z2792,Z3880⟩,⟨Z743,(R u42 Z1729 42),(R u126 Z3192 126),(R (R Z4133 u48 48) u112 112)⟩,⟨(R u92 Z1029 92),Z2017,Z3491,(R u92 Z1029 92)⟩,⟨(R u57 Z1245 57),Z2551,Z3707,(R u57 Z1245 57)⟩⟩,⟨⟨(R u43 Z516 43),Z1543,Z2839,Z3945⟩,⟨(R Z800 u48 48),Z1818,(R Z3261 u128 128),(R Z800 u48 48)⟩,⟨(R u21 Z1084 21),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3524,(R u21 Z1084 21)⟩,⟨(R Z1339 u122 122),(R Z2618 u59 59),Z3747,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u92 Z1428 92),Z2661,Z3792⟩,⟨(R Z590 u28 28),Z1579,(R u57 Z2925 57),Z4027⟩,⟨Z929,(R u101 Z1889 101),Z3341,Z929⟩,⟨(R u85 Z1156 85),(R u101 Z2313 101),Z3608,(R u85 Z1156 85)⟩⟩,⟨⟨Z187,(R u92 Z1446 92),Z2685,Z3859⟩,⟨Z681,Z1609,Z3052,Z4061⟩,⟨Z992,Z1958,Z3437,Z992⟩,⟨Z1201,Z2424,Z3651,Z1201⟩⟩,⟨⟨(R u42 Z469 42),Z1511,(R u126 Z2797 126),(R (R Z3909 u48 48) u112 112)⟩,⟨Z773,Z1750,(R (R u126 (R Z3207 u122 122) 126) u128 128),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u21 Z1050 21),Z2049,Z3500,(R u21 Z1050 21)⟩,⟨(R u121 Z1265 121),(R Z2565 u58 58),Z3715,(R u121 Z1265 121)⟩⟩,⟨⟨(R u43 Z521 43),Z1547,Z2849,Z3953⟩,⟨Z809,Z1834,(R u64 Z3271 64),Z809⟩,⟨(R u85 Z1104 85),(R u43 (R u42 Z2226 42) 43),Z3560,(R u85 Z1104 85)⟩,⟨Z1358,Z2641,Z3754,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1367 u59 59),Z2647,Z3773⟩,⟨(R u43 Z531 43),Z1559,Z2863,Z3965⟩,⟨Z897,Z1846,Z3318,Z897⟩,⟨(R u85 Z1111 85),Z2269,Z3569,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1433 92),Z2666,Z3821⟩,⟨Z619,Z1589,(R u121 Z2938 121),(R (R Z4041 u48 48) u112 112)⟩,⟨Z944,(R u37 Z1907 37),Z3384,Z944⟩,⟨(R u85 Z1169 85),(R (R Z2353 u48 48) u62 62),Z3620,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1461 21),Z2692,Z3866⟩,⟨Z719,(R u64 Z1626 64),(R u57 Z3118 57),Z4078⟩,⟨(R Z1013 u28 28),(R u37 Z1971 37),Z3458,(R Z1013 u28 28)⟩,⟨Z1219,(R u57 Z2490 57),Z3661,Z1219⟩⟩,⟨⟨(R u42 Z477 42),(R u126 Z1530 126),Z2823,Z3928⟩,⟨Z782,(R u43 Z1773 43),(R u64 Z3221 64),Z4153⟩,⟨Z1076,(R u42 (R Z2139 u41 41) 42),Z3509,Z1076⟩,⟨Z1296,(R Z2591 u122 122),Z3724,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1421 92),Z2652,Z3780⟩,⟨Z565,Z1565,Z2888,Z3980⟩,⟨Z903,Z1867,Z3323,Z903⟩,⟨(R u21 Z1133 21),Z2276,Z3577,(R u21 Z1133 21)⟩⟩,⟨⟨Z155,(R u92 Z1437 92),Z2676,Z3830⟩,⟨(R Z642 u5 5),Z1596,(R (R u121 Z2945 121) u122 122),Z4047⟩,⟨Z956,(R u37 Z1913 37),Z3408,Z956⟩,⟨Z1188,Z2382,Z3639,Z1188⟩⟩,⟨⟨Z377,Z1470,(R (R Z2777 u53 53) u62 62),Z3871⟩,⟨Z734,(R u42 Z1723 42),(R u126 (R u121 Z3137 121) 126),Z4110⟩,⟨(R u92 Z1020 92),(R u101 Z1997 101),Z3471,(R u92 Z1020 92)⟩,⟨Z1235,Z2541,Z3670,Z1235⟩⟩,⟨⟨Z512,(R u126 Z1539 126),(R Z2832 u53 53),Z3936⟩,⟨Z789,(R Z1788 u33 33),(R Z3258 u128 128),Z789⟩,⟨(R u21 Z1081 21),(R u43 Z2188 43),Z3519,(R u21 Z1081 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2613,Z3743,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1425 92),Z2657,Z3786⟩,⟨Z576,Z1572,(R Z2910 u128 128),Z4022⟩,⟨Z924,(R u37 Z1875 37),Z3328,Z924⟩,⟨(R u21 Z1143 21),(R u37 Z2296 37),Z3598,(R u21 Z1143 21)⟩⟩,⟨⟨Z163,(R u92 Z1441 92),Z2680,Z3841⟩,⟨Z671,Z1600,(R u121 Z3036 121),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z983 u81 81),(R u101 Z1937 101),Z3428,(R Z983 u81 81)⟩,⟨Z1195,(R u43 Z2400 43),Z3645,Z1195⟩⟩,⟨⟨Z459,Z1501,(R u126 Z2793 126),Z3881⟩,⟨Z748,(R u42 Z1730 42),(R u126 Z3204 126),(R (R Z4134 u48 48) u112 112)⟩,⟨(R u92 Z1035 92),Z2023,Z3493,(R u92 Z1035 92)⟩,⟨(R u57 Z1248 57),Z2557,Z3708,(R u57 Z1248 57)⟩⟩,⟨⟨Z518,(R u126 Z1544 126),Z2840,Z3946⟩,⟨(R Z801 u48 48),Z1819,(R Z3262 u128 128),(R Z801 u48 48)⟩,⟨(R u21 Z1085 21),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3525,(R u21 Z1085 21)⟩,⟨Z1341,(R Z2619 u59 59),Z3749,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u92 Z1429 92),Z2662,Z3810⟩,⟨(R Z591 u28 28),Z1583,(R u57 Z2927 57),Z4030⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),Z3351,(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),(R u101 Z2317 101),Z3610,(R u85 Z1157 85)⟩⟩,⟨⟨Z261,(R u21 Z1449 21),Z2686,Z3861⟩,⟨Z684,Z1614,(R (R (R Z3076 u28 28) u58 58) u59 59),Z4064⟩,⟨Z993,(R u37 Z1959 37),Z3439,Z993⟩,⟨Z1213,Z2428,Z3652,Z1213⟩⟩,⟨⟨Z471,Z1512,(R Z2802 u117 117),Z3918⟩,⟨Z775,(R (R Z1760 u97 97) u106 106),(R u126 (R Z3209 u122 122) 126),Z4141⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2056,Z3501,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1268 121),(R Z2566 u58 58),Z3716,(R u121 Z1268 121)⟩⟩,⟨⟨(R u43 Z522 43),Z1553,Z2850,Z3954⟩,⟨Z815,Z1839,(R u64 Z3273 64),Z815⟩,⟨(R u85 Z1106 85),(R u43 (R u42 Z2227 42) 43),Z3563,(R u85 Z1106 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2642,Z3756,(R (R Z1363 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z1372 92),Z2649,Z3774⟩,⟨(R u43 Z532 43),Z1560,(R u64 Z2874 64),(R (R Z3972 u48 48) u112 112)⟩,⟨Z898,Z1849,Z3319,Z898⟩,⟨Z1129,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3570,Z1129⟩⟩,⟨⟨Z141,(R u92 Z1434 92),Z2667,Z3823⟩,⟨Z621,Z1591,(R u121 Z2939 121),Z4042⟩,⟨Z945,(R u37 Z1910 37),Z3385,Z945⟩,⟨(R u85 Z1170 85),(R u126 Z2365 126),Z3632,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z326 u5 5),(R u21 Z1462 21),Z2698,Z3868⟩,⟨Z720,(R Z1627 u28 28),(R u57 Z3124 57),(R (R Z4105 u48 48) u112 112)⟩,⟨(R Z1014 u28 28),(R u37 Z1972 37),Z3467,(R Z1014 u28 28)⟩,⟨Z1221,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663,Z1221⟩⟩,⟨⟨(R u42 Z478 42),Z1532,(R Z2827 u53 53),(R (R Z3931 u48 48) u112 112)⟩,⟨Z783,(R u43 Z1774 43),Z3227,Z4164⟩,⟨(R u21 Z1077 21),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3512,(R u21 Z1077 21)⟩,⟨Z1305,(R Z2592 u122 122),Z3733,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1422 92),Z2654,Z3782⟩,⟨Z566,Z1566,(R Z2906 u128 128),Z4017⟩,⟨(R Z906 u17 17),Z1868,Z3325,(R Z906 u17 17)⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3578,(R u21 Z1140 21)⟩⟩,⟨⟨Z158,(R u92 Z1438 92),Z2677,Z3833⟩,⟨(R Z644 u5 5),Z1597,(R u121 Z3026 121),Z4049⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),Z3412,(R Z962 u17 17)⟩,⟨Z1189,(R u43 Z2394 43),Z3641,Z1189⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1475 85),(R (R Z2778 u53 53) u62 62),Z3872⟩,⟨Z736,(R u42 Z1726 42),(R u126 (R u121 Z3138 121) 126),Z4111⟩,⟨(R u92 Z1023 92),(R u101 Z1998 101),Z3488,(R u92 Z1023 92)⟩,⟨(R u57 Z1239 57),Z2545,Z3690,(R u57 Z1239 57)⟩⟩,⟨⟨Z513,(R u126 Z1541 126),Z2837,Z3939⟩,⟨Z791,Z1797,(R Z3259 u128 128),Z791⟩,⟨(R u21 Z1082 21),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3521,(R u21 Z1082 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2615 u59 59),Z3745,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u92 Z1426 92),Z2658,Z3789⟩,⟨(R Z588 u28 28),Z1573,(R Z2911 u128 128),(R (R Z4025 u48 48) u112 112)⟩,⟨Z925,(R u37 Z1879 37),Z3331,Z925⟩,⟨(R u21 Z1144 21),(R Z2299 u41 41),Z3601,(R u21 Z1144 21)⟩⟩,⟨⟨Z164,(R u92 Z1444 92),Z2681,Z3854⟩,⟨Z677,Z1603,(R u121 Z3038 121),Z4057⟩,⟨Z989,(R u101 Z1939 101),Z3432,Z989⟩,⟨Z1199,(R u43 Z2401 43),Z3647,Z1199⟩⟩,⟨⟨(R u42 Z463 42),Z1503,(R u126 Z2794 126),Z3885⟩,⟨Z771,(R u42 Z1732 42),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R (R Z4137 u48 48) u112 112)⟩,⟨(R u21 Z1044 21),(R Z2035 u48 48),Z3495,(R u21 Z1044 21)⟩,⟨(R u57 Z1251 57),(R Z2562 u58 58),Z3712,(R u57 Z1251 57)⟩⟩,⟨⟨(R u43 Z519 43),(R u126 Z1545 126),Z2841,Z3949⟩,⟨Z804,Z1822,Z3263,Z804⟩,⟨Z1102,Z2223,Z3528,Z1102⟩,⟨Z1353,Z2630,Z3750,Z1353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 Z1430 92),Z2663,Z3813⟩,⟨(R u92 Z601 92),Z1585,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4033⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3359,Z936⟩,⟨(R u85 Z1159 85),Z2329,Z3613,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1452 21),Z2687,Z3862⟩,⟨Z687,(R u64 Z1615 64),(R (R Z3099 u122 122) u128 128),(R (R Z4070 u48 48) u112 112)⟩,⟨Z999,(R u37 Z1960 37),Z3445,Z999⟩,⟨Z1215,(R (R Z2429 u107 107) u112 112),Z3653,Z1215⟩⟩,⟨⟨(R u42 Z472 42),Z1514,Z2806,Z3922⟩,⟨Z777,(R (R Z1763 u97 97) u106 106),(R (R u126 (R Z3210 u122 122) 126) u128 128),Z4144⟩,⟨(R u85 Z1060 85),(R u42 Z2132 42),Z3505,(R u85 Z1060 85)⟩,⟨(R u121 Z1274 121),(R Z2567 u58 58),Z3718,(R u121 Z1274 121)⟩⟩,⟨⟨(R u43 Z525 43),Z1554,Z2852,Z3957⟩,⟨Z883,Z1842,(R u64 Z3282 64),Z883⟩,⟨(R u85 Z1107 85),(R u43 Z2233 43),Z3564,(R u85 Z1107 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2643,Z3757,(R (R Z1364 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u92 Z1375 92),Z2650,Z3775⟩,⟨Z533,Z1561,Z2882,Z3974⟩,⟨Z899,Z1855,Z3321,Z899⟩,⟨(R u21 Z1130 21),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3572,(R u21 Z1130 21)⟩⟩,⟨⟨Z149,(R u92 Z1435 92),Z2674,Z3825⟩,⟨Z622,Z1592,(R u121 Z2941 121),Z4043⟩,⟨Z946,(R u37 Z1911 37),Z3390,Z946⟩,⟨Z1182,(R u126 Z2375 126),Z3635,Z1182⟩⟩,⟨⟨Z346,(R u21 Z1464 21),Z2753,Z3869⟩,⟨Z724,(R Z1656 u128 128),(R (R Z3129 u53 53) u62 62),Z4106⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),Z3469,(R Z1015 u28 28)⟩,⟨Z1223,(R u121 Z2516 121),Z3665,Z1223⟩⟩,⟨⟨(R u42 Z479 42),(R u126 Z1533 126),(R Z2829 u53 53),Z3932⟩,⟨Z785,(R u43 Z1782 43),Z3231,Z4166⟩,⟨(R u21 Z1078 21),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3515,(R u21 Z1078 21)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2593 u122 122),Z3735,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1423 92),Z2655,Z3783⟩,⟨Z567,Z1570,(R Z2907 u128 128),Z4018⟩,⟨(R Z908 u17 17),Z1870,Z3326,(R Z908 u17 17)⟩,⟨(R u21 Z1141 21),(R u37 Z2284 37),Z3579,(R u21 Z1141 21)⟩⟩,⟨⟨Z160,(R u92 Z1439 92),Z2678,Z3835⟩,⟨Z647,Z1598,(R u121 Z3027 121),Z4050⟩,⟨Z971,(R u101 Z1934 101),Z3424,Z971⟩,⟨Z1193,(R u43 Z2395 43),Z3642,Z1193⟩⟩,⟨⟨(R u1 Z420 1),Z1496,(R u126 Z2790 126),Z3875⟩,⟨Z741,(R u42 Z1727 42),(R u121 Z3144 121),Z4113⟩,⟨(R u92 Z1024 92),Z2011,Z3489,(R u92 Z1024 92)⟩,⟨(R u57 Z1242 57),Z2547,Z3696,(R u57 Z1242 57)⟩⟩,⟨⟨Z515,(R u126 Z1542 126),Z2838,Z3944⟩,⟨Z794,(R (R Z1813 u97 97) u107 107),(R Z3260 u128 128),Z794⟩,⟨(R u21 Z1083 21),(R u43 (R Z2192 u41 41) 43),Z3522,(R u21 Z1083 21)⟩,⟨(R u92 Z1325 92),(R Z2616 u59 59),Z3746,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u92 Z1427 92),Z2660,Z3791⟩,⟨(R Z589 u28 28),Z1577,(R u57 Z2923 57),Z4026⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3339,Z927⟩,⟨Z1154,(R u101 Z2304 101),Z3602,Z1154⟩⟩,⟨⟨Z186,(R u92 Z1445 92),Z2684,Z3858⟩,⟨Z678,Z1606,(R u121 Z3040 121),Z4058⟩,⟨Z990,Z1957,Z3433,Z990⟩,⟨Z1200,(R Z2406 u48 48),Z3649,Z1200⟩⟩,⟨⟨(R u42 Z466 42),Z1506,(R u126 Z2796 126),Z3892⟩,⟨Z772,(R Z1735 u33 33),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u21 Z1046 21),Z2043,Z3496,(R u21 Z1046 21)⟩,⟨(R Z1256 u17 17),(R Z2563 u58 58),Z3713,(R Z1256 u17 17)⟩⟩,⟨⟨Z520,(R u126 Z1546 126),Z2842,(R (R Z3952 u48 48) u112 112)⟩,⟨Z808,Z1828,(R u64 Z3269 64),Z808⟩,⟨(R u85 Z1103 85),(R u43 (R u42 Z2225 42) 43),Z3543,(R u85 Z1103 85)⟩,⟨Z1355,Z2639,Z3752,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u92 Z1431 92),Z2664,Z3816⟩,⟨(R u92 Z611 92),Z1586,(R u121 Z2935 121),Z4035⟩,⟨Z941,Z1905,Z3372,Z941⟩,⟨(R u85 Z1166 85),(R u42 Z2336 42),Z3616,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1456 21),Z2689,Z3863⟩,⟨Z690,(R u64 Z1621 64),Z3105,Z4071⟩,⟨Z1001,(R u37 Z1969 37),Z3446,Z1001⟩,⟨Z1217,(R (R Z2430 u107 107) u112 112),Z3656,Z1217⟩⟩,⟨⟨(R u42 Z474 42),(R Z1523 u62 62),Z2811,Z3923⟩,⟨Z778,Z1765,Z3211,Z4147⟩,⟨(R u85 Z1062 85),(R u42 Z2135 42),Z3506,(R u85 Z1062 85)⟩,⟨Z1288,(R Z2588 u122 122),Z3721,Z1288⟩⟩,⟨⟨(R u43 Z528 43),Z1556,(R Z2855 u117 117),Z3960⟩,⟨Z894,Z1843,(R u64 (R (R Z3288 u48 48) u62 62) 64),Z894⟩,⟨(R u85 Z1109 85),(R u42 Z2238 42),Z3566,(R u85 Z1109 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2644,Z3763,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
