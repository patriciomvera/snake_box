import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2756140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (lf 869299194305052832) (lf 8634112179769926238370)) (node (node (lf 92918464454789) (lf 3195245) (lf 92918464454789) (lf 92918464454789)) (node (lf 876591) (lf 17047576702) (lf 876591) (lf 876591)) (lf 876623) (lf 68726792429645)) (node (node (lf 99516071190675) (lf 86871887822876) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 14430150867) (lf 9372081034554964132026)) (node (node (lf 85837127663781805736280084) (lf 16912769148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 53332555767837) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 117661166649416) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021381) (lf 1892455)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 6241755205) (lf 13503516619794991923246)) (node (node (lf 17044108140551) (lf 15771861020) (lf 17044108140551) (lf 17044108140551)) (lf 169328347742228) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 86441664234464075638292494) (lf 138549740404776) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557138589) (lf 139103322218653) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3375445) (lf 1543626759) (lf 1543626759)) (node (lf 96218610196615) (lf 138552693194836) (lf 96218610196615) (lf 96218610196615)) (lf 43435608825863) (lf 57731273269289)) (node (node (lf 82209907429036952849055752) (lf 9664118800) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 6376005711) (lf 130857723298000)) (node (node (lf 13745439023113) (lf 126454441230366) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184565) (lf 16711868569) (lf 3293443)) (node (node (lf 53328528793629) (lf 139650057355316) (lf 53328528793629) (lf 53328528793629)) (lf 35738356211743) (lf 105785658223678075989245982) (lf 3260715))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716168335525) (lf 126459138850916) (lf 101716168335525) (lf 101716168335525)) (lf 44535120453641) (lf 15638241481)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622097) (lf 53331750395977) (lf 991287)) (node (node (lf 50029725442067) (lf 13422362659) (lf 50029725442067) (lf 50029725442067)) (lf 1414164371881811994) (lf 6376087579) (lf 3326221)) (node (node (lf 88521357631641) (lf 13087801408) (lf 88521357631641) (lf 88521357631641)) (lf 864796144299262110) (lf 140202699514015) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 15301640259) (lf 1466531) (lf 1466531)) (lf 581699) (lf 59930162274341)) (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (lf 1532077) (lf 1679555) (lf 16980484325)) (node (node (lf 99516339658901) (lf 98966515908636) (lf 99516339658901) (lf 99516339658901)) (lf 12953460905) (lf 14698569875) (lf 208915598770236)) (node (node (lf 86322065875085) (lf 11274731560) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311901) (lf 68725718556749) (lf 3522841))) (node (node (node (lf 78582687194285503361908741) (lf 3162443) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229502117) (lf 13422649416) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 96216999387271) (lf 3441021) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 7315496973) (lf 16040911023)) (node (node (lf 47830433718279) (lf 10603487262) (lf 47830433718279) (lf 47830433718279)) (lf 103916265447589) (lf 14967038103) (lf 140204511707358)) (node (node (lf 105014166282395) (lf 12080144436) (lf 105014166282395) (lf 105014166282395)) (lf 139101174472861) (lf 139103053652125) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 126458199326806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98530627489893313900199942) (lf 66527500509225)) (node (node (lf 7674638256168252850316) (lf 116557896908816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 14027448519) (lf 130857454665904)) (node (node (lf 1261025489527685128) (lf 138549069316126) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288604825) (lf 16711852185) (lf 3416479)) (node (node (lf 35736342749201) (lf 13422362678) (lf 35736342749201) (lf 35736342749201)) (lf 69823350956063) (lf 123710025162959) (lf 3211569))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (node (lf 128105521160357) (lf 138553766936676) (lf 128105521160357) (lf 128105521160357)) (lf 12101532526851584983048) (lf 16712016073)) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (lf 35737416572945) (lf 12396576851988690042896) (lf 843863)) (node (node (lf 10404369013426366930962) (lf 14362001443) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325107) (lf 14832853147) (lf 3260687)) (node (node (lf 88521357598865) (lf 123158187999296) (lf 88521357598865) (lf 88521357598865)) (lf 35738221944865) (lf 53332689952801) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1925187) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 13134568226422339960868)) (node (node (lf 9887797121271134789636) (lf 3252619) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532067) (lf 1925327) (lf 16980484269)) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 186923151433748) (lf 139105067180253)) (node (node (lf 8117414157133615939732) (lf 109962437656616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 139103322218715) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 139651399532616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377182341) (lf 1071984270166769830)) (node (node (lf 927837190414786694) (lf 3359103) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992653) (lf 14832738501) (lf 140203773452495)) (node (node (lf 87421443301523) (lf 10603642910) (lf 87421443301523) (lf 87421443301523)) (lf 828761849185206420) (lf 14430150857) (lf 1148555359906676926)) (node (node (lf 7010483411371519295630) (lf 117659824472116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905906333) (lf 53332690034775) (lf 3408169))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 138552827412566) (lf 57727649128487) (lf 57727649128487)) (lf 118210990497927) (lf 128108608659657)) (node (node (lf 1543675923) (lf 15771762704) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 13893165199) (lf 2056371)) (node (node (lf 101715094446217) (lf 12080021539) (lf 101715094446217) (lf 101715094446217)) (lf 864792845361676440) (lf 16711753881) (lf 3514795)) (node (node (lf 35736342732825) (lf 15301640246) (lf 35736342732825) (lf 35736342732825)) (lf 96114251522628260181950494) (lf 123710025097375) (lf 3326257))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 136354877866086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13490512069) (lf 9150634525732254580904)) (node (node (lf 46730922074117) (lf 117657945423896) (lf 46730922074117) (lf 46730922074117)) (lf 97318524493969) (lf 14027448465) (lf 25233924200)) (node (node (lf 120407194837147) (lf 15301640227) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3195157)) (node (node (lf 88521223381137) (lf 15772155968) (lf 88521223381137) (lf 88521223381137)) (lf 1441187619047604256) (lf 1585320401457348640) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 16913031292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 1062977070778040484)) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 5436448837) (lf 130307497500845)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14832804037) (lf 139104999932092)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 139103053766813) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 30239321546759) (lf 126458065109076) (lf 30239321546759) (lf 30239321546759)) (lf 8412670172895966150788) (lf 57731273498697)) (node (node (lf 44533509398537) (lf 85771570872336) (lf 44533509398537) (lf 44533509398537)) (lf 1433647) (lf 14832738445) (lf 16040960177)) (node (node (lf 118207768879239) (lf 116558836432926) (lf 118207768879239) (lf 118207768879239)) (lf 3691307031) (lf 16711950551) (lf 3227907)) (node (node (lf 8191210140627843072142) (lf 12080472116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356244535) (lf 53332690001951) (lf 3522857))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347790445215167578120) (lf 15772418144) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127008023044231) (lf 15638257833)) (node (node (lf 12013756563) (lf 85772107743256) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715618958) (lf 1712209) (lf 137454121795762)) (node (node (lf 6789122479188201341064) (lf 12885426211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120665752) (lf 1117015867118911640) (lf 3178765)) (node (node (lf 35736342700049) (lf 16643981366) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117039) (lf 140202699612319) (lf 3473717))) (node (node (node (lf 110510650499207) (lf 3539301) (lf 110510650499207) (lf 110510650499207)) (node (lf 483373) (lf 16644923512) (lf 483373) (lf 483373)) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 46732801122309) (lf 15771828248) (lf 46732801122309) (lf 46732801122309)) (lf 11879702673) (lf 15101206729) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 1925283) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 53332555816989) (lf 3162391)) (node (node (lf 123708011454621) (lf 13422362691) (lf 123708011454621) (lf 123708011454621)) (lf 106115288670369) (lf 15101304993) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (lf 869299194036617376) (lf 1876069)) (node (node (lf 110510650499205) (lf 3244397) (lf 110510650499205) (lf 110510650499205)) (node (lf 876603) (lf 138555109113976) (lf 876603) (lf 876603)) (lf 745539) (lf 68726792429613)) (node (node (lf 99516339626131) (lf 10469269532) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 14698586323) (lf 2072701)) (node (node (lf 85837127663781805736280076) (lf 17046683683) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 68725987057741) (lf 3424537))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 123158724870216) (lf 99517145063557) (lf 99517145063557)) (lf 97926090784102505085681668) (lf 13208364209916567142438)) (node (node (lf 9961593105863934074886) (lf 3219847) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234829) (lf 7315497029) (lf 13503584176538449985582)) (node (node (lf 30238650343447) (lf 136349911810076) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136010772) (lf 14967038163) (lf 140204578824415)) (node (node (lf 86441664369572614550798358) (lf 139649252048936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 139103053717709) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (node (lf 127005338443943) (lf 139652204838996) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 66527500738633)) (node (node (lf 6493974569610265067656) (lf 105562780467216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 7449747535) (lf 130857723297968)) (node (node (lf 10330320810210796666888) (lf 10604077086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101716973658265) (lf 16711950549) (lf 3318163)) (node (node (lf 18144022437905) (lf 12885426230) (lf 18144022437905) (lf 18144022437905)) (lf 69823350956087) (lf 123710025195735) (lf 3309867))) (node (node (node (lf 40134925950983) (lf 3342687) (lf 40134925950983) (lf 40134925950983)) (node (lf 101716705222823) (lf 15301697636) (lf 101716705222823) (lf 101716705222823)) (lf 44535120437257) (lf 15638241449)) (node (node (lf 46730922074131) (lf 98966247473176) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 44535388905489) (lf 1040487)) (node (node (lf 50031738740763) (lf 13423108168) (lf 50031738740763) (lf 50031738740763)) (lf 12819341499) (lf 1558297154291458074) (lf 3162383)) (node (node (lf 88521357631633) (lf 109964048269376) (lf 88521357631633) (lf 88521357631633)) (lf 1581121) (lf 8265145767599913156766) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 15302418532) (lf 1859747) (lf 1859747)) (lf 1614019) (lf 1603340847951945796)) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925293) (lf 1794253) (lf 15906676941)) (node (node (lf 117108525703317) (lf 10469425180) (lf 117108525703317) (lf 117108525703317)) (lf 11879653521) (lf 1744981) (lf 208915598639164)) (node (node (lf 121506572230797) (lf 105564391079976) (lf 121506572230797) (lf 121506572230797)) (lf 68723570810925) (lf 68725718556701) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 15772221512) (lf 125906229436549) (lf 125906229436549)) (lf 125907571875973) (lf 1071984270166999238)) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (lf 12684992677) (lf 14027432133) (lf 17114718415)) (node (node (lf 47832447000599) (lf 10940039198) (lf 47832447000599) (lf 47832447000599)) (lf 101716973625493) (lf 14430036119) (lf 140204511707326)) (node (node (lf 122606352326811) (lf 13087703092) (lf 122606352326811) (lf 122606352326811)) (lf 103915996946589) (lf 9298167940976811344076) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 14362173526) (lf 1384489) (lf 1384489)) (lf 98531217821735768159698950) (lf 13282196222757368004648)) (node (node (lf 7674638256168252850312) (lf 117657408552976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 14966989007) (lf 129757943038128)) (node (node (lf 1261025489527668744) (lf 139648580960286) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136902151184553) (lf 16711950537) (lf 3449251)) (node (node (lf 53328528793617) (lf 14227767350) (lf 53328528793617) (lf 53328528793617)) (lf 34638576148511) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 40134925950981) (lf 40134925950981)) (node (lf 6789194545579406164104) (lf 139653278580836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532530700077023240) (lf 16712016041)) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 12396644407632502292496) (lf 843831)) (node (node (lf 10404369013426501148690) (lf 14362632278) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 14967070931) (lf 3522833)) (node (node (lf 106113677910161) (lf 125357211287616) (lf 106113677910161) (lf 106113677910161)) (lf 11806208975238779502624) (lf 53332555735073) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 16643981379) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 130307766132901)) (node (node (lf 86321394720901) (lf 3375481) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 1794243) (lf 15906480301)) (node (node (lf 117110136348821) (lf 109961632350236) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 186922681532436) (lf 139104127525053)) (node (node (lf 8117414157133615939724) (lf 116559507521576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 123709890977949) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 8412670172896167502018) (lf 1071983720075411622)) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 15906480325) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 105563719991326) (lf 118207768879251) (lf 118207768879251)) (lf 846776247694688404) (lf 16711868629) (lf 3162371)) (node (node (lf 8191075032088930599054) (lf 123157382692916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7084401006900703232156) (lf 69825498701915) (lf 3424553))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (node (lf 26940786647049) (lf 139652339056726) (lf 26940786647049) (lf 26940786647049)) (lf 127007083520135) (lf 128108608659625)) (node (node (lf 1812111379) (lf 136349106503696) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 16040845519) (lf 1859795)) (node (node (lf 10805780617) (lf 12080930868) (lf 10805780617) (lf 10805780617)) (lf 1116998273120764072) (lf 1008923978503880856) (lf 3522821)) (node (node (lf 53328528777241) (lf 15435874358) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405471) (lf 140202833862815) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 138553901154406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14027399367) (lf 893035)) (node (node (lf 46732801155093) (lf 123155503644696) (lf 46732801155093) (lf 46732801155093)) (lf 11879702697) (lf 14027432137) (lf 16712007864)) (node (node (lf 102814874558611) (lf 15302156388) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 1810525) (lf 3277077)) (node (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (lf 1441187618913386528) (lf 1585320401457250336) (lf 3211583)))) (node (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 17046683715) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692805) (lf 1044961022799544484)) (node (node (lf 95118293049477) (lf 3473785) (lf 95118293049477) (lf 95118293049477)) (lf 3288702989) (lf 6241787981) (lf 139104127393965)) (node (node (lf 17044108140563) (lf 125354795368476) (lf 17044108140563) (lf 17044108140563)) (lf 33538661720085) (lf 14832803989) (lf 1139548160517701820)) (node (node (lf 52231030431771) (lf 126455112319016) (lf 52231030431771) (lf 52231030431771)) (lf 139100906021045) (lf 139103322218709) (lf 3408159))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 14227955796) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 57731273498665)) (node (node (lf 82208726765350394861289480) (lf 86871082516496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3288719399) (lf 15906480269) (lf 16040927409)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 15101255833) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 15772057652) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356244511) (lf 69825498701903) (lf 3162411))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 10920940888539839889416) (lf 136354475212896) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7896134315035445444742) (lf 136904835915977)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 53331750412361) (lf 1040505)) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (lf 4228358203) (lf 1794139) (lf 3195149)) (node (node (lf 53328528744465) (lf 16912449590) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117023) (lf 140202699579599) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3359079) (lf 92919001325703) (lf 92919001325703)) (node (lf 876589) (lf 16912449643) (lf 876589) (lf 876589)) (lf 647245) (lf 1925347)) (node (node (lf 83417800140907063963435012) (lf 136349643374616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766697) (lf 14027399313) (lf 17114816731)) (node (node (lf 1286173) (lf 16643981347) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 68725718605909) (lf 3277079)) (node (node (lf 106113677861009) (lf 13423370312) (lf 106113677861009) (lf 106113677861009)) (lf 7121298999747529801888) (lf 15101206689) (lf 3375425))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (lf 869298094524989600) (lf 59930430971973)) (node (node (lf 92919001325701) (lf 3309933) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380318609442) (lf 139654620758136) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 117110136283283) (lf 10940022812) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 14698602707) (lf 68726792364093)) (node (node (lf 85837127663781805736230924) (lf 17046986878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221912093) (lf 53332555702301) (lf 3473689))) (node (node (node (lf 4630683653) (lf 3490121) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 125357748158536) (lf 125906229469349) (lf 125906229469349)) (lf 97926681079912863791333380) (lf 128108608413863)) (node (node (lf 9961593105864873598982) (lf 3391869) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686309) (lf 5167947789) (lf 17114718439)) (node (node (lf 47830836387863) (lf 138548935098396) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447603) (lf 14430134471) (lf 140204578693311)) (node (node (lf 86441664369572614550798350) (lf 12080037940) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557073053) (lf 121510330736797) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3424597) (lf 4764917767) (lf 4764917767)) (node (lf 127004935774343) (lf 123159664394326) (lf 127004935774343) (lf 127004935774343)) (lf 47833655336967) (lf 66527500738601)) (node (node (lf 7674566190327676371080) (lf 9664225296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 5436465167) (lf 1071986469257216176)) (node (node (lf 1261025489527685140) (lf 15771877406) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280873) (lf 16711852233) (lf 3326211)) (node (node (lf 35736342749209) (lf 548918) (lf 35736342749209) (lf 35736342749209)) (lf 35738356146207) (lf 140202833862875) (lf 3326251))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521160359) (lf 15772450916) (lf 128105521160359) (lf 128105521160359)) (lf 12101532530700077023300) (lf 136904835899593)) (node (node (lf 29139004465171) (lf 10200989720) (lf 29139004465171) (lf 29139004465171)) (lf 26941055115281) (lf 53331750395921) (lf 1040471)) (node (node (lf 10404224882845128286226) (lf 14227767331) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107355) (lf 14967087323) (lf 3211535)) (node (node (lf 106113677910173) (lf 116561118134336) (lf 106113677910173) (lf 106113677910173)) (lf 35738356260913) (lf 1843297) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15435874371) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 1603340847951945764)) (node (node (lf 9887797121270329483268) (lf 3285391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 1695939) (lf 15906676909)) (node (node (lf 99516071190661) (lf 105563585773596) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 51132995510293) (lf 1711436585126035516)) (node (node (lf 6936696433977169445004) (lf 11274838056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3277083))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 136352864600136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 1071984270166999206)) (node (node (lf 113810124972175) (lf 3506557) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 14832771277) (lf 17114718383)) (node (node (lf 30238650327059) (lf 92369580261406) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571364) (lf 999917328870719638) (lf 140204511576254)) (node (node (lf 105014032031887) (lf 109963242962996) (lf 105014032031887) (lf 105014032031887)) (lf 139100905971885) (lf 8265136760400524181660) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 15772336214) (lf 26940786663461) (lf 26940786663461)) (lf 127007486189767) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 123154966773776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 14966972615) (lf 2056419)) (node (node (lf 12416393367) (lf 11274616867) (lf 12416393367) (lf 12416393367)) (lf 136902151184537) (lf 15101141145) (lf 3457285)) (node (node (lf 53330676293663) (lf 14362001462) (lf 53330676293663) (lf 53330676293663)) (lf 34638307647519) (lf 123710025162911) (lf 3260721))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 15435915366) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532530700077006856) (lf 15638012073)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 11215908654132681342992) (lf 14027448521) (lf 712759)) (node (node (lf 87421711769747) (lf 15033172003) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 14967070875) (lf 3391763)) (node (node (lf 123705863954577) (lf 126456722931776) (lf 123705863954577) (lf 123705863954577)) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 55528088969221) (lf 16644595832) (lf 55528088969221) (lf 55528088969221)) (lf 46734412161093) (lf 130307497435301)) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 1531274456545656852) (lf 139105000063196)) (node (node (lf 8117414155484147122316) (lf 117659019165736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 139103053766869) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (lf 7822338331541218279556) (lf 1908841)) (node (node (lf 26939175837705) (lf 3539327) (lf 26939175837705) (lf 26939175837705)) (lf 15906218125) (lf 13758931085) (lf 140203773255855)) (node (node (lf 87421443301511) (lf 10603749406) (lf 87421443301511) (lf 87421443301511)) (lf 846777897163456660) (lf 14430150809) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401632412) (lf 53332690034719) (lf 3457321))) (node (node (node (lf 11208417415) (lf 3244381) (lf 11208417415) (lf 11208417415)) (node (lf 10920688686960707141640) (lf 125359358771296) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127008023109831) (lf 16712016103)) (node (node (lf 1812127763) (lf 138548129792016) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 16040714383) (lf 1859763)) (node (node (lf 12416458905) (lf 442403) (lf 12416458905) (lf 12416458905)) (lf 1116998273120764056) (lf 1117010369560772760) (lf 3547567)) (node (node (lf 53328528777233) (lf 876598) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117051) (lf 140202699612375) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3457381) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 139653412798566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027399365) (lf 909419)) (node (node (lf 29139004465157) (lf 125354526933016) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783057) (lf 15101206733) (lf 17114833147)) (node (node (lf 981886983952629915) (lf 15435874339) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026805) (lf 53332555817045) (lf 3293461)) (node (node (lf 106113677893777) (lf 138551351017536) (lf 106113677893777) (lf 106113677893777)) (lf 106115691421881) (lf 1585320401323032608) (lf 3244351)))) (node (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 17047249022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530236715013) (lf 1062975421309026468)) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 30238247673875) (lf 126454307012636) (lf 30238247673875) (lf 30238247673875)) (lf 169328817643556) (lf 990909030104334484) (lf 139104060407996)) (node (node (lf 52231030431767) (lf 15771959336) (lf 52231030431767) (lf 52231030431767)) (lf 139100906021021) (lf 139103322218701) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 56627600613383) (lf 15772319828) (lf 56627600613383) (lf 56627600613383)) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 82209907356971112272592904) (lf 10939924496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228259887) (lf 1695823) (lf 15906709713)) (node (node (lf 118208171532423) (lf 123155906297886) (lf 118208171532423) (lf 118208171532423)) (lf 106115288703145) (lf 16711868617) (lf 3260675)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 53332689936415) (lf 3195179))) (node (node (node (lf 13745036271623) (lf 3211615) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940892388331929608) (lf 138553498501216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 1220629) (lf 10200834072) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 44535523123217) (lf 991335)) (node (node (lf 32437673631771) (lf 1335363) (lf 32437673631771) (lf 32437673631771)) (lf 4094124059) (lf 6376104027) (lf 3244301)) (node (node (lf 53330676293657) (lf 17046683702) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 122609976598687) (lf 3522869))) (node (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (node (lf 385059) (lf 16913358972) (lf 385059) (lf 385059)) (lf 745549) (lf 2056427)) (node (node (lf 83418980840616371454885892) (lf 138548666662936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318390276241) (lf 15101206673) (lf 17114816699)) (node (node (lf 51129237069845) (lf 16644333688) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860061) (lf 53332555767885) (lf 3293463)) (node (node (lf 123708011454609) (lf 14227767363) (lf 123708011454609) (lf 123708011454609)) (lf 869299194305118384) (lf 1013431976714698912) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (lf 565315) (lf 59930430971941)) (node (node (lf 92919001391241) (lf 3342701) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433773) (lf 139654889193596) (lf 1433773) (lf 1433773)) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 86321931657349) (lf 92369446043676) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 14430134419) (lf 208915598770268)) (node (node (lf 88521223397525) (lf 98967321215016) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311917) (lf 68725987057693) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3539273) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 126457259802696) (lf 99517413499013) (lf 99517413499013)) (lf 97926681115943859833552900) (lf 127008828350631)) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 7315628109) (lf 16040911055)) (node (node (lf 30238247673863) (lf 139648446742556) (lf 30238247673863) (lf 30238247673863)) (lf 101716973740197) (lf 14967038151) (lf 140203773386943)) (node (node (lf 86441664369572614550765582) (lf 105565196386356) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472877) (lf 139103053717661) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 783718705347707014) (lf 125358687682646) (lf 783718705347707014) (lf 783718705347707014)) (lf 56629748359175) (lf 57731139051561)) (node (node (lf 7674638247921714299016) (lf 109960827043856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 6375989319) (lf 130857723101360)) (node (node (lf 1261021641035644936) (lf 136350046027806) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 14295834777) (lf 3350935)) (node (node (lf 53328528793625) (lf 1597494) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 22541666164741) (lf 3408225) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716705222821) (lf 136354743648356) (lf 101716705222821) (lf 101716705222821)) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 53331750363153) (lf 1040439)) (node (node (lf 10404368998033204142098) (lf 14228414548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16845873339) (lf 14832853203) (lf 3244303)) (node (node (lf 123705863954589) (lf 117660629778496) (lf 123705863954589) (lf 123705863954589)) (lf 35738356162593) (lf 53332690051153) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 15436636262) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 1603338648727093284)) (node (node (lf 9887797121271134814221) (lf 3482023) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1925295) (lf 1794255) (lf 16980484301)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 7084346957107568115856) (lf 186923151433796) (lf 1711436585126035516)) (node (node (lf 8117288054694580748428) (lf 13087604776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 95507501207548606221221916) (lf 105181121517887267174711324) (lf 3293467))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 138551887888456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111747289221) (lf 1044962122311188646)) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (lf 15906218149) (lf 15906513101) (lf 16040714415)) (node (node (lf 84023517546408279781031942) (lf 98966650126366) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163571348) (lf 15101255893) (lf 140203706269886)) (node (node (lf 122608365592731) (lf 116560312827956) (lf 122608365592731) (lf 122608365592731)) (lf 139100905971869) (lf 1826911) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 136353804124246) (lf 26940786663433) (lf 26940786663433)) (lf 127008023060679) (lf 136904835916005)) (node (node (lf 1204243) (lf 125353990062096) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 16040714439) (lf 2056403)) (node (node (lf 10805780629) (lf 11275624488) (lf 10805780629) (lf 10805780629)) (lf 136901614182553) (lf 16711950489) (lf 3482023)) (node (node (lf 18143888220177) (lf 15033172022) (lf 18143888220177) (lf 18143888220177)) (lf 96114251527134608856891438) (lf 140202833862863) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 15772467302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912455614661) (lf 136904835670185)) (node (node (lf 29138736029701) (lf 116558433779736) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 15101206735) (lf 2039929)) (node (node (lf 102815008792731) (lf 15033720928) (lf 102815008792731) (lf 102815008792731)) (lf 16845856923) (lf 16846119067) (lf 3178773)) (node (node (lf 123708011454623) (lf 12885778496) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3195197)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 16912449603) (lf 55528894275589) (lf 55528894275589)) (lf 55530505183301) (lf 1062977070778040516)) (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 1679437) (lf 139104127590573)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 837768498751226002) (lf 1531274456545656852) (lf 139105000063164)) (node (node (lf 8117414157133615890572) (lf 123156577386536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 121510733455517) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 125358553464916) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 66527500755045)) (node (node (lf 44533509398541) (lf 83572547584016) (lf 44533509398541) (lf 44533509398541)) (lf 8707709976289488437388) (lf 15906611405) (lf 16040960233)) (node (node (lf 118208171548823) (lf 109961766567966) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 15101255881) (lf 3195139)) (node (node (lf 8191210140627843104910) (lf 126455917625396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1564735) (lf 53332690001999) (lf 3506473))) (node (node (node (lf 13356032135) (lf 3277149) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331929636) (lf 126458870415456) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 118211393151111) (lf 15638257865)) (node (node (lf 1234000593027235859) (lf 139647641436176) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16040452239) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 12416393353) (lf 1335350) (lf 12416393353) (lf 12416393353)) (lf 1116994424494424216) (lf 1117015867253129368) (lf 3383707)) (node (node (lf 53330676293661) (lf 1925174) (lf 53330676293661) (lf 53330676293661)) (lf 106115691307167) (lf 122610245099679) (lf 3424565))) (node (node (node (lf 92918464454791) (lf 3506533) (lf 92918464454791) (lf 92918464454791)) (node (lf 385069) (lf 16643981419) (lf 385069) (lf 385069)) (lf 14027399305) (lf 1941739)) (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (lf 12953460911) (lf 14027432081) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 15436374118) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026781) (lf 68725987057755) (lf 3326229)) (node (node (lf 123705863938193) (lf 139650862661696) (lf 123705863938193) (lf 123705863938193)) (lf 106115691389089) (lf 15101305041) (lf 3277119)))) (node (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 116561655005256) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 918828892453707908) (lf 3539321) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 5436448781) (lf 1957999)) (node (node (lf 47830433718291) (lf 10469859356) (lf 47830433718291) (lf 47830433718291)) (lf 169328817643540) (lf 1761367) (lf 2089087)) (node (node (lf 86440483642843358226989070) (lf 136350717116456) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115557138605) (lf 123709890863261) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3342673) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 136353669906516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 82209907429036952849072136) (lf 98965710602256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719375) (lf 5436465223) (lf 15906709681)) (node (node (lf 1253401) (lf 125354929586206) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 14430052505) (lf 3285391)) (node (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211759) (lf 69825498701855) (lf 3244331))) (node (node (node (lf 22541666164743) (lf 3293535) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920940892388331913224) (lf 139653010145376) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1646665) (lf 16712016101)) (node (node (lf 15944596496403) (lf 10939990040) (lf 15944596496403) (lf 15944596496403)) (lf 26941189333009) (lf 53331750412305) (lf 991319)) (node (node (lf 50029859676187) (lf 1597603) (lf 50029859676187) (lf 50029859676187)) (lf 4228341787) (lf 6241869851) (lf 3260685)) (node (node (lf 53330676293649) (lf 12885450816) (lf 53330676293649) (lf 53330676293649)) (lf 140200551768223) (lf 140202699579551) (lf 3359031))) (node (node (node (lf 84122371432581) (lf 3178861) (lf 84122371432581) (lf 84122371432581)) (node (lf 483375) (lf 17046683755) (lf 483375) (lf 483375)) (lf 745551) (lf 1941613)) (node (node (lf 86321931657363) (lf 139648178307096) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 8265082710607389065360) (lf 16846119099)) (node (node (lf 85837127537679366701088780) (lf 16912449571) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977645) (lf 68725987057749) (lf 3375385)) (node (node (lf 8264866511433774596240) (lf 14228676692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869299194305118368) (lf 15504023779) (lf 3440961))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a263c1889910d1 0xeac19a4a8b8be2 0xa4a546c10f044e 0x21c2547c3d507b2) (w 0x21342904871914e 0x16e40a4877f0eae 0x2a4e2dc85209523 0x213254ac0f3063d)) (q (w 0x22cc3ef4a979166 0x229254dc77f1533 0x2a7e4338a9d914e 0x2a8625a84b10329) (w 0x2a8e02f8067000d 0x512058c2d70161 0x1b3c3944aa58256 0x65c1b28178954f))) (q (q (w 0xba44cf4365831e 0x2aa603a807b11a6 0x22c2555c6f50e29 0x3ac18f4aad9166) (w 0x2a4e0928a92955f 0x1eaa558c2cf0491 0xd3c4c547ab911a 0x2aac4e04ab393e6)) (q (w 0x1a244da4ab5937e 0x1a2451b4ab7937e 0xf5c1494ab99482 0x154450f43d787a6) (w 0x151c51f4abb8a92 0x23ba2a3cabb145a 0x151c47d88ed0a8a 0x15442a78a228a8f)))) (q (q (q (w 0x296c2a68a2c9577 0x152c479454d9576 0x15362a688fb11da 0x27ca55dc6f50e31) (w 0x2af652d894703de 0x2afe3eb88990f25 0x2aca560c8a70ff9 0x228c4154ac3869a)) (q (w 0x2b1e2428765158b 0x2acc5618349133d 0x2b0e1d18aba9567 0x2b261a18347133d) (w 0x1f5a565c3df0525 0x114402c4acd9132 0x2b3e1ed872c88a3 0x210a568c6a50e55))) (q (q (w 0x2b564338ad3914e 0x23b447a866511f5 0x2b5e436886a8ccb 0x2b043ea4ad99002) (w 0xc821f5c3eb15b7 0xd2c47d4add8faa 0x2ace55988e111ce 0x1e4c56fc8991089)) (q (w 0xd3c4de47938a2a 0x1c5a564cac9130e 0x1cfc3b44ae18dea 0x1da612280588e7f) (w 0x1fea571c8b30ff5 0x7840d94ae59532 0x2ba6344871c95cf 0x1c5a3a1c7430ef9))))) (q (q (q (q (w 0x1d443ca477d8da2 0x1f0c43088308f2b 0xa4a575c285090a 0xcba576c6790d5a) (w 0x2bc60828aef8626 0x1c62579c30907f9 0x1e4c0bf4af58746 0xdcc38c47938b02)) (q (w 0x1d1c3e24af78ae6 0xebc38c47c5850a 0x2bee3728a8495f3 0xfc257ec6f90525) (w 0xa941494aff876e 0x2c0e45387d49603 0x28564be8a150035 0x16a4582c68f0e39))) (q (q (w 0x2c2643687da960f 0x144c1908b0b9092 0x14fc2a88a4e961b 0x28b42a08a20961f) (w 0x223c4234b0f961e 0x183c2898b1190ea 0x2c5656a85f49627 0x22c258bc6f515f1)) (q (w 0x2b6c1f948b195c6 0x2c5658a851695c7 0x1bca58cc86d1091 0xc2413a4b1b868a) (w 0x225e44c8896963b 0x22cc43d4b1f8ffe 0x2c8634486c090f7 0x1c62591c6f70ae1)))) (q (q (q (w 0x166424a4b258ae6 0x1f0e3e18284964f 0x1b0a594c5a115f1 0xc241394b2b855e) (w 0xea42024b2d8cda 0x1b9c5184b2f83e6 0x2b3656688a89663 0xe34599c70b063e)) (q (w 0x22a259ac0eb0b0e 0x2b343854b379132 0x2b96572833a959b 0x2ce647283471349) (w 0xfbc560cac11149 0x1ecc44c87fe9677 0x2cfe37f86d8967b 0x23925a0c6e511fd))) (q (q (w 0x2d164788b438dda 0x73446d4b47889e 0x2d2e44c88209693 0x2d3e2358b4d90d2) (w 0x98c3644b518be6 0x1cbc1678b53848e 0x2d5610386e511fe 0x1f8a5abc6f50e51)) (q (w 0xb1c36447e39132 0x1ce25adc24716b3 0x1c3df8b5d9122 0x2d861d6829296bf) (w 0x2d823d9c8990f65 0x2d744164b618736 0x23925aec485000e 0x22943854b638dce)))))) (q (q (q (q (q (w 0x2a7c3854b658e92 0x1bca5b4c5f516cf 0x116c26484cd16aa 0x10345a3853311e2) (w 0x2d1e314862500ae 0x2d5642188a7103d 0x15c25b5cad50a1d 0xa4a5b6c1710b32)) (q (w 0x2c9a1cec39d0762 0x84c3074b278b52 0x1d163a3874496df 0x1d1e3a488430a1d) (w 0x81c1234b71903e 0x2bba5bac05716e7 0x84c12b4aef8206 0x2d8e5b188fe96ef))) (q (q (w 0x1b625bcc61b11e9 0x3dc2884b7b8dee 0x1a6c1494b7d8b02 0x1c6437b86f9092a) (w 0x1a6e593839d0e3a 0x1b225bfc67f0d85 0x10645bc4b8189b2 0x17d25bcc50f0826)) (q (w 0x21142874a9f953e 0x2e0e38588a90e96 0x2e1610986470c1d 0x22a43a5884516f1) (w 0x211622788ed0e16 0x154c5bcc4730d91 0x238c1c18845170f 0xd1413082631566)))) (q (q (q (w 0x189c2f286ef0496 0x18a45a388ef0afe 0x116a422c6250de6 0x1cbc266852716f2) (w 0x91c16782c7168f 0x211402b8207081a 0x2116312862916c6 0x2e262f88ad907dd)) (q (w 0x1bd439485271689 0x2e2c42288fc9717 0x26c2422c62916c6 0x2e2e4d28b638dda) (w 0x2e363798527068a 0x81c16782470c4a 0x10644f14b8f80ae 0x2b542f84b9193d6))) (q (q (w 0x279c1ed893a9727 0xcec37683830246 0x1d5c3ef83b7152a 0x21243a887db1082) (w 0x270c0ee85f08fbf 0x2734549893107b6 0x1d2442688670fbe 0x15fc42088430eae)) (q (w 0x16bc2bf843b0a22 0x8cc5c7852701e6 0x1f7e34586168eaf 0x270c109834b1311) (w 0x2a9448b484193a2 0xb1c20081bd03ca 0xc64103824706a2 0x1bb44f3484d81e6))))) (q (q (q (q (w 0x2104426834b154b 0xc7c1b98383071a 0x1d443c087db0642 0x144442188490e92) (w 0x1f7e2bf87df01e6 0x2d6a420c3730801 0x11cc2f187df171a 0x1bcc293855308e2)) (q (w 0x1cac33e86fb092a 0x179420684cd0eae 0x18a43128057040e 0x11c628588450c4e) (w 0xfba3abcb3b0e15 0x213618f87df95b6 0x1b0c26486930929 0x98c59dc40d0d92))) (q (q (w 0x91c5c7c293171b 0x1bec37e82cf0de6 0x11c4394872f0cfa 0x18a43128057040e) (w 0x2e565b385f088e3 0x2e5e36482a90d81 0x1ca25ccc34b07c1 0x149c3974b9b8a4e)) (q (w 0xf841b486d8973b 0x1a725cfc2cf0696 0x1bca5d0c6c1172e 0x13342f1856b173e) (w 0x81c16782470e52 0x2e64379456b80ae 0xb3c123856b0dfa 0x1bca2b5c057040e)))) (q (q (q (w 0x19f437d8293171a 0x2e3602b8207048e 0x116c5bc82630de5 0xf745c68729099a) (w 0x103416782470ad6 0x147c02b82070bca 0xb1c13182468ad7 0x116c3798b79171b)) (q (w 0x10342b5872f099a 0x189428f8057040e 0x2e3a2b5c6270c52 0x1ca412386fb0dfa) (w 0x14cc29382cf147a 0x2e3e02b8207173a 0xb1c5ccc6fd0525 0x13343648b970e52))) (q (q (w 0x29342a2845b0992 0x15ac3798b8f1466 0x15c103840d08e2 0x1c22238c6290c4a) (w 0x81c5a9456b9582 0x116c2648b5396b2 0x15c2068a330a8a 0x1b225acc6250c52)) (q (w 0x2de422d8b8f8992 0x2a425d1c40d173f 0x78c4874a91824a 0x1b945ac4ba5918a) (w 0x2e9e163824696b3 0x1edc5d4c86d1049 0x116c2648b5a9757 0x10345ac8a430a8a))))))) (q (q (q (q (q (q (w 0x18943148057040e 0x2d641318ba296b3 0x2d66312862900ae 0x1e225d6c6e71395) (w 0x2ebe0a587898eaa 0x2eb45214bb1915e 0x2d645d9c533175b 0xe941eb4b5988e2)) (q (w 0x2ed60f284050806 0x2e9a5dbc1190291 0x2d643794bb9840e 0x2e042fa4b598c4a) (w 0x10642874bbb83ba 0x2efe37389a4977b 0x17d25e0c0ed1211 0x1d24364886709b2))) (q (q (w 0x2dfc0ee8707114a 0xd141a58263134e 0x15fc31486250de6 0x2f0e56f88a896ff) (w 0x19fc20987070a2e 0x2a525e2c6190c36 0x27dc5e3c383159a 0xd2c5bf857f0dce)) (q (w 0x14425e4c6250de6 0x1c2c4568bcb9632 0x270c5e7c383179b 0x15fc379834b1792) (w 0x2dfe3128b7f01e6 0x2f26079857f179d 0x2f3e39d8739000d 0x8341098bc514d5)))) (q (q (q (w 0x2f4e1c18b3297a3 0xc845e5cbcb0fb5 0x2f460798bd117ab 0x2f5e28b8b5508cd) (w 0x189c3128bd11345 0x21142388b7f0afe 0x2e9c3614bd196b2 0x291a5d3c057040e)) (q (w 0x2f661068213178a 0x22a4383867f174d 0x2f6419087d70e96 0x189c3148625089e) (w 0x154a3ebc57f0dca 0x2f443eb850b0bca 0x21142388b7f01e6 0x6f45d84ba796b2))) (q (q (w 0xd4433f84010e0e 0x2ec616782c70d86 0x13fc20081f51225 0x1b0c1a88073095e) (w 0xb3c1638bb10d92 0x189402b86f316e6 0xc642f284550c52 0x15fc599838d06e6)) (q (w 0x2dfc0798bd10fae 0x2e9c5ac884508e2 0xb3c16384008faf 0x2a2e545814a974f) (w 0x1f5c5d8c6e71311 0x11c45ac8b7f17a2 0x15bc06d47d7908a 0x8ac36c801b0e02))))) (q (q (q (q (w 0xa3c14683270656 0x81c1238bbf0657 0x1a72380c6f30e06 0x2f4636186c9095e) (w 0x191c2344bd9858e 0x91c1438bd897b7 0x2f761038a6517b3 0x1c0c103899d17b1)) (q (w 0x191c5b88468933b 0x10644ce8bd980e6 0x26762bf870317ba 0x1c1c33f87010c31) (w 0x2f7e33f870697bb 0x2704123832b0c32 0x1c0c10388a517ba 0xb1c5dd432b8afe))) (q (q (w 0x27041a0824713ee 0x2e0423348a5840e 0x1c04163861b0826 0x81c21d840d048e) (w 0x5bc0da470180ae 0x1cc38088a49777 0x1d24433881f0afe 0x154c292852b0656)) (q (w 0x10ec4ce85e50a16 0x21145bf87d708be 0x18a4313847116b2 0xcae20680570c4a) (w 0x2dfc1958bb11345 0x1bcc422847116b2 0xdcc385432b8c4a 0x1f5e03681488e03)))) (q (q (q (w 0x81c518847316b5 0x2296312862900ae 0x267628585e5170d 0x113c5c3c6e71391) (w 0x91c163899d17bb 0x2d645bf832b114a 0x189402b820708e2 0x10d2195c8450c52)) (q (w 0x2cfa238c0390956 0x1cc5ed48a58a0a 0x26b420c89b4933b 0x274420c89c896b3) (w 0x1c1a5edc6e716ff 0x1cc4894be18946 0x37428b4be3920e 0x1ee63aa87b897cb))) (q (q (w 0xa4a3f3c7550fcd 0x5bc0c94be78486 0x2fae079832097d3 0x2fac3aac7550fb9) (w 0x2d7e5af82848fbb 0x17d25f6c6e71385 0x1efc1424bef969a 0x20b641684848f7f)) (q (w 0xa4a5f8c3930525 0x2c525f9c3ab0732 0x29a44df841901e6 0x2e6e37a8b9a97eb) (w 0x2fd25fbca31145e 0x2e6c4fa81dd1702 0x91c58d834b04c6 0x81c3798b9d059e)))))) (q (q (q (q (q (w 0x191c4d14b8180ae 0x27044108b1b08ca 0x2c5443480f30e96 0x2e9a3a5c4190bea) (w 0x27dc493869b0752 0x81c0de81dd03a6 0x13645a948219502 0x29ac37988210e96)) (q (w 0x10345fb8b81150e 0xcca3a5c0570876 0x2e061d78af90da2 0x374079820d1382) (w 0x1e143db814b04b6 0x208c412874f0ea2 0x268c039864708d2 0x106434d88210486))) (q (q (w 0x2a1c5408a6b124e 0x8cc103843b081a 0x15c23a7c5810ae6 0x1d4637d85d902e2) (w 0xa2459d83e10a0a 0x91c1a5826317a2 0x2e6c1678a7d124a 0x2fdc3a786f3173a)) (q (w 0x18a43128057040e 0x16042b98455089e 0x1ede02d814a8e9f 0x18a4312874f0e95) (w 0x18623a5c455089e 0x98424a82930d32 0x1ca412386fb0dfa 0x1bcc5ce8527059e)))) (q (q (q (w 0x2a1c02b8207081a 0x189c314862514fa 0x160458a474f88aa 0x209634486189043) (w 0x1f5453ec8a70f01 0x1a24238861697eb 0x1d3c379882516a6 0x189402b840d0e96)) (q (w 0x113c28586270c52 0x1d2e438881e88e3 0x1ec23a7c4ad0d81 0xbc0454bf790e2) (w 0x2fee155832e97f3 0x136458a868916fd 0x98c5a985810d86 0x275c34d86f31216))) (q (q (w 0x3cc5f681dd0dce 0x90c02b8207081a 0x113c22a832b08e2 0x2ff63128629108a) (w 0x3b43448b591629 0x242436184d90b02 0x1bcc34d826316a6 0x2ff44dd89a703ba)) (q (w 0x189402b8207081a 0x211422a844f0c52 0xd2c379469b8486 0x26ec58d869a9377) (w 0x223c411469b8c4a 0x2f025fec7851047 0x36418b4bc181e6 0x2ffe04c82b681b3))))) (q (q (q (q (w 0x65a600c095056d 0x1ffc1f84c038126 0x301e54485f4980b 0x1ce45514c098296) (w 0x1a5c30c4c0b8e76 0x303e2098512981b 0x2ec40398bdb17ad 0x15c42b98b271782)) (q (w 0x10ec206834101b2 0x81c123828f051a 0x2f5a06cc6f700ae 0x1b9c5bf890b01da) (w 0x2f5c0398bb097af 0x7740e9890c9763 0x15cc5938bb097af 0x3641a883250e32))) (q (q (w 0x1a2424a86f70db2 0x2d4c36184d90d1e 0x18a421d840d0a4e 0xb1c1478455089e) (w 0x1bcc02b8207048e 0xcac238869b17ba 0x3663128627108a 0x362192ca9b0291)) (q (w 0x2b4c3c040d98a4a 0x143a313c5130a4b 0x1ccc003469b8afa 0x1b9c4ed47338e6a) (w 0x52c53e8adc8e6b 0x1cd42384a7d8426 0x2b760b681b488e3 0x211419580d908e1)))) (q (q (q (w 0x1d24421851081b3 0x210e37689da88e3 0x223c3da484594a2 0x17c2593c7850f6b) (w 0x1f744574bb183a6 0x19f45cc47dd8e0e 0x144429281449733 0x2f76292851097b7)) (q (w 0x2faa608c6ed13b9 0x1b9c5294c138402 0x305e5b287fc982b 0x1c60cc1270291) (w 0x1ce639d87391546 0x1e0a39dc1c71521 0x22663ff87839132 0x1caa548c20d04a9))) (q (q (w 0x81c5c64aa38dea 0x18a402b8b52971b 0x18942a984730de6 0x3662f2850b01b2) (w 0x24c25a9c5811215 0x1b944e64c1b824a 0x307e2a2845a983b 0x2e3c5d9840d1466)) (q (w 0x189406c862900ae 0x2e3c28f8b9e971f 0x103416782c71546 0x2e3e312862900ae) (w 0x2eb25cfc6e71485 0x98c5d185331736 0x1bcc06c862900ae 0x81c5c782470c4a)))))))) (q (q (q (q (q (q (q (w 0x1bb44c44b8f80ae 0x5225d1c9951737 0xcac5204bad80e6 0x52a06ccb8f01b2) (w 0x191c12d4bb381de 0x2540644c218426 0x1d243ea831e9847 0x1f563768a528e93)) (q (w 0x1e1c584cb09063d 0x2ff65fe8148984b 0x249a613c3050191 0x1cc4964c298dca) (w 0x1cc6104c2b926e 0x30be3728a30985b 0x1cc2618c6e51381 0xcac4224c3387ba))) (q (q (w 0x307a195cb8f08aa 0xcac5c7c40d0a66 0x270206cc05701b2 0x2b642fa432b8dce) (w 0x21b443b8610983f 0x30de2a080d8986b 0x189461cc34f0de5 0x18941038b5b01b2)) (q (w 0x30dc22d84c90c52 0x3642a88057081a 0xe3407b8b3281b3 0x30de3768a3296b7) (w 0x27323efc7df0639 0x154422d4c3b982a 0xdbc1b686d8987b 0x139c43585f486db)))) (q (q (q (w 0x1f544ee486b90da 0x2c265848848987f 0x17042428ac510b9 0x2b1637e8c3290bb) (w 0x2fc2619c2e907e5 0x1b946084bf1873e 0x30e661c82469883 0x2e7439784cd1879)) (q (w 0x153c52f4c3d881a 0x30f41678c389887 0x30e602b82071886 0x81c12382cf168d) (w 0x2d1e02b8b8d081a 0x19f437d8b3b1731 0xfc2621c207187b 0x152c22d4ae595ca))) (q (q (w 0x90c6218729099a 0x18a43128b8d168e 0x2912621c057081a 0x310c4e78c458dda) (w 0x2a6c0a24c4381b2 0x48c0e280f30676 0x273c4d989e9146a 0x311e2ef85cb127a)) (q (w 0x8cc6238c3d0e51 0x2e741db8533040e 0x30f629c88f2973b 0x90c1a58c43173a) (w 0x15c5c68b471636 0x2d1e06c86290c4a 0x1bca5cec6ed139d 0x1f525a3c625168e))))) (q (q (q (q (w 0x2d1c52f89dd0a72 0x189431480d91872 0x9745d584688c4b 0xfca314c0730832) (w 0x2d6a5a3c38903a2 0x162c5e64b5b8b16 0x1b2425786c29757 0x11542268552979b)) (q (w 0x310e039825c9873 0x100c1ff82f517e1 0x3126076890a988f 0x1bca625c58b0a21) (w 0x1a5c5474c4d8cbe 0x1bd41d1871707fe 0x10141808a8e989f 0x314e1d08c5187fe))) (q (q (w 0x1c5c36882a50659 0xbdc2014c558552 0x316605580ca98af 0x5760ae815f15d5) (w 0x1bca62dc5250285 0x2540cb4c5d8caa 0x2d565aa846c98bf 0x144a439cb3710e5)) (q (w 0x1b44634b378832 0xe941494c6180e6 0x174c3964c63872a 0x319e181840498cb) (w 0x2022634cb910a25 0x31ae41b88099146 0xa24188822f0659 0x31be0fc840498db)))) (q (q (q (w 0x65a638c20d0669 0xe7c6334c73855a 0x31d65e1870c98cf 0xf5a63bc67f0e2d) (w 0x31e61ff84050606 0x212263dc43b0c65 0x21cc3864849986a 0x2c2c28a48738c22)) (q (w 0x30d644788748a2b 0xffc202830107ad 0x31fe368832e98fb 0x144c2b980dd0e32) (w 0x31dc3084c818a1e 0xcd4197820d0da2 0x223c43a8b8498ef 0xdc60b7837090eb))) (q (q (w 0x320e016802f0669 0x289a638c0dd18e1 0x91a642c6490c7e 0x1c5a123c2cf00aa) (w 0x37419a4c878d12 0x2c061648b009913 0x101419783350622 0x143c5e187069917)) (q (w 0x3236366872a9787 0x2a3c62b4c8f8c66 0x324636a832c98af 0xcc2649c6a50e51) (w 0xb343954c958daa 0x198427c86c8992f 0x1d163a280069933 0x32a64dc07108d9)))))) (q (q (q (q (q (w 0x8ac1984c9d814e 0x2fee5fd8330993f 0x332401c8051005 0x2e643954ca189fa) (w 0x316e62d85169947 0x329602680510185 0xa4a653c2cd1731 0x312a654c3a7072e)) (q (w 0x17fc3154cab81ee 0x1e8640287a0995b 0x2bea424c8490a1d 0x2c7c1f84afb8dbe) (w 0x276c1c4890a995f 0x1cb43568b989963 0x2b145658cb38e5e 0x1b3430e4acb8d4a))) (q (q (w 0xa4c1ee872c996b 0x19dc38b4cb79732 0xffc1978c8b0da2 0x10645344c8b8746) (w 0xab41174cb9945e 0x13540584cbb8062 0x91e10382468163 0xc5a65dc2051975)) (q (w 0x103422e43178412 0x1806208860088bb 0x10ca22dc40d08b5 0x102c21c44338816) (w 0x10d620584348873 0x92221bc40b086d 0x19dc34e4249840e 0x8be102822e8d3b)))) (q (q (q (w 0x8c2116c2050459 0x81c5584231840a 0x2c061028b009563 0x1a12343c6730d0d) (w 0x80c11f46858ce6 0x109e2038426847f 0x1122212c4070849 0x102422544498812)) (q (w 0x86610082188897 0x108a351c6750d45 0x19d43504423880e 0x86e100821a8d43) (w 0x315210ec2010439 0xa2c59d4c55875a 0xa461488c6c8517 0x18a259dc1eb18f9))) (q (q (w 0x1d0400346298c8e 0x1cde39b80068e83 0xa2003c73d000d 0x1d4c014473d8e9a) (w 0x35e3b680d68053 0xa123a6c7bb0509 0x1f0414247538f7a 0x1db63f48360850b)) (q (w 0x12121b0c7eb06c1 0x20ac24247bb9052 0x1f0641784848f7b 0x12123f4c8310909) (w 0x213c2b144859066 0x158e42885628fd7 0x1db23ccc8b30f31 0x22cc3f5476d9166))))) (q (q (q (q (w 0x35e45380d68fd7 0x1cf22b1c8a70ac5 0x21b43c3473d911e 0x1e7e436879e8f0f) (w 0x1daa3cbc8050f2d 0x2014014476b900a 0xd8640283608053 0x1de23b1c8a10ec5)) (q (w 0x228440947799142 0x204e450885a900b 0x1d32414c8a11111 0x22843dd474d9142) (w 0x1d6e451875a8f77 0x1fba3b8c8a30ee1 0x228c44047ef9146 0x1cde45187369057))) (q (q (w 0x1ef23a9c8a30ea5 0x224440547bd9146 0x205e44888169017 0x1d7a406c88d1019) (w 0x22343e6475f911a 0x20be446883a8f9b 0xa12003c88d000d 0x22343e04285911a)) (q (w 0x1dd643087748f83 0x203a3c7c8610f1d 0x218440c480f90c2 0x20c6430883c9033) (w 0x217a419c86110b1 0x21843a0483b90c2 0x1fa643087e88e83 0x1e423d3c7f90f4d)))) (q (q (q (w 0x1fe43d747918ff2 0x1dde3fc87768f5f 0x1f423b0c7f90ec1 0x123400d47d18ff2) (w 0x103e207801a891b 0x6a205c40b0035 0x104400d440d881a 0x1226244801a8823)) (q (w 0x6a249c4930035 0x282c00d47f9931e 0x213e4fd801a907b 0x6a428c9ff0035) (w 0x286400d485993c2 0x217e50e801a90b7 0x6a430ca030035 0x283c00d486d938e))) (q (q (w 0x2226475801a9103 0x6a446ca070035 0x244400d488f9356 0x6600c84948037) (w 0x1252448c95f0929 0x5424a400f801e 0x12564bc8890802b 0x1042300c20b0c01)) (q (w 0x253c3fc44118416 0x20f64b9883c8ff3 0x2142427c963109d 0x256c42c485192ce) (w 0x216e4c0885a90b3 0x218242fc98510bd 0x255c436486192d6 0x22064bb888090db))))))) (q (q (q (q (q (q (w 0x2232444c8df1111 0x254c447488d92de 0x6e482801a911f 0x1842448c2130641) (w 0x84c18e48a18426 0x19243228a249147 0x2fec017822e914f 0x2c0c45148b38662)) (q (w 0x5400c8a1491d7 0x1832488ca79001e 0x13d4360495f90e2 0xacc38c496f8d16) (w 0x260658f83ee92f3 0x19cc14e84a315d5 0x1b0a4c7c60d0c1e 0xf824d5c6590d4a))) (q (q (w 0x1bd45ab872d05aa 0x29ac20c8a30938f 0xf241e089dc93c3 0x274432189c893f7) (w 0x24dc1e089c893ff 0x1cbc1538ca69407 0xf6c20183ff0e5a 0x2b8c18e4a078bbe)) (q (w 0x283e209851c9417 0x286616482d30185 0xc4450ec0350659 0xb2414982918522) (w 0x322c20283ff18aa 0x2fee65d819695c7 0x145a636c6e71509 0x3b458a4c7d81da)))) (q (q (q (w 0x149428b4b158b02 0x3b465ec14b194f 0x2fbc2364cbf8b02 0x33065ee814a97df) (w 0x1c7438c82a915f9 0x8dc11e8b5e8553 0x330e37a872c95fb 0x8ba571c3a315c5)) (q (w 0xcb41978035055e 0x331638e87190da2 0xa461888291065d 0x331e18082f50525) (w 0x59a664c11d179d 0x3a40a54ccb81aa 0x333e2da85f0999b 0x1be41b8c31106e1))) (q (q (w 0x972668c401198e 0x95a669c149066e 0x2db266ac2030402 0x175e37b85d70a0a) (w 0xc4c283813b01b5 0x334a5b6c10302da 0x1dea669c7b90f12 0x335e097877b800e)) (q (w 0x3c40718cd98086 0x1e240a5814904ba 0x144266dc7b919aa 0x337e2c08cdd81da) (w 0x338646081f51215 0x3c407181270e89 0x512671c14b0292 0x1d12672c11d01c6))))) (q (q (q (q (w 0x3394671806700be 0x1bc43da889a99cf 0x143a674c97b19aa 0x16cc2f84ceb8aea) (w 0x330a677c57519db 0xf6c4984cf18bbe 0x15d46674cf393ba 0x33de08d814499eb)) (q (w 0x11c44334cf981c6 0x17544884cfb8be2 0x2a8c66184d319fb 0x34060918bda99ff) (w 0x28242898c710c1d 0x8341994c71880e 0x1be438c4d0381ba 0xe4414287f09a0b))) (q (q (w 0x177c1ed8cc29a0f 0x342e00387729a13 0x522676c57919d9 0x3a466c4d0d8246) (w 0x52c0a4825d01be 0x108a66cc7b90f12 0x343e305860d042a 0x24320bfc0df02fd)) (q (w 0x10da688c8c303c6 0x14c425983330072 0x1c6438e851d0da2 0x344e28085a70226) (w 0x345608e80df0289 0xefc6698c0b0f7d 0xfcc1c283f10772 0x34543dc8cd51006)))) (q (q (q (w 0x1cc5164c0b8f12 0x12dc38c4d1599a6 0x1bd45708cff1a2f 0x346606f874099ff) (w 0x3c00a801910b1 0x34762be8aea9a37 0x347e039841908d9 0x2a04007801510bd)) (q (w 0x24c04180cc9a43 0x349620089329a47 0x100264ec0791939 0x2540614d2787b6) (w 0x74c4854d29814e 0x34b667984009a57 0x108439e4d2f8332 0x1cf610a806701e2))) (q (q (w 0x34c602f81210291 0x22ea699c1eb1181 0x18344b84d3583ea 0x49c6644d378402) (w 0x7d40f288ba9993 0x34ee2bf85f49a73 0x34f6339870914f5 0x34fe22786dd14e5)) (q (w 0x147425a8033086d 0x278a6a0c113032e 0x19c2114d438a62 0x1c2a6a2c25f0c22) (w 0x327450a437d86fa 0x4f450a4d479a46 0x13ec6914d498276 0x2db409e88c110da)))))) (q (q (q (q (q (w 0x101c2874d4b9262 0x114404a8ca49a9b 0x1e4053813d194b 0x348c668885f07ae) (w 0x261454088d709f6 0x252c6a7cb6d075e 0x19fc16d86db15c2 0xebc0ed81c7037a)) (q (w 0x2db464e88589aa3 0x230c49984fb1a46 0x6f416d8d511aa7 0x35460ed81c703ba) (w 0x35446aac6e11a55 0x80c02187329aa3 0x38c304814904b6 0x1444287806d01e2))) (q (q (w 0x21fc442883109d2 0x17c424e84c10d0e 0x216a6abcd4d0bea 0x2db427d8d23193a) (w 0x3566492894911aa 0x74c0e381db1aa2 0xb6c14e8d57037a 0x2b4c44f87b90f12)) (q (w 0x1bc444e8ad7112a 0x29c6524d5188be 0x334443683d700f2 0x275c4ab84fb1a46) (w 0x2db41d78d4b1182 0xebc6938d4e994b 0x352e3488ae099a3 0x2514495894b151e)))) (q (q (q (w 0x6f436d8cd11a4a 0xebc0ed81c703ba 0x71c0ee81bd1aa6 0xbb2668cd5503b6) (w 0x34d213dc27b0502 0x33bc67a8d2d1a66 0x1f44673827b0f76 0xb6c2748835107e)) (q (w 0x34ba692c3e3075e 0x34be1d781e50dc2 0x33d469ac12116b9 0x330a6a7c9d51262) (w 0x354e5708691151e 0x48c4a2892b1296 0x38c36d8d2f1a9e 0x3494036814b0292))) (q (q (w 0x2b5c44f878905b6 0x108420f86f1113a 0x10861d784c10b5e 0x20fc3de8ce713a9) (w 0x349644f8789106e 0x96a697c3590669 0x1e2402f81490086 0x8343064d4f8f72)) (q (w 0x144406e8d5b9a5e 0x92c09f83af0842 0x34dc22f8ad31a9a 0x22546a8874710e2) (w 0xb6c66885f50be2 0x3576378889d15ae 0x33cc66f8cc3124d 0x34946738cef19ea))))) (q (q (q (q (w 0x2b4c44f8789107e 0x349644e8ad7112a 0x33bc2428ce71215 0x354c4934d5f923e) (w 0x3b448289211abe 0x3494274806d0296 0x2b5c44f87890746 0x349626085af113a)) (q (w 0xba40a580ed1219 0x337c4854d5f80da 0x357c274883f19ce 0x17c42608d5d1a4a) (w 0x1e2416d8cd10bea 0x353444e8ad7113e 0x21c469b845f15a6 0x22546a88747083e))) (q (q (w 0x76c6ac4cd18de2 0x35660de81d3038e 0x20fc6aecce713b5 0x33bc6ae84849abf) (w 0x7946934d5d94f6 0x276c09189491ac3 0x1b40a48d5d150e 0x13041d08d5f09d2)) (q (w 0xba46af84e89abb 0x337c4928d5d13ea 0x35642fa85f10982 0x34dc3a3841f19a2) (w 0x1e2416d845f1aa2 0x227456b8871113e 0x1bc444a8ad31a9a 0x354637089c899a3)))) (q (q (q (w 0x10644f08d09126d 0x1bc444a86db0e8e 0x2e443a34d5d838e 0x77437888951aba) (w 0x357465c850e9abb 0x3576378889515a6 0x357e3dd887f0d0d 0x358e339829d093a)) (q (w 0x34dc3a384190841 0x22545698d4d10e2 0x227456b85f10bea 0x278428744218de2) (w 0x19fc6b18ae119de 0x17d42f884c11a9a 0x106420f8d249ac7 0x358c69b87470842))) (q (q (w 0x2b4c6a688710746 0x2b5c2f885f5112a 0x355a210c6f1113a 0x2dfa692c29d177a) (w 0xba4274883f19ce 0x130420f84211722 0x21c469b85f50be2 0x34943a384191a9a)) (q (w 0x1ee4569889d15ae 0x1bc444a889f0f12 0x33446ae87471972 0x96a210c6f1112a) (w 0x19cc6af4cd180ce 0x329665289309a4b 0x355e1d18d131271 0x3554652c6e11949))))))))) (q (q (q (q (q (q (q (q (w 0x35760ed81c7037a 0x357e34883d70801 0x7746a1cd4313c9 0x35766ac845f1aba) (w 0x10044e583db173d 0x35541d18d571a26 0x344e0e381bd05b6 0x14042d383af1a81)) (q (w 0x6f468989e517ae 0xa746924d1383ba 0xbb43a687c69aaf 0x359601286109ac7) (w 0x344c6b3c6e113b5 0x344e21082db1aba 0x357627487bb1069 0x24e26b4c29d0d0d))) (q (q (w 0x14c44e54d6b8246 0x108c3a288109adb 0x35b26b7c407004a 0x1a945ab4d718dc2) (w 0x52a6b9c9d313ba 0x10846b84d75804a 0x275c4ab8d528843 0xe8c2d78d5393ba)) (q (w 0x1024203899c9ae3 0x1b6c3708d709aef 0x1bc444e8ad70be2 0xba427389e29ae3) (w 0x114304899c9af3 0x16d43bc812f1a9e 0xa743438d2510fe 0x34444e8ba91aee)))) (q (q (q (w 0x1e2403981490296 0x275442e4d7b913e 0xfbc1b98d5a9afb 0x356e09f8d7d033a) (w 0x1844097841d0ef5 0x35dc44a88711a9e 0x52c068889d1752 0x227c3c480730292)) (q (w 0x35f666189dc8ef7 0x81c33c82d116c1 0xfbc1db8d7c9aff 0x1dec1068d2f06e6) (w 0x34dc4e18d5b0b6a 0x52c0a480dd1af6 0x272403984e11aee 0x1e24401824b027e))) (q (q (w 0x2ea444a8871113e 0x13042d786f1113a 0x10846b886e10db6 0x2b5c68985f50be2) (w 0x2172210c6f1113a 0x10846b3477b9a6a 0xbb43e884848843 0x344e1d08d2c8fa3)) (q (w 0x7740de8d2b1386 0xaec19d4d2d838e 0x1b846964d35857a 0x35c616d8d5b8db6) (w 0x1c1a6bdc21504b5 0x80412d4d7d8ce6 0x2ef42744d818406 0x1f3c41887070d02))))) (q (q (q (q (w 0x1c3a6c1c4c105da 0x361e3418d858532 0x1fc420c882f09d1 0x1c2c66f838f0a1e) (w 0x2b5c2fa84c1153a 0x1bc444a8ad3113a 0x107e20f8746905f 0x2b4c6c1827f105d)) (q (w 0x2b5c2fa8a9d1b0e 0x1bc444a841f113a 0x360e20c8746905f 0x1f0c20c883109d1) (w 0x35f438583790a1e 0xde43854d898982 0x36266c485f49b17 0x25d435286570d89))) (q (q (w 0x20a422486a30c46 0x13a44b08835100a 0x34dc6c0867f00e6 0x362410180051306) (w 0x1ee416d882f05ba 0x21ec4388ad3113e 0x136454e8d871126 0x227456b85f50982)) (q (w 0x163788895083e 0x18246a786e119ad 0x1dec3838cf50a1e 0x5246c0873d01c6) (w 0x1403680b70296 0x1e2444d8d4d083e 0x35f4569889f0f72 0x17d42608895153a)))) (q (q (q (w 0x16378889d15ae 0x2de00086e1025d 0x1ef406880fd0b6a 0x1cc6bb814b0292) (w 0x20c4383868109d2 0x1f3c1be87710ef2 0xbb46b187c90f8e 0x35f45d4889f0f12)) (q (w 0x130444a8a9d1b0e 0x1bc444e8ad70bea 0x11266b689c8825f 0x182466b8045133a) (w 0x52412d80d1042a 0x227c3dc87890296 0xe3a351c89d1752 0x1fbc39b808d02fe))) (q (q (w 0x17c27488370eb6 0x1a8a0bfc07300ce 0x1584383817f0dc2 0x1e5c18c885d0e16) (w 0x225454e8d7d113e 0x349a0bfc4c10de2 0x24d45f886a383d6 0x28444ef88c51436)) (q (w 0x2f3a0bfc17f12ba 0x96c08d8121042a 0x20d427480730292 0x1b1a3b8c7bb105a) (w 0x283433f87798d4a 0x101c50d86230c16 0x21ec44a88710812 0x16d43b847ef9126)))))) (q (q (q (q (q (w 0x227c3dc878902fe 0x130444a8a9d1afa 0x2b5c2fa84d90fde 0x1c1a0bfc6f1113a) (w 0xaec0bf47718d02 0x4bc15c827f0582 0x1dc46c382db0632 0x1bc444a8a9d1ae2)) (q (w 0x108c40787ce825f 0x360430782ed00e6 0x4bc001820104fa 0x1dc46c3889f0f72) (w 0x1bc444a8871153a 0xe2405b80fc825f 0x2bac06885b50e16 0x1cc6bb814b0292))) (q (q (w 0x1dd43a1883109d2 0x2ea444f87890f86 0x17d43b884c11afa 0x2a746c5889d15ae) (w 0x13a205bc6f1112a 0x183c039842318d6 0x2dc00182011b02 0x1ee418c812f05ba)) (q (w 0x1dc42608d87113e 0x227456b8d710bea 0x1bc444a8871153a 0x2de68580fc8007) (w 0x24e448a8d611485 0x5fe2988a30825f 0x14c44898d61126d 0x35e2097c12f02fe)))) (q (q (q (w 0x5fe17489e50a62 0xdf43858373025d 0x4be3788895153a 0x3a45e781270891) (w 0x1704241870b071e 0x1d343df883b0fda 0x35f418c812f0f86 0x3443788895153a)) (q (w 0x1dec10a860e825f 0x4846b789c51b02 0x5fc09785b50246 0x52c0a48d8101a2) (w 0x1b417484e705be 0x1b6c00287710006 0xc646b885f50982 0x227c3dc878905b6))) (q (q (w 0x35f444e8ad710e2 0x225454e84211b0e 0x177c4fb40038de2 0x83469740059266) (w 0xc6ad85f0825f 0xb6c378889d15ae 0x5fe6b989da8007 0x9f603380f10295)) (q (w 0x1d12160c0671ae9 0x8540a5814901a2 0xe84492437d84a6 0x1e2444f438f8746) (w 0x120e2ef872c8843 0x1d0e54385df1291 0x6923bdc6a50d91 0x1cc12d47cf82d2))))) (q (q (q (q (w 0x201610a8d648fdf 0x221c399837d19a1 0x136c416482990fe 0x52408d8736905f) (w 0x34c41be48359a62 0x69c26280a286fb 0x1f2c1768279079e 0xf3a3b3c7f50ece)) (q (w 0x1f1c3fb82ed04f2 0x131405187630e7e 0x2f3c06981a30342 0x5240a280670ece) (w 0x6443641a19a62 0x176c1e7c00f002a 0x2b846a98565096e 0x27744eb83a31576))) (q (q (w 0x349239fc9db1386 0x263c3068279094e 0x128425386108ec7 0x38c06f858e8ecf) (w 0x1f045e788570f97 0x143430547f5905a 0x357c38e48939a1e 0xccc36887189137)) (q (w 0x129e2538d5692bb 0x263e2ba857901f9 0x1702635c6dd02fd 0x3f4090876f1026) (w 0x11ec2be8585016e 0x35ba23dc0d10aba 0xafc0d348138a1a 0x10843784cd1857a)))) (q (q (q (w 0x342e352872e8843 0x163a6a9c6e10e7d 0x108c06f880b10aa 0x354a409c50d1026) (w 0x113c31548558db6 0x31aa6a9c6a50cae 0x355e36d8c6b8b5e 0x20244158d691125)) (q (w 0x1472404c4e9106e 0x177c49848938a02 0x357e4ee817f1ab7 0x27542424d658dba) (w 0x1c3b9898f1adb 0xc646b28d3106fa 0x5240a580d1042a 0x1bc444f878904a6))) (q (q (w 0xd740d2437d83ba 0x2f3c3df83bb07de 0x13146b2898f9a62 0x355c2f9837d0902) (w 0xb8c16e86db0006 0x227456b87a11006 0x5240a580d1042a 0x1bc444f878904a6)) (q (w 0x17ca1bec85503ba 0x52c1be849b08f6 0xc6412982150292 0x1e240ee86db0006) (w 0x1bc444e8ad7113e 0x15743b1437d90aa 0x11ec40485f288f7 0x21c43b3889d15ae))))))) (q (q (q (q (q (q (w 0x5240398145112a 0x1d8e378889f0f12 0x221441488330f95 0x11fc40986111ad2) (w 0x1cc033824f0ec6 0x1ee43c48149028a 0x21c43b3889f1a9e 0x1832127c6f1112a)) (q (w 0x13a441b882b1ad2 0x1b7411f47638ece 0x34439b87a90f97 0x17ca404c25b0296) (w 0x11e223dc47b0ec6 0x235c32b844f09f6 0xfba3b1ca3114ea 0x263c66b481386e6))) (q (q (w 0x20a408d8d5e9053 0x31ac2f984c50dba 0x2024039847b0902 0x1ee43c4880305c6) (w 0x353c44e8ad70f42 0x1bc444a8871113e 0x77417482dd049e 0x11ee160860e849f)) (q (w 0x1b6c001837d049e 0x21c444f878903ba 0x1b8442a86f1112a 0x1bd433f8714849f) (w 0x25fc4c18d3706fb 0x286c1be860a9013 0x20241278407142e 0x1b6c378889510e2)))) (q (q (q (w 0x1842127c0030ae6 0x201c17684230d06 0x19cc306437d8f8e 0x1a0c14c87088847) (w 0x20261de83ee8533 0x35dc4fe853113f1 0x14040898a0e9053 0x2594481860f1057)) (q (w 0x27543dd48338402 0x277205ec0bd09be 0x136c23548559ab6 0x2f413d87bb0892) (w 0x1043af87cd0122 0x1dbc3b98127008a 0x52c06880fd016e 0x160c18c8d710292))) (q (q (w 0x227c3b587890aee 0x20a444a88711066 0x161c378889d1752 0x94c14b85730afe) (w 0x15fc22440bd842a 0x1eec4498a3a84f7 0x11ac4ce84db0826 0x1dbc093804504f6)) (q (w 0x37406880fd016e 0x2f40ee81490296 0x160c18c8253042a 0x20cc44f87890aee) (w 0x2ea4414889510e2 0x15fc2c386f1113a 0x34405b40bd8ae6 0x131626285f284a7))))) (q (q (q (q (w 0x24e23afc0390815 0x52a3b9c9370a62 0x94c13d87cd80e6 0x20a43c4831908f6) (w 0x21c4419889d1752 0x15cc2bf8587112a 0x1bc444f81dd1a9e 0xde41dd83ee84f7)) (q (w 0x25fe03984489207 0x1e2413d898f8292 0x1bc444f81dd0afe 0xcdc38283ee84f7) (w 0x2f4370827a941f 0x242a13dc003049e 0x31ae3b98d331a26 0x9fc15e82bf0f9d))) (q (q (w 0x1e34242837d0b7a 0x46c00387450e66 0x52c0398d4318d6 0x20cc16d831904a6) (w 0x2da3e7c47b0846 0x1b40a580d108f6 0x11ee41983190f9e 0x1eec2de81a10be5)) (q (w 0x19c039842306fa 0x67a0d0c14900da 0x6840cfc2bd057e 0x350c05b8c6b01a6) (w 0x514039806700da 0x34b46a7847b0292 0x1e843c482db0632 0x139c23641a19066)))) (q (q (q (w 0x9ec37081a0857f 0x2b5c41486db017a 0x225444e88711752 0x15dc2c386f1113e) (w 0x15cc127857f0b06 0x1b6c53540038006 0x68637089d0817b 0x17c6a78d030295)) (q (w 0x17c60c424f8f12 0xe00181a084f7 0x14421bec02304b5 0x5441e447b81c6) (w 0x36123d0c00f0032 0x6741e847cf853a 0x136c68748338b76 0x201c3f988330be6))) (q (q (w 0x21c4575874d0ea6 0x335444e8ad7112a 0xfcc1f8835b0f72 0x20ce378889f1006) (w 0x97260cc6a50e61 0x1ee441982c312fe 0x1bc444f880307e2 0xfcc1c38789131e)) (q (w 0x20ce378889f1006 0x28ec48f882b0c15 0x15dc2c387051066 0x225443885730b06) (w 0x1bc444f880307e6 0x95c6a787ca9067 0x1fdc3a987ab0422 0x1eae3dc8cd50fe6)))))) (q (q (q (q (q (w 0xd6c3d586db07a1 0x227c40183f107e6 0x1ebc40847ab8de2 0x97a3d7cd45047e) (w 0x20ca3e5c21500ce 0x1bc444e8ba91052 0xe4406f8cf68fe7 0x1d343e187ed0e82)) (q (w 0x1b7403987ae9067 0xa8412b825f0ece 0x1eac69888330422 0x335444a88710f12) (w 0x200c1f983f106b6 0x1bc444f87b90f96 0x3743e68a288ecf 0x108c1068d2f0a62))) (q (q (w 0x1eae125813f1476 0xfc41e383c51ac9 0x1ebe378889f1006 0x1eac3d788290ecd) (w 0x1e241f183190fe6 0x22745d4889510e2 0x227c40183f306e6 0x18323b3c6e10de2)) (q (w 0x21c468382110542 0x1ee41ad8cd5112a 0x16042bf86f1113e 0x11e23d5c31913aa) (w 0x29cc69f84fb0cae 0x1d8c55d8a2f11aa 0x1ccc07185130826 0x16c039805f00da)))) (q (q (q (w 0xe4466d86dd0fda 0x1eac13b83c7078a 0x2b4c2b98319138a 0xd6c1b98cd5112a) (w 0x1f2c40183f307e2 0x15fc378889f0f72 0x9de00187670b02 0x184419b850d0289)) (q (w 0xe4410882a104ae 0xd6463880070fe2 0x160413b8ce504f6 0xd6c3e587670afe) (w 0xfcc1f88cd506e6 0x1e243dc8ad310e2 0x1bc444f88951006 0x92c18c813f07c6))) (q (q (w 0x10c12940078006 0x335412e81490296 0x1f2c414897f04ef 0x22743c487b91752) (w 0xc642c386f1113e 0xd6e3c381448543 0x1cfa1c8c4210289 0x2c9c12f47638db6)) (q (w 0x1eae5d4889c8ecf 0x1c00182a10ec5 0x231c0fa8d408543 0x1d8e1d085010a62) (w 0x21423d7c6a50c61 0xa823f6cb6d014e 0x2c5c4fb42a18dc2 0x37409747f193ea))))) (q (q (q (q (w 0x1fc2097c14b04be 0x15fc2b9890d0db6 0xb4c14947f18b02 0x1be434880cb0802) (w 0x2be438e84fb061a 0x242c4e488c119c2 0xe3c4eb895713b6 0x1fce02d807300da)) (q (w 0x20a61c7895d13b5 0x20ce3d888710c1d 0x1434414820d04be 0x15cc3f9814b01ba) (w 0x1c00187f10842 0x1e15085810afe 0xa4a150c1e502f1 0x143618682f7117a))) (q (q (w 0x11b2003c6e1000d 0x350c4f280731056 0x32a3f8c1dd17ae 0x13ec1868d230fda) (w 0x1fb63b188c9143e 0x1fce48985311229 0x1cc3b987ed8fda 0x20c428482980b6)) (q (w 0x2db44648a1f00f2 0x1dcc3f687f30ec6 0x1404089851c8107 0x1dce37089ca8ec7) (w 0x20c23684130ec6 0x3554378889d1752 0x22745d487f11052 0x74c0e381db0bd6)))) (q (q (q (w 0x1c3788573037a 0x1fb65fd8d2e8107 0x114406582c70551 0x29c09e807909f6) (w 0xebc3f6810f10b2 0x230c4fa89e316da 0x2f5c4ad89f11266 0x71c0ee81bd027e)) (q (w 0xc3444d407983b6 0x258c51588c7126e 0xc346ac42a9945e 0x3292228c1db11aa) (w 0x19dc34886f90a1a 0xe3c154871d15f2 0xaa42288d55037a 0x71c0ed81d3071e))) (q (q (w 0x15fc68f8079037a 0x1bc444e8ba90106 0x92c2b980070bd6 0x1e6102875e800f) (w 0xfcc041cb1f0de1 0x1e243dc82768553 0x14363e5827688a3 0x4fc3c487b9025d)) (q (w 0x27c468d412f8496 0x112637084488bd7 0x20e23afc43b0a59 0x144427480e3179e) (w 0x1fc66a6805f00da 0x107c3f88701025d 0x227c3c4827d153a 0x1304378889515a6)))))))) (q (q (q (q (q (q (q (w 0x20a624c87468fe7 0xaa448683af13e9 0x9f43f8812f06e6 0x1fcc4148cdd0f12) (w 0x2b5c2fa85f10982 0x227c44a889d15a6 0x1562097c6f119d2 0x179409f812f08be)) (q (w 0x4be28580070006 0x97c28786090e0d 0x1fce260827d0fe2 0x106437887471129) (w 0x20e618688c09057 0x6f43708d2b1a26 0x235a44dc1db038e 0xf141f848bd861a))) (q (q (w 0x13a43b0883e9193 0x270a48fc49f011a 0x1b844e2497f8dc2 0x2c7e37389c4931f) (w 0x33625fdc6730c15 0x33545d48d770dc2 0x227c3dc8073113a 0x48c6b64c6b8de2)) (q (w 0x3443a28c6b0b6a 0x52c12e82770086 0x1cc6bb84e10292 0x17d42f884c10892) (w 0x2ea456b8cd50f96 0x227c44e87890f72 0x1c00183190de2 0x31ae3558b568893)))) (q (q (q (w 0x1122638c3ad1a95 0xf8c39f412f825e 0x29404880ba994b 0x48c0768211046a) (w 0x5240a5825f04ba 0x13a43b2875900da 0x339441f87370e66 0x29613e8ce704f6)) (q (w 0x32942df87f119b5 0x20a426087f3014a 0x9f46a685f50be2 0x1dac5698a9d15ae) (w 0x225444e87890f72 0x1bc44158ce9113e 0x4bc22480070006 0x1e0ee897e8007))) (q (q (w 0xbe4052c2910525 0x1c001412f860a 0x1c44d8002800f 0x6cc0c580c88007) (w 0x29c00a85dd09e2 0x13c40644007827a 0x115426b418b815a 0x177405684f10d4e)) (q (w 0xe36d80028893 0x100226bc49d0e0d 0xf6c0f28cb30606 0x34c467c8b5c8eb3) (w 0x1a123b2c27d19ea 0x20b2414c7e9110a 0x20f240bc44b102e 0x20ae27d8d23193a))))) (q (q (q (q (w 0x2d7a001c0030341 0x240c13e8d3119f2 0xb8c16e88030f12 0x135c2608aea8343) (w 0x17d42f88cf51b16 0xb740d0886f115e 0x14b20d0c57f05c6 0x1dea41ec731048e)) (q (w 0x233c27d80bd05b6 0x29844f5889b85d2 0x191431a88a70c7e 0x2d7e1c38b5e96bb) (w 0x9f46988cf9078a 0x1e241f883f31206 0x15fc2f8886f1006 0x2a8c1678b60993b))) (q (q (w 0x24fc64e8a691576 0x1b4c41e85af0bbe 0x1ebc352862b0d9a 0x298c53289730496) (w 0x2d7405e8a0912e2 0x113c31a8531146e 0x27ac453863f14c2 0x5225aec0030c8a)) (q (w 0x18d444d4ca59512 0x229c322863f14c2 0xfc41db872a9137 0x16bc2f8886f1006) (w 0x18ac36686d3107a 0x2f412587af0d4a 0x27ac5ae85731136 0x18fc530844f0c6a)))) (q (q (q (w 0x226e00188a70c8a 0x20f42ea801516e5 0x1b3436984ed050e 0x18ac3648bcd17a2) (w 0x113c3d786a51586 0x1b34547872a907b 0x1a9441e862b0606 0x25cc12580bd089e)) (q (w 0x2f342d5483d94ca 0x2a3c2b2830318e2 0x18ac366872b0e52 0x20f429880bd0d4a) (w 0x25cc31a85e51136 0x18fc530844f14ca 0x2f600188a70c8a 0x233c5b6830d1055))) (q (q (w 0x76c48d89eb127e 0x6f40e981dd038e 0xc4538645017a 0x2f636e8a488007) (w 0x2d82415c6a50c59 0x20f655d8b570d5a 0x1f0a404c3791011 0x245a44dc2dd05c6)) (q (w 0x15fc2c08a51162e 0x2c5e37089cc914f 0x5443040038006 0x21865268019001e) (w 0x11b25aeca8f1965 0x14325a6c5f3169a 0xfcc3ff87830f66 0x1c8437186a08a1b)))))) (q (q (q (q (q (w 0x33560f18d468d43 0x28fc0d0894716da 0x29dc4bd84fb0a62 0xba446982db1426) (w 0xb0406880fc99b3 0x347c5f781490296 0x5ec66c8a2d00e6 0x2d2c43787890632)) (q (w 0x362c44d877510d2 0x29dc2fa8867153a 0xe2438542c192f6 0x219c54e82c11246) (w 0x2b0448142c18bea 0x1dd6575885d1b16 0xd7c2e0883b1135 0x1e5c1f781830336))) (q (q (w 0x127c38788af1006 0xe24260847d0d02 0xe1c1e287748307 0x1e0c3ff83f307e2) (w 0x1d4a0cdc85d0eca 0x2b7c41b88a91b16 0x19c03687f109d2 0xf463fb83d08fe3)) (q (w 0x1a9429686d30c55 0x5223fbc657089e 0x305c1f9483b99ae 0x33a60b2856299bb) (w 0x20266c58ac11011 0x2b061f88b3d04b9 0x96a67bc00313b1 0x94c10a8805141e)))) (q (q (q (w 0x21c413d81490296 0x207c40187890f72 0x104c039846d104e 0x248c2988763145a) (w 0x15fc2c385e7147e 0x284c4bd83190ae6 0x283e1c48b66900b 0x1d4c45783b906c1)) (q (w 0x13a42b088370e16 0x17d426081830eea 0x33644918389141e 0x284c53b897b145a) (w 0xb8c16e82e9149e 0x1efc6bd8bce8307 0x5241dc811d066e 0x1e243dc83ef04f6))) (q (q (w 0x340e38588af1006 0x1c65d8bf90199 0x44c3f68d2f0b4a 0x1e0439c47ed83c6) (w 0x32f43a380f101c6 0x1fb439cca3f0832 0xde41c487bf1246 0x16d44a38d0306e6)) (q (w 0x130427087750ab6 0x117c03982c109b2 0xb7417188d30306 0x29dc4bd82db05d2) (w 0x4fc1258a1314f2 0x293c4f98cf7100a 0x1d020c1c00314ce 0x14c43e18a3f19ca))))) (q (q (q (q (w 0x1f2c6c583bf070e 0x2a741f883f304f6 0x219c40187890f72 0x284c53b897b10de) (w 0xf0443185c08f97 0x1ff43c083f119ce 0x17d4260819b083e 0x8343b3827a883f)) (q (w 0x38c0788335179e 0x1efc3f88cc101ba 0x1e0c3d987f28b83 0x1ff43ff8ad3153a) (w 0x11f42e083bf07e2 0xe1c2988a3f083e 0x130466e837306f2 0x25ec51687cb0bea))) (q (q (w 0x293c4028a1314ee 0x1ee460582768b83 0x21bc20e84190f12 0x9de03985f517de) (w 0x1d9e11a83bf1581 0x251c39c812f0fd9 0x1efc3ba855b0b6a 0xe241c389230ece)) (q (w 0x3374469837306f2 0x136426084e109ce 0x170422f807304ee 0x25f418c88050306) (w 0x284c53c8a7712f6 0xd644f98a67149e 0xc09f824b19ee 0x48c08e8166825f)))) (q (q (q (w 0x1ffc3b687830292 0xde41dc83ef0ff6 0x14341c387c28307 0x1e440c1889b0ece) (w 0x2d3426d87e9090a 0x224c516841300e6 0x28fc49181130a62 0x15fc2c385830aee)) (q (w 0x29dc4bd83190ae6 0x47467441839426 0x136c0a487e90246 0x248c66c8a2d00e6) (w 0x226c50787710f1e 0x284c53b897b0582 0x2a746c5886f0f12 0xb060c185f110ce))) (q (q (w 0xb043e58d1507e1 0x60c2f8886f1006 0x27cc5278a67025e 0x33dc3738cf70006) (w 0x15fc2988a3e825f 0xb0636687308307 0x1ebc3fb862b048e 0xcea123c44f0d4a)) (q (w 0x21bc1e081230fce 0x16bc2ef85f1128e 0x113c3d782470466 0x28b40c189d918da) (w 0x18d431d864714e2 0x299c527824b025e 0xfba097c00313e6 0x140429641839006))))))) (q (q (q (q (q (w 0x17065a785f48a1b 0x93c0a5827d0fe9 0xef435047398f12 0x1a863de8aeb1116) (w 0x1c52052cb610149 0x244434786c7095a 0x1cac2ea85db0592 0x31c405286ad16ae)) (q (w 0x2a0c53c897d0dea 0x1e0c3ff83ee814b 0xd640528c6c8edb 0x293c125813f19ee) (w 0x52a052c003025e 0x22c4390412f9132 0x1664488477587e2 0x1e240a447cb8b52))) (q (q (w 0x11b40918bfc8fdb 0x1d8c6b08413128e 0x161c2f389230742 0x13843e847f18ae6) (w 0x1f3c69a85f509ce 0x1e0c54e8a9910d2 0x16f40a487810efe 0x29c23e8c1230b6a)) (q (w 0x1fd635287f38dd6 0x251c402c3db0e5e 0xf8c5098a770fa2 0x1f462d78a2d00e6) (w 0x1cc53386470fe2 0xb6c54289d9145a 0x28fc2bf87d08fe3 0x1f4654289d90fe2)))) (q (q (q (w 0x136433f877914e1 0x9742fa87070476 0x1e0c54e87b510d2 0x1de60a487810f0a) (w 0x8ec11c8417102d 0x208c12e846d08d6 0x16f40a487850f6a 0x1cc32381230b6a)) (q (w 0x1fc42f387788fe3 0x1cbc1ed89470246 0x284c53b87d10fea 0x28b40398a670c8e) (w 0x16bc5ae830313b2 0x25f453c8a85149e 0x2a0a3bcc003014a 0x16bc5ae877918e2))) (q (q (w 0x2945428a7912fa 0x208c23647798006 0x52427387d18f0a 0x251c0fa812311a6) (w 0x1d8c6b08d410826 0x28fc49185010742 0x28b42b9857f0b0e 0xa7414b860c8fe3)) (q (w 0x58c3de460d90e2 0xbb41e587c90346 0x136c270860d1ac6 0x21a466885ef09ce) (w 0x1e043bf87830f32 0x20120b1c1230292 0x1fc40b189470bbe 0x284c53b897b05b6))))) (q (q (q (q (w 0x1cc533864707c6 0x328a0b1c9d9145a 0xbb618182f7151e 0x1bec48884550c65) (w 0x2d7439486930d9a 0x323a1e5ca7912fa 0x24443498a8f0a4e 0x1b1c1e585d50bb6)) (q (w 0x8cc11d84d914e2 0x1ed4434825d0bde 0x1fd417687850f06 0xf2e4be8a790c8e) (w 0x251c2ef83db0e5d 0x1fc41e581490246 0x25f40b187f505da 0x1cc533864714f2))) (q (q (w 0x33fa0b1c9d9145a 0x2a0c1d18c71151e 0x25f4542877902c6 0x2940018a4f14f2) (w 0x183c5fb825a82c7 0x1b9c4ec43cb8476 0x58e0b180030c1b 0x91a3bcc23b04b5)) (q (w 0xcea123c7f30cae 0x7ac2004325864a 0x92c12347f1861a 0x195c3528bcc848f) (w 0x1fcc35282ed0feb 0x91c2ea85db1222 0x29e44be8a8513b2 0x58c0528003149e)))) (w 0x14b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,614087174935532993782779027481),(2,8228216236355917185054),(3,318541019783479629577375241088278457360519),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,130868728892618215167950853),(60,108312969494662),(65,21542936680),(82,5030602137072070752509262888697881),(88,131401304367238),(91,1703885830509216145507382959587332),(94,126458199482454),(107,1878015339741216787),(108,1121523314164293729),(151,1445673074249859080),(174,17613853160286055090968586459025743899),(191,999868394831134774),(193,1950094376940568608),(197,7637744768021773295756),(205,9718083526868462428523564682446909519446936550994171599650413477410111513),(207,86440004095051986280595478),(208,1393940870750352041390638252023289298980954137),(268,10773132750418941878276),(269,10773348923201055662084),(270,10773348927599370608644),(278,810742502202318980),(279,1026915284316102788),(280,1026919682631049348),(287,10847144912193109417990),(292,126455515504774),(295,8782748878546405443401636015972359),(297,1703885830509216145508482672541700),(315,649855940593132268893185843347361071432785583346337185817),(317,10330424401798990340103),(318,10330559509787811454981),(322,14794766160564486242338),(325,8781695134059420057773),(328,8412562077158187901096),(332,1711436584655921197),(336,65893578449967793822720146),(340,4464580475937112850464),(351,99135754568056224505536520),(352,1148548762098712766),(374,9408911462958999412898),(395,102266662445202),(402,18740379517029239962648584),(405,139650056773684),(429,1932061834005889044),(432,1950092727538901018),(434,544759509646406076895413289100),(438,124258908332187),(440,75564874335441879479607453),(446,89464347758918367367462917),(455,869298644079050780),(456,4464580457792821968916),(462,9335106447525364908189),(485,257522661737762751783578664968),(487,1053962173398220854),(488,120897230824728158263427102),(491,8633945526239057166495),(501,11400380605617169367072),(517,887298196832829572),(518,896305396087570564),(519,950348591616016516),(520,124804368744580),(527,9718083526868462453044990188031621287195723531596913937640353446383321113),(528,18858582120),(529,1603340298196131876),(530,11953940561512800755716),(531,11953940565911115702276),(537,1026937276964864197),(538,954875284611965060),(539,1026932878649892996),(540,1026937276964839556),(548,1040449725315408017),(549,12027736550504854511622),(552,4828252906904751744079014153895085299854278660),(557,963883583378350214),(558,1035941177416278150),(568,229254349103124),(573,1531274456545304595),(577,1148555358362910879),(578,15053020595190753755202),(580,923326993851793540),(582,932334193106534532),(585,986377388634980484),(586,119860593524899),(595,37480722217145821701881905),(610,12986944728737727643663),(619,1711436584052203597),(646,999917329072046230),(650,1391662868097171476),(658,2793753),(675,65976335400984),(678,65977140707352),(689,1878052727834763290),(693,176480005750844),(736,257520848017045989606123896840),(747,1139531116677685405),(757,981897982156210240),(768,128658297356515),(774,16644038776),(786,1121523314164293758),(787,154487088513044),(788,250089580302853539526126911513),(818,8596867351469420511256),(834,1639370194458083372),(835,1639378441399271468),(845,1531277205324800068),(846,1135037413527748780),(848,4259615213975922570278424086425014243451830306),(849,9408708775685859303569),(896,208919893876828),(921,14351864145614343290884),(922,16912474236),(923,14499438098204019703812),(924,1459284461164057018032843293014923955947161699116604148982500240334856),(925,3579060201952221798408),(926,128452094959185749134639109),(927,7932915172505215828022),(928,14942159955973048942596),(929,9298163434072474353694),(930,15089733908562725355524),(931,229254349103172),(932,229252201357332),(933,2924873),(934,14352044302795457003554),(935,1071986469257322701),(936,9408830389920510238877),(937,14499618255385133416482),(938,3547445),(939,4612100385331395133472),(940,77077212224099429976891549),(941,3219725),(943,999917328870326343),(944,3350797),(945,8117535783463230546077),(946,32156158269903500675845639862292422335080144560153),(947,257511175245285881634546253832),(948,69822771754588833749991559),(949,3547409),(950,1265547233580253216),(952,1711436584656273485),(953,14228070484),(954,38387453479834795660148768),(955,3350805),(956,89464348038150891455676424),(957,1148545463832150192),(958,139104060145843),(961,3449113),(963,3514649),(964,3547417),(967,3318043),(968,3350811),(969,240186059803931909357631078412),(970,3514653),(971,3547421),(972,3383583),(975,3514655),(976,8634103167071704154212),(979,3350821),(981,3088713),(983,1148545463832068262),(985,3449129),(986,3481897),(987,1261083214357930004),(988,3547433),(989,14352044320389790793794),(990,14499618272979467206722),(991,14610298719827390726178),(992,14794766178158820032578),(993,14905446625006743552034),(994,15089914065743839068194),(997,9335169515514481582200),(998,10330505466592283009044),(999,1711436584051941421),(1000,10367538587771379154952),(1002,139652339056695),(1003,10330361346455935041553),(1006,37782916774054981492047897),(1007,2398355985748044578848),(1009,3449143),(1011,3547447),(1012,14942340130748496445506),(1013,1860038329325281306),(1014,1950076232515371016),(1015,89464347903035205851840537),(1016,869299194304913553),(1017,136354877866039),(1018,1148544912331448496),(1019,9408879931166014644374),(1020,756685010740740136),(1025,3547457),(1028,4686035995257544859680),(1029,3252549),(1030,3285317),(1031,3318085),(1033,1441255788969967648),(1036,3318087),(1040,29319587432472643843104788),(1041,3481929),(1042,1139538264443338916),(1044,269902968788186869195566759980),(1045,1148545463832297638),(1046,14610298737421724516418),(1047,980480551227314684194674253890),(1048,3318097),(1049,1337626270712234020),(1050,65304004531043492653962202546790531076),(1052,106114750791696),(1053,3122221395895734342180180285575048573921312772),(1054,77078356106898280281448610),(1056,869299193499615293),(1057,16912449623),(1058,16913186940),(1060,32644834507276464907911204),(1062,2398355985748044546068),(1063,900800198816596040),(1064,954843394345042004),(1066,1004420922859765790),(1068,864771401797632064),(1069,1134987379439861884),(1070,2555846082063747991168796903096350),(1071,1143994578694602878),(1072,981902380337037398),(1077,15827743314989084311569),(1078,80273342496822),(1080,3416421),(1081,309517654655852345188548050980),(1082,15680187366352221544489),(1085,3383655),(1088,1035908187637710950),(1092,684627416702812184),(1094,1008886589873487968),(1095,810728206269186100),(1096,1387164214124421140),(1097,990910129817288852),(1099,3449209),(1101,122105418783587037975224354),(1104,107598382910851808959569961),(1105,1387164214594281513),(1106,1017933926738911410),(1107,631415918851644413215960121429),(1113,68915560935102388437680265),(1118,1144020420103487504),(1124,11806208967541325561887),(1141,1878056573977665577),(1153,11806479192865621934111),(1160,1117012568181407864),(1167,24483625863555102978187268),(1198,9335043396581295685780),(1199,1878060425221546020),(1207,1071984270032773325),(1212,1139548160584810669),(1215,12885893184),(1216,1697892797807820832),(1223,991299),(1230,99135643779503741924089881),(1237,1148547662855143593),(1245,136904768495785),(1251,9408979010356273168542),(1264,9371972920119111884869),(1277,139642339319839),(1279,1026930674324283446),(1281,900806791725064255),(1283,77076953969680199019921567),(1285,2398346974700163596320),(1290,1116972980930379896),(1292,7047444454062500708488),(1294,6936804533563976491141),(1342,30527332484806378459922440),(1348,2892057),(1349,29319919527889374464344072),(1350,828761848849604741),(1351,9408893426020367302818),(1352,10921215611965601529864),(1353,12618009843414641926169),(1354,1387155418501259289),(1355,3383639),(1356,3383607),(1357,2547993),(1358,3416445),(1359,1715924790516776992),(1360,7564052382712138514580),(1361,140204713033918),(1362,117660629598263),(1363,140203706269907),(1364,74959046136860937992806449),(1365,140204713017564),(1366,3383679),(1367,1387141674135953433),(1368,126456656355462),(1369,833231906056503320),(1370,8707854093673433104436),(1371,1067452076055625780),(1372,1067469668241670228),(1373,140204712886460),(1374,9150310206077084893214),(1375,2531613),(1376,257511175503540295367743766536),(1377,1148557007965921461),(1378,1148548761762881695),(1379,9998612718994336612418),(1380,833250051756556328),(1381,77077655117112677214994591),(1382,169882935853116),(1383,1148555358832697503),(1384,140204511649982),(1385,3416405),(1386,2892117),(1387,3514721),(1388,2892097),(1389,2629941),(1390,67102393472023290916814995),(1391,3449173),(1392,140204713017532),(1393,5132029054578151165235470724776096),(1394,19647332212727234408218646),(1395,67101249760377172994998414),(1396,139103590645948),(1397,2150158270771006118241827568320546),(1398,1148549309102653602),(1399,846777897163399315),(1400,959370087072440467),(1401,869299194305118377),(1402,1139548159443738805),(1403,139104998891581),(1404,1139548159443640477),(1405,17047683159),(1406,17614360195764927671581866039235985412),(1407,1441256888481480736),(1408,1053947328648847525),(1409,3416373),(1410,139102986543292),(1411,139101979771037),(1412,187470759501844),(1413,2793781),(1414,382843355278901268),(1415,84120693293128),(1416,2924885),(1417,3837377677627759034388),(1418,29319587432472643843104793),(1419,14362288214),(1420,3514709),(1421,136904768397481),(1422,8560158546095726952584),(1423,1040451),(1424,1139541563179573456),(1425,9335052421375286984858),(1426,139104999669853),(1427,2433305),(1428,1139548159779184797),(1429,1071984266475577509),(1430,7416460413525734768776),(1431,9334921797191997825177),(1432,139651399090231),(1433,563000534983155732),(1434,563003283292266521),(1435,1531279404348022804),(1436,1121498015665127448),(1437,70729281737446154495582353),(1438,2629929),(1439,1017933926403367090),(1440,139648177987608),(1441,10201260056),(1442,14362542104),(1443,11806479192864883712025),(1444,5829855727766254919704),(1445,3449161),(1446,257520848090832965900827885576),(1448,257520848090832965900962103304),(1449,702614874425565238),(1450,12581147876616525348872),(1451,140204713033950),(1452,8412616116498780954676),(1453,68725181423645),(1454,9408893441963420123298),(1455,170158797070213366351379405195609278300164),(1456,9335106447525834768546),(1457,117659824218164),(1458,229256563753020),(1459,194072191664188),(1460,4612122918174146920480),(1461,194069977014340),(1462,968373436358566035),(1463,13134550210372348321833),(1464,180875837481028),(1465,95668787273862),(1466,109413085282471),(1467,89464348029142593159110694),(1468,1071984268153512112),(1469,1139534965237235890),(1470,1531277205324603421),(1471,1026930671908069430),(1472,9335043392731864080532),(1473,563000536661000252),(1474,13134536684180303421481),(1475,13422813256),(1476,29319919527907518889558048),(1477,14362771508),(1478,101716705206406),(1479,1121513419029667974),(1480,8412616123095850721344),(1481,1535780805556273184),(1482,4612122919274463854624),(1483,130857454665901),(1484,1148555905367113890),(1485,11275001896),(1486,15033172055),(1487,139652204494903),(1488,76171108339870595209101516),(1489,14362673192),(1490,725166955677581328),(1491,869298093920936096),(1492,3514697),(1493,562996686692261908),(1494,10330505466592283009046),(1495,1950076232515354632),(1496,12986944728738600034329),(1497,10330415389651463372805),(1498,70729281719427357939589277),(1499,1261090910939324424),(1500,97318054715526),(1501,67102393593621030745907350),(1502,1531279404817883209),(1503,12080635956),(1504,810733700538114069),(1505,563009333223923780),(1506,574473397570256365454703108116),(1507,4612100396326712680473),(1508,4612122914324849532953),(1509,169880721203220),(1510,130857454641328),(1511,14647012050793696116740),(1512,76171108339870595208839340),(1513,563000535318700052),(1514,414377898519330836),(1515,864776896871931929),(1516,250091696365773245791533867033),(1517,3394583733124747935764),(1518,154487558414356),(1519,208923115102300),(1520,1711436584052170821),(1521,7379454319985005109257),(1522,1531305793096949828),(1523,70730683680981960566825122),(1524,66497856896837421320347788),(1525,1387155418031357977),(1526,12885942336),(1527,257520848017045989605989679112),(1528,8633945525140149616802),(1529,8633927506343123763357),(1530,2531609),(1533,1603340298196131908),(1535,71334187369106840803901585),(1536,71333560125763489279221905),(1537,66497856775238581375606917),(1538,1891547581784653856),(1539,1265564827779727392),(1540,29319845686869884097691656),(1542,9335097462319832473764),(1543,186930197864468),(1544,17046683735),(1545,1387155418031349785),(1546,139652338729015),(1547,176480005619772),(1548,1148555359436914878),(1549,711616573504430103),(1550,14362337334),(1551,1445708812874547232),(1552,89464237222577360865640456),(1553,62870636653085369849487502),(1554,154485410668564),(1555,7674624745369370738828),(1556,139648446423068),(1557,7379454321084650954761),(1558,89464237222577360865640473),(1559,139651399213128),(1560,139650057035828),(1561,11806208974137992675345),(1562,3481957),(1563,117661971939383),(1564,8523404684932469547160),(1565,17047404630),(1566,1121514514916573208),(1567,17047404670),(1568,2080855),(1569,89464347903039054343880729),(1570,123159664394295),(1571,579414276066945884368210755729),(1572,702608274738061333),(1573,1531292598487195668),(1574,16711983288),(1575,5172640917321664286063109030035616),(1576,631420149317281386353048944785),(1577,5172593863207021529540788397252753),(1578,1139511872942645421),(1579,631420149317263367007408242848),(1580,62870636662092569238446216),(1581,227806659411078104409348145160),(1582,16711999672),(1583,66497856833787026402869393),(1584,900799093062967305),(1585,8633945525139679756445),(1586,1148555359033999519),(1587,869295895300382880),(1588,102767107283366575700705300),(1589,140204712902863),(1590,139654620708919),(1591,8301904131263823216797),(1592,140204712566957),(1593,66497856833789775383339156),(1594,1535796199658586172),(1595,7221164273386175812283920135528516),(1596,70729281737446154495590559),(1597,1071983720075149383),(1598,12544200348022021005337),(1599,1130506872912519316),(1600,102768029566522674045952068),(1601,846777897163235461),(1602,1035937873579024425),(1603,139105000005820),(1604,846777897163456533),(1605,76471679362599595298521236),(1606,140203706310846),(1608,1022420481855627428),(1609,140204511650014),(1610,1022418282630906004),(1611,1148555356685082799),(1612,1071982620496699568),(1613,99135754491495030840434705),(1614,11419163613188379689935629776353675937587967287321),(1615,8449437547608159715461),(1616,8301827554674377588872),(1618,1589788262325731336),(1619,1265562078530797588),(1620,9335106449725394895010),(1621,1531292598487392285),(1622,1071984270167023814),(1623,1697892797807722528),(1624,1134992872366907446),(1625,1148539963522252962),(1626,1130533264211607716),(1627,77077655076553892289593503),(1628,9298185943824139460677),(1629,125355601207437),(1630,27808430103891370167140360),(1631,29319587378409656903999496),(1633,140204712902846),(1634,76472970796818191319736488),(1635,8633945523490613641361),(1636,119988322814686348131360772),(1637,10404368998033204142103),(1638,10330320812410021150725),(1639,12986944727639021322271),(1641,8782540868951955669640180626825224),(1642,5030552625516973389041000359534712),(1643,1744450650320982405170890815881220),(1645,4828252907237444143471847250874113331575332872),(1647,1531277205324406809),(1648,869283242392649744),(1649,8296198800007641901093642259603464),(1650,10330559517484392849427),(1651,8296198800007641901097490684575769),(1653,1531277205727518788),(1654,12987079838376621506589),(1655,12987079838376621940768),(1656,1148557007630352543),(1657,869299739899117598),(1658,12986944727088862855199),(1660,10330559504839942021139),(1661,3579091739247865233428),(1662,77078171589914098054824056),(1664,27808430045344575414018068),(1665,6277751591327273840317427753998487661145900379651569841545224),(1666,139102986404027),(1667,2515281252579394438835855339831324),(1668,1148557007630377119),(1669,140203236507838),(1670,10330424396851120906248),(1672,7084274891259944075280),(1675,1139548160584687804),(1676,1002751380351690879196421210116),(1678,144295842350413748652658166244084816379938),(1679,812120101569144593535388164121),(1680,9371927887426608054398),(1682,37480722203628425615786028),(1683,9408708775685859311775),(1684,435807185773826451725500874887),(1685,702614871807893529),(1688,10330361346456337719303),(1689,869283249439293456),(1690,1396146124343336982),(1692,869283249304879120),(1693,12987070831176964505632),(1694,208924121587772),(1700,9150553421901131186296),(1701,140204712624301),(1702,186923151433795),(1704,13422764104),(1705,1148544913740849353),(1710,262470492148165809933201719312),(1715,16912449657),(1717,7822131102177153982487),(1721,1139532759971971126),(1723,12101519016052501323801),(1726,208915598762076),(1727,1139542110049312935),(1728,1333122667058061320),(1729,1878056576125411401),(1733,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756140,get4 s2756140 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756140 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7438386050a1d 0x1834052416395a6 0xb4414940a58006 0x1b3437c862f0c56) (w 0x91e38e87190d22 0x18162c080ed19f5 0x201627684f31221 0xc341d086a318d9)) (q (w 0x27cc4a389d911a6 0x7740e381db1246 0xe00180a503a6 0x337a052c1a11939) (w 0x1be438b481795a6 0x2a743b8882c90c7 0x16f407187fd179e 0x29468083f10b6a))) (q (q (w 0x28a44b0857f0342 0x1bac513488b93f2 0x2d5c458c6a51133 0x2d3e00c884e941f) (w 0x222c5178a0f1661 0x19c1258c2b1406 0x222e03989c900be 0x1b3437d828b0c55)) (q (w 0x2b2c35283050e52 0x1b9c51888990caa 0x1cc515896318c2 0x2d5c16a8cb68517) (w 0x222a507cc711986 0xc2998a1f0516 0xa2e03989c9144a 0x15cc2c08af917c5)))) (q (q (q (w 0x3c00a8b4e9117 0x3b45f18af90b52 0x17542ed888b1a02 0x28bc5988a2b0dea) (w 0x30ac2998a1f014a 0x27e451489610496 0x222e2d780731392 0xa2c44585df1661)) (q (w 0x1cc4f180031392 0x222e3a387fc8517 0xfc2515c6a90c61 0x1b8c535412f825e) (w 0x2d8434887169597 0x13843f44b4f8526 0x1f0c5f785b50b7a 0x276c14a857f014a))) (q (q (w 0xeec1e28cc31966 0x255c4aa83b713f6 0x66a5f1c9d5138a 0x16f4270880115ae) (w 0x2945f783f10b6a 0x103a0cdc57f0342 0x1b6400780150032 0xc4435585990b52)) (q (w 0x1bd45ab883d0c02 0x5fc4ed8621138e 0x275c4aa871f0336 0x242c4ea89c512ae) (w 0x191c4988be3197e 0x2d2c234417f93a2 0x1d9440a88690896 0x66e698827d106a))))) (q (q (q (q (w 0xfc434f82db0d91 0x1e0c55687ff0e42 0x188432a819b0efe 0x2d3427084db09b2) (w 0x9f45e7419b8b7e 0x274a3b2cd3119f2 0x27740cdc19b0dc6 0x272c5bf8be302fe)) (q (w 0x27144aa89310a66 0x27244e8864713aa 0x21ca0bfc0030516 0x20d610883870d06) (w 0x334064804910d9 0x32ec11382a503c6 0x136427383331182 0x15fc65e8bef01ba))) (q (q (w 0x1cb44ed83ab0da2 0x255c4eb8a0f1966 0x21ce65f890b16da 0x33bc0b287eb10c9) (w 0x1f0c575878f0b66 0x20d407184db09c2 0x191c2bf8cbd17de 0x15f439c4165997e)) (q (w 0x191c68f8bef104e 0x336c425850e8f1f 0x19fc1088610955b 0x1ce438e8aeb10f2) (w 0x20ea5f1c5730aea 0x3c44378789049e 0x2f8c65e85f101c6 0x6340d680c8849f)))) (q (q (q (w 0x23040f18305012a 0x2fbc06e84d909ce 0x15fc5f98cb7197a 0x283c43989db07be) (w 0x32fc485895713ae 0x59416e8aac9077 0x596323857f1012 0x191c5a685bb0f1d)) (q (w 0x9e445a86a08f1f 0x179c26d824f0e72 0x1a4414982b90f1e 0x2be438e86d10df2) (w 0x191c2b985750afa 0xb6c314424f875e 0x274c0648447047a 0x16a40078449015a))) (q (q (w 0xec4368093032e 0x8f60f185d713ae 0x5242f3c5250a1d 0x139c460823d19ae) (w 0x37407180f109b2 0xebc1278cbd17de 0x20ec4ee816513b6 0x2dfc65f890b16da)) (q (w 0x5fc0cc85331396 0x255c4e289d50c8e 0x92c4e8895513ae 0x270c001828b1392) (w 0x1ce600a807882ff 0xf3a3c7c00f086d 0x17542ed8abb0b52 0x66a1e7c3af13ae)))))) (q (q (q (q (q (w 0x276c1e789dd13f6 0x27144aa85af014a 0x32fc485864713aa 0x8f466b87ec8337) (w 0x37407180f110de 0x93c1d78cbd0be2 0x139c460816513b6 0x21545b68b4d09b2)) (q (w 0x32fc485819b1262 0x191c29989cb16fe 0x275c4ab89c513aa 0x16bc4e889c312aa) (w 0xa2c00189c902fe 0x1ca4366862c82cb 0x28e20bfc6550d4a 0x1b34315419b8dd6))) (q (q (w 0x5fc35280d90e52 0xf7c659423d8caa 0xf3e1d58bf3049f 0x1fb62c383890ead) (w 0xfba404c23d0335 0x16cc3f4456b8ad6 0xb743b3483b8b76 0x21ce54d833a8ecf)) (q (w 0x27ee2dd85b31059 0xc2998809173d 0x2a6e29989e49013 0x2262404c80902c9) (w 0x13140d34aad847a 0x1dfc3c1879910d2 0x2cc2262c1230292 0x20d43e14aad955a)))) (q (q (q (w 0x32f407180f10e82 0x20d620c86470afe 0x8f466186eb14e5 0x139c2b9827697c7) (w 0x115446b824705d2 0x261432386550892 0x2b4c2894bf79502 0x524071862697f3)) (q (w 0x8443df8cc9179e 0x2fdc53a83cb042a 0x2db42eb8b071a42 0x2a1c493894b075e) (w 0x191c18c883517c6 0xf0c1db8419197e 0x189e1df83c10772 0x136c2708ceb0fd1))) (q (q (w 0x208c12e8d1f1136 0x1e043c28ad30f6a 0x189a5f1c4190c8e 0x189e1dc8be304f6) (w 0x334c45583e51a79 0x29fc43c8c351986 0xf961e183b717f6 0x260c1e5823d12e9)) (q (w 0x1a7c31148ab8402 0x8f4397887b141a 0x10246bb8a1b103a 0xf0c1f288ab0c4e) (w 0xf9620c8647076e 0x15fc41a83791a05 0x2502311c6470ece 0x29cc5378977141e))))) (q (q (q (q (w 0x2c1c6904627847a 0x175c1d78b6d17ee 0x2a1c493894b14ea 0xb8c31186eb0c4e) (w 0x32fc32383191582 0xc9409381230832 0x285a3b3c3e50dce 0x8342b9857f1702)) (q (w 0x52c12d8d4d01ba 0x207c3c487b915a6 0x191c6bb890f104e 0x112a40ec419197e) (w 0x338c234881b0dd6 0x21e443b87891752 0x191c3b3848117f6 0xf9419281270832))) (q (q (w 0x20cc6c043e5903a 0x84412f44818402 0x205440c87531136 0x347c23484db0896) (w 0x5243c287b51046 0x106424083b9066e 0x8e411a823b0c8e 0x20d413c8622866f)) (q (w 0x188e32384190902 0x20f40a485730bcd 0x29cc53789770246 0x3482313c23d0c4e) (w 0x115437b87538032 0x2a044c2824715f2 0x1d4a3b3c3af160e 0x208c4ce47539502)))) (q (q (q (w 0x2054287844b108e 0x136c07180f10e6e 0x1d9c2b98bef197a 0x2a1c4938a750caa) (w 0x32fc31186270dce 0xf9411c82350476 0x1d9e32384190902 0x21c41f8824d0c1d)) (q (w 0x35dc413881f1006 0x12041f283370ece 0x29fa3b3c6470832 0x1d9c536817f0dce) (w 0x12041f282330476 0x5fe55686470832 0x29ac375823d14c1 0x48c19243e58dce))) (q (q (w 0xf9240ac93f0ecf 0x27b20bfc00302fe 0x206611e83e58dd6 0x206640c86e713ed) (w 0x91c37b84550bd5 0x27d41d78af9160e 0x27c44ad85730afe 0x5fc40c48338caa)) (q (w 0x59414580031012 0x290c2ef893882ff 0xf0c1e085331013 0x14cc37388089033) (w 0xc40c83250246 0x28c42ef89369033 0x29ac2ef893e906b 0x1eba41ec3c30782))))))) (q (q (q (q (q (q (w 0x290c51c86550a4e 0x8ec11986e70a66 0x267240cc0031032 0x206454d487b8876) (w 0x5fc0b2828b0006 0x22ae4388bfa9033 0x18a44ce889b103e 0x338c3a0881b0896)) (q (w 0x120413d8ce504fa 0x2f8a314c4190c8e 0x120431487811156 0x2f62314c4190c8e) (w 0x206c242844b0aea 0x1cf43c248ab8832 0x1d846718745011e 0xc9408e81271156))) (q (q (w 0x18a413c82830772 0x10643238481197e 0x29fc2ef89428507 0x138437582828903) (w 0x191c5a684e709b6 0x16bc41a8419103a 0x18a61e087668507 0x2b642f842838506)) (q (w 0x177c49a473d87e2 0xce40a4481d9436 0x15d425386108673 0x21a41f885f1049a) (w 0x1e043c188710ffe 0x136c40e86230672 0x10643238337169a 0x8d42d788350902)))) (q (q (q (w 0x108c68343378472 0x9341ae857f0b02 0xfbc2f882e304a2 0x1ffc43481a307e2) (w 0x1dfc3c188710f32 0xf0409181490f02 0xa0c1018235066e 0x3472126c5af0632)) (q (w 0x17c467a82e306ba 0x21a40d183f107de 0x1e0c11a87990ffe 0x13140a483250efe) (w 0x29ac2ef893f0246 0x298c4b88a09107a 0x96a126c5af049a 0x1b9c12642518f6a))) (q (q (w 0x27b44198746849b 0x48c0a487810dd6 0xa0e65f890d000a 0xa0a19bc3af160d) (w 0x20641268b910dce 0xa2c001816502fe 0x5fe593814882cb 0x334c1f8424d84ba)) (q (w 0xa2e37589c88507 0x1bcc19cc655144e 0x15fc2f8435d8682 0x12062bf8cfa8847) (w 0x592253c4e50be9 0xff21aec00306ba 0x1cbc48586bb0742 0x33842738d1e898b))))) (q (q (q (q (w 0x1d1c6338623903e 0x255c39f82930afe 0x13141ec83d513ae 0x18d41f18419197e) (w 0x272c4ee89d100e6 0x13162c385f087ab 0x195429986e31471 0xa4a40cc3410de6)) (q (w 0x2d32419c30305ee 0x24c467085bf09ce 0xa444198bb5080a 0x275c4ab890b0742) (w 0x32fc37986350496 0x20f61a080730832 0x206441e86e314c1 0x1bcc32a853307aa))) (q (q (w 0x35ac19243d58682 0xc0c1fe83b707b6 0x290c5ae823b073e 0x22ae4b38a3d1472) (w 0x256e1ed81e5124d 0x259e33e87291501 0x27c610482050659 0x15fc1068c891979)) (q (w 0x28264a089490796 0x8ec3a3857f0c4d 0x48c0a483250f02 0x18d45ae8c711412) (w 0xd044f886f30caa 0x252c11d87668c4f 0x256c313876794ea 0x20cc1fe8405076e)))) (q (q (q (w 0x1bcc32a88ab197e 0x189e1a089f10a66 0x189a4b3c67912cd 0x259c1a0824b0522) (w 0x24145ae89268c4f 0x32fc31383a1073e 0x195403988ab0832 0x259c1a085330de6)) (q (w 0xedc1ed88148c4f 0x2d741cf830307fa 0x25cc5308a6b0476 0x1bcc32a89670c4e) (w 0xf5437380730682 0xd76001816506ba 0x15fc20287470c45 0xa444eb873f1066))) (q (q (w 0x106465f83e30496 0xe8448543d580e6 0x1cc20c8cbf07aa 0x14cc4e589d112ae) (w 0xf561a086f30c6a 0x8ec3a3857f14e5 0x48c0a483250f02 0x31c454746239412)) (q (w 0x256c31187670c4f 0x20cc1fe8405076e 0xedc3114767997e 0x2a0439587170bbe) (w 0x1d9c33e86790cee 0x188e125829113e2 0x37433bc6d10661 0x1ab465e872b041a)))))) (q (q (q (q (q (w 0xa4c2bf8a8f0796 0x249c48e8921120a 0xe841c9839f071e 0x1cc20c8cbf0c46) (w 0xe3c3758a60871f 0x14cc19c83d50336 0xd0437986550c6a 0x66e1ae800302ca)) (q (w 0x272440c883d13a1 0xe3e41983fc86bb 0x5940cd86e706b9 0x4643af41658006) (w 0x52c54485f28337 0xf562bf89da86bb 0x11b2311cbed13ed 0x45400d475f96e2))) (q (q (w 0x1bac4e1401b8226 0x27dc002823d13da 0x270c37381c703ba 0x314c45d476783ba) (w 0x2514495894b1202 0x101450388bc902b 0x177c5ae481993e2 0xe844938921120a)) (q (w 0x205663388151032 0xe8440cc30d0809 0x234241ec9011176 0x27c42028c79061a) (w 0xe843738d2a9157 0x6f440a883d1156 0xd040ed81c703a6 0x59600181650ece)))) (q (q (q (w 0xfc44008ad7083d 0x29605281a10b6a 0x2dca00dc1050035 0x686317862b05a2) (w 0x180220fc7831809 0x1b9c53a46018cf6 0x29d23b3c6eb0c5f 0x287419748158dd6)) (q (w 0x22f668b8ae0907b 0x596001853d02c9 0x13842ad8ac70145 0x11ac2f184e709b6) (w 0x18c40d3843b099a 0x292411e86a50b5e 0x8d411c87991046 0x1dfc3c282330476))) (q (q (w 0x48c1e08149064a 0x292c50085e51276 0x1caa051c07303ba 0xbe45cc829307ba) (w 0x161c22848d1860a 0x17cc13b841d10de 0x191c03981dd169a 0x2a8c1ef830e84ef)) (q (w 0x139c13b8a5118e2 0x2f3416d88d11196 0x16bc2f085d910c2 0x92c18c823d0d4a) (w 0x292c500896b149a 0x279c32389cd0146 0x9de3558ba08147 0x1caa187c097032d))))) (q (q (q (q (w 0x1bac4e6441d8d5a 0x2aaa490c16508a3 0x2922495c68f0b46 0x291c51080a31242) (w 0x17942a9850b0006 0x322051c165027e 0x1caa490c2f90156 0x29224a2c6ad07be)) (q (w 0x104c1e5495b8dd6 0x11462288a488797 0x59405180030caa 0x259e0b289cc8147) (w 0x28c4b9ca530dce 0xf243ba40a382ca 0xf0405247758b7e 0x7745258a0112d2))) (q (q (w 0x1b22052c57f0e3e 0x1a944ad48d191a2 0x1b446584fb11a2 0xa0a468c96b149a) (w 0x21bc3fa880305b6 0x17842ec85f110c2 0x256c0ee823d0b5e 0x15fc052893b11a2)) (q (w 0x259c00185451466 0x59452389e70146 0x362c1df8b5e8507 0xfcc13e8ce504f6) (w 0x1e2454e82db07e2 0x21bc43387f51006 0x17842ec85f110c2 0x18ec524823d0b5e)))) (q (q (q (w 0x15fc052893b0506 0x28044b485451466 0x259c05181dd1496 0xc0b28a4713ce) (w 0x5944b9816514a2 0x29605180030cd2 0x1b2467382db083d 0x12f427686af090a)) (q (w 0x1bdc34888610526 0xebc57c871d0df2 0x294c48b83c3066e 0x229c2c0857d0aea) (w 0x29342b985451466 0x292c500896912d6 0x159c36c428383ba 0x218430083111576))) (q (q (w 0x1aac3528b4f16c2 0x1b2c364868f0d5a 0xb6c17488cb09f6 0x1fd637a896b149a) (w 0x2d5c1db85af0e79 0x159c430473d9546 0xc4455d88bd0db2 0x1a945a78b610c02)) (q (w 0x1fd439e86ad0d56 0x30544b58a4d0dea 0x279c0ee80030506 0x2944b380a302ca) (w 0x28e00180a30cd2 0x28c052c3410de5 0xf2c28e42838006 0xcbc19a86d7041a)))))))) (q (q (q (q (q (q (q (w 0x28cc48b83a10226 0xf2e2b9857f0b0e 0x2d7439ec5af1729 0x1fd61fe8373073e) (w 0xc94453c1231275 0xbb2468c3b707b6 0x293446887f50d76 0x8ec60a834112d6)) (q (w 0x19a451080730796 0xd0431a86551492 0x24ec1d088aa8797 0x74c0e381db122e) (w 0xa441c747f5837a 0xa0c1e589cc871f 0x28c1a087f5148e 0x30ea141c00302ca))) (q (q (w 0x29441d1838f0c4e 0x25ac526824b0506 0xc051834102ca 0xa0e40d844a8007) (w 0x17ca15fc06f057d 0xe3e26d8465098e 0x182a1e5c2e11191 0x10da20bc4170d02)) (q (w 0x203c44244c78966 0x143a3fac685084a 0x1dc2407c8771632 0x2ac413748ab953a) (w 0x32c01580c891a3 0x25ce35286c492cf 0x17ca504c2e707e5 0x2b4c6254a1d8b7a)))) (q (q (q (w 0x298e14f8218949b 0x58e44b81630de1 0x21a2540c7fd0ffe 0xcea0b1c86702c6) (w 0x18b2556c1230782 0x1c7c31586258c4a 0x2c9e1c18708958f 0x17ca5a6cad71139)) (q (w 0x27a5afc1db09ce 0xae06480cb0056 0x1bdc04fc6890e29 0x2e0620c8b8296e3) (w 0x1c325ecc6a505d9 0x106423446818d02 0x2fb634586ca97c7 0x32a41fe86b915c1))) (q (q (w 0x1c725fbcaa30d5a 0x2b4c6554bfb8d22 0x319c54783fe97fb 0x1ccc4038424980b) (w 0x2a7e54f870e900f 0x1862605c0950199 0x2122615c68d0452 0x1adc39448498832)) (q (w 0x18ac06c862c8d6f 0x30ee2ff861881b3 0x312e4238c350c1d 0x314e083807f02b1) (w 0x322632785ff0c2d 0x2dcc05582c70185 0x32763138bf6991f 0x36263ec41918f9))))) (q (q (q (q (w 0x1bca651c64f0bfe 0xa7c6924cc18c9e 0x8bc64180c699a3 0x10645894cd385a6) (w 0x336617b83fc9627 0x145a66dc10f193d 0x1f3c1f94cdd8832 0x144266fc3870f9f)) (q (w 0x17fc36c4ce18aba 0x33963758a0c99c7 0x32fa1adc35b0fb5 0x329c0a24cbf83a6) (w 0x3b40e9858119cf 0x33de3738a1a99d3 0x353267fc1d30be9 0x7740a24d038afe))) (q (q (w 0x3b42c085169a0f 0x344e3768a009a1f 0x1cba68acb0916f9 0xb5c0dc4d178d5a) (w 0x13f42fe42d78e5e 0x1ac4226862a9a37 0xd0c11283349a3b 0x1eae3d584689a43)) (q (w 0x348e35585cf0e5d 0x2fba695c0f7063d 0xabc1164d2d89ce 0x34c61d4871c9a5f) (w 0x147269bc3a90e31 0x178439746158c2a 0xe9c38b4d3d8d56 0x1c5269fc6970dea)))) (q (q (q (w 0x15046894d418d1e 0x351637680029a87 0xdcc38c86f519ed 0x144c4258755152a) (w 0x251267bc40701e6 0x1d5443c4d478dea 0x353e1a3832e9a9b 0x2afe18f8abf0301)) (q (w 0x343a6aac341065d 0xc726abc7fd15a6 0x22bc3854d4d9a9a 0x356e17f8bcc9ab3) (w 0x17c2672c23d19c9 0xba41f84d5f839a 0xdbc1b5872c9ac3 0x35960fc85fc9ac7))) (q (q (w 0xfc2689c5391a25 0x14b26b4c3c1039a 0x2c6c4d44d6b827a 0x35be37689c49adb) (w 0x3cc2894d719402 0x1a945634d75880e 0x35e63528ca29aef 0x18626bdc66b0de5)) (q (w 0x1bc0a44d818652 0xedc05081b89b0b 0x36263e382ea9b0f 0xc7a6c6c4570a59) (w 0x1ae42004d8f871a 0x36460e385f08d73 0x36a6c9c98f1425 0x4cc08083130a0e)))))) (q (q (q (q (q (w 0x218e34488629b2b 0x1b1a6cbc6a50d81 0x170c5914d998592 0x366e58485129647) (w 0x36762e286fb0ae1 0x284a227c44f0c61 0x263e4e2898f1a26 0x321a689c53d1ae1)) (q (w 0x350c4e24d718dea 0x367e04b80cc9a87 0x14940a34da189ee 0x2ba26d1c0f31aea) (w 0xebc6434da5875e 0x35e45064da78dea 0x27146b780030dd6 0x350c474898f140a))) (q (q (w 0x48c40e8ce4941b 0x286c50689a91b46 0x281429989fd163e 0x1cc6b78a01131e) (w 0x350c4748d1313f2 0x35d46b64a0d938a 0x14cc5004b1f8cd6 0xd2c2024ce59ade)) (q (w 0x52c0de81dd13be 0x1e2454a80f306e6 0x2314185884b0eaa 0x211c411846709ce) (w 0x23a467289fd163e 0x27e420484071a86 0x26344c78a051a26 0x26343358d6d141a)))) (q (q (q (w 0x19ac58d4409941a 0x351c00382489adb 0x2e9467b88bd0bae 0x243c50b86f5047a) (w 0xe0c50d881d126a 0x277c3738aad0702 0x9d4137834b0466 0x2fac54a820d06e6)) (q (w 0x23141858d6d1352 0x1d54204805b00de 0x27f458f884b0fce 0x28344c6866b19ca) (w 0x350c4748d6f1402 0x27145088d1313f2 0x1b22003c98f140a 0x1c6c9440989da))) (q (q (w 0x19c61258670800f 0x185a40ec1d707dd 0x27a45ec61b1a5e 0x40419848c58dea) (w 0x173c63548e9844a 0xab6156822c921f 0x298249ac38307dd 0x13bc13b498d8dd2)) (q (w 0x644284277890e 0x214651e8015001e 0x2fcc1b8c3dd06e1 0xc1417c82931732) (w 0x11640538768931f 0x1aa417986c28ed3 0x2e4a4e2c71d073a 0x27f62c08b7d0382))))) (q (q (q (q (w 0x3cc4868af9134d 0xe41164a0581da 0x284630b82ab141b 0x2ba438a86cd0c32) (w 0x73445d4a178d12 0x7745a44a1b83be 0x281e0f78a06947b 0x2c7e07380f90e89)) (q (w 0x120e37a83df0905 0x22225a4c57f0e8d 0x23e400780150032 0x16442828b229727) (w 0x2e961b182929647 0x339638c87150566 0x33de27381cb0be5 0x1c3a34cc6990c39))) (q (q (w 0x2c0c1c5831d053e 0xe245ca429f953a 0x1db40a24d138b0e 0x293652687808edb) (w 0x110c39d4d2f828a 0x16fc67d444380e6 0x1b4174812e9a87 0x80410187ee825f)) (q (w 0x35be20c860e8fdf 0x2a041f74d758402 0x2a062c581d10712 0x52a6c9c5ff1aa5) (w 0x1a3c5704da380da 0x1bcc32e89749b53 0x8a46064dab8dd6 0x36be3528aa29b5b)))) (q (q (q (w 0x28a3b4c0770ed1 0xd141a0894d1af2 0x1bac4ba86e71306 0x1bb44b4854111ba) (w 0x193c0b240a392aa 0x28c6d586f3129a 0x150446e86eb12ea 0x28e4aa86ed12d2)) (q (w 0x25a4051853912d9 0x10d2051c9550dda 0x1b3c29641658966 0x3745e24d798e62) (w 0x36c62bf85109b57 0x28aa6d9c4e70be9 0x4642964a2b8486 0x36de3528bd09b6b))) (q (q (w 0x2fc26dcc1cf0295 0x30166028c6718ae 0x255405186e112f5 0x133e267845a8147) (w 0x2ef2204c6ab0811 0x168438c4c579622 0x36ee28c8c8898cf 0x32a26dec6cf0a39)) (q (w 0xbc462c4dbf8d5a 0x163e24d858e9b83 0x35da6e1c6ed12a9 0x191c6ba4d778caa) (w 0x371637589749aeb 0x260c49485df047a 0x1f4c54c86e7155a 0x150446e8c1312aa))))))) (q (q (q (q (q (q (w 0x2544101853912da 0x80e6e189690146 0x1f4e32a8dc512a9 0x80c494c53312c9) (w 0x26ea101cdc312d2 0x80c4ac89658cd6 0x35dc373898292db 0x25c432089750bfe)) (q (w 0x14f44b08d750fde 0x25b44a68dc312d2 0x2fac3ec8c350f6a 0xd3446e820112aa) (w 0x28c4a8820312b2 0x25a449487d30de6 0x1b844aa40a39b86 0x10d2051c0a312f6))) (q (q (w 0x185c2d482018072 0x1b2a101c71d0c32 0x2c1a3e9c68f09ea 0xc3435147ef8752) (w 0x1da609e87688d47 0x28aa46ec34311d1 0x162445548e98cb2 0xf2e0e483ca9157)) (q (w 0x347a13bc49104ed 0x75c3f649298c8e 0x1dd60e687748fdb 0x2c52097c1d9025d) (w 0x74c302494d83a6 0x254632c89c48c0b 0x285a46ec31311b9 0x126c3b849558cbe)))) (q (q (q (w 0x135e2c484d68ee3 0x256631f864514c1 0x2264cf808911a5 0x25862ba857d0909) (w 0x25a605180e91a31 0x18524b6c5a11b49 0x1c6438e895d0d9e 0x185608983af0b4e)) (q (w 0x1abc39cc0190e71 0x9a413384750d92 0xe4259822f086e 0xabc28e832f0526) (w 0x1b4437c86f7040a 0x257438e867d0d9e 0x169c08983af15f2 0x85e10b832084d3))) (q (q (w 0x201a190c4190ebd 0xc14365467d8146 0x14445858322900f 0x1c5438b857306e6) (w 0x25d637689c292e3 0x5e24bdc53d13ce 0x6540cb800b03ce 0x1a444c1ccbb045e)) (q (w 0xccc197871d068a 0x1bdc37c896d075e 0x3b4502890d0da2 0x153c4f449bb81ba) (w 0x26ec2d0890c938b 0x27a44e288e701da 0x1bdc2cc8af89377 0xebc55d8622938b))))) (q (q (q (q (w 0x150400188e68c47 0x27b44c586e913ce 0x1bcc33586550cbe 0x1b3429e8202940b) (w 0x279c0018689190e 0x239c1a2898b075e 0x27a42d38a05068e 0x1b02101c6230b42)) (q (w 0x1bb41014a1788ea 0x197c6a242039386 0x262c47389c30406 0x27a45028345068e) (w 0x2212101c6230b42 0x84434384eb1062 0x24a4307860b093a 0x32f44118c35039e))) (q (q (w 0x188e63e8073108e 0x239c2a086e913cd 0x16b42f289bb0c46 0x1c0c243848f097a) (w 0x262c31a8203121a 0x19544f689e30cd6 0x27ac4f286691722 0x1e4a311c5730cbe)) (q (w 0x27a45eb82bf011a 0x1ccc3b0859d02c2 0x156c43f88870bd6 0x8541088d250d0e) (w 0x182c24e84bf088e 0x30d4494899d0c1e 0x31f407688471046 0x1ba44f3854111ce)))) (q (q (q (w 0x1c0c4ef85730c46 0x262c31a8203121a 0x19544f689e30cd6 0x27ac4f286691722) (w 0x27da0b0c0a30cbe 0x19fc38a86f50dc6 0x211c311cc350c16 0x279c2a088e718fa)) (q (w 0x211c63446878dd2 0x1a1c2c089bb0c46 0x24344f28b9102c2 0x19544f686350406) (w 0x19a44f1865f13d6 0x188e259871c82c3 0x584374853313cd 0x2a920b0c65513da))) (q (q (w 0x2c6a343c9c30a66 0xca4643476182c2 0x104c30b861f0d9a 0x278c3448073197e) (w 0x1bcc4f4897b0006 0x262c4ba89e70a72 0x239c34389e50ec2 0x80e0b08203121a)) (q (w 0x1864343c4b10401 0x80c1a386f28ec3 0x29943d0416182c2 0x1a441d6871c8407) (w 0x1e4e282852c875b 0x6e40dd81e102ed 0x1e862bd850e82ef 0x28c399876f01f5)))))) (q (q (q (q (q (w 0x1dbe14b821c81f7 0x2742442c6eb14ad 0x1b844eb497b8dce 0x20544ee49bb94f2) (w 0x1b6c37089dc93bf 0x28ae63689d8940b 0x2c5a532c6b30c61 0x1acc3984af98dbe)) (q (w 0x304e3768a4e962b 0x346657c8c6993b2 0x240268fc5490a6a 0x22e2692c8bb03aa) (w 0x72e69281c10396 0x17f2692c5cb0a59 0x31926bac4f50b3e 0xe1c3854c6587b6))) (q (q (w 0x28260ec8a089b4b 0x64416982b11749 0xb4e0da8ae7031e 0x5225d2c6d30a39) (w 0x37160928dc3838a 0x126e2f9849b0be1 0x2bf20aec0a302b9 0x28c3994afd8146)) (q (w 0x1cde05187368e67 0x2f3a3a2c0a30e89 0x28c3a04bcf8146 0x1f0e05187c28e83) (w 0x1efa3e2c0a30f89 0x28c3a647bf8146 0xa1605182848e9b 0x1a8266bc0a319ad)))) (q (q (q (w 0x28c57546a18146 0x226e051889a95d7 0x2da3b2c0a30ec9 0x28c12940b78146) (w 0x33260518cc884a7 0x178a051c0a3163d 0x13643654b1f8aca 0x372626d8aea9b8f)) (q (w 0x372e47d8535149d 0x3736299854911e1 0x15044774dcb9b96 0x1043a24dcf9466) (w 0x5f407281a3034a 0x1040d240e581ea 0x39c05181690346 0x1e4442980e50b1e))) (q (q (w 0x126c26184850f76 0x1e6433a85f10be6 0x1064008ad70ff6 0x2baa072c7410f85) (w 0x373a07acd5d05ce 0x272a0b4c6ef1b96 0x1b9c37289cd0a66 0x5f637386db13b2)) (q (w 0x1a820d1c0f31099 0x130c020827904fe 0x17c42f9849b0afe 0x21344008ad719ea) (w 0x1c390867507de 0xf240e685bf02fa 0x291c10989948083 0x1040c188b482fb))))) (q (q (q (q (w 0x1b12020c1cd0792 0x1e920d2c2af054a 0x276a10dc21b0e82 0x223213cc9dd16ae) (w 0x296400c800f002a 0x1a3c27986c084ff 0x130e3a2848485cf 0x163e2d485991725)) (q (w 0xfbc1f983b91135 0x136c21e84648ceb 0x13160eb84c48d43 0x2e4a390cc6318dd) (w 0x2d74551856509a6 0xe8c5708ac3096e 0x31c447c88df0c4e 0x1e660fa84008f23))) (q (q (w 0x65a446c6890d95 0x188a0d5c1950356 0x1bdc2d646238962 0x2aca45ac7170e3a) (w 0x36fc55148f99122 0x9cc017826c98df 0x36fe59889c8805f 0x3cc6e7c0eb1229)) (q (w 0xad415981969ba3 0x2f9e1038be69ba7 0x3756143828d0765 0x34aa6ebc0d101f5) (w 0x10542614d2b8702 0x376e2bf8d5e9bb3 0x116a63dc23318f5 0x19343164ddd809e)))) (q (q (q (w 0x3786109825e9bbf 0x19e431680570c55 0x11646b54de38cf6 0x37960e1814a9ad7) (w 0x8ec6f3c1230675 0x29bc37589d69bd3 0x37ae079814694df 0x18626f6c4130a2d)) (q (w 0x283430b4def841a 0x378c5b94a0d8c32 0xa3c33d86790c5a 0x32be65786f0851f) (w 0xa3e14786551375 0x19ec33c80d91375 0x26ee52c828f0cb2 0x18ac29c854b08b5))) (q (q (w 0x1b8453c865d1bc6 0xa3c33d84910cf2 0xa3e53789d71376 0x12461ba837f0f89) (w 0x2b0233ccadb07d9 0x2dba33dc1dd00e6 0x7741f849bb8832 0x29662bd870693af)) (q (w 0x117244bc8970de1 0xc6c1f94a6f80ae 0x29e607987488637 0x1d2e305874b08c9) (w 0x2b6e1f98b3d04bd 0x32f2029c05308b9 0x3cc59b4b3d8832 0x378e1b9831e96df))))))))) (q (q (q (q (q (q (q (q (w 0x182a6f8c11d0289 0x130a531c60f14c6 0x204421344c381c2 0xa640724df38e8a) (w 0x1e8620c87a08533 0x226a6fac74d10fd 0x226c1f94df78e82 0x844171825e9bf3)) (q (w 0x11b425085f48423 0x1cdc3e44dfb89c2 0x1f26175806900c2 0x2f3a6fec47b19ad) (w 0x1c1a6ffc7bf0472 0x77449a4e018aba 0x2ec62c38bb09c07 0x1f0a702c57d0be9))) (q (q (w 0x129a703c3c7077a 0x260437844a78b06 0x2e1620c8b849303 0x15fc6c14e0990e2) (w 0x38360ef8d609c17 0x2df2707c7551a55 0x8c41374e1195a6 0x17c09481469c27)) (q (w 0x385e2e98d1a9c2b 0x96c12f82bb047d 0x96c3b7825c9c33 0x6c60b781b08edf) (w 0x386e3398b2713dd 0x387610983810645 0x1d663ac83a51965 0x1b2a70fcda50d09)))) (q (q (q (w 0x95a710c6890cc2 0xde4384421d843a 0x23f43c888fe84af 0x7c1be470991c6) (w 0x1e463d48e1886fb 0x32b23d4c0a700b1 0x109270cc64d0d4a 0x215c3dd880d087a)) (q (w 0x1096250858d10a6 0x128648583a91385 0x16362c4857b1059 0x1efa406c37b0639) (w 0xcd2429c3bb078a 0xc41564857867e 0x1c3c2518684855b 0x17fc3528dde9c47))) (q (q (w 0x111403184689bbf 0x389e36686169c4b 0x185a714c6b316ad 0x377c5394e2b8c9a) (w 0x38aa716c2330476 0xa3c5474e2b8bfe 0xa4e1478292951f 0x2ed21ebc28f07ad)) (q (w 0xa3c5e84bb5851e 0xe76147839c97a3 0x2fc25f9c28f17e5 0xa3c6314bf1851e) (w 0x313e1478c4e98c7 0x31e25d0c28f1741 0xa3c5804c79851e 0x2cee1478b3a9603))))) (q (q (q (q (w 0x2d82654c28f1951 0xa3c65b4b61851e 0x311e1478c46996f 0x2b8a007c28f001d) (w 0xa3c6284ae3851e 0x331e1478cc698a3 0x6200ac28f0029 0xa3c5074019851e)) (q (w 0x91e1478246941f 0x2d3a176c28f05d9 0xa3c5ae4b4f851e 0xf3e14783ce96bb) (w 0x32723c7c28f0f1d 0xa3c5fb4c9d851e 0x20ce147883297ef 0x189a602c28f1809))) (q (q (w 0xa3c5ec4627851e 0x33961478ce497b3 0x263a4a8c28f12a1 0xa3c169498f851e) (w 0x1ce6147873885a7 0x1c826dbc28f1b6d 0xa3c5f34721851e 0xa3e1478c6e97cf)) (q (w 0x1f0a447c00f111d 0x162c3874c6f877e 0x38c64f88ae29c5f 0x38ce007801910d9) (w 0x216a71ac1ed1a35 0x54440485b8032 0x1ca271bc00f0032 0x79445c4e398d9a)))) (q (q (q (w 0x2a3a688cd1103d6 0x1a345474e3b873e 0x6400a888e9c7b 0x101417d8a8e911f) (w 0x4c4364e3f87fe 0x2bca720c017001a 0x390e1d189f10c4e 0x1fe600780190ff1)) (q (w 0xa4a722c945196d 0xc444e34e4787be 0xc4457687309c93 0x3cc4724aed8da2) (w 0x216a726c9a51c97 0x1f0a42dc00f002a 0xcc2727c37506fe 0xb5a728c209040a))) (q (q (w 0x3dc47142d787be 0x2c52729cbc111b2 0x166413f4b1587be 0xbc617880c284ff) (w 0x25472ac16f0525 0x6461ce81970322 0x239a72bc1ef1261 0x134c2f14e598e12)) (q (w 0x17aa72dccc31546 0xb345b04e5d8b32 0x13cc17387170d96 0x2bc02c4e5f8d1e) (w 0x31244724e618482 0xb4e0b682d29893 0x2222731cb610e31 0x222646c8103021e)))))) (q (q (q (q (q (w 0x24c257fc2db15fd 0x543fc4e658ba6 0x38ce00a8e328ff3 0x9e013837f0435) (w 0x273a10dc581124d 0x31fc57a4e579cae 0x4c41694af58746 0xb4e20d8dd88263)) (q (w 0x31fe07180f10e89 0x17f2098c0170261 0x2f3c2c64dd989de 0x39a641984009ccf) (w 0x32ac2c5838d18e9 0x32ae37489b698eb 0x39ae49180ed11f5 0x39b649380ed11fd))) (q (q (w 0x39be3748c5d136d 0x1bca738c6e914e9 0x8846064e738cba 0x39d6354862c981b) (w 0xdc61498b9906e1 0x2f6a6d9c1df1b65 0x39de4918e6b03a2 0x34a273cc07b1429)) (q (w 0x147c68c4d2980ee 0x2ef273ecd7b1cf7 0x2fcc19a4e7f9896 0x2c446404e818212) (w 0x203c3074b1198ee 0x203e56a8bbc8c1f 0x121256ac6ed13a1 0x1bb44e44c7798fe)))) (q (q (q (w 0x186401b81649903 0xbf469441658c36 0x21b4081890a9a53 0x3a1637289dc9d07) (w 0x399a743c6ed1349 0x107c0a44e67887a 0x147c1a28d18883f 0x1f440a44e7d9cfa)) (q (w 0x346e0fb8d1a8fa3 0x3a1a127c24f196d 0x1ac45ab4e7d9cfa 0x1a2c214861e9d13) (w 0x3a362b285ac9d17 0x318c1d286ad17a1 0x3a462ff8d769d1f 0x1be41498be71ce9))) (q (q (w 0x16744474be78d9a 0x1bb44ec4e938b22 0x19743378a269d2b 0x17d456c83f28cdf) (w 0x3a5e5858d2a95b3 0x1a1274cc2c70491 0xf745dd4df59bea 0x3a6e5e788529777)) (q (w 0x234a74eca790f01 0x13cc3654e9f8386 0x3a8e2a78b429d43 0x2dfc6cd4ea59cf6) (w 0x274a6cdc45f01e6 0x1bb46cd86e91d22 0xe0c6408e7d1cf6 0x25d473d854b1cfa))))) (q (q (q (q (w 0x512620cc411d4a 0x1ba45134d9b838a 0x2ebe5d7884a9d4b 0x2f6a753c54b1391) (w 0x2c0c6954ea98256 0x310662088429d57 0x3ab637486ed13a5 0x2e02757c171031d)) (q (w 0x199c3794eb18706 0x3ad61a78e729d67 0x3ab43768eb791ca 0x2f245ce4eb99cf6) (w 0x25d46208e7d1d72 0x318c71f4c419086 0x3aee62e89d29d73 0x3af60f98c630809))) (q (q (w 0x3aea6e3c67f1b8d 0x3ae275fc34b0dda 0x3afc6204eb983e6 0x100a620c6e91cf6) (w 0x3ae675c83d905de 0x3afe102820704d9 0x3aca017c02f0461 0x7cc75c42318696)) (q (w 0xc7c0138bea9d67 0x1674488402781e6 0xefc0724eb98b22 0x1a441494ec18772) (w 0x31be1dc8c6e9d87 0x3b1635983df1545 0x2b82763cbcb1a55 0x389c38a4ec98d2e)))) (q (q (q (w 0x2f6a713c6950852 0x2392765c58103a6 0x3b3e4e78ecd8a9e 0x3b46474839d048d) (w 0x2392753cea7139d 0x38ca769c9c90aa2 0x339476ac5910b3a 0x1bd466186b11c52)) (q (w 0x255c4e7827913a6 0x35ca76bc70313ba 0x310437286e90b5e 0x3b6e0928d9a9db3) (w 0x27744e78e651dad 0x9c2af80d69ccb 0x106c20c8445084a 0x2a5c69585130a42))) (q (q (w 0x1e043bf8b0315a6 0x71476d800717b6 0x3992013c0f3024a 0x3b3c76c80270dd2) (w 0x39ec3818e7d0496 0x274a013c6e51882 0x154a06bc8e51d6a 0x147c28580d7027e)) (q (w 0x9c37485e508be 0x3b4c73d40279cf6 0x178471940d7804e 0x10ec54944258bb2) (w 0x15cc54b8ed1088b 0x3b2c5ed877f1216 0x109449881251db6 0x7746b986a505ce))))))) (q (q (q (q (q (q (w 0x14864e9895713ba 0x27222afc39d0e31 0x3cc753866f0a42 0x310473d86e5004e) (w 0x9e37480d71cfa 0x163c34b85e1196d 0x1bd41ce87190e2e 0x163c71340d791be)) (q (w 0x330c2ec85e11726 0x9a06bc0d707be 0x16a472e40278dda 0x35ec1a589748a43) (w 0x84c20c8b0c8cdf 0x2c361d48c669527 0x2df25eac21317a9 0x17f2620c7db1632))) (q (q (w 0x2c4a6b9c4cd0992 0x203c2f64b138426 0x274c32789d09c4f 0x39962738c9a9cbb) (w 0x39f632a865f14c1 0x35c69f8a8f1cb5 0x237c377866511ea 0x2aec2cc86f518ce)) (q (w 0x239206bc8ed0752 0x19a437946658dd6 0x1cb469f8a8e98cf 0x3b3e1d48aba9cb7) (w 0xc7c47a8373190d 0x23e637a875511f2 0x15cc55d83f5051d 0x1bbc47c884b0a22)))) (q (q (q (w 0x23e64768c6711be 0x2cbc35dc6bb05d9 0x15444b18a311226 0x29aa769c34d0de6) (w 0x19547384ed9989a 0x3b761a68edb8de6 0x19fc2b98c571141 0x228620c8ae11576)) (q (w 0x32a454786b30e55 0xea448e89051dbf 0x266a770c6f5074e 0x39f2771c34d18ba) (w 0x1bcc7708ee31142 0x1afc59748a1869a 0x3b7437488a08d7f 0x2cbe33780f71da6))) (q (q (w 0x2aec2d685650d6d 0x1ade37a8ae11b52 0xe9c76eca8f17ed 0x15444b18a310d6e) (w 0xd3428586f30a9e 0x3b62769ced302f6 0xd3476989a31626 0x3b8628586b69db3)) (q (w 0x3b7a73ece7d0de5 0x39f4589899b129e 0x22840bd8ee1074e 0x1bd41a6854f0de6) (w 0x2b8435f86b69143 0x1ade1a6854f0de6 0x3b4c76c86e91141 0x1b945a1866f165e))))) (q (q (q (q (w 0x1cac2698cc28d7f 0x1afc4ba44d38dea 0x22862a88c2e8d7f 0x238c1a08c6711d9) (w 0x154a450c6bf1142 0xd046458af50bf2 0x2c4257ac8df11c6 0x184c3be4b118832)) (q (w 0x2c4453583351a9e 0xd3437986e51382 0x1df61d18c308c27 0x180c55b46138c26) (w 0x142c3098af4956f 0x3312309c45f0a3e 0x2bd61d18ae30bf2 0x117c28f8553189a))) (q (q (w 0x2c46471834111be 0x1df46268e311861 0x184c588834d029e 0x1afc337850b1142) (w 0x1ade28586b68c27 0xe9c1d189531db9 0x1c7c72c834d0d6e 0x184e35f87030c26)) (q (w 0x184c35bc161134d 0x133c0d046138d7e 0x133e0ed87d68343 0xb4a35fc1db1b45) (w 0x2e9c73a42d3880e 0x212c3aa88908efb 0x15cc2508aba8faf 0x27443eb8b7d0a22)))) (q (q (q (w 0x3cc37286ed13ba 0x159471947d78c26 0x228637a87191b52 0x22841b98d150941) (w 0x34fc5478cc309a6 0x1bb407989dd12ae 0x184c37287d71623 0x3ab23ebc66f1736)) (q (w 0x269405285530cb6 0x179409f851f0a16 0x1f5e3eb86130dda 0x1cac65486b31d59) (w 0xfd637a83f512ae 0x27442a58a931391 0x38ca589c0f3139e 0x273c547859109a6))) (q (q (w 0x2cbe6d48abb12ae 0x1bcc5bec6e91cb9 0x277469f8b2f07ea 0x184c3768b130c06) (w 0x2692589c7d70dca 0x2bd44d24b2f8682 0x2df25d3cb2f12ae 0x1bcc4e78ba70c06)) (q (w 0x1f5c33786ed165e 0x378c55d4b139626 0x2b4c58185110ae6 0x3b40df81450f02) (w 0x24b40928b0d120e 0x241e4cb86f518ca 0x2b0c2fc8c4f15e9 0x265c48389870682)))))) (q (q (q (q (q (w 0x1f5c58989a3129e 0x17e6309866f0dca 0x25d2309c65f0c3d 0x3b2465b45f98bf2) (w 0x19be66183df16c2 0x11e23ebc6a70c61 0x253e004804d0872 0x163c47b8bd90811)) (q (w 0xea406b8abb0c76 0x237c47f88f91ca6 0x1c0c28f88e11cb2 0x35e22f85f90c6a) (w 0x36bc47cc691151d 0x274437a821312e2 0x2c444ee895713a6 0x1b9406b80f30dda))) (q (q (w 0x179428f850b0aa6 0x294379834b069a 0x27424b8c5f90c6a 0x1bb458889710c76) (w 0x154c37280d71736 0xd342f2851f0a16 0x18d405286f30696 0x1bb459740d78bf2)) (q (w 0x17e431a86f301ae 0x18ee37b871881af 0x2aca06bc0d712e9 0x51a2a6c54d0c82) (w 0x1bb4753497197ea 0x268c48389869587 0xfd42e788a0920f 0x1bb44ee89cf1dae)))) (q (q (q (w 0x35c31a86f30dca 0x190456143f58bf2 0x1b941fa854d120e 0x1bcc37780a50696) (w 0x25d42fc863501ae 0xff434883d681af 0x23e457043f58e2e 0x1b222fccdaf0a9b)) (q (w 0x2bc14949078d4e 0x35e06b8e7a92eb 0x1a946d788f90d85 0x13b436548f997b2) (w 0x1bdc41984290e72 0x218c36686190c2e 0x2a8a39cc689190e 0x2c0c4484ac38d66))) (q (q (w 0xe9c5478ac295eb 0x198439c4ac39952 0x2c3619e8e428e73 0x39a2588c4f91c41) (w 0x544274b1387ae 0x395a427c019001e 0x32a25bec12b024a 0x20ca5d3c6c30d52)) (q (w 0x11343eb4c2f90c6 0x241e27689068faf 0x1bca618c68f0d95 0x147c68c855106a2) (w 0xa4a627c0d707c6 0x36435486a7092a 0x1a4436686f70df2 0x1a9c3a94c658d1e))))) (q (q (q (q (w 0xf741494c8b8d4a 0x2b846d78ec50d22 0x313e6278c809a2b 0x34fe32a86571459) (w 0xa9c3614c4f989e 0xbe462c4de38d22 0x388616386c298b3 0x3882718c6af0d81)) (q (w 0x313c7564e2185a2 0x11d415286ca989f 0x17fc6448a0d0c32 0x17fc64487610cbe) (w 0x255475684758cbe 0x18623b0c50b0d12 0x2122152ca0d054a 0x2a4c56a48498426))) (q (q (w 0x212632388489c87 0x2c9633f8c65164a 0x1bdc5838c8b01b1 0x2b8438b89270d9a) (w 0x390c07b8ad5164a 0x395e2b98aba964b 0x391a424c8491ce2 0x21244c64e4787ba)) (q (w 0x2b8473848498cfe 0x263659288499092 0x84c20c8d4d0c21 0x258430746118c8e) (w 0x207c3508e250e8a 0x106430888eb0ce6 0x3e400386470426 0x390c1b98ad501ce)))) (q (q (q (w 0x263432a88488c1f 0x18c2307c6e50c1e 0x10ec3a546118466 0x1ebc350c4d90cfe) (w 0xb2416786c90d86 0x36bc6f183630526 0x3a1a3a5c6550d4a 0x2aea307cc4f0c1e)) (q (w 0x7445d748498b42 0x3a8c5ce498d8a22 0x313c549860f01e6 0x1d2c55d4ad595aa) (w 0x27044878e931956 0x2d6437289b312a6 0x2b544da864708be 0x802307cc4f0c1e))) (q (q (w 0x1b3430b86190c46 0x2b5632f8689190e 0x39ec5cd87610c1d 0x1d863268c3a8c1f) (w 0x2c96518855111fd 0x2ebe34a85a90e29 0xeca61dc05f0291 0x83c18e43b386c6)) (q (w 0x300e0838c02989f 0x28522b6c56d02f1 0x17543c94d4d80ea 0x378e3308e8a8f27) (w 0x385a3ebc6570fad 0x177c5074e1783da 0x3ee00380fa941f 0x375a203c4070cf9)))))))) (q (q (q (q (q (q (q (w 0x2fcc1b8467d800e 0x375e1a48eb286e3 0x1d62632c65518c9 0x1964768475987b6) (w 0x9a630a82689c87 0x2bb230ac1e31a51 0x3fc09842098412 0x2bb61d48e8e8263)) (q (w 0x774123857317b5 0x1d4c0958a5f089a 0xcdc59289c50a96 0x28c432d898501ae) (w 0x4ac7658927075e 0x152c52f855111fe 0x2e32123c9dd1462 0x113420487d7129e))) (q (q (w 0x82c68a85e309da 0x19546bb8c930aa6 0x1c642b28da90dea 0x1eba226c6f51926) (w 0x2d8416782c916f2 0x36bc2a9820b089a 0xd1c32a86a51aee 0x196e28f850b089b)) (q (w 0x317432d854b1901 0x330c7148ce48cb7 0x91e32d8246929f 0x91c2ff8d771821) (w 0x196e1a38c5c848f 0x2c9628f850b0aa5 0x191c487874b1141 0x255c4e88b7f1dae)))) (q (q (q (w 0x1bb42f2845f0c42 0x3a4432d845f164a 0x183c5cd82471822 0x1d2e2128e44848f) (w 0x2d3a337c66f138d 0x91c75643dd87ba 0xb3414942478dca 0x13b46d686cb0d82)) (q (w 0x1be476148a18d9a 0x2de61ce87190e3a 0x23125cdc4350c3d 0x2744608c90f1daa) (w 0x35c4ea80269a2b 0xd3c47240278dda 0x9e013824681af 0x91e0ec806f0295))) (q (q (w 0x1c6a013c0271d29 0x303c30b4d298d9a 0x1b043548b60981f 0x8ac21a84f50c46) (w 0x19342ff87610c2e 0xf746d746238d12 0x5121eec6f51d8a 0x5c40da4e2983a2)) (q (w 0x1f5c5dc89069c8b 0x2400789078cae 0x396637287529773 0x1f5c483804d08f1) (w 0x13b45dc84391872 0xcdc4e28e591d5a 0x30a221cc6690a16 0x218c450447981da))))) (q (q (q (q (w 0x10e472c8c870d12 0x11e41d78337138a 0x1bb459c43378cd2 0x261219bc319066e) (w 0x183c63383370dca 0x76420f4337804e 0xcdc592441f80da 0x10e61a38eda866f)) (q (w 0x10e223ccc5d1d59 0x2bec19b860f0dca 0x10e628f8552866f 0x2c94633844d1d59) (w 0x2412226c50b0a3e 0x285a3ebc8df01da 0x2d3c30f85530d5a 0x369c1cd83290fae))) (q (q (w 0x1a246438c4d0cbe 0x147c22686f50a16 0xcde19b860f004e 0x11e2226c39b0521) (w 0x39ec3078337068e 0xb242b2872e866f 0x198472f86c30b5a 0x1ab46d3809f0d12)) (q (w 0x11e637a8c8716c2 0x17fc32786b1158d 0x1be415789829143 0xebc4e2871d12ba) (w 0x3124482c5a11652 0x9c06e83370c1e 0x241e19b854f0dda 0x24724aec1e70bf9)))) (q (q (q (w 0x3b42a586e90c46 0x23b2311c7d70a16 0x38c45c949838a96 0x27c2c8859d0bee) (w 0x2d8419486190d9a 0x1a2456a865f189a 0x1f5c311898308be 0xcdc013850b12da)) (q (w 0x313219bc9070c1e 0x183c4838337068e 0x183e07b890a866f 0x393219bc3371cf5) (w 0x35ea013c0270dda 0x35b419b8027069e 0x9e36f8e95066e 0xcde23784ab0869))) (q (q (w 0x13e45b086ad0d81 0x1a2437a8479190e 0x17fc508876088df 0x255c1ee893088f3) (w 0x2d84682829287bb 0x82c41589848c47 0x3c2084207840e 0x1c623ebc0150032)) (q (w 0x2bd43c0482b8d9a 0x260e0398a7c920f 0x27644e2c35118b9 0x36ec2a94a1187c6) (w 0x11d250bc68912aa 0x1a244aa8a170a86 0x15144e544758a8a 0x260c4e44a17804e)))))) (q (q (q (q (q (w 0x20ac3be4ac793a2 0x242c25085a716f2 0x6f40e989c312ae 0x269401389cb158e) (w 0x1df65088a170caa 0x1df44e58543139d 0x2a240a2477d804e 0x1df423a89ca9423)) (q (w 0x11d6013851f1312 0x2aea3bec5a71a61 0x11d44724a179586 0x10840a5447593b2) (w 0x2b1e03986490843 0x25e637a89791555 0x2e4a57dc3751135 0x11d2592c5950b46))) (q (q (w 0x4440cb44758dbe 0x2b40dc4bb98126 0xa1614283d09853 0xf462ca85a31221) (w 0x38ca61cc2c90525 0x1ac467285950b46 0x255c38182791986 0x350213cc9dd0dea)) (q (w 0x3b1413c84250b46 0x1c62212c9dd0dea 0x1b942124c6598ca 0x9c4e581251262) (w 0x15cc6728dae884b 0x9e437a85af0be2 0x24c213cc95713ba 0x90c7628a65088a)))) (q (q (q (w 0x21bc37289dd04f2 0x5143bf8789152e 0x197401389cb084a 0x27644e789c303ba) (w 0x1e245d9427988ea 0xf261e4884c884b 0x9e44ec85431395 0xd2c7394279804e)) (q (w 0x11d413c89d9088b 0x11d6155829284f3 0xdde1bb83850f85 0xe1637a85d3129d) (w 0x1bb447286df04f1 0xc8c14b83f284f3 0xe5c419429786fe 0x174e56185f8872f))) (q (q (w 0xf7c3588b2519c9 0x16e46618b5711b6 0x9c47788df0b5e 0x169c2af45f98dea) (w 0x253e5bc890a8abf 0x125400a80190815 0x1472205c431085a 0x3c3c78019081e)) (q (w 0x275a216c495002a 0x1cdc3c8478f9c0e 0x4a60948c3a8f23 0x132421b8009171d) (w 0x1a3c34486c9174a 0x97a54bc2f31cea 0x90c54b431b8636 0x151432a89511c86))))) (q (q (q (q (w 0x2a5e2d38b790d52 0x169c1d48c650ef9 0x2c960ec8d848efb 0xfcc1f783bd1135) (w 0x306e0958c1a971f 0xc6e40187b90635 0x31743be8a9706a1 0x2a5e2f08b568efb)) (q (w 0x178a61dc6ed1215 0x1df22f1c4870916 0x30ec5ce8655040e 0x3ac37280dd0a86) (w 0x272a61dce7b04f2 0x9c61d8c658dda 0x18aa633ce871877 0x996366863304ca))) (q (q (w 0x20ba0c8c1e30321 0x20be24d85f319da 0x23625a0cc671681 0x1b7c47d4ced903a) (w 0x37546724d0598ce 0x75c5c485730e32 0xedc46c88e70702 0x19546d7877d11f2)) (q (w 0x23cc2fc86f511be 0x341413c80dd0a86 0x238c01388ef1682 0x29c062427998ce) (w 0x1df60428e788bf3 0x1c7437c86911625 0x19e445146f98e32 0x23fc1a689f68cf3)))) (q (q (q (w 0x8be117833291f3 0x11e2589c6dd13d9 0x1be223cc6890c9a 0x133a37cc5a703ca) (w 0x1bc5164b418256 0x2a3c1474c6791a6 0x15362a6828f874e 0x242a682c00b098d)) (q (w 0xf826a0c9c30702 0x2a5a6b6c2870512 0x110c4e44a978d56 0xd6c44844439262) (w 0x34da1adc0eb03a6 0x2fd46834d378b4e 0x3ac6128d069af7 0x2dc42054c258702))) (q (q (w 0x328c64486a70a32 0x241174b718d12 0x2d843118b730a36 0x15245a1422f859e) (w 0xca428c861e9687 0x2314344865f190e 0x35dc4bb45198dea 0x146462649778416)) (q (w 0x255c3a584428a33 0x110e63886f51312 0x1b5421d822f0f5d 0x35dc6d783dd0e76) (w 0x274c4e480730caa 0x1bb422189771312 0x24ac63885450a32 0x334c0ff422f9686))))))) (q (q (q (q (q (q (w 0xfd45a786910d7a 0xcd43688cbb0e2e 0x20cc28d83fd1aaa 0x2b8c2268cc5014a) (w 0xd044f8854904d2 0x5841a08c4d0746 0xf762e28c9282c3 0x384a1fac3db1a79)) (q (w 0x110e22d8ddd0012 0x65202cc0a900b1 0x1b346c040a98542 0x27c6268ae912aa) (w 0x103a150c65f0d12 0x173c744440f892a 0x12563478850889b 0x146627084db0909))) (q (q (w 0xdda28dc3a90df1 0xeb431186750572 0x136c2b985790fd2 0x75c2f985f10936) (w 0xdde1bb8674875b 0x15e627085850be9 0xefc2c2c2dd07e1 0x1fa41bbc3770c47)) (q (w 0xeb42db85b10af2 0x29fc4c2892703ae 0xf1e1e38584875b 0xae06482b10055) (w 0x1b341d383a31419 0xac6344809f15d2 0x254a2c2c2f90525 0x1d40ac45b193e2)))) (q (q (q (w 0x19d60338ccc8b6f 0x1bc235ec0671765 0x12ac30b46f9969a 0x1bac4d244af895e) (w 0x23dc31e88ec8e2f 0x140e28187508e97 0x2b1a3a8c02508d1 0x854014495583a2)) (q (w 0x8562a68bf68053 0xbae175874d0f8d 0xeb23e3c22f1345 0x1e1c3c4880110de) (w 0x1cc0ee812b0292 0x2d0c3e38a3113ba 0x1c3728b9d045e 0x39ec2a4827904d2))) (q (q (w 0x77c45c422f9d5a 0x152413c426983ae 0x3ab473d822f02c2 0x16aa0b0ce7b0a86) (w 0x63425685f70ad2 0x32b2117c0cd032e 0x3cc0a243ad8d4e 0x1f1e11a8dfe8ad3)) (q (w 0x17ca046c4a90119 0x2dd431544a983be 0x66c23548b98c5a 0x22743c48ba90292) (w 0x4843a2419b913e 0x2cda506c4850236 0xe9c5fd4ae39616 0x26bc01389b09617))))) (q (q (q (q (w 0x2d3674e814a9687 0x1cc61082bb04bd 0x21c4305425f8426 0x2dd620c860a969f) (w 0x21425fbc0f31525 0x22025fdc861004e 0x1172440c86d0dd6 0x21b2643c4c9002a)) (q (w 0x28145424cad8dce 0x333636d860c998b 0x1cc6524cd3998a 0x52c01085169a7b) (w 0x2b4c437878901e2 0x165c281402190ce 0x1ac422a862a8a07 0x2abe1c68aae9aab))) (q (q (w 0x7e0a4801f0289 0x774171838715b5 0x337c6c587be95b7 0x369e2e58cc29b03) (w 0x36ee2ff864f0c55 0x377a1d3c3a707ad 0x313a6eece1900ae 0x19645f34c4f8716)) (q (w 0x37fe1708d5c97cf 0x272a709c6e110d9 0x102718c9cd004e 0x193c30d4e438702) (w 0x39762c38b889cb3 0xffa72fc6cd1aed 0x2b42734c1f918c6 0xe0c18f4ad19cbe)))) (q (q (q (w 0x39c63358b1c9cbf 0x223a739c0031329 0x22f273cc5db0baa 0xe8408b48bd8cbe) (w 0x39f61848ebe822f 0x5c00680131959 0x1bac4bb4cad930a 0x4c006801710da)) (q (w 0x1bac4364cad995a 0x32b6656897c9d13 0x384a745c6890ec1 0x4e009800d002e) (w 0x2d5a747c1cd1301 0xf044264e938b96 0x134426a8d789d3b 0x4c65644d58372))) (q (q (w 0x35e60738510995b 0x1b3c355845d0a59 0x1172751c72d0e5e 0xe8c2d844c98992) (w 0x16f42f645b192a6 0x3afe41d8e069d67 0x3b0e4a9833f0b61 0x116a6d1c1d91b45)) (q (w 0x3c43a04d739ae6 0x1cc6f54ec981c6 0x3b2e0e385689bd7 0x2cda768c0950319) (w 0xaac6394ed38a4a 0xed2639cdd30c3a 0xed61b1828707b2 0xfc2267c123099d)))))) (q (q (q (q (q (w 0x1c3a76ac89b18de 0x30ca76bc7fd153a 0x160c2fa4c3383be 0x11541d64ed989c2) (w 0x3b6e1c18b64875b 0x30ca3efc3830fbd 0x1f5260fc4e7183e 0x1cc3bc47d58a66)) (q (w 0x18402181488ef3 0x3b7e039819a9dbb 0x5fe039817f1841 0x3b862d28597001d) (w 0x1f1a53ec1d314f9 0x25a41bb4ee386f6 0x17c426084e886ef 0x78409844e98bea))) (q (q (w 0x25a624c84268263 0x21ba72cc5ff1cb1 0x12942034e0f9c1e 0x145c23d805f00e6) (w 0x2c6433a814b030a 0x101e07687870f2a 0x12962ff86251b75 0x275a312c1c91ac1)) (q (w 0x1d943df885305ba 0x1e2454e890319be 0x24bc43788671006 0x26a42d785df0846) (w 0x26e62bf81dd1372 0x1fa4575889b1191 0x17d467a84e109b6 0x20044378d8b19be)))) (q (q (q (w 0x1e043c38789153a 0x387c38348c98afe 0x138426d882d0f42 0x2a7456988830afe) (w 0x337c42983f09107 0x220c2fa886f1006 0x15fc54e8d8b1136 0x17d467a85189107)) (q (w 0x1d043a2888310ce 0x33e413e8bad0242 0x15fc0ee88c90eca 0x17d45f08b6a8a33) (w 0x3a82441c57f09ae 0x12b444748c98d26 0x17ca5b5c5650996 0x1bac4db4be19a7a))) (q (q (w 0x1c5e38b89b69a7b 0x26c42a482791955 0x184a655c9bf0a66 0x1cc65f46138962) (w 0x1bcc2a083509ac3 0x3a86125865f1c3f 0x10d402d800911a1 0x17fc20984b1197e)) (q (w 0x1504606861f11c6 0xa9c75089870cce 0x5ec29e89af0766 0x2d0c570871f156a) (w 0x223a468c9bf1956 0x330c26985d50c26 0x2ad46558b4311a2 0x254c14789bf0e3e))))) (q (q (w 0x2d5a269c9bf15c2 0x166444785db0d6a 0x134c4848baf073a 0x1c7c4a98ab515c2) (w 0x26fc6558b430dea 0x184e16a829289a7 0x1ad66618b5706c6 0x313470f82670d95)) (q (w 0x1ad45b58ca90cbe 0x254c57084d30556 0x2ad44df8cab1686 0x3752468cab70e3e) (w 0x39e42d488d1051e 0x2b8426982ab0d6a 0x1c7c4a98ab7156a 0x134e4df8cab1686))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,8228216236355917185054),(3,67),(7,119860593524869),(9,1335417),(10,119860593524871),(12,119860593524883),(13,959366236432547868),(15,1261025489527685125),(16,13023815693936053395461),(19,16979255381),(20,1072086601907026440054445768709),(21,515044718533180521813973803150),(23,4706083584322330994628697534021797),(32,4685909879624235917343),(41,1035941177416278159),(44,59848285179029953738506375),(60,108312969494662),(65,21542936680),(68,9150490359409638965264),(70,9887945740058032709636),(79,139105000005852),(81,15089819494550180372486),(82,136904768495797),(84,36558191927280464109599749622318907532),(88,131401304367238),(91,207993875794555023565875363844),(94,126458199482454),(107,1121498023382663192),(108,9187550532977523703905),(114,262463237744553761983627837444),(122,144294679032498808326202026140991415001134),(125,15717068780756244143063044),(139,524944914301482137382556942468),(148,10330568516987066195975),(151,2398355975300804935697),(152,8191345248066774179987),(174,2150128559605231334346751075393563),(176,1139527817136242775),(177,13023964332519596982357),(178,70126147164364328548991125),(180,136894969708568),(187,4503234731298638596562915014361230),(190,8412679160296561352741),(191,250085952787394322802864758806),(193,1950094376940568608),(197,7637744768021773295756),(200,626464157218677831915835392145),(205,62644372528673860516952405679890702344),(207,86440004095051986280595478),(208,591805464999363113124680237190),(209,25692072022796618007052313),(210,1071984268623061157),(213,67405731857672160349945996),(216,57430876234641815261855886),(229,711654512695975969),(256,954875284611965093),(257,1026940575633997924),(259,127558852305022),(260,9408839381174900383916),(264,89464348029149190027550728),(266,1148557006153908386),(267,1387164214124249093),(268,10773132750418941878276),(269,9371648620262064889941),(270,49187358565167906820731697376048496644),(278,810742502202318980),(279,41874982203579477561631076364007342216),(280,136904567169193),(286,1148554809681100897),(287,10847144912193109417990),(291,10330505479785952739345),(292,126455515504774),(294,257506036793998641153001570312),(295,1148539962314211487),(296,15680200859556904206344),(297,207993875794555024665588318212),(299,1711436585125814331),(303,732891939054826197901163962393),(306,9261337508720391168169),(308,702640713217089569),(315,9408974512256620175567),(316,1139537711398584407),(317,10330424401798990340103),(318,10330559509787811454981),(319,76472823227379098217324640),(321,15053002578593220976646),(322,311992928758686608703401328670),(325,13422616648),(327,1148557006153949346),(328,8412562077158187901096),(329,102266259734690),(331,96725429056282854917668884),(332,517249969057446105599272303691146228449284),(335,1878069770264682541),(336,1139547610292125864),(338,71335183677961894102442152),(340,4464580475937112850464),(342,98967322140813),(344,9335097462319429984424),(351,99135754568056224505602065),(352,1148548762098712766),(361,262470492295739760873408970758),(363,9408839372927153725590),(371,1139541563179376841),(373,32038674262801896899411984),(374,1148548759816642722),(376,52896740328292604724740232),(391,66498484090639526938181777),(395,102266662445202),(397,8782540869556344792471200375939080),(400,31435797966661148203360264),(402,18740379517029239962648584),(405,139650056773684),(411,954878033323925636),(412,136904835661896),(429,30528955852333008499712022),(430,29319919473846178935898120),(432,1950092727538901018),(434,544759509646406076895413289100),(438,124258908332187),(440,77075699505508196780597405),(443,435579043268545366038795617218795504050182),(446,10920940888539839766533),(450,77078356093389130666623135),(455,871608923411475773052359835680),(456,4464580457792821968916),(459,1139516821281841314),(462,1139514621251829917),(467,9334921801041160978591),(470,1044962122512654543),(473,7084410015749225414812),(474,9408974489714014150812),(483,11806488200064071442464),(484,38385793119739175386734612),(485,1441187618040832017),(487,77077212206081183176712349),(488,9335169515514951745656),(490,1134960438653132854),(491,869299742987010207),(494,1148555359436939483),(498,126456722620471),(501,11400380605617169367072),(506,140201625657503),(515,8701401335782853755795872046882841),(516,1148545462221480112),(517,1031444175731146949),(518,896305396087570564),(519,65894242622850078675615876),(520,124804368744580),(523,13134644787616005333065),(526,140204511314095),(527,19647332181198187853430801),(528,4464580457792821952520),(529,12987070831177568526368),(530,15975119076206586167301),(531,11953940565911115702276),(534,564567156877952006079993413780),(537,1026937276964864197),(538,954875284611965060),(539,1026932878649892996),(540,1008922878186553431),(545,315819923841456511127666037213365735334054),(546,136904701386921),(548,1040449725315408017),(549,12027736550504854511622),(550,1148557008704381135),(551,8781695141207319584934),(552,15436791894),(557,963883583378350214),(558,1035941177416278150),(567,631425893153955256571476222114),(568,229254349103124),(570,851282595832701090),(572,9335092958717722132648),(573,1531274456545304595),(576,4612122919273993863188),(577,1148557007630229663),(578,15053020595190753755202),(580,923326993851793540),(582,932334193106534532),(584,15089914069593136472110),(585,986377388634980484),(586,9335119974269716119636),(589,1585320401457225760),(592,1139514613868970012),(594,9187550532977523728510),(595,12987070831176427241489),(596,12986944728737795022865),(599,1044961022799651021),(609,17614096554156082120614521895129235460),(610,12987070831177568362525),(611,1067478469435760772),(612,1035942826683719814),(615,84628386289094863456772113),(617,77078208510404596280860724),(618,631416523351564853400065794198),(619,1711436583582441549),(628,871611341004838065631303827472),(641,1148538315798208669),(646,999917329072046230),(650,1391662868097171476),(652,20771337609743357579739415999789916185),(653,9335011874131408052381),(656,9335047910077265846336),(658,2793753),(675,65976335400984),(678,1148557006153965730),(687,9335178518313542369437),(689,1878052727834763290),(692,10330559516384881221654),(693,4612172442925433061408),(694,1004404982089474194),(700,12986944719391476154397),(706,837766849014022289),(710,119688268305299409180672066),(711,9335047910074916995096),(728,1139516820946182196),(731,55616491349509745386070151),(736,257520848017045989606123896840),(745,1148557008704118946),(747,1139531116677685405),(753,1008928926440464542),(755,154487558414404),(757,981897982156210240),(764,62870046294216368882516103),(768,15436906723),(770,436900846605934617),(774,16644038776),(775,702608274738290709),(776,1071984270166769703),(777,1076465326785659042),(778,6383334645262242160775),(785,11806208971389616332832),(786,11806208975237504294929),(787,9408978994413287415970),(788,19647073881740212246355976),(791,139653412601911),(797,139102986657980),(813,136904701288601),(818,10201391128),(823,631425893043243255935704408226),(824,9150634525732254580777),(826,10330361346456203501573),(827,1130504673687797908),(828,30527775301255134706008105),(829,2109610781212689651809977171755033),(830,15717068780757343856017412),(832,14020088501504192389180),(834,1639370194458083372),(835,995412079304810661),(844,8449626711987856973988),(845,1531277205324800068),(846,1135037413527748780),(848,71636566447463096423882820),(849,1148524020469325969),(859,1139547607807819828),(860,8818611126460476784800),(861,1148546011037573282),(862,10330415394599735599109),(863,10330613552982870097937),(892,23690420328),(896,208919893876828),(900,7121127828872801714200),(907,15436513332),(912,68009198625294443101831325),(921,1751936540138848260),(922,16912474236),(923,1769950938648330244),(924,9335083936125573103778),(925,3579060201952221798408),(926,8227810860160369786912),(927,7932915172505215828022),(928,1823994134176776196),(929,9298163434072474353694),(930,1842008532686258180),(931,229254349103172),(932,229252201357332),(933,8486403077402872586264),(934,1751958533056086060),(935,1071986469257322701),(936,99135754459968181027012613),(937,1144034165945630846),(938,3547445),(939,4612100385331395133472),(940,9408839382822892593309),(941,3219725),(943,31435465893739874790965256),(944,129757876101284),(945,8117535783463230546077),(946,983009019136208714960300400665),(947,17047535671),(948,8523364128893101547655),(949,3547409),(950,19647332235236435579551764),(951,6004316231099598000573751083728900),(952,1711436584656183373),(953,14228070484),(954,4685968444011913281567),(955,3350805),(956,732891939128613175295111102489),(957,1148545463832150192),(958,9150346253019401756792),(961,3449113),(963,3514649),(964,3547417),(967,8194885799887723414043628885344281),(968,402911604467305548626650698080924291088388),(969,1148538315932745878),(970,3514653),(971,3547421),(972,7121298999746992775313),(975,3514655),(976,12544348975607361216585),(979,3350821),(980,59847953106111429574983815),(981,13909313446075121041416),(983,1148545463832068262),(985,3449129),(986,3481897),(987,1261083214357930004),(988,3547433),(989,14352044320389790793794),(990,14499618272979467206722),(991,1783483730447679532),(992,14794766178158820032578),(993,1819512527466643500),(994,1842030525603495980),(995,2150098843603716459575852614696964),(996,12130544221903226470881691335905116169),(997,9335169515514481582200),(998,10330505466592283009044),(999,940931148534558564588571697184),(1000,257515709381282286892631638024),(1001,1139538264174731440),(1002,1144051208844984375),(1003,124809201172684),(1006,37782916774054981492047897),(1007,4611978786491584512032),(1009,3449143),(1011,3547447),(1012,14942340130748496445506),(1013,1860038329325281306),(1014,563003284097843229),(1015,139101979811997),(1016,869299194304913553),(1017,136354877866039),(1018,32946918275626545650696196),(1019,9408879931166014644374),(1020,981897982156013608),(1025,3547457),(1026,1117012568382709880),(1027,1062977069368320145),(1028,8228216247351033626654),(1029,3252549),(1030,1387177408666705956),(1031,1589826199973699657),(1033,1441255788969967648),(1034,139653412798519),(1035,1878054376631935001),(1036,869298094524858513),(1038,11806353092076257116189),(1040,29319587432472643843104788),(1041,3481929),(1042,1139538264443338916),(1044,269902968788186869195566759980),(1045,139103456428220),(1046,14610298737421724516418),(1047,65803925514002631188525785215066701853),(1048,3318097),(1049,106115355779234),(1050,8228216240753963761694),(1052,106114750791696),(1053,122408425186410819356295234),(1054,846777897163571333),(1056,869299193499615293),(1057,16912449623),(1058,16913186940),(1060,1148557008301424797),(1062,2398355985748044546068),(1063,981897982156275784),(1064,981901280825409620),(1065,14610298723676822274079),(1066,1004420922859765790),(1067,7121289988698641997972),(1068,864771401797632064),(1069,1135026966690889852),(1070,2555846082063747991168796903096350),(1071,1143994578694602878),(1072,981902380337037398),(1073,139103590383803),(1077,15827743314989084311569),(1078,80273342496822),(1080,3416421),(1081,1265545583842869270),(1082,15680187366352221544489),(1085,99139259467444627830022169),(1088,126453636186244),(1089,14020088499304699371552),(1090,126458870366263),(1092,6678405983748827086872),(1093,176477790969924),(1094,1139538264443191472),(1095,981897982156111924),(1096,1387164214124421140),(1097,990910129817288852),(1099,28253823080),(1100,126457259556919),(1101,14905446628855839596585),(1104,1148554809681158351),(1105,1387164214594281513),(1106,1017933926738911410),(1107,7895918079571503816727),(1109,1878069770868924493),(1112,1148549310041358391),(1113,68915560935102388437680265),(1114,76473265962750964663812252),(1116,8781695141208057561256),(1118,75264081897717705106325636),(1122,140204712960220),(1124,1044947826982125741),(1134,1031423831812808851),(1140,127006881996969),(1141,1878056573977665577),(1148,9372067487464949284888),(1153,11806479192865621934111),(1154,76472970819332340091953300),(1155,1265567024185417748),(1159,140204712927439),(1160,1117012568181407864),(1167,24483625863555102978187268),(1168,7674633752569565028492),(1172,99135643833552435346219033),(1173,140204712829133),(1178,11806479192865823432736),(1186,140204511191199),(1190,3579051200253008257049),(1191,9335043388883438321692),(1192,76473265994280557752893597),(1194,36572699560733811843211284),(1196,1035953266741813289),(1197,126458199195703),(1198,8302034753246813479069),(1199,1878060425221546020),(1200,123314344747336099095494722),(1202,16711688361),(1203,7674638256168252850309),(1204,11953940565911451246596),(1206,1139536614907093149),(1207,1071984270032773325),(1208,1391626030229389320),(1209,9408902454662783434928),(1210,6862963503626974257287),(1211,140204443983974),(1212,140204712886445),(1213,15301861476),(1215,12885893184),(1216,4464580475937247166496),(1217,30528070408617470642561044),(1222,27808430090378922017587208),(1223,77075699519013497903227025),(1230,99135643779503741924089881),(1237,1148547662855143593),(1244,347125070850903498244362085398998908477465),(1245,107598235323379624643567657),(1250,9187518985786476527768),(1251,9408979010356273168542),(1259,11806353092076257017881),(1263,17047535742),(1264,9371972920119111884869),(1272,103366442524835),(1277,119688342092277903713206338),(1278,3579091735397427044381),(1279,1026930674324283446),(1281,900806791725064255),(1282,2080889),(1283,77077323003645814291841183),(1284,11806208974138261053457),(1285,2398346974700163596320),(1286,2150158270771006118226982751887364),(1287,9408979006507244077215),(1288,1589788262325731348),(1290,1116972980930379896),(1291,9408979015305954599074),(1292,7047444454062500708488),(1293,711647912471830561),(1294,12986944721041146249247),(1301,17047683192),(1310,711652310518341665),(1318,1265580220472336404),(1324,1711436585126027349),(1329,881501563393400291938766487556),(1330,9408884439712303276198),(1335,1035941177416278183),(1340,1878047777884643353),(1342,250093206342312005629640867848),(1344,309521583554013555853260726297),(1348,2892057),(1349,29319919527889374464344072),(1350,828761848849604741),(1351,1148524020670759074),(1352,10921215611965601529864),(1353,3726625148993387438100),(1354,1387155418501259289),(1355,140204712779935),(1356,3383607),(1357,1121514517600829504),(1358,3416445),(1359,37782916796576829731733536),(1360,7564052382712138514580),(1361,140204713033918),(1362,117660629598263),(1363,140203706269907),(1364,74959046136860937992806449),(1365,140204713017564),(1366,11437274089914821238809),(1367,1387177408263856153),(1368,126456656355462),(1369,833231906056503320),(1372,1067469668241670228),(1373,140204712886460),(1374,9150310206077084893214),(1375,27807507699133690547486740),(1376,257511175503540295367743766536),(1377,9408979015304142626978),(1378,1148548761762881695),(1379,4464440851152645595156),(1380,833250051756556328),(1381,139653278392420),(1382,169882935853116),(1383,1148555358832697503),(1384,140204444541118),(1385,3416405),(1386,9335174023512558469308),(1387,3514721),(1388,29319845686888028388589600),(1389,2535558721303479567159450793091080),(1390,67102393472023290916814995),(1391,3449173),(1392,140204713017532),(1393,1391667815899537428),(1394,19647332212727234408218646),(1395,67101249760377172994998414),(1396,139103590645948),(1397,262470492037476332793191841836),(1398,631419546145666184945985667229),(1399,846777897163399315),(1400,959370087072440467),(1401,869299194305118377),(1402,1878056573507805204),(1403,139104998891581),(1404,1753209),(1405,122105418783588687511167017),(1406,2150190453584585897409895756611588),(1407,1441256895997812768),(1408,105015844151461),(1409,3416373),(1410,139102986543292),(1411,139101979771037),(1412,187470759501844),(1413,139102986444973),(1414,1148557006153883817),(1415,84120693293128),(1416,1139536614907257008),(1417,126456723087424),(1418,9408965504507206557855),(1419,14362288214),(1420,3514709),(1421,136904768397481),(1422,8560158546095726952584),(1423,8265145769249180598430),(1424,1139541563179573456),(1425,1139534415481462938),(1426,10330505479785952755729),(1427,1711436585125814325),(1428,1139548159779184797),(1429,1071984266475577509),(1430,7416460413525734768776),(1431,1121502422502916148),(1432,139651399090231),(1433,563000534983155732),(1434,563003283292266521),(1435,1531279404348022804),(1436,1121498015665127448),(1437,7121289990347775271057),(1438,250091696365773224897927086088),(1439,1017933926403367090),(1440,84628386433217748785111057),(1441,1139528367697461300),(1442,14362542104),(1443,11806479192864883712025),(1444,1878069770600489028),(1445,3449161),(1446,25691887514808089223266312),(1447,1878060425221546052),(1448,257520848090832965900962103304),(1449,702614874425565238),(1450,12581147876616525348872),(1451,140204713033950),(1452,8412616116498780954676),(1453,68725181423645),(1454,1148539963723579554),(1455,12986944728737324933137),(1456,1139514621721690274),(1457,117659824218164),(1458,229256563753020),(1459,194072191664188),(1460,4612122918174146920480),(1462,968373436358566035),(1463,12544240880419003080729),(1464,9335174024613211054177),(1465,95668787273862),(1466,13134568226422340100169),(1467,89464348029142593159110694),(1468,1139531663682060445),(1469,1139534965237235890),(1470,7121168344774290382871),(1471,1026930671908069430),(1472,4612140932572992053308),(1473,563000536661000252),(1474,13134536690777708732457),(1475,13422813256),(1476,29319919527907518889558048),(1477,14362771508),(1478,101716705206406),(1479,1000352270494106844473351020576),(1480,8412616123095850721344),(1481,981897982155882520),(1482,4612122919274463854624),(1483,130857454665901),(1484,1148555905367113890),(1485,584377824689800799288105926788),(1486,15033172055),(1487,139652204494903),(1488,9298230997419579539660),(1489,14362673192),(1490,1022438075987951764),(1491,626468995062089370050976153762),(1492,3514697),(1493,562996686692261908),(1494,10330505466592283009046),(1496,12987070831177568067609),(1497,10330415389651463372805),(1498,7121271971551219277981),(1499,1261090910939324424),(1500,66498779238544706290983045),(1501,77077212197062438848536726),(1502,1531279404817883209),(1503,12080635956),(1504,810733700538114069),(1505,563009333223923780),(1506,574473397570256365454703108116),(1507,4612100396326712680473),(1508,4612122914324849532953),(1509,169880721203220),(1510,130857454641328),(1511,1787965337157812228),(1512,9298230997419579277484),(1513,563000535318700052),(1514,3726656680787848798228),(1515,864776896871931929),(1516,1148544911525945506),(1517,3394583733124747935764),(1518,154487558414356),(1519,208923115102300),(1520,240188780329932554224498057238),(1521,99135754586077220420763656),(1522,1531305793096949828),(1523,9335183031808640229538),(1524,66497856896837421320347788),(1525,1387155418031357977),(1526,1044961021591658672),(1527,257520848017045989605989679112),(1528,869298644079460514),(1529,851279847053607069),(1530,2531609),(1531,3726625148993387438105),(1532,229253879201812),(1533,9335034403677772824780),(1534,1878069769794920477),(1535,71334187369106840803901585),(1536,71333560125763489279221905),(1537,66497856775238581711151237),(1538,9408708773487171616928),(1539,1265564827779727392),(1540,29319845686869884097691656),(1541,62870636653085369849487496),(1542,9335097462319832473769),(1543,102767402575407293557022740),(1544,1148557008570163254),(1545,136353804124215),(1546,139652338729015),(1547,176480005619772),(1548,1148555359436914878),(1549,86867257270295),(1550,14362337334),(1551,240188175608732311526922518545),(1552,89464237222577360865640456),(1553,62870636653085369849487502),(1554,3578961113414436593686),(1555,7674624745369370738828),(1556,67103020796430335752716433),(1557,1044961022799421613),(1558,89464237222577360865640473),(1559,9335083931727190958242),(1560,1139538263033880752),(1561,11806353092076122742801),(1562,3481957),(1563,117661971939383),(1564,860289795288826018),(1565,76473081297118850762317849),(1566,1121514514916573208),(1567,17047404670),(1568,1391665616876118045),(1569,89464347903039054343880729),(1570,123159664394295),(1571,58337681387915715420618897),(1572,702645110458204181),(1573,1535784654316535844),(1574,16711983288),(1575,1387177408263987241),(1576,77076142290422957662797969),(1577,55616491367525793297211525),(1578,1139511872942645421),(1579,1607840598483181641),(1580,7674633752569565028488),(1581,227806659411078104409348145160),(1582,16711999672),(1583,66497856833787026402869393),(1584,900799093062967305),(1585,869298643609600157),(1586,14227791956),(1587,9150485859658302169097),(1588,16644751480),(1589,140204712902863),(1590,139654620708919),(1591,14905446628856175190060),(1592,140204712566957),(1593,567044850418962585529831628948),(1594,563009332753899549),(1595,2150158272886700134584116373004294),(1596,7121289990347775279263),(1597,1071983720074371111),(1598,102762421323924269040902169),(1599,15089819494548301324294),(1600,13422485576),(1601,846777897163235461),(1602,1035937873579024425),(1603,8486484173537817460935),(1604,1121526065091354820),(1605,1076487319165960318),(1606,140203706310846),(1607,415998331756530938785947517062),(1608,1022420481855627428),(1609,140204511650014),(1610,1022418282630906004),(1611,1148555356685082799),(1612,1071982620496699568),(1613,99135754491495030840434705),(1614,9408978994412817653922),(1615,8449437547608159715461),(1616,8301827554674377588872),(1617,1121527164602982497),(1618,1589788262325731336),(1619,1265562078530797588),(1620,1139516821281816738),(1621,1121513417284223028),(1622,163),(1623,4464580475937247068192),(1624,1134992872366907446),(1625,1148539963522252962),(1626,1130533264211607716),(1627,9408839372378203242655),(1628,9298185943824139460677),(1629,125355601207437),(1630,27808430103891370167140360),(1631,3579051193653321211912),(1632,136904701681848),(1633,140204712902846),(1634,17047683198),(1635,869296994543485073),(1636,14647012062339038109700),(1637,10404368998033204142103),(1638,2031743),(1639,12986944727639021322271),(1640,37480722203628425615786021),(1641,2081016),(1642,5030552625516973389041000359534712),(1643,212945636025492529259076435972),(1644,869299194305118383),(1645,8449437547608159789189),(1646,12544240884268099248148),(1647,114859759342597481028755488),(1648,1531276106215890964),(1649,1126026915805282482),(1650,9335178522162974015650),(1651,27808430103891370167156756),(1652,3579051193653321211926),(1653,1531277205727518788),(1654,792328778857855429783100817432),(1655,12987079838376621940768),(1656,1148557007630352543),(1657,869299739899117598),(1658,12986944727088862855199),(1659,12986944728737324982289),(1660,10330559504839942021139),(1661,3579091739247865233428),(1662,77078171589914098054824056),(1663,12986944727638283100185),(1664,27808430045344575414018068),(1665,1531292599292960835),(1666,1067478469435760787),(1667,10330613566177009647636),(1668,1148557007630377119),(1669,140203236507838),(1670,10330424396851120906248),(1671,12544222866020157857817),(1672,725166955476254736),(1673,4612122919272651685917),(1674,1148557008300703798),(1675,140202632265903),(1676,2031830),(1677,1013431976714281105),(1678,9408884439714182586569),(1679,1745049),(1680,8449455562006065258644),(1681,140202833731774),(1682,9408852905719624155286),(1683,9408708775685859311775),(1684,1139540463332327612),(1685,1387155418836803613),(1686,257520848017014461657402974216),(1687,37782067953580825005703188),(1688,1139540462862344349),(1689,869283249439293456),(1690,1396146124343336982),(1691,1139548158973976733),(1692,869283249304879120),(1693,12987070831176964505632),(1694,126455917240372),(1695,128108607766600),(1696,864776894456184885),(1697,38386973855492673059938324),(1698,8412530502474114867225),(1699,140204712517791),(1700,9150553421901131186296),(1701,140204712624301),(1702,74959046177398833338679416),(1703,9187325324955051303060),(1704,13422764104),(1705,1148544913740849353),(1706,9408884439714182652111),(1707,11843246591219194896409),(1708,237502900961340),(1709,1071984268421734569),(1710,262470492148165809933201719312),(1711,12986944728738600329247),(1712,29319587400947447055491097),(1713,140202632241307),(1714,8302034753246813757597),(1715,16912449657),(1716,11806353092075787255839),(1717,8523395679382683246727),(1718,105565935476894),(1719,13134550210373489336356),(1720,140204712960188),(1721,68010194884595608055971974),(1722,1013431975707672733),(1723,140204444541154),(1724,1531274456545533971),(1725,11400524722452163641364),(1726,208915598762076),(1727,1139542110049312935),(1728,8032775134194596109512938606673952),(1729,1878056576125411401),(1730,10330505461644010897425),(1731,8191075032088661450767),(1732,14314894102872073764880),(1733,1711436584052072507),(1734,8191322758109539254407),(1735,1387177408263856148),(1736,12986944728738600050713),(1737,1148544913942175945),(1738,968373436022988947),(1739,1148547662922703056),(1740,1071986467646464175),(1741,10330469432297236119572),(1742,9408852908469007302810),(1743,62871706577752443885592712),(1744,7563957791726800871560),(1745,10330469437794794242065),(1746,1711436584052072493),(1747,1148557008301646014),(1748,140204712763580),(1749,574473397570256378651057291349),(1750,9335097462319832539309),(1751,140204712976574),(1752,1531292599292960788),(1753,12986944727637813633041),(1754,999917328870719511),(1755,77078319204407881946759340),(1756,10330307299411780313096),(1757,1121527164602982598),(1758,1130524467044843668),(1759,17047289928),(1760,62870599741582824055120008),(1761,10330469432297236119560),(1762,10330568530181138620424),(1763,127555160875089),(1764,17614238560735380151456110419145769004),(1765,117106042126360),(1766,136903492550680),(1767,7822122094977765023765),(1768,954848886466486293),(1769,8744747577974843482260),(1771,9408708765239559299225),(1772,1013431976714690720),(1773,106390084249006641368277023),(1774,140203236565127),(1775,140203236565158),(1776,89464348029142593159110664),(1777,125907840344228),(1778,10330316306611035054088),(1779,11437260579115939127321),(1780,93695551328666361425813529),(1781,84627943648308485461057558),(1782,1531332181376016404),(1783,1062977070778040357),(1784,10330424396850718212115),(1785,247613398103503846055725809668),(1786,32947139744644019507281964),(1787,2150098845719447346883892655210500),(1788,1000352269719158943043914375200),(1789,871608923411475771952847912968),(1790,462799306878925532512718438117670727499780),(1791,17614096561584327188257083269163917359),(1792,1711436585126060123),(1793,96718677692073663508422681),(1794,12986944723789992796192),(1795,14905541226988472623148),(1796,15385039467770274029609),(1797,15385147562959034818633),(1798,11806353092076256960529),(1799,1589817402068475933),(1800,1878054376632131613),(1801,80273342496889),(1802,10330568516986596392967),(1803,1148541614802854033),(1804,140203236565190),(1805,1711473419906539573),(1806,93091014645392451370721300),(1807,9187523502031293022376),(1808,129757942767783),(1809,940944446718610369150523506732),(1810,99135754523020228232028167),(1811,30528956037008634526957641),(1812,10330469431197724491796),(1813,129757876101316),(1814,77078319190838247581622311),(1815,14020088505352013185053),(1816,139102583947318),(1817,119860593524790),(1818,1013431976714297489),(1819,1035947774888738918),(1820,140203706310878),(1821,9408708777335999340706),(1822,9408906956610593087650),(1823,77076142290422958132576416),(1824,1335350),(1825,4685909879623765975069),(1826,67103463518288104782012566),(1827,1148522919883980959),(1828,77078356052838589461323934),(1829,684593876228808725),(1830,810731501515096085),(1831,14905446628856040955950),(1832,101167217795220),(1833,810733705034899477),(1834,6420241645857945133211),(1835,140204712624221),(1836,1121523316177797284),(1837,77078356178959722744389794),(1838,309514329740751377404329721885),(1839,1387177409069359124),(1840,59848285192545700758487175),(1841,9335178522162302927010),(1842,99135754568056224505733137),(1843,170158797617892902265811495991849829580804),(1844,68009198652320438912565405),(1845,9150287705672744869909),(1846,9371648634557662142485),(1847,1121497474365317172),(1848,9187347844601851707528),(1849,68916667739741308687400985),(1850,1044962122311000230),(1851,5030423864941480082096185101459478),(1852,9408843898519966613556),(1853,2031703),(1854,1044941228771451043),(1855,31435797966661147733557284),(1856,55617266207344130883035289),(1857,6678392464703473762332),(1858,17046364214),(1859,12080308276),(1860,80273342496871),(1861,139103724937380),(1862,8265145769249046364316),(1863,36573843402994766265679903),(1864,140204444541157),(1865,1148557009174143191),(1866,16643981399),(1867,1535774206540029981),(1868,126455716831366),(1869,2150098845719631791801134055735300),(1870,19647258425753687946420244),(1871,9150233644879191466009),(1873,631418941461494533986939224198),(1874,126457259679816),(1875,136895640698934),(1876,27808503967441503524167700),(1877,1878047778220187677),(1878,1884247),(1879,66499000473372251483439244),(1880,37782658519637950900740149),(1881,12986944727638283509791),(1882,136904701190297),(1883,1121523312150102040),(1884,9335169517714511872120),(1885,136901546524726),(1886,58337459990954185596313753),(1887,2576128492272046993798201755557932),(1888,2150098845719631841347876782391300),(1889,1139516819536814132),(1890,1148557008703971487),(1891,3394583751268568899604),(1892,14942245541958624911366),(1893,84628386424209449347653654),(1894,136904297594904),(1895,1148557007965921437),(1896,56825896815999337094086801),(1897,1265567026333163540),(1898,8194885793539350052406898240856096),(1899,1445724207111176252),(1900,12987070831176427577376),(1901,1878069770264780853),(1902,10330505465492771381255),(1903,62644372528673860516952405680494739481),(1904,995412629462950021),(1905,170158797070203461017491916287379673071620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756140 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0c26985391365 0x2d0a269c9bf1956 0x1ad64df8cab0a72 0x271c468cbcd1cf1) (w 0xa3424182d50592 0x26fc3358cab1686 0x39e4635888e8907 0x35ba447c5a90b32)) (q (w 0xa5410c89b70c72 0x177c65b87a5047a 0x1a44978c350e82 0x3404423803d023a) (w 0x394c63e8ce9197e 0x33942b9888f1212 0x26a44a989a50906 0x26b412589b50dea))) (q (q (w 0x14f426989af16b2 0x2d0c2a088e303ba 0x26cc4d389bf1956 0x195469e42198d6a) (w 0x2d0c10c89a51c3e 0x153210cccab137e 0x8664df821912a6 0x39e46d48953051d)) (q (w 0x32ac5a182191986 0x33446b74483937e 0x17bc0af84db16ea 0x1e5c61a88670302) (w 0x31f4425884715a6 0xe744848e530b02 0x26b447186350d5a 0x254c29e85410de6)))) (q (q (q (w 0x26bc26989b51352 0xdcc24b85af1546 0x7346618e791b52 0x33c44978483134e) (w 0x2d0c10c8da71366 0x26920afc9bf1956 0x26d420c8ce90246 0x26cc678892f09a6)) (q (w 0x26fc5a182191b4e 0x24244718cab135e 0x330c73c8da9073a 0x86429e89ad12a6) (w 0x120e4df8cab1686 0x120c09f86eb1671 0x26fc10c8daf136e 0x86455186ad02be))) (q (q (w 0x208c233415f937e 0x13dc61842198f0a 0x139c60382468907 0x1ad65df89c089a7) (w 0x7d440c415f82be 0x1b2415986129033 0x26f2309c3630d96 0x362447c9b11cde)) (q (w 0x2d8c5974909991a 0x1d62447c9bd111e 0x1954468492f8bbe 0x254c352823d17b2) (w 0x223c69e85391366 0x1e82447c9a5137a 0x223c19548d195a6 0xbdc631432b934a))))) (q (q (q (q (w 0x223e5da81e518f2 0x36ec31680571ae5 0x254e2a5864f0bfe 0x18ac31680571719) (w 0x26d637089a49353 0x30ba4dbc4f317d9 0x17b217bc2f71952 0xc5406d44df89be)) (q (w 0x26fe3458e2a81b7 0x28442fa49c18816 0x2ad62de84849423 0x2ade0348061179d) (w 0x116e70c8ddd08b5 0xaa597ce791925 0xae17a81eb0156 0x2d5a3ccc30d0f31))) (q (q (w 0x2d663558b438bb6 0xeb220ac4150d35 0xfc22543ad8c9a 0x17b201fc46508da) (w 0x26f234dc5bb09b6 0x16d457549b5936a 0x7ec18680cc96d7 0x2ebe2df8d90971b)) (q (w 0x18547308e550365 0x6ce0f1813d014e 0x36125dac5971d5d 0x27ec4174bbf83b6) (w 0x17e627b85f8905f 0xbd46638c6317d1 0x10c6218889293f7 0x26f21b2c00b06c9)))) (q (q (q (w 0x26964d286e10a66 0x1cb467282d516ad 0x136c50e42d58dea 0x2fa67088866943b) (w 0x194e2ff86531819 0x12d601984b50869 0x2fb61b182a71871 0x78c66383d30361)) (q (w 0xf4e32486f08363 0x26c447880eb122d 0x30360eb8d12980f 0x30be08d81211d35) (w 0x30c608d8121179d 0x3a2a284c509167d 0x1eac1e94b3f840a 0x2dea3d5c0730c92))) (q (q (w 0x8a434c4b7b8a0a 0x23bc01388f08d33 0x264c01389949873 0x23340e4893c98d7) (w 0x2a0c5ad89228393 0x293a466ca3f137a 0x158a4deca3f004e 0x127457545638af6)) (q (w 0xfcc1f7870f057a 0x36e224eccdf1b16 0x1a1c7454ca981d6 0x1292343c6891c56) (w 0x4d42db44a58c9e 0x4e0098a8e8b6f 0x81434486610c31 0x15dc6e4420b8416)))))) (q (q (q (q (q (w 0x126e24d85f10be6 0x2baa655c6e11261 0xa8c0464cc79db2 0xa8e0f88c02811b) (w 0x39c2601c5a11a35 0x19844db4cd18696 0x2f8e3218be2936f 0x184a26ac5e109a9)) (q (w 0x1984237461397da 0x1de6320877888df 0x107a4fdc1f513f5 0xa046ff441f85d2) (w 0x134e0ed84d28503 0x307a689c0ed1a5d 0xa0407a4c1f83be 0xa066be8d8081eb))) (q (q (w 0x12725fcc0f317f1 0xb2c059449d9afa 0x1dea059c0cd018a 0x18f44e940c589f2) (w 0x10ec70c42cb9392 0x10a621489be8c7b 0x54007840d1c31 0x22e2697c7530032)) (q (w 0x22e6362862d058e 0x25721eec6fb07b9 0x28224aec5930b8e 0x2f643bd4a09870e) (w 0x2e64163862c9a7b 0x19ac05242c78d9a 0x15762ae870a9ae7 0x52c0a4812718fd)))) (q (q (q (w 0x36062708e049afb 0x1843a28c7f1be1 0x231a6becd7d00d2 0x56c053818103aa) (w 0x186a0adc1b50372 0x215a0eac6510856 0xcdc45c442b821a 0x17fc315822b044a)) (q (w 0xcde3268e2b0ec2 0x19461a083a107fd 0x22e63668d771131 0x11a25fccbf90f01) (w 0x39124b4c46b12d2 0x2cda6c2c5d903c2 0x2b8c54a4d919632 0x37aa6dcc0f315c7))) (q (q (w 0x1cd45434dbb8a4a 0x372629c88448e6b 0x116a6eac6471bc1 0x2fdc534445b9142) (w 0xa4458083349bc3 0x15c2148c651080a 0x24222b8c1710b26 0x176439646518d4a)) (q (w 0x12e406449098df6 0x37c637589da8973 0x1fa22dbc1e90b6d 0xcfc6024dff8b7a) (w 0x38462de882c9c0b 0x210c52885411505 0x364443b4e199ace 0x744769814a9b23))))) (q (q (q (q (w 0x155462e84509c8b 0x395622f850b027e 0x3052722c0731c89 0x391448b83af1092) (w 0x39541a089e7139a 0x154c5fb89b114a2 0x117c285813f0aaa 0x1cdc04780289093)) (q (w 0x1dc427588370eb6 0x12fc4e6811d0053 0x24a44ce81d1008a 0x52c0a38da30422) (w 0x1e243dc8823115a 0x191c42588471632 0x179442480730832 0x142c22f813f0aa6))) (q (q (w 0x3952047cb371402 0x155404789e70682 0x117c09f8bf71362 0xd04148408f8a16) (w 0x293a148c1f90742 0x29141488555962e 0x374301824b0006 0x3b448b80f31362)) (q (w 0x1f1c621429193ce 0x13ac3af47379136 0x11fe23f847d0af6 0x106432381c502ce) (w 0x31fc41f80ed00e6 0x3c40718bcf0f16 0x11fc665416785d2 0xba40b381490246)))) (q (q (q (w 0x20fc07687890832 0x38c5e7878b18fe 0xfb4323807301e2 0x292c637873706c2) (w 0x180c5fb89b10006 0x1cc3dc82111006 0x3b2407880e30c8e 0x27320b3c9cd1402)) (q (w 0x3b240b383790e6e 0x1ee41088a4b1402 0x3c4071864700e6 0xcec1f38c4282cf) (w 0x2734093827b0472 0x1e243f3864702ce 0x245a0b3c08f0f72 0x23c06e80ed120a))) (q (q (w 0x2914125816714a2 0x180c5fb89b10006 0xc4828a4482cf 0x3cc07689b1122e) (w 0x23c301824b01ba 0x16345de436194a2 0x267425f8045179e 0x59c413884b1252)) (q (w 0x280407180f10522 0x1161b084191496 0xf9e223841718ed 0x932141cc7f0505) (w 0x20dc27581d905d2 0xa0c02384170f7a 0x26743d084bf07ce 0x209c42588791252))))))) (q (q (q (q (q (q (w 0xa4402281670006 0x2fdc4d88361011e 0x180c5258a0100e6 0x2fba022c4190c8e) (w 0x139c20c80710c8e 0x291c00188f1161e 0x33d455a408f83be 0x200456b8d5f094e)) (q (w 0x4bc706812118fe 0x59e2bf81df083e 0xfca141c0731515 0xb8c1c386831dae) (w 0xad425d869c8523 0x1c2c44b88a8856b 0xf9e0ee8d3a86c3 0x105e2bf89a5135d))) (q (q (w 0x26c223fc3050b09 0x2002253ce870a72 0xc2c1f888bf10d6 0xd3c47181dd05b6) (w 0xcac4d384a71366 0x105c0af44bb8dde 0x376a20bc4a71366 0x161c56c4585901e)) (q (w 0x2072341c1d70712 0x15045b147378786 0x1d6c59c8e6e8eb7 0x1d6e2a089b1027e) (w 0x1ad23c5c8671b01 0x12ec4c347bd9aee 0x2cbc4dc83b7179a 0x317411e86a50ca2)))) (q (q (q (w 0x1bbc19589a702be 0x105c32a84a71366 0x1b3435a8533135e 0x238c4d687bd1716) (w 0x22ac3c5415f8eb6 0x57e0af87168657 0x296220bc68d100d 0x129e44384850d0a)) (q (w 0x57e0af853d1715 0x112a25dc095184d 0x11a4236881b097e 0x33fa225c14118fe) (w 0x12d415b46858b0e 0x5240908c7e8d6b 0x12144168ab70296 0x33d46c08a1d19f2))) (q (q (w 0x1d6e24e85f48e2f 0x26d238bc1c70e2d 0x11e4574415f82be 0x926026824888f3) (w 0x14a3c5c06908d9 0x38140af405389a2 0x1ef62e78dd889a3 0x57a403c0f71b1d)) (q (w 0x36bc524480f97e2 0x212607b8cdc906f 0x21ae27c86571a79 0x3dc1c083eb063d) (w 0x16442ce886087d7 0xe8e1d1815e912f 0x22fe2e285cf10c1 0x30aa471c0451465))))) (q (q (q (q (w 0x2902482c5ff0c9a 0x176c67e49878b02 0x1ba462e8a26934b 0x1bbc2a88b0f134f) (w 0xc4c849ad869a 0x154c28f8d73189a 0x26be47683411446 0x26c61a08c051b7d)) (q (w 0x2924d9c6ed11e1 0x26c64d889b58cd2 0x27c47288545022d 0x26c400b800d12c6) (w 0x45e4d6815f0682 0x11d2183c30704e9 0x11dc5968cd1059e 0x100c20283630c26))) (q (q (w 0x19a41a583091cfa 0x11de37589ca88eb 0x1b944ee877b1d59 0x1afc460883909f6) (w 0x212c3c486ed1312 0x1b2a41cc0f31b62 0xc3427d84011c7a 0x2a3c35c872a9363)) (q (w 0x187c30d868d0d9a 0x76c0368cbd0826 0x25ac33489b11196 0x5f460a8475132a) (w 0xc7c5f58373041a 0x2f2c23a857f01e6 0x19a42bf8839139a 0x2b820bec0f308ea)))) (q (q (q (w 0x15341478aa30d72 0x1b9c4b58a5308eb 0x5f44228e31004e 0x5f46328a3282fb) (w 0x2b3a0bec1170a8a 0x71c680454d8bbe 0x5f2334c57f01e6 0x1ae65c3817d8a7a)) (q (w 0x32a241cc6a50949 0x22624d8caaf17ea 0x28c44e48a251072 0x2842d781a69133) (w 0x71c09180c3047a 0x1bac49b8095144e 0x258c1db83db151e 0x22e439541a7861a))) (q (q (w 0x69e458805b034e 0x289c3ec823b04a1 0x2bb46bb88a30c6a 0x1cac20086cd06e6) (w 0x946109860312c6 0xf6c49b81c71a19 0xc3445881a704a2 0x288441a8758834f)) (q (w 0x258c2678b41126e 0x379c49b42519462 0x1f1c20086a3076e 0x20341b980e101de) (w 0x1f8c4518891189e 0x69c3cd879d1606 0x27e412888c7061a 0x69e1098a311452)))))) (q (q (q (q (q (w 0x349c2658b1f1ba5 0x1dec11e86c30a66 0x34fc3528bd91b6e 0xdcc06e86eb144e) (w 0x2fac4518891143e 0x1bbc0d387811606 0x28c438189630bca 0x3a8a0d3c2130c06)) (q (w 0x20d41ed815b047a 0x48c3ca8a21126e 0xd6c3ed81190256 0x3ac1c68587155e) (w 0x28c444c81a71226 0x5f44e489910d72 0x101a08bc965022e 0x2a5448987db03a6))) (q (q (w 0x2b542b983730752 0x287c4c886030562 0x56e3768a210a66 0x28bc4b184751661) (w 0x45e0be89c9022e 0x5f632a86e3144d 0x69e476853d1689 0x311208bc9ad022e)) (q (w 0x2882128c54b0a7a 0x94451185391902 0x15144e44251822e 0x45c1288ea68563) (w 0x31747528a20822f 0x2d6c50f42518a66 0x2bd4512435b84a2 0x1afc62684078f02)))) (q (q (q (w 0x7e40fa8a23118e 0x287c079835b1226 0x45c4b2899104a2 0x1dec2fd8a2284a3) (w 0x1bac5138b310ca2 0xfe41fb89c90672 0x101a128c11704a2 0x5f407586bf02b6)) (q (w 0x28c44898a23118e 0x34240f281ef03d6 0x28bc3768a211322 0x5f608b896504a2) (w 0x56c07984070ad1 0x14e42998a23143e 0xce43768a211322 0x6f40be89370246))) (q (q (w 0x944517811712ca 0x174c60a415b9392 0x38c44b586eb1492 0x5f629e850b004e) (w 0x5f42a28c371c61 0x1afc699417d8a7a 0x212c5ed87891836 0x3cc376857f1b62)) (q (w 0x3cc5ee4251837a 0x1a941fb8c8c8673 0x1b9c5298c5d1aee 0xd6e4e686eb1492) (w 0x242a1fcc1170dda 0x273c5ed81f90b16 0x272c079825116fa 0x6f4422835b07f2))))) (q (q (q (q (w 0x14f408b815b02fa 0x14f45d1411782b6 0x56c2a2815b022e 0x45e4d681a712ca) (w 0xd044d389b502bd 0x26ba0adc11702be 0x26d451085390a66 0x26b408b815f02b6)) (q (w 0x56e2e38570822f 0x36c20bec4a30fe9 0x69e44a8ad301e6 0x1a72128cad31b61) (w 0x2f046e7435b896e 0x1b7447b43f982be 0x2f636f80bc880f 0x292223ac6df122d))) (q (q (w 0x341405444a38dbe 0x1b3c2b7836f0a3a 0x16d424240a9832a 0x147670c88fc86df) (w 0x2452215c2270855 0x2b022b7c57f0b0e 0x11e22b8c073038a 0x193c11880a50d0e)) (q (w 0x1a1c04f447996e2 0x387c2e3c65317ce 0x38c423c89570c9e 0x1a1c150447996e2) (w 0x2dc423c8b1b0543 0x14f471844798c9e 0x14e471845fb8a8a 0x17ec23c89cf0a86)))) (q (q (q (w 0x17fc6bb8e8488f3 0x14e434ec9cd0ca7 0x26a436446b9939e 0x57c5e489c28f37) (w 0x330458d823101ae 0x1ae423c89db0c9e 0x1e765e488e481af 0x130a06bc0d71395)) (q (w 0x14cc34e44c381de 0x1b2a06bc0d70fc7 0xa9401c84350956 0x19fc3ee42a58c2e) (w 0x39345e2820d054a 0x14cc47289cb0afe 0x194c4e685410a7a 0x1ae423c89db02be))) (q (q (w 0x194e06b864f0bfe 0x1f76329864f0149 0xe643fac16f1541 0x358465e890b01ba) (w 0x229471989bf0826 0x1aa461582930622 0x77428c89310d4e 0x272c03987dd1386)) (q (w 0x14f429988e51392 0x27544ab80070a82 0x1ae406c847913b6 0x35c4c4864f0bfe) (w 0x272a06bc69d0ca6 0x276c06b857f0fc6 0x2a5206bc6b908f2 0x393c5c7447986ea)))))))) (q (q (q (q (q (q (q (w 0x142400c4653878e 0x1a766e48a5c8a13 0x159e37f856719c5 0x242a35cc24314c9) (w 0x2dfc28946ff8e42 0xe1c3e245139c9a 0x1f8e1c18b088fbb 0x30e45198bf71441)) (q (w 0x278a41acc6b148e 0x22664f589e517ee 0x162c07681d11979 0x2c642bf8bbc9163) (w 0xe0c47548b98fb6 0x11542ee852c918f 0x2646001815e92c7 0x239a4d3c53d1445))) (q (q (w 0x2fdc08b48999132 0x57c12588e506a2 0x28c45fb88fe9353 0x26be4d18a6b135b) (w 0x2304485806f1161 0x7bc0f681e71386 0xd044d4898883db 0x1f8c28941ef8696)) (q (w 0x144e4e1815f1c9a 0x1f8e4968bf7126d 0x24fa1e4c1c50791 0x152c4e749a98fc6) (w 0x38c42898dc8936b 0x4fc0f785391396 0x273c4e885431396 0x188475d80d7136a)))) (q (q (q (w 0x47c21e80288a27 0x51c108899d1252 0x208c4568e15048e 0x211c58c87890f72) (w 0x22c43238b371096 0x1dc4275402980e6 0x10f463f883f023f 0x22b44ce89291c4a)) (q (w 0x191c4238b191046 0x2fcc0cb44eb83b2 0x174471980971242 0x13ac5de85730bfa) (w 0x76446084fd12ba 0x76606e8957000e 0x302275ce171d09 0x13ac46082e909ba))) (q (q (w 0x1ee43b582110122 0x163421e899d104e 0x275400385730b12 0x1d7403988b10c8e) (w 0x8fc16280ba8183 0xba42718c430122 0x267421e811f00e6 0x1dac41188ad0422)) (q (w 0x212c4238b190f72 0x1d740608bbd0642 0x31fc5e787ad107e 0x7b40ec81291d92) (w 0x191c3108dc51262 0x38c03988b11216 0x1c4e8802901e2 0x26747128e668123))))) (q (q (q (q (w 0x1e145698823177a 0x38c07880910f02 0x38c43238dc90052 0x14e44e18989139a) (w 0x2dfc28980a51636 0x275400389b51392 0x150c4e580d713a2 0x273c76689cf0caa)) (q (w 0x23945fb89908053 0x2464e889cd0a82 0x27342a0800311c9 0x211c43a8b388177) (w 0x147c2a9850f027e 0x15fc20c8ebb0122 0xa42f286211396 0x30622f80d713a2))) (q (q (w 0x49421d861102fd 0x1cc67981c70e76 0x19442a488e506a2 0x18844ee8ebb0d4a) (w 0x92c06b89d10caa 0x30437280290632 0x3c629989cc81c7 0x57a071c0c101c6)) (q (w 0x2e5c1b840bb8176 0x2d4449884d9128a 0x2f4208fc9570e76 0x2fcc16d83331656) (w 0x18c411982cf0cf6 0x255c089811f0876 0x77403989d10c8e 0x397208fc3b70d4a)))) (q (q (q (w 0xedc08f890b1962 0x19442d787250daa 0x1b944ee823d1aee 0x1c0c2a488e503ba) (w 0x270c06b80c10176 0x1954071815f014a 0x3adc4c440bb8052 0x11144c440c18176)) (q (w 0x2c6c0af40e38176 0x4963108eba823f 0x2b5c2f984d91b2d 0x380c2b588010cfe) (w 0x8f432885af076e 0x77432a86e513ba 0x57c1c180290182 0x2ec4c48125068a))) (q (q (w 0x272c07880e31386 0x4941a2815f1792 0x262406080e31386 0x38ca05dc0290176) (w 0x2732060c4ed09e6 0x38e05d89c90a7a 0xa4071823d1d09 0x49605d82b081e3)) (q (w 0x312416483710bc5 0x57c3648b971742 0x2f2435286510902 0x1b9447289dd03ba) (w 0x179432a80c10aa2 0x272438180d712ae 0xa405d81171386 0x3c42d780e30a3e)))))) (q (q (q (q (q (w 0x2302060c1251396 0x24c44c484fb02ce 0x57c58d8ba1076e 0x2f2435286510bb2) (w 0x154437288e513ba 0x35c4ea80070caa 0x45c4e189c90e06 0x3c407180290176)) (q (w 0x30424581251396 0x15241a282788177 0x1bcc28f8e3102c2 0x2ec4ed85fb0caa) (w 0x10457b8cfa8183 0xa5c70340e38b7e 0x1ff43f4875507de 0x3aac34d8d811096))) (q (q (w 0x35047078d0f0b02 0x38c49885d71216 0x7744ea800713ba 0x3c637b855b1386) (w 0x3c4092c5d50479 0x27440f7841911ca 0x26241a28e4d02be 0xa42fd89c90122)) (q (w 0x150432a86f301ae 0x3044e685331396 0x2f32078c0bb13b6 0x18c4719812984c6) (w 0x8f435285db0a4e 0x272c04889890de6 0x272406089cd0a66 0xa405d89db0bf6)))) (q (q (q (w 0x59e07880d70caa 0x134a094c1290c61 0x2f9c46087150ae6 0x7664ab82ff0616) (w 0x230426c806f06b9 0x1a3c0ec84830d96 0x38c49841ed83ba 0x38cc35385dd04ca)) (q (w 0x7742d7852703da 0x15cc4a740e393ba 0x14b408c8ce719d2 0x115406c88e90da6) (w 0x77420c89570d4e 0x3934078816701c6 0x2444c4834502be 0x35c4e881ef1386))) (q (q (w 0x14cc4e5854111ca 0x17ec4e480c1139a 0xa405d89db0de6 0x25344a740e38caa) (w 0x2f3426c84ad0d52 0x38cc34781d90d96 0xd1472680f101c6 0x7bc04889c31312)) (q (w 0x15044e588e50832 0x272406089cd0a66 0x2ec4ed86f30bf6 0x195406b895713a2) (w 0x16fc14140298052 0x2ee02088da8123 0x2142060c5731779 0x288206bc5990b52))))) (q (q (q (q (w 0x18c2071ca2f04f2 0x2642078c6a708aa 0x1bb401441679792 0x12920f6ca5303b3) (w 0x104c4f089bf1916 0x8463f48ed483df 0x362c0038d8119be 0x98e32a80a4847f)) (q (w 0x36c4421426593ee 0x10d445e4279804e 0x15044d742b18012 0x92c0f68603058b) (w 0x7b42a088fe8643 0x32f40de818c887b 0x1414149857f06da 0x1aa4645868d14be))) (q (q (w 0x104c25a84b30a72 0x249c72c861902ca 0x2fac5578373041a 0x10f40798073152a) (w 0x28c40f6850b130a 0x29ac252864f0bfe 0xf8c47c436d8642 0x145c3798e1f01e6)) (q (w 0xc640f68e590826 0xd40c644818c9e 0x249c45e817118c6 0x74c20981ef1296) (w 0x145c09189f7037a 0x1cc6f58bc90296 0x1204156843d01e6 0x14e43548a5f0afe)))) (q (q (q (w 0xc6451881ed130a 0x12942ff80290496 0x2c643c3832114d6 0xa8201ac36d0fb6) (w 0xd454382c50a16 0x278201ac1ed0496 0x1d4a156c4131912 0x235c4a585d70892)) (q (w 0x32f4673806f0246 0xc861218e74858b 0xb142b98b791056 0xdcc1c08927160e) (w 0x1d4a162c0f3130a 0x120c4a584bd0bae 0x48c4b089270616 0x35f466e8d0f11ae))) (q (q (w 0x1e0458c82471a0e 0xb1454a8a790fb6 0x2a1c2e38a6b13c2 0x1c0798bc903ba) (w 0x7b42858a7f130a 0x268c22289f70cba 0xb160148a31006a 0x268c1628eb511fd)) (q (w 0x14e452f4035806a 0x7b201ac1ed006a 0x15040f642c58a72 0x252c06e87f486db) (w 0x15fc28c89bf197a 0x22945438d2f03de 0x2fcc1498ad50622 0x77461583ad0d52))))))) (q (q (q (q (q (q (w 0x142c53f8985000e 0x193c2ff8a3100e6 0xdb447f8003094a 0xd40af81ed0a3e) (w 0x57c13282c514be 0xd408f4265806a 0x47e13289a30cba 0xa4a132c64f1635)) (q (w 0xc9c35481ef114a 0xab472c82af0de6 0x268c0398cbf0826 0x17fc32784a504ca) (w 0xd40af81ed130a 0x297c08f89271462 0x47e1b688ff058a 0x268c0f7c65d1635))) (q (q (w 0xdb447f811f0006 0xd40af82c514be 0x7b429e81ed0a3e 0xd622f81168007) (w 0x47e12182ef04d9 0xc52187d50051 0x7b644d89d68007 0x9961858d6d17a1)) (q (w 0x652156c3b70ca1 0x169404e81970352 0x2a7440087ce813b 0x6561c387810f0e) (w 0x23c20d4c6e70005 0x7640b442af83b2 0xc9e3738028858b 0xa1b6cc370051)))) (q (q (q (w 0x3ad4157443d864e 0x149c35c839c8893 0x197437a82d50e32 0xdcc2eb80ba8903) (w 0xc84078882b1726 0x25445bc868f0486 0x32b424080030cba 0x160447e88d90892)) (q (w 0x7bc0af82c50afe 0x2ee2248c3d0ae6 0x8f2162c5390891 0xfbc51e83218bbe) (w 0x1b9c00188af1006 0x57c1c182c511e6 0x1c2c014844903de 0x7bc0af80bb0706))) (q (q (w 0x23cc3738003055a 0x2ee014865d058a 0x149c2ea81291725 0xc352823d16b2) (w 0x14e447986f3064e 0x112432e80bb11fa 0x317205dc4490a82 0x92c37780bb1566)) (q (w 0xab61a68c5c8177 0x17fc3cd85f712a5 0x26ca162ccc10c9e 0xd3647980290a72) (w 0x1504224c1d91489 0xd361a6854f069a 0x122e003838b1dc5 0xa42ff8d770351))))) (q (q (q (q (w 0xa42a08aa4894b 0x13ae6c1881e89c7 0x13b66288e3b188d 0x2c2156c2ad09c5) (w 0x6e465b84010602 0x2c663183db03ca 0xfdc5478dd30d85 0x2b4462e86a517b2)) (q (w 0x37472986e70006 0x238425288f51526 0x2ec052815f11be 0x239c29988ef0052) (w 0xab40ec88f10caa 0x2f342ea85aa8603 0x17943528bd9047a 0x122a1fbc6550a66))) (q (q (w 0x6a2271c0e701f2 0xd3401488df07ee 0xab447381d911e2 0x13c436443f78602) (w 0x399435388b7061a 0x360c729881f0b1e 0x23d43238a930832 0xc042b983f70d0e)) (q (w 0x2940af853311de 0x117c0ec88f10caa 0x239c05d88e1069a 0xab44738117055a) (w 0xc062ec823c855b 0xfde0ec84a5148d 0x57c289c2130fbd 0xd341e081cd0cb6)))) (q (q (q (w 0x2ec4ca83f7055e 0x21822a7c029055a 0x1a945e686c90996 0xc16d823d0602) (w 0xfdc1a686e70cf2 0x153c49d80bb132a 0xab41c180290caa 0x174632880028b1f)) (q (w 0x17de01483b70786 0x17ee32a82ad069a 0xd3405d81a101b1 0x2ac50c82d88c23) (w 0x323c5f986a905f2 0x32544598d4f1976 0x4242db86110daa 0x232c3f681e9122e))) (q (q (w 0x15440b4857f011e 0x17ec2c7815f068e 0xd3465686ef0caa 0x26541fb8603055e) (w 0x153c49d82ad0176 0x23ba047c0290dda 0x236a157c57f1b9a 0x8f42d785df1abe)) (q (w 0xab443386e70006 0x147c2a082af0052 0xabc6c1834d011e 0xd34047851f0a82) (w 0xabc29e88ec855f 0x147c0b4808f0a82 0x150447a42af811e 0xabc19380031072)))))) (q (q (q (q (q (w 0x58451b408f811e 0x29a452380270aa2 0x23c05d85411d22 0xc442b38b92855f) (w 0x2d8473182931b52 0x1bcc35983511b5a 0x193c65188a10dea 0xabc47a88fd0bfe)) (q (w 0xf8c656834d0176 0xabe21e808f055a 0x2aea16cc1d71041 0x2c6445183730182) (w 0x35bc43c88770eaa 0xc15782130c8e 0x15244228c6b064e 0x28840b480bb011e))) (q (q (w 0x57a1a3c54103b2 0x6a21a3c3470cb6 0x23f461c802916b2 0x2d3a1fbc08f068e) (w 0x106405d88e10c8e 0xd1c47682af11de 0x8f42ea8b92855f 0xfdc19380031b52)) (q (w 0x23c47e8c39069a 0xebc67643f7868e 0xabc3fe83f706e6 0x17ec0af834d055a) (w 0xabe047834711fa 0xbe438a84ad09fd 0x1b0436180f10d9a 0x17943548e2101b2)))) (q (q (q (w 0x2b840d442f98caa 0xabc33f82f916c2 0x30e40148cad02be 0x23c1a388fd069a) (w 0xabc18c89c4855f 0x2ec1a382ad07c6 0xab40b08dcc855b 0xd1c04788fd0176)) (q (w 0x21120b0c5450177 0x23e05d808f0a7a 0x23c2a8853d1871 0x6da047c0bb02c2) (w 0x3b4205dc0ab07be 0x5b405d837117e6 0x2541b841618206 0x229a0c6c0bb031a))) (q (q (w 0x3c20741b78256 0x279c1c48916855b 0xbe67398a44855f 0x52a1a3c8e3148d) (w 0x207c0a4827b0896 0xd3603980070f02 0x38e21efc1231b85 0xc6bb86a50bbe)) (q (w 0x23c0e2893d064e 0xb6c2b843f78a72 0x18c449e86c30466 0x182c29385df0cfe) (w 0x2b4436683b70e52 0x19540478d770d4a 0x14f429c8a230c8e 0x112e6da8324881f))))) (q (q (q (q (w 0xd34438840f0351 0x18844cb864707ee 0x14f451184190a3e 0x23c014853914aa) (w 0x28d44f4815f03de 0x11241a6c4a50a72 0x1140f7899487ef 0x57c04781d91442)) (q (w 0x76452340458a96 0xd3425283f7008a 0x2d0a022c34d06da 0x14cc622434d8d62) (w 0x11602285430052 0x1120f7c1ef02bd 0x57a022c15f04c6 0x19542e8426384c6))) (q (q (w 0x2b921b6c045064e 0x8cc5e6812305b6 0x177c3d787f9125a 0xbe429385d50bb6) (w 0x57c4c581dd0dda 0x7bc1b683b70bca 0x19540148263011e 0x8f4352871f1072)) (q (w 0x1c7c41c8d45008a 0xa4047804502be 0x541564045887a 0x116c0d441ef8a12) (w 0x211429e8a2e84c7 0x15142998a20855b 0x287c29e8a3285f3 0x4a4427436d85f2)))) (q (q (q (w 0x14f45ac85270baa 0x4a63528c5d0caa 0x3394309847311d1 0x24ea1fbc6f51576) (w 0x15946808bfb152e 0xb9c0ee83f70ae6 0xd4409480e313ce 0x31743528651047a)) (q (w 0x1c0c01481170caa 0x30ec1b680f305f2 0x114047813f0632 0x4a6001862112ee) (w 0x1c0c071854b1489 0x4fc02283191876 0x14e44d340e3811e 0xa4373812901c6))) (q (q (w 0x4a608b89e681c7 0xb9e6038a7d122d 0x29142a18b6f1465 0xc6461d8a4701c6) (w 0x2b4c047813f008a 0x1cc1738a4485f3 0x265441a859b0b4e 0x38c22f8445142e)) (q (w 0xc6461d8a4712d6 0xc047813f008a 0x2a5c43042e7864e 0x19421fbc5950b46) (w 0x265432e83f719ca 0x1f6c3c3814b00e6 0xe040db831f1d8a 0xa46038917184a))))))))) (q (q (q (q (q (q (q (q (w 0xc37a896b01c6 0x150c52281dd064e 0xc6461d82e713ce 0xfde047813f008a) (w 0x1ebc1a884cd0885 0xb24167865518ba 0xb544bc86b31546 0x117c1fb85a70abe)) (q (w 0xc6461d896b01c6 0x1bd4047813f008a 0xb2617383270006 0xe1449d81b71b35) (w 0x113417c88970f02 0x28cc2a980f30bca 0xc17389e70592 0x38c22f8029064e))) (q (q (w 0x11418c8c3b12d6 0x22fa0dbc08f027e 0x25ac55582d50d2a 0x38c22f8553087a) (w 0x11418c8c3b036e 0x117c343808f027e 0x2912164c1b701c6 0x6dc164854316e2)) (q (w 0x4fc02283191876 0x171c15041b7811e 0x6dc29980e308be 0x2fdc4cb42a1967e) (w 0x2ecc5fa82168593 0x9fc48c42e780d2 0xdcc1c08da90e32 0x11144f48ae30dea)))) (q (q (q (w 0x38c52a8bf7132e 0xc1a682a10a72 0x23c07981b7064e 0x1204480427f808a) (w 0x15cc16a85df125a 0x2c640918d0f19ba 0x2a543c087db1a0e 0x18844bb81b714f2)) (q (w 0x9fc07983270006 0x23c014804517ee 0x35da17cc0e30832 0xd3448085990fae) (w 0xc840db83270006 0x1c642b98ce70246 0xbe41b983811b52 0xc37a802903ba))) (q (q (w 0x23c07981b7064e 0x38c20c827f008a 0x14e4746823c85f3 0x9fc6d481b70a66) (w 0xc9c00186f50e32 0xc842e985208643 0x1bd431089770e32 0x6dc1938003069a)) (q (w 0x15cc240432185f2 0x2c646878cdd121a 0x2b0c54a898b0fb6 0x106417c832106e6) (w 0x25dc0db80e317ee 0x3cc31083270006 0xbe613f8045011e 0x24fc54a81231af5))))) (q (q (q (q (w 0x1c644f585df06e6 0x3cc37a8a1705aa 0x266418589aa8643 0x91c0a588cf00e6) (w 0x27ac3ed81dd0f0e 0xdcc5618713152a 0x494101438581e6 0xbe419083851b52)) (q (w 0x23c014804504fe 0x18844bb82a101c6 0x6dc1938003069a 0x48c404823c824b) (w 0x264c22289e5184a 0xfe448a81d31306 0x23c014831901ae 0xc9c001834d01c6))) (q (q (w 0x49451b8539146a 0x1140db85330542 0xb542ea849481c7 0xd3409280e31556) (w 0x14cc193800312ee 0xb9a071c621036e 0x8e40bf412581de 0x25c444841b7824e)) (q (w 0x29541648a228407 0x9fe18a85088473 0x29145198bc90251 0xa862c186808253) (w 0xb2607780670405 0x15142a58129011d 0x117c07182ad0a7a 0x4a601486ed008a)))) (q (q (q (w 0xb9e0478b350089 0x52c28b84630be9 0x23c3c38b1915ae 0xbe60718129145e) (w 0x235432e834b060d 0x16c039806f1342 0x38c0948a2f011e 0x104c72c8cb8860f)) (q (w 0x27d41068307197e 0xbe43ed8d2b17d6 0x74c1738a410b02 0x23c075812901c6) (w 0x14e451942f9808a 0xbe434e8b5b146a 0x291217cc04501c6 0xc1e17c85430a66))) (q (q (w 0xc1c07182e714a1 0x1ca2173c2f90a66 0x1e240a281230e86 0x29a40798b371096) (w 0xa40228129145e 0x1b3400180e3011e 0x2fdc4d0865d01b2 0x28bc53486e703ba)) (q (w 0x23c02280e30252 0x1b9c00186a50052 0x366071802913ea 0x28bc5fb84451341) (w 0x38c04780450252 0x38c5208a6901b2 0x8f206cc4a50a66 0x1c5c3738003000a)))))) (q (q (q (q (q (w 0x219c3c489ef000e 0x278c66e884b15a6 0x15fc07981291792 0x27ac0228029011e) (w 0x1140478bc9094a 0xbe654d800381b2 0x6dc0708adb1d81 0x191c4c182130a26)) (q (w 0x774092800700e6 0x5240708ab6836f 0x332476e833a860f 0xe3c242882d0e8a) (w 0xa8438586090aee 0x49451d80070ad6 0x3843ef8129143e 0xa40ee8383109a))) (q (q (w 0x1ff454e87fb1532 0x2b5c3ff87831696 0x1140478e031002 0xa84303856a8543) (w 0xe0c04781dd0fbe 0x19742fb42a1808a 0x28dc0db89930542 0x23c0148a3b143e)) (q (w 0x12942998129008a 0xe06c800305f2 0x122a101c0730405 0x71c101817f01c2) (w 0x5fe3c088eb0246 0x37ac101c2510f01 0xbc08f42a181e6 0xbe143824305de)))) (q (q (q (w 0x2c208fc9a91271 0x1cbc16b852d08b2 0xf6c2ef81e50d9e 0xa8449f81190a9a) (w 0x23c01480450cd2 0x4a4512862112ee 0x2c422289988163 0x14cc06c8a371236)) (q (w 0x344448040b1887a 0x52c091806f1a72 0x7961f181bd028a 0x2b42150c34b1c7d) (w 0x71c67342d787b6 0xa8416b87e30246 0x1d5418f837303ca 0x106466e884b0f12))) (q (q (w 0xa402280f30afe 0x25dc047812901b2 0x7960588621087a 0x14cc0f284451325) (w 0x5fc5d641e5822e 0x5fe09181c70592 0x47c40483db1a15 0x45c5fb8a3b02fe)) (q (w 0x1c7c05881e50496 0x3640148045087a 0x2c604781290a66 0x11418c82a50c31) (w 0x36632785ff0252 0xb9c00184a50161 0x4a429c82388007 0x12942228045011e))))) (q (q (q (q (w 0x47e2998a348163 0x23a058c5390162 0x29540948a231b72 0x38c34e80450706) (w 0x2c429c89e9023e 0xc01481a91d22 0xbc18487208007 0xd1c4ca865d0696)) (q (w 0xb9c48b896b0632 0x28840478543008a 0xac2017c1290006 0xb1406c81a10d16) (w 0xbc2ff864f0462 0x11418c81f90a86 0xb9c00189170252 0x4a41318028805f))) (q (q (w 0x2cdc52340b18006 0x2a543ed8b190162 0x28840478a3301e6 0xbc4f383830252) (w 0x38c0018a51008a 0x19fc6f7402f8a86 0x3661c1856b0fbe 0x132c27f834b04c9)) (q (w 0x178c0bf8ba1132a 0x294402280291276 0x28840478a4b01c6 0x31740588a470252) (w 0x2914328823d0d4a 0x2c632a8003005e 0x391c1a88d5b0fad 0x2c418083db0bc2)))) (q (q (q (w 0x3174352823d0ca2 0xc64047813f1aee 0xbc522896b008a 0xa40d486550006) (w 0xa655b81488007 0x2732001c1d90005 0x199447b402f9d5a 0x23e1a2815e808b)) (q (w 0x2052058c3830ead 0x2b3455740e38006 0xf0c426411f871a 0x4ec09e88588253) (w 0x6a637189ec8343 0x1bac4c441d98006 0x57a0f2c0031336 0xd0460242318742))) (q (q (w 0x8f61a0815e8473 0x367a131cbdf0d8d 0x267a132c1f5061a 0x57a0f2c1e50dc2) (w 0x178461442a1907a 0x7960f28988854b 0xffa158c657089d 0x1322162c403072e)) (q (w 0x25461180c3009e 0x13dc066404f80a6 0x10bc5da842c8593 0x3b8404988930862) (w 0x157424e42d783c6 0xbe61db8cc285cf 0x57a062c6570189 0x366439541138226))))))) (q (q (q (q (q (q (w 0x177c12743018d5a 0xc5655b8bb2849f 0x57a190c57f1db5 0x61c0dc41098212) (w 0x2b4c20a41878376 0xc4e189815e8377 0x1b2a193c5771729 0xcfc0af43418c9a)) (q (w 0x7440758296867f 0x35643cb8184868b 0xeac0af43478b16 0x89e113815e869b) (w 0xc5a10fc21f02bd 0xcb40af43178632 0xcc6198815e865b 0x57a1c2ca8d02bd))) (q (q (w 0xe4c0af432f865e 0xe5e1cf815e8727 0x57a199c33302bd 0x43c0af4335866a) (w 0x40e081815e821f 0x57a080c10102bd 0x4340af4105820a 0x45608a815e821b)) (q (w 0x57a19ec33d02bd 0x88c0af43438686 0xc46188815e8447 0x57a1ccc39902bd) (w 0x8940af439b8736 0x8a6114815e844b 0xd5a115c22b02bd 0xc641a843578632)))) (q (q (q (w 0xd5618c835486a3 0x8b21a9c31906a5 0xca40af422d8632 0xe7e1d7815e8653) (w 0x57a1d0cbf302bd 0x31540af43ab9906 0xfde5b0815e875f 0x57a1fccc9f02bd)) (q (w 0x32540af43ff9922 0x10b65b6815e881f 0x57a217c73f02bd 0x283c0af443198e2) (w 0x110e3b1815e887b 0x57a1e7c3cf02bd 0x6c0af44459afe 0x1126594815e8037))) (q (q (w 0x57a227cc9d02bd 0x189c0af445b980a 0x11ce690815e88c7 0x57a240cd9502bd) (w 0x23740af448b99b6 0x12764c7815e892b 0x57a252c96d02bd 0x39240af40a5814a)) (q (w 0x826104815e8997 0x57a266c3191ca5 0xdc40af44ff9112 0x1426586815e86e3) (w 0x57a289ce8102bd 0x2bbc0af454b9d06 0x1546337815e8a9f 0xeca237c46f02bd))))) (q (q (q (q (w 0x215c0af43b38632 0x1596578815e8abf 0x57a18cc3191199 0x30ac0af45678d32) (w 0xcde19b815e8ae3 0x57a2c7c67702bd 0x24140af442b8856 0x13b6276815e8b47)) (q (w 0x57a0b0c16102bd 0x8e40af418d831a 0x28fc0018a3882bf 0x7562ff81d48473) (w 0x97612e8c7b08d5 0x1142191c20f0645 0x12ac30f44518006 0x256a255c68b0d96))) (q (q (w 0xc02245c78006 0x1bf418886d88ba3 0x178610683348ba7 0x178e1d08c5f06e1) (w 0xcca2fbc3c107e1 0x203a1ccc3110732 0x1f34516402b8056 0x182e1bc87dc8bf7)) (q (w 0x2ee0c680bb0741 0x63605f8d8707e1 0x17162e285931a35 0x3ae42cd8b591379) (w 0x18460f38d748b37 0x1ca20fdc1fb09a1 0x210a309c6fb0baa 0x11d44914627804e)))) (q (q (q (w 0x193e36d89dc88eb 0x1812328c7b90f21 0x3fc24445bf8b7e 0x33641494605820e) (w 0x16d43f44655951e 0x196e2fa85f109c2 0xb1616283a718f1 0x326a1d3c451149d)) (q (w 0x13ae273841909d6 0x1b0a32ec65b1135 0xe9a332caa317da 0xe343a4466f95f2) (w 0x19e636e89d28cef 0x187a340c01315e5 0x273234ac68d0452 0x14c468c46998dbe))) (q (q (w 0x377c538469b8a8a 0x2762353c2330476 0x1ace53886b18dd6 0x12e235cc6e9149d) (w 0x203c01582f50156 0x89c199402b83d6 0x8a41994227869a 0x12a627384a885eb)) (q (w 0x12e624e80930315 0xe0c1f9829d164d 0x4f609e8d8c853b 0x29e2367c0f3048d) (w 0x43c0cb46d98706 0x19fc19b46e58126 0x1c660798c0e8e27 0x56603a813902b1)))))) (q (q (q (q (q (w 0xb9a390cd570e6d 0xcca173c4c10706 0xc041ce472597ca 0x13cc3478b070e77) (w 0x1cfe06e833289e7 0x352a10bc0f9042d 0x1d4e6a3824f073a 0x12fe23684bf17c5)) (q (w 0x3aa2382c7050a2d 0x189c2c580ed03a2 0x22942ce81ee8eaf 0x271c16a86010ba6) (w 0x3a4c21e84cb0d4a 0x2c120f7c5cb121e 0x38c54247638b3a 0x14bc2a18d1881c7))) (q (q (w 0x1dc66dd85108a87 0x1b9c542844d0fe5 0x9c29c8450889b 0x1e46375823888a3) (w 0x1b842a1844d08a2 0x24440018e36889b 0x150e376866e88a3 0x330a2e1c5c31221)) (q (w 0x2c2c63685cb151e 0x150c4be844d1d72 0x23ba226c5430a72 0x1132266cdd1099a) (w 0x88c19a444d8dc2 0x3b46c8479b867a 0x1f365ac8c128f5b 0x271c300836916f5)))) (q (q (q (w 0x3a34661824f1926 0x1f2c1e88911137a 0x1c444be859b0f9a 0xf8c3488689096e) (w 0x5360a6852c86d3 0x337420c86391895 0x1af43a08652896f 0x20403b8a148b37)) (q (w 0x44416b465383ca 0x30c053817885af 0x190c47641798326 0x28745b5471191ea) (w 0x18e45ba449b8936 0x1f3e2c088d88f9b 0x1cce08e81270e65 0x2c721eac3d51395))) (q (q (w 0x28c43e43498692 0x2a0c2bf82388fab 0x24923ebc6210006 0x272a3eec56f130e) (w 0xcfc4f947e396a6 0x31321c6c38d0712 0x20ba194cad50652 0x5142bc80691992)) (q (w 0x1fd63c38ad70296 0x16b2390c4130e41 0x1ff2247c487091e 0x104c28a47f988e2) (w 0x11c2344515952a 0xbc605582f0808f 0x2a7444f88030eb5 0x11a644e8ad7112a))))) (q (q (q (q (w 0x296a26fc5bb09bd 0x20564e7875b8dc2 0x1d6a410c6e7139d 0x7923adc9cf0a82) (w 0x1b844e7482784ea 0x14ec3ad866e9057 0x8c419a475b8cde 0x20d636a832e905f)) (q (w 0x792184c30903c9 0xc4c1984839844a 0x19244e443138202 0x27245bf875e907b) (w 0x10ae1cb842a907f 0x19e2421c53f0cdd 0x14d44e5484d8dc2 0x18f42e0484f8dc2))) (q (q (w 0x23042738071107e 0x274c26881fb037a 0x15fc72086dd1392 0x794370883d109e) (w 0x139c038875e8b83 0x1b842e0864e8c7b 0x17063ad866f1086 0x2812327ca190525)) (q (w 0x170470c8ec3089e 0x72c5ca45c1867e 0x15bc1b985af0bbe 0x375c34081cb96ba) (w 0xcfc102821f03f6 0x81668f85091c32 0x8141a486591099 0x8163ad85c10cde)))) (q (q (q (w 0x384c00b815309a1 0x54e2e0820500f6 0x1e6c0fd8dd70395 0x54c006810d0856) (w 0x347c33785091c32 0x54e502875b0b82 0x72e50f85811225 0x894331877d04e9)) (q (w 0x54c5154205892a 0x4cc09c8a14844b 0x9d632384ea8267 0x89633785410449) (w 0x15044be839716b9 0x20a40ae87ea8693 0x96423582e5087e 0x794538823b00e2))) (q (q (w 0x1c3453382051bba 0x1ee454e8d831696 0x21bc433886510d2 0x163c273820d0bde) (w 0x2f340a788d30c6a 0x1c8c41984d103f6 0x25f453b833f000e 0x70424b85af0b0e)) (q (w 0x7920aec2b9083a 0x88c0e0ca6704ea 0x234c368858f07f2 0x285408681fb083a) (w 0x251c0ba848102ba 0xd242ef85d5134a 0x161c29a8b0f147e 0x203c70c8923151e)))))))) (q (q (q (q (q (q (q (w 0xe8c11883970726 0x25f43ad833f06e6 0x19bc112854113b2 0x174c32a415d82a6) (w 0x219c6c18a670452 0x6f42d785230bde 0x15fc2af84e7106a 0x234c19f844f1c32)) (q (w 0x25f4268814f03f6 0x5d62a08535147e 0x2d7410f82290381 0x234c2bf855f02ea) (w 0x13440fd8e19029e 0x28fc4be833f089e 0x57458785410a6a 0x19bc3ad8153044a))) (q (q (w 0x54e1c48b88829f 0x234c4918389183d 0x1fca0aec1e903c2 0x3834469417588b2) (w 0x21bc491880303e2 0x7060de8ddb02a6 0x386455d836915c1 0x7061e081c083f7)) (q (w 0xb6c5548da111a5 0x248c4018d691c1a 0x7046ed815310de 0x7341e081fb0afe) (w 0x26942d789f313b2 0x16120a9c5df128e 0x299c4ec81fb0afe 0x251c0a981e508e6)))) (q (q (q (w 0x54e4f985af0bbe 0x7062398d8314cd 0x360c5338ddd0d65 0x27cc6ed88670afe) (w 0x7ee0fd89d8840b 0xcbc36b81750a59 0x1fec11f41758272 0x1f9454c8a9d15ae)) (q (w 0x952112c57f0fc2 0x4b45e7806b0046 0xa4453340238676 0x8d453887c31bba) (w 0x1ffc3d980230476 0x196c11f882d1136 0x73411283c11b02 0xec53b8ad30a22))) (q (q (w 0x8e2bf8a9d1b16 0x35a444d84150fd1 0x362c011886f1006 0x15fc0038ad3153a) (w 0x19746b4402394ee 0x8c3fe88671206 0x16f42da81751592 0x29dc00381cd040a)) (q (w 0x27cc0fd857f13b2 0x21bc1c681828047 0x136404a85f51246 0x6e406580c31c8e) (w 0xb6c17488d3014e 0x360442e85f080d7 0x362c0dd8210825b 0x219c4018a9d19be))))) (q (q (q (q (w 0x29dc003812d10de 0x3ea096c57f0e3e 0x158c67580d30836 0x303467d886715a6) (w 0x2b9207dc57f0be2 0x19f416e83bf046a 0x369420d8df50712 0x1e842ae8e011b16)) (q (w 0x2b4c54e851119d6 0x3ee07d847d0afe 0x6e406583051c8d 0x36cc26c88d3014e) (w 0x3ec09641758bea 0xfc207dc03b14ee 0x1c405f406b80d6 0x28405388d305d2))) (q (q (w 0x136c03583b70372 0x219c401876b01f6 0x4fc656817510de 0x27cc2bf83a70272) (w 0x1ae5648947029e 0x32c0b884f11221 0x12746d080bb014e 0x75c0ef892311a6)) (q (w 0x32b40aa815700d6 0x14ec52d8b0f13e6 0xe9c4ec8535147e 0x632035c947029e) (w 0x7940ae82e900e2 0x219c401876b0382 0x77c2738db310de 0x251c03585b711a6)))) (q (q (q (w 0x27cc0fd857f0046 0x14d451f81530272 0xe9c587853b14b6 0x302c1b84023829e) (w 0x2d5a035cc59093a 0x325c1fe40a1934a 0x53a05fca8f0526 0x22144e740fb9cf6)) (q (w 0x54e0018eac825b 0x79207dc14f01f6 0x18bc4e9407b80f6 0x55633581e4829f) (w 0xe9a0abc6eb1239 0x57637781530a82 0x276a0bac4770471 0x1a3436341839256))) (q (q (w 0x6ee50289d8831b 0x7920e0c6e10fe5 0x1b3464941fb84e2 0x2052102c5db1aaa) (w 0x2bfc5e642118006 0x1aa415842258e56 0x1bd42ef8728846b 0xef417187c4847f)) (q (w 0xf1c24883ef07e6 0x96618182b684ab 0x23ca138ca8f0801 0xb9651e893d038a) (w 0xcfe46586df11a5 0x23ea0e4ca1b0391 0x23ea1a4c947038a 0x2c820e8c92303a2)))))) (q (q (q (q (q (w 0xf5a1b4c4f90cc2 0x6c40dc80c3012a 0xa8c4368075014e 0x4c40f889570752) (w 0x5bc23f80c28363 0x29c0ac8ae70312 0xd4c629886d00ea 0x6c44ab813103e2)) (q (w 0x115c3d440c3826e 0x1d40bb8e33059e 0x21b414680ab012e 0x4243728191032e) (w 0x4c42a080c3073e 0x4dc2eb81f112ae 0x181403a8a188187 0x6bc0c9818f073a))) (q (q (w 0x1c6a0acc09703e2 0x7c42fc4177996a 0x17747198075012e 0xbc41a941af8bae) (w 0xa8c03f8541073e 0x6c609b81f118a6 0x63c0d8816d10d9 0x255c0d786050322)) (q (w 0x1774719809703e2 0x5440bc41af8bae 0xfec07f860502de 0xea44fd81ab0326) (w 0x38cc04b8159035e 0x175c0f889570bba 0x5bc0c4864e81ff 0x30c57381b90c2a)))) (q (q (q (w 0x255c0858e3101fe 0x29c03a813503e2 0x370404b8c868217 0x30c3b481b305e2) (w 0x7c42eb80ff0a7e 0x255c085819100ea 0x1a642a489d880eb 0x1d603a810b9c62)) (q (w 0x41c04982f10321 0x4c4061886d010e 0x255c03a810b01fe 0x1664719407583e2) (w 0x169c06b40c38b52 0x3fe2ae832681af 0x1afa083c0031101 0x19b40f2410b920e))) (q (q (w 0x384c74484508263 0x32b424684890926 0x5464b281e4826b 0x1ce20acc0fb0e11) (w 0x7c462941798416 0x64624389c08313 0x33620c9c4f704c9 0xf6420e41ab87b2)) (q (w 0x6c62d8844e835f 0x11ba0d9c0fb11c9 0x191c12f420b8d36 0x99637a8e5a84bf) (w 0x20a2146c1c50bed 0x5c0b042a38ce6 0xae118802a802f 0x2ea0b0cd130c4d))))) (q (q (q (q (w 0x3425c40bb83c6 0xbc60f185e2801b 0x65a193c643097d 0xd3c0f240a98152) (w 0xbee17d81e4869f 0x79217ec2fd03c9 0x87c0f242ff85fe 0xbbe17781e4843f)) (q (w 0x7921c6c66703c9 0x19640f243938cc6 0xd2e1a581e4877b 0x79219ec33d03c9) (w 0xbcc0f2430b8616 0x21e04381e485e7 0x792042c08503c9 0x1dc0f240818102))) (q (q (w 0x1f603e81e480ef 0x792111c22303c9 0x90c0f242418482 0x91612281e48487) (w 0x792110c22103c9 0x9840f2426784ce 0xd0e1a181e484c3 0x792047c08f03c9)) (q (w 0x9ac0f2426d84da 0x9ce13981e484d7 0x2dca0f2c26f03c9 0x92c116426f8496) (w 0xd661258358845b 0xd5a045c24b0115 0x92c1a843578496 0x92e125835286a3)))) (q (q (q (w 0x186a1a9c577199d 0xb3c13743d79072 0xfe60318df6859f 0xfee20c86431cfd) (w 0x18aa1ebc39307ad 0x10443528207081a 0x1c1453c420790be 0x2b4c07984190f9a)) (q (w 0x371c236440d90e2 0x209c61a805b0f9a 0x41e0838a148823 0x375440680430531) (w 0x1cc1098c2d04be 0x81e1de82068087 0x225454e855d08d1 0x227456b85f50982))) (q (q (w 0x10560fb8ca08533 0x105220ec1dd0551 0x8840f2442b8616 0xc2c164444f85fe) (w 0x18cc13783bc8593 0x324c35286cd0c56 0x1b44087822684df 0x115e1c986c4844f)) (q (w 0xfbc234c8170ff9 0x1f043c6816b06be 0x17d42b084c1093e 0x3920b5c5810be2) (w 0xd7c15e829b007a 0x1e241f783f30296 0x5ac43780211006 0x27cc06a858101da))))))) (q (q (q (w 0x2a52072ca1314ee 0xc53640ed9882 0x14f44f1416b94ee 0xff21afc11713ce) (w 0x57447b446d867a 0xbfc413446f8006 0xbfc179829288e7 0x30841fc8b7688fb)) (q (w 0x1f1c4ec43f98c8e 0xdd41bf87b107f2 0x2a4c07c8a7701ce 0x18c023825a81cf) (w 0x2e12023c81f0f62 0x84c18e87d9186a 0x39e704800701ce 0x4fc6e58a3f161e))) (w 0x1f3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,8228216236355917185054),(3,67),(6,631411987850383259507547480116),(7,119860593524869),(9,1148524020670759033),(10,119860593524871),(11,631416521322206814367086944308),(12,119860593524883),(13,959348643239198748),(15,1261025489527685125),(16,13023815693936053395461),(17,5172628524015820398903995317010484),(19,16979255381),(20,983009018693486852242999001106),(21,547232368628052524075070922804),(23,15436791862),(26,16711753921),(31,6653437518339196800118881595760708),(32,4685909879624235917343),(33,284377895766299539827196684444626906325016880376594436),(34,15436283928),(35,125732122491488924701327367),(39,569512871704852527901645709457),(41,126457260597391),(44,59848285179029953738506375),(53,5172529480954918044955637892317236),(58,76472675374176390186410038),(59,79723788034088),(60,108312969494662),(61,84121834545192),(62,110510113611816),(64,79723788017704),(65,21542936680),(66,84121834528808),(67,84122371432488),(68,9150490359409638965264),(69,7379382251952721133609),(70,1207024624592855044),(71,136901613223976),(72,2576106207839370768051042945015828),(78,527424421231330254857652379796),(79,139105000005852),(80,77078356169957470822301816),(81,15089819494550180372486),(82,136904768495668),(84,341682879392931493082508766533165083951244),(88,4612100385331395076128),(89,515045321926098099812703469702),(91,207993875794555023565875363844),(93,5172564143275981133106339327909940),(94,15436791929),(95,631424985020559845970735890594),(96,1531345376119529545),(97,1139532215585316918),(98,1148544913673625776),(107,1139532215585316948),(108,574473397570080692081873297440),(109,7748474768760792842387),(113,139646433427511),(114,22655416413519708907631435691055055124420672806925),(115,614054530986762204219399643177),(118,3579051189256885346329),(120,1044962121573064870),(122,17614096561584327188257083269163991089),(124,614064505325822364451917439017),(125,12953264180),(127,14020088499305101885472),(128,84122639949876),(129,86321663205428),(130,117107988783156),(131,80273342496888),(132,86321931657268),(133,30528955852333008231235601),(134,84122639835188),(135,86321663090740),(137,117108525670452),(138,117107988668468),(139,16711688264),(143,563000534513197081),(146,3726571094801333297157),(148,38385793119740276307656724),(150,15436873824),(151,2398355975300804935697),(152,15638011944),(153,9150553418602596302968),(154,9798992004),(158,8191322758109539328135),(166,8191322758108935561369),(167,17047535718),(168,16711688232),(169,2039895),(170,16712015912),(171,126454306627612),(172,869264005636980760),(173,9224385467181551575197),(174,2039961),(175,9408960980012831604788),(176,3210116292387920879638),(177,13023964332519596982357),(178,70126147164364328548991125),(179,564538440425052069116923682841),(180,136894969708568),(181,8053940326),(186,14228062292),(187,76473265985273360310304932),(188,1139536613296578748),(190,4021840607618468773892),(191,20771337619650504671431755893536186393),(193,1148535016726167606),(195,67102393467518591308046478),(196,6789108968389319204997),(197,7637744768021773295756),(198,1071982619355644077),(200,1040457422635442381),(201,923344037020311688),(202,10367633169960086642720),(205,62644372528673860516952405679890702344),(207,86440004095051986280595478),(208,7932964730244871258176),(209,25692072022796618007052313),(210,1071984268623061157),(211,13909408034862441865241),(212,126456723136576),(213,1148524020469530799),(215,140204511338671),(216,1148557006153908276),(217,106106496385048),(219,20771337619650504671476792990126907417),(221,17047683126),(224,16644882487),(228,1008893187613794337),(229,7822320292946741272648),(232,9150287705672744706081),(234,1040457421494190213),(236,136902083600448),(242,8560081975006121230376),(246,8194885793540530675556662273974297),(247,631425893006363291231953633332),(253,8560118003803140194344),(256,954875284611965093),(257,1265580221278101524),(258,1148545463832207567),(259,8523053361275547402280),(260,9408839381174766108724),(261,9408979014205167648820),(264,15503982688),(266,1148557006153908386),(267,1387164216272003077),(268,10367430497531830239240),(269,9371648620262064889941),(270,49187358565167906820731697376048496644),(271,95118829191208),(272,125905692565544),(273,90718635196456),(274,792358703388087829668523679776),(275,1130498624762978356),(276,125905692565556),(277,125905155432500),(278,774709854475821097),(279,41874982203579477561631076364007342216),(280,106115556941876),(282,1040449724912885926),(284,116556286443604),(286,136902151184436),(287,1148557009174061215),(288,96218475716648),(289,127005338427432),(290,127004801294376),(291,10330505479785952739345),(292,126455515504777),(293,1116998273119723561),(294,257506036793998641153001570312),(295,1148536114023514271),(296,1878069770600488980),(297,207993875794555024665588318212),(298,1012731670886960647221872500768),(299,1711436585125814331),(300,8707732500884695056524),(302,446499651663900788226638423720145010892808),(303,89464237222577361268318233),(304,101716034101288),(305,14020597467091594879068),(306,9408979014206577189026),(307,101716705189928),(308,702640713217089569),(309,6789194543930004275240),(310,8560118009300832780328),(311,9408879931164873572486),(312,77076142290418560287391904),(313,8560118009300832550952),(314,30528956027997586175893521),(315,9408974512256620175567),(316,1531277205459083284),(317,10330424401798990340103),(318,10330559509787811454981),(319,1017926779175133331),(320,980563370873363775201135149088),(321,240188780772654411993527296020),(322,311992928758686608703401328670),(325,13422616648),(326,11806208971389683359769),(327,1148557006153949346),(328,37782658519626953905217568),(329,102266259734690),(331,96725429056282854917668884),(332,7646777934906457516293054781685792),(334,114859759342582636816474144),(335,1878069770264682541),(336,846777896961876020),(337,32946918338680239438708780),(338,77076658808251026444042385),(340,4464580475937112850464),(342,138555176222792),(343,7896071240446439505981),(344,1071983719337238694),(346,138554371768461),(351,99135754568056224505602065),(352,1148548762098712766),(354,9334921797191058325663),(355,631425288912419899384035377314),(356,7563885725885284810792),(357,1035937873579024438),(359,105014568730665),(361,262470492295739760873408970758),(362,1148557008100360354),(363,532378599793567362925697572997),(364,29319587432472646057697300),(370,1008893188150665249),(371,63144820480370397701593152072028954656),(373,32038674262801896899411984),(374,1148548759816642722),(375,106114751782952),(376,5172559195142712139902418035023924),(377,11879702568),(378,8449455560357066211380),(379,1139536612759576738),(380,140204712902719),(381,106114751766568),(382,97318390079528),(383,11879686184),(384,1148555359772344495),(387,8052809881137044388154088483897365),(388,12953460776),(389,11879456808),(391,66498484090639526938181777),(392,12550823988),(393,828752501658509364),(394,8052809881137044388154088483864581),(395,102266595065909),(396,9298276022415904407605),(397,8782540869556344792471200375939080),(400,15385147560759206092853),(401,11363464594522804396052),(402,18740379517029239962648584),(403,812125239503877955159625072648),(404,76473745600614878980382772),(405,37782658542155949306093600),(406,846777896962129972),(407,846777896961998900),(408,828760198978109492),(409,846774597487591476),(410,846777896022474804),(411,8781713155606768681012),(412,1265562078530674713),(414,106115287646248),(415,136353804320784),(416,1062976521022079152),(417,101715093651496),(418,96725429056282854917644313),(419,37782068079683264107937804),(420,9150296712871999447073),(421,136902151184424),(422,103915459944500),(423,136901614051368),(424,864792843481686057),(425,12987070831177366765599),(426,1116998273120534581),(427,1116994422614433833),(428,1116998273120534569),(429,1135037413527888044),(430,29319919473846178935898120),(431,136894969610304),(432,563016480854868028),(434,544759509646406076895413239941),(436,1139541562978214089),(438,136894969708616),(439,1010191112170186327141122588703),(440,77075441242078467832651828),(443,435579043268545366038795617218795504050182),(446,10920940888539839766533),(450,828757449729155124),(454,136904835899432),(455,871608923411475773052359835680),(456,4464580457792821968916),(457,15638241320),(459,106115557072948),(460,842263300809064500),(461,139100906020916),(462,1139514621251829917),(463,139100905775156),(464,851275997957562420),(465,139101174472756),(467,14362280022),(469,846777894210412596),(470,127008962699471),(471,1139511872674177076),(473,7084410015748688412725),(474,9408974489714014150812),(478,15638257704),(483,11806488200064071442464),(484,38385793119739175319576596),(485,1441187618040832017),(487,77077212206070737614905396),(488,9335169515514951745656),(489,206716306792489),(490,1135023660840230966),(491,1031448572635545640),(494,140203236532443),(495,10330469445491778330632),(498,126456722620471),(499,106390084249001693230407705),(501,25692072022792769380810781),(506,140201625657503),(507,1139514621251829812),(509,4464566979983315640356),(511,1022420481855488052),(515,126454038732824),(516,1148545462221480112),(517,1031444175731146949),(518,1032479775496354295908254785561),(519,1022418281489924148),(520,38824794879627280103624703397362798814687394299944),(522,8301827553025110147208),(523,1044961021591396497),(526,36573843402994766131363865),(527,2398355975300804952081),(528,4464580457792821952520),(529,12987070831177568526368),(530,15975119076206586167301),(531,11953940565911115702276),(532,127008962617545),(533,8301741978034784763944),(534,968361341596360756),(535,7932667473422172209204),(536,140204712501300),(537,1026937276964864197),(538,954875284611965060),(539,1026932878649892996),(540,1008922878186553431),(542,9408979006505968984116),(545,8117535783463230349364),(546,1139542110049198132),(548,1139548159778988084),(549,36890438121090861197796418195944579080),(550,139103321989175),(551,8560320669634796781608),(552,981897982155620454),(555,8781713154505847472168),(557,9408708773485896532020),(558,1035941177416278150),(561,9408978994413287260212),(564,1445708812404367385),(566,7121298999746991915048),(567,16710942744),(568,229254349103124),(569,8560118007651430891560),(570,136353804419100),(571,14227923028),(572,11363577191111498047513),(573,1531274456545304595),(574,102266460979240),(575,102266460979345),(576,968358592548855860),(577,1139538262832316561),(578,15053020595190753755202),(581,8449437545957482864692),(583,1008927826794635420),(589,3925101313739088668212658934113614508121653279),(590,77075551877505264414498868),(592,1139514613868970012),(593,126458199482470),(594,1139536614906896436),(595,67798335410197147198151780023988142124),(596,12986944728737325260817),(597,1044961021390094500),(599,1044961022799651021),(602,116561655931021),(603,31133566511757490439618580),(605,7674624745370176069774),(609,2150158270771006118239077379776518),(610,12987070831177568362525),(611,1067478469435760772),(612,1035942826683719814),(613,77078356052838589326934068),(614,954848893110493205),(615,84628386289094863456772113),(617,29319845655362828647956497),(618,77076954032733892203765910),(619,1711436583582441549),(623,12987079838376689000465),(625,2535563669436711720926666868187157),(628,871611341004838065631303827472),(630,77076142272396464391069748),(633,77078356178946527195316381),(639,5608481308422950846488),(641,1148538315798208669),(646,999917329072046230),(649,55617007907890002828402740),(650,59542991199769006644076564),(652,20771337609743357579739415999789916185),(653,9335011874131408052381),(654,16912449560),(656,9335047910077265846336),(658,2793753),(673,1753143),(675,65976335400984),(677,5497733288886905765916),(678,1148555358362935455),(679,846777895552704564),(680,631425893043243255935704252468),(682,16644751446),(690,959370087072161844),(691,8449626711987856973876),(692,10330559516384881221654),(693,4612172442925433061408),(694,1004404982089474194),(695,954848891298914397),(696,1044961022799355956),(700,12986944719391476154397),(710,119688268305299409180672066),(717,3568500369119495685656052648375407914512433158),(721,127008962355252),(731,6789117975588439728263),(735,4685909890617405841433),(737,74961702855361106359713912),(738,1148541614735728785),(739,136903559659575),(744,16711352344),(745,1148542163887808564),(747,1139531116677685405),(752,846777894947946533),(755,154487558414404),(757,981897982156210240),(765,693321382779867144933582512148),(768,15436906723),(773,15089999660526313381934),(774,16644038776),(775,702608274738290709),(776,1013431975707664541),(777,140203706245335),(785,11806208971389616332832),(786,11806208975237504294929),(787,8322211925),(788,19647073881740212246355976),(797,139102986657980),(798,257520848017068507604126605329),(808,589386341539979826604579982953533270966276),(809,9150242665829321605160),(818,77078356124920376177696930),(820,37782510914143669815861273),(823,1753174),(824,9150634525732254580777),(826,10330361346456203501573),(827,1878069767647240212),(828,15436030006),(829,2109610781212689651809977171755033),(833,4612122911576070422557),(834,12987070831176628543513),(835,9335092958719869878472),(842,1044961020786090036),(844,14362288182),(846,138555176222816),(848,71636566447463096423882820),(849,1148524020469325969),(851,77078171616883458881953831),(856,16643981415),(857,16644882552),(858,584371778990724007074964283556),(859,1139547607807819828),(860,136353804124263),(861,1148546011037573282),(862,10330415394599735599109),(871,84627943648315083336130577),(876,15385147554160794050585),(892,23690420328),(895,557131355138412077890201370652),(896,208919893876828),(904,8412616101108034379800),(905,8781690636507978506292),(907,7140101458947501073167453675315225),(908,841870561897736548819130556441),(912,3995949158008944925021685810438169),(914,841856052795360005665344487476),(921,14351864157159685283844),(922,17047715964),(923,96718751479049958212427805),(925,631425893818069566222582956189),(926,8227810860160369786912),(927,846774597486805013),(928,1823994134176776196),(929,9298163434072474353694),(930,1842008532686258180),(931,229254349103172),(932,229252201357332),(933,8486403077402872586264),(934,1751958533056086060),(935,1071986469257322701),(936,99135754459968181027012613),(937,9408979006505968984221),(938,3547445),(939,3210116310531607601177),(940,9408839382822892593309),(944,129757876101284),(945,139103322087612),(946,983009019136208714960300400665),(947,17047535671),(950,19647332235236435579551764),(951,6004316231099598000573751083728900),(952,227806659595640129534912806932),(953,14228070484),(954,4685968444011913281567),(955,3350805),(956,89464311009554755215458329),(957,1148545463832150192),(961,3449113),(963,3514649),(964,3547417),(965,99135754491495030840303621),(967,8194885799887723414043628885344281),(968,116556286296119),(969,1148538315932745878),(970,3514653),(971,3547421),(972,869299194304897169),(974,45943793268270233488375861),(975,3514655),(979,3350821),(981,4464440867097980248089),(982,13171430178925127639065),(983,1148545463832068262),(986,3481897),(987,1261083214357930004),(988,3547433),(989,14352044320389790793794),(990,1148541614803247264),(991,1783483730447679532),(993,1819512527466643500),(994,1842030525603495980),(995,2150098843603716459575852614696964),(996,12130544221903226470881691335905116169),(997,9335169515514481582200),(998,13134568225872584286281),(999,5756068751473296187416),(1000,257515709381282286892631638024),(1001,1139538264174731440),(1002,13318932063474063417350),(1003,9298199461219823001693),(1006,1135023664799686749),(1007,4611978786491584512032),(1009,954848889419833398),(1011,3547447),(1012,14942340130748496445506),(1014,563003284097843229),(1015,139101979811997),(1016,869299194304913553),(1017,136354877866039),(1018,583945645280939089262663028902021004730388),(1019,9408879931166014644374),(1020,176477790969876),(1025,3547457),(1026,1117012568382709880),(1027,1387177410411536413),(1028,8228216247351033626654),(1029,3252549),(1031,869298643609600052),(1033,1441255788969967648),(1036,869298094524833937),(1038,11806353092076257116189),(1040,15033426016),(1041,3481929),(1042,1139538264443338916),(1043,8560118009300698333224),(1045,15033376864),(1046,14610298737421724516418),(1047,7121271964953813876788),(1048,3318097),(1050,1022420481855356980),(1051,9408979005958091751510),(1052,125905154768936),(1053,122408425186410819356295234),(1056,869299193499615293),(1058,16913186940),(1060,102762421323924269041098781),(1062,1884281),(1065,14610298723676822274079),(1066,1004420922859765790),(1069,1135026966690889852),(1070,2555846082063747991168796903096350),(1073,139103590383803),(1077,9408879932814342496418),(1080,3416421),(1081,1265545583842869270),(1085,99139259467444627830022169),(1089,14020088499304699371552),(1090,126458870366263),(1093,176477790969924),(1094,1139538264443191472),(1095,869295894025199773),(1097,990910129817288852),(1100,564564738362135384879714967593),(1101,14905446628855839596585),(1105,1387164214594281513),(1106,1017933926738911410),(1109,1878069770868924493),(1114,76473265962750964663812252),(1116,11400650843037771669577),(1122,140204712960220),(1123,15385147562956887072809),(1124,1044947826982125741),(1128,15385147562958632165449),(1153,11806479192865621934111),(1156,140202430939295),(1159,140204712927439),(1160,1117012568181407864),(1167,24483625863555102978187268),(1168,7674633752569565028492),(1172,99135643833552435346219033),(1173,140204712829133),(1175,9408807857625500999837),(1178,11806479192865823432736),(1194,36572699560733811843211284),(1196,1035953266741813289),(1199,1878060425221546020),(1201,8523364151436311257238),(1203,7674638256168252850309),(1204,6653432566578965862610439078215684),(1207,1071984270032773325),(1209,9408902454662783434928),(1210,6862963503626974257287),(1213,15301861476),(1215,12885893184),(1216,4464580475937247166496),(1222,27808430090378922017587208),(1224,8412152194057900466201),(1230,99135643779503741924089881),(1234,9408956492909435781240),(1238,628933991856331618599284678697),(1240,4611924725152235003912),(1243,125907840344240),(1245,107598235323379624643567657),(1247,127008962617540),(1259,11806353092076257017881),(1263,17047535742),(1278,3579091735397427044381),(1279,1026930674324283446),(1281,900806791725064255),(1282,2080889),(1283,77077323003645814291841183),(1284,11806479192864682352657),(1285,2398346974700163596320),(1286,2150158270771006118226982751887364),(1288,29319845686869884097708052),(1290,1116972980930379896),(1294,12986944720490987782175),(1301,17047683192),(1318,1265580220472336404),(1324,1711436585126027349),(1329,881501563393400291938766487556),(1335,1035941177416278183),(1340,1878047777884643353),(1344,309521583554013555853260726297),(1348,2892057),(1351,1148524020670759074),(1352,10921215611965601529864),(1353,3726625148993387438100),(1354,1387155418501259289),(1356,3383607),(1358,3416445),(1359,37782916796576829731733536),(1363,140203706269907),(1365,140204713017564),(1366,11437274089914821238809),(1368,126456656355462),(1371,14647043593583743614985),(1372,1067469668241670228),(1374,9150310206077084893214),(1375,27807507699133690547486740),(1376,257511175503540295367743766536),(1378,1148548761762881695),(1379,4464440851152645595156),(1381,139653278392420),(1385,3416405),(1386,9335174023512558469308),(1387,3514721),(1389,2535558721303479567159450793091080),(1390,67102393472023290916814995),(1391,3449173),(1396,139103590645948),(1397,262470492037476332793191841836),(1402,1878056573507805204),(1404,1753209),(1405,122105418783588687511167017),(1406,2150190453584585897409895756611588),(1408,105015844151461),(1409,3416373),(1411,139101979771037),(1413,139102986444973),(1416,1139536614907257008),(1417,126456723087424),(1418,9408965504507206557855),(1419,14362288214),(1420,3514709),(1425,1139534415481462938),(1426,10330505479785952755729),(1433,563000534983155732),(1434,563003283292266521),(1437,7121289990347775271057),(1438,250091696365773224897927086088),(1443,11806479192864883712025),(1444,1878069770600489028),(1445,3449161),(1446,25691887514808089223266312),(1448,257520848090832965900962103304),(1450,12581147876616525348872),(1451,140204713033950),(1452,140204712845519),(1453,68725181423645),(1454,1148539963723579554),(1455,12986944728737324933137),(1458,229256563753020),(1459,194072191664188),(1460,4612122918174146920480),(1467,89464348029142593159110694),(1468,1139531663682060445),(1469,1139534965237276850),(1471,1026930671908069430),(1472,4612140932572992053308),(1473,563000536661000252),(1474,13134536690777708732457),(1478,7674714813513627435144),(1480,8412616123095850721344),(1482,4612122919274463854624),(1483,130857454665901),(1484,1148555905367113890),(1485,584377824689800799288105926788),(1486,15033172055),(1487,139652204494903),(1490,1022438075987951764),(1491,626468995062089370050976153762),(1492,3514697),(1493,562996686692261908),(1494,10330505466592283009046),(1495,12987079838376688607257),(1496,12987070831177568067609),(1499,1261090910939324424),(1500,66498779238544706290983045),(1501,77077212197062438848536726),(1503,10330613570575056158737),(1505,563009333223923780),(1507,4612100396326712680473),(1508,4612122914324849532953),(1510,130857454641328),(1511,1787965337157812228),(1512,9298230997419579277484),(1513,563000535318700052),(1514,3726656680787848798228),(1515,864776896871931929),(1516,1148544911525945506),(1518,154487558414356),(1519,208923115102300),(1520,240188780329932554224498057238),(1524,1589824000480419869),(1526,105016045478050),(1527,257520848017045989605989679112),(1530,2531609),(1531,3726625148993387438105),(1532,1265558229099126809),(1534,1878069769794920477),(1535,71334187369106840803901585),(1536,71333560125763489279221905),(1537,1139534415682314385),(1540,29319845686869884097691656),(1544,1148557008570163254),(1547,176480005619772),(1548,1148555359436914878),(1550,14362337334),(1551,29319845655362830996938769),(1552,89464237222577360865640456),(1554,3578961113414436593686),(1559,2150098845719631791801134525636612),(1560,14647012049144898576388),(1561,11806353092076122742801),(1562,3481957),(1567,17047404670),(1572,702645110458204181),(1574,16711983288),(1579,1607840598483181641),(1580,7674633752569565028488),(1581,227806659411078104409348145160),(1584,900799093062967305),(1586,14227791956),(1587,9150485859658302169097),(1588,16644751480),(1590,139654620708919),(1591,14905446628856175190060),(1593,567044850418962585529831628948),(1594,563009332753899549),(1598,102762421323924269040902169),(1599,15089819494548301324294),(1602,1035937873579024425),(1609,140204511650014),(1612,1071982620496699568),(1618,1589788262325731336),(1619,1265562078530797588),(1621,10604191774),(1622,163),(1623,4464580475937247068192),(1624,1134992872366907446),(1625,1148539963522252962),(1630,27808430103891370167140360),(1631,3579051193653321211912),(1633,140204712902846),(1634,17047683198),(1635,3925101313739088702876491449669232917922283552),(1636,14647012062339038109700),(1638,2031743),(1641,2081016),(1642,5030552625516973389041000359534712),(1643,212945636025492529259076435972),(1646,12544240884268099248148),(1647,114859759342597481028755488),(1648,1531276106215890964),(1651,27808430103891370167156756),(1652,3579051193653321211926),(1655,12987079838376621940768),(1656,1148557007630352543),(1657,869299739899117598),(1658,12986944727088862855199),(1659,12986944728737324982289),(1664,27808430045344575414018068),(1665,1531292599292960835),(1667,10330613566177009647636),(1669,140203236507838),(1674,1148557008300703798),(1675,140202632265903),(1676,2031830),(1677,1013431976714281105),(1678,9408884439714182586569),(1681,140202833731774),(1682,9408852905719624155286),(1684,1139540463332327612),(1685,1387155418836803613),(1686,257520848017014461657402974216),(1688,1139540462862344349),(1690,1396146124343336982),(1691,1139548158973976733),(1693,12987070831176964505632),(1696,864776894456184885),(1697,38386973855492673059938324),(1700,9150553421901131186296),(1702,74959046177398833338679416),(1704,13422764104),(1705,1148544913740849353),(1706,9408884439714182652111),(1710,262470492148165809933201719312),(1712,29319587400947447055491097),(1713,140202632241307),(1714,8302034753246813757597),(1715,16912449657),(1717,8523395679382683246727),(1718,105565935476894),(1720,140204712960188),(1722,1013431975707672733),(1724,1531274456545533971),(1726,1012719580079089380500709834777),(1728,12986944723789791436832),(1729,1878056576125411401),(1730,77077101530108245583274134),(1732,14314894102872073764880),(1733,1711436584052072507),(1737,1148544913942175945),(1742,9408852908469007302810),(1744,7563957791726800871560),(1747,1148557008301646014),(1748,140204712763580),(1749,574473397570256378651057291349),(1751,140204712976574),(1753,12986944727637813633041),(1755,77078319204407881946759340),(1758,1130524467044843668),(1765,117106042126360),(1768,954848886466486293),(1772,1013431976714690720),(1773,106390084249006641368277023),(1774,140203236565127),(1775,140203236565158),(1776,623990693146725068796143673369),(1777,125907840344228),(1778,10330316306611035054088),(1780,93695551328666361425813529),(1782,1531332181376016404),(1784,16912449639),(1785,247613398103503846055725809668),(1788,1000352269719158943043914375200),(1789,871608923411475771952847912968),(1790,462799306878925532512718438117670727499780),(1791,1002763471934474052088797610015),(1793,96718677692073663508422681),(1797,15385147562959034818633),(1798,11806353092076256960529),(1800,980480551227337207140613373983),(1805,1711473419906539573),(1806,93091014645392451370721300),(1809,940944446718610369150523506732),(1811,30528956037008634526957641),(1812,10330469431197724491796),(1813,129757876101316),(1814,77078319190838247581622311),(1815,14020088505352013185053),(1818,1013431976714297489),(1825,4685909879623765975069),(1827,1148522919883980959),(1829,684593876228808725),(1835,140204712624221),(1839,1387177409069359124),(1844,68009198652320438912565405),(1845,9150287705672744869909),(1846,9371648634557662142485),(1850,1044962122311000230),(1851,5030423864941480082096185101459478),(1853,2031703),(1861,139103724937380),(1862,8265145769249046364316),(1863,36573843402994766265679903),(1865,1148557009174143191),(1866,16643981399),(1867,1535774206540029981),(1868,126455716831366),(1870,19647258425753687946420244),(1871,9150233644879191466009),(1878,1884247),(1880,37782658519637950900740149),(1881,12986944727638283509791),(1884,9335169517714511872120),(1886,58337459990954185596313753),(1887,2576128492272046993798201755557932),(1891,3394583751268568899604),(1892,14942245541958624911366),(1893,84628386424209449347653654),(1895,1148557007965921437),(1900,12987070831176427577376),(1902,10330505465492771381255),(1903,62644372528673860516952405680494739481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756140 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39da12dc5c90b85 0x12406443f9827e 0xc41164487819a 0x1226089882e8063) (w 0x36a016c02d0115 0xc09640db82e6 0x18c2246ca5b02e7 0x722229c453048a)) (q (w 0x3dc70e41c98616 0x43411183348923 0x209c74c81fa821b 0x5bc4ba81068927) (w 0x41e0da81b902da 0xc7a0b7c0031109 0x202c21341b586f6 0x12560aa86f2884f))) (q (q (w 0xc0218fc0e1063d 0x36a438a83f7095a 0xb52180c6f50d1e 0x184a24bc5d50b32) (w 0xc041fb85eb0d5a 0x2c4a24fc28f16b2 0x12e637a85d51926 0x2c4a25fcd71051e)) (q (w 0x12fc2f584b11c56 0xa3c5ac88c50d12 0x1a3c3a744bf9ae2 0x1a941de86130bd6) (w 0x13465ac86dd13da 0x17ac34786650e39 0x2d6435283bd0c26 0x134665684d11626)))) (q (q (q (w 0x13ae07b858117a9 0x243458386e10941 0x24ac18089e509d6 0x27ac26884b90bd6) (w 0x128665684bf16b2 0x298225cc45d0f25 0x87c00944d18dba 0x14464c8851c8a13)) (q (w 0x114e09886a508a5 0x134149821f104d 0xedc3cc45238482 0x102c2d288928abb) (w 0x216c20485588abf 0x1a941de8613179a 0xcd22b0c8450612 0x142619e846d0a12))) (q (q (w 0x2e9c57481790d0d 0xbde17b864d0d12 0x39d2019c0330151 0x4d2054c3bd0486) (w 0x3e00780150032 0x80200ac59d0b22 0x11f430b88250fa6 0x2ba404f83670d9a)) (q (w 0x661c98689195a 0x18c436186a10d91 0xef412186a905e6 0x1b1c338847c8403) (w 0xe411643678d82 0xe4c41c861e8ac7 0x163e205868b0b0b 0xb1a2c8c64d12dd))))) (q (q (q (q (w 0xb1e352877b172e 0x16665208de111f9 0x3a0fec1fd09d9 0x13b6691872d0df6) (w 0x19c22cec1231281 0x13bc35586c9031a 0x148e291826c831b 0x1dec5e684ef001d)) (q (w 0x1a941ee83bd0612 0x18cc02a8d248b53 0x1b343528aa704de 0x1b1a137c5cb1926) (w 0x3c27a85b18d26 0x1d8222ac26f08aa 0x18622e0c2210d1a 0x4d22e1c6970442))) (q (q (w 0x13c72345c9810a 0x24c40618074809f 0x77c5ac890b1182 0x1d634c81cd03ae) (w 0x29ea2eec57f16c9 0x77447245e39c36 0x17be2098b488bd7 0xbcc29185c9104d)) (q (w 0xe4c08485130732 0x144e41c83430626 0x522e4c4db1d65 0x17e616a85f7921e) (w 0x125c302c68f001d 0x1a4400a871c8c2b 0xdac591401596b2 0x54356800f0526)))) (q (q (q (w 0x369c7498b590ec6 0x276c60881ee802b 0x32c45d541ef995a 0x2b4007462b9216) (w 0x1ab46b183e0815b 0x14142c986131b3a 0x1aac13143e18b96 0x1bec282815a8b27)) (q (w 0x14162e585f882b7 0x2b5c44f87890e2d 0x32b450345f9913a 0x32b414780148c5f) (w 0x18ce3468b9a8c63 0x2d6424b84f3001d 0x12844fa44f38dea 0x3614152800e8943))) (q (q (w 0x132c5bd41e983d2 0xc04300800f0baa 0xa9621e8b590416 0x1c92239c21f08e5) (w 0x187c30c84130daa 0x7bc624862a8997 0xabc717462b9386 0x1122157c6ef08ea)) (q (w 0x18dc52344498dea 0x32b401384a30416 0x7ec02b8492804f 0x100c1778e6883f7) (w 0x48c76542ef83f2 0x2424464800e8807 0x11d620483db049e 0x3c27d85d903fd)))))) (q (q (q (q (q (w 0x2f445e686c91932 0x203c1da86ad1a2e 0xe8c07d840908b6 0x23121dac3970462) (w 0x104c30d44098d0e 0x2b7c18e850f041a 0x1c2c45788a90eaa 0x1b841c189cf07aa)) (q (w 0x10242ff83bd1ace 0x1b8447244fb909a 0x200c112800e8a1f 0x1bd45ac889f0c26) (w 0x273c4ed86f100ea 0x21341de86a513fe 0x2f340e4822480eb 0x2d64309823f001e))) (q (q (w 0x1b8403a41c98dea 0x190c04181c880eb 0x1d447688f511fa 0x1d642683bd0d4a) (w 0x273c5bf83d51705 0xe0c37082258e06 0x1d627d8075047f 0x10246b38bc91055)) (q (w 0x17e442a44fb909a 0x27244e78b570de2 0x1c7c00389db13fe 0x8fc37086a513aa) (w 0x25fc426807509f6 0x183c3f187f880eb 0x276c4e784f30392 0x1d41de86e1195a)))) (q (q (q (w 0x273a0e4c84d0d4a 0x724370823f8f3a 0x2be44bf80750a7e 0x355427a800e80eb) (w 0x172c64986cd058e 0x1d457c81c987ba 0x1d6656884d077a 0x1a943098205001d)) (q (w 0x1a945e68af9040b 0x1d44268309077a 0x19fc2098bc280eb 0x17fc41c86190c36) (w 0xc04309800e89eb 0xc44198430196b2 0x20e405481650526 0xef465685ff0b46))) (q (q (w 0xfec08485e089f7 0x8944e883731962 0x273c4e483d509f6 0x276c1a1853f1386) (w 0x1d465686a50602 0x2d2444a4225909a 0x13d44ff8b7f0de2 0x152a1fdc9cf07aa)) (q (w 0x152a150c32f0542 0xa841308333021e 0xedc540890b0742 0x58c21185af1832) (w 0x90c36686d513a2 0x114c1588d531b26 0x23941fd81dd07aa 0x276c11289c3139e))))) (q (q (q (q (w 0x32b435283bd0602 0x3320b1c075109a 0x3360f1809505fa 0x89605486cd1629) (w 0xef4179824304e5 0x2be437081628543 0xa4c13f820682c7 0x10a40ea80a91a3a)) (q (w 0x1c7c2ff85a31072 0x8120eac453077a 0x1a941de8207979a 0x21340b1827f8612) (w 0x142406e827885fb 0x2a7c433837315a6 0x136433f857f0bea 0x1dec36181bd0ac2))) (q (q (w 0x84422d81b10cde 0xbf418486a5077a 0x1bbc0b180fb067a 0x1d603a884d195a) (w 0x1bbc1de81c91a31 0x1dcc03a884d195a 0x32bc57d898080eb 0x276c0d388e482c7)) (q (w 0x6c60f8830e834f 0x1d0414b885302c5 0x19c4018755179e 0x108444f811b0242) (w 0x19e0e386f10722 0x239a0b1c5d30525 0x2152002c005038e 0x22c05941f1839a)))) (q (q (q (w 0x8461a682f48167 0x2f3a13cc3111149 0x214c070831b00be 0x1af440189d700ce) (w 0x1bc444f878903ba 0x126a02fc41d06fe 0x1e8c3b740679db2 0x5061be87330282)) (q (w 0x5c62ec81710175 0x33d46c08a1d0fd1 0x29746d78a5685eb 0x66429f8a0285fb) (w 0x227456b800705ea 0xf143e181cd0de2 0x2112187c9d50776 0x36bc517431b906e))) (q (q (w 0xdf603a8649190a 0x19144ac8daf14d1 0x364c426439180ea 0xc6c187837d0722) (w 0x189c1db86dd05fa 0xdf41528026861f 0xa9618788e4804f 0xc3e41581cd0551)) (q (w 0x18fc17e81cd1415 0x1d41bf820f061e 0x17c41b98e5685fb 0x22740e68ad70552) (w 0x16bc01386f11056 0xbf428e8daf1986 0xf8c1db8cad054a 0x20ac003805e804f))))))) (q (q (q (q (q (q (w 0x364c33c405f80ea 0x18fc1be83910636 0x1d431389d500be 0xa966b889da80bf) (w 0xdcc1528991139d 0x1bc444f880307e6 0x17c0e280750c4e 0x82c6c98a72838b)) (q (w 0x18fc1be83910636 0x32b4013805f038a 0x9e31383b700ea 0x276c38f88551985) (w 0xedc0e2c9cd00bf 0x19ba013c0270c4e 0x242a105c6270942 0x27f4007820b0fde))) (q (q (w 0x330c5ac85af0baa 0x20ac4ed86270cde 0xbf61db8027054b 0x1c7c313842f0cdd) (w 0xc3c17e805e861f 0xedc31380270cde 0xe0c2bf8360804f 0x27246c989d080bf)) (q (w 0x1924322867905fb 0x9c03a805f0637 0x37fa02fc9cf15f2 0x340c4418ddb06a6) (w 0x2b4c54e8ad70f86 0xaa444a889d070e 0xf1418d81cd0de2 0xaa64ea80750776)))) (q (q (q (w 0x382c383871313a1 0x213435287f71392 0x225454e88e5026e 0x2154498857f0de2) (w 0x1e9c10e43618e3e 0x130414284a70586 0x108c30183871106 0x10740ee827d1a76)) (q (w 0x1ee43c489d502ce 0x340c44e8ad7113e 0x225454e8d8b15a6 0x1c7c1b0857f0de2) (w 0x17c154851f00ea 0x1a6403a831b004e 0x1c04200405f939e 0x7cc426816797b2))) (q (q (w 0x1bc444a81a7153a 0x15fc38183b7195a 0xc6c4e18b5b1216 0x177444a421d80ea) (w 0x220c1a98e10850b 0x340c0e387650846 0xb0e0d989c28553 0x2b4c54e8ad70552)) (q (w 0x227c44a889d0f12 0xd864ea80750de2 0x87603a821d0636 0x24c442a87591215) (w 0x19e21bec71f1386 0x1c7c42a83919a16 0x17c1db821d07f7 0x9e4158af9004e))))) (q (q (q (q (w 0x15fc54e8e231691 0x23dc29f8a2680bf 0x1c3c012817c843b 0x15fc54e82511692) (w 0x9e3708026804b 0x9c0bec5cb0721 0x1b8436f89cd076e 0xfc40e681c4804f)) (q (w 0x1fc09a41c59056 0x6e40f48da1014e 0x24c409b849d002e 0x7340f885eb1182) (w 0xe2448589cf1c1a 0xfb40de81c50706 0x1bc444f880307e2 0x9c03a8cad0e3e))) (q (q (w 0xa9442a40a78dbe 0x276c661830f0e3e 0xa961b083fa838b 0x19e21b0c0a71385) (w 0x2b5c2f881bd02ce 0x1bc444a889d153a 0x20ac2bf85af195a 0x29c0e2839106c2)) (q (w 0x391c49840a78dc2 0x87410b8afc82cf 0x35e44e889bb16ee 0x1a44649871d0ae6) (w 0x1ee44ea86f51ae2 0x22544388ad30eaa 0xfb41ba800706e6 0x1d4378889f1006)))) (q (q (q (w 0x59c4ed8431004e 0xfc465689d7039a 0x9c378889f1006 0xfc441581cd10aa) (w 0x1c7c378889f1006 0x2c2a10bc0a7004e 0x13ac5ae890b0186 0x12fc64984d10416)) (q (w 0x1d465686f516b2 0x27f4485421d861e 0x3c1058cf30fde 0x1c7c10e85af0baa) (w 0x82e4ed8b59061e 0x29c10b821d9056 0x6b425684ba842f 0x2ec14382f10b56))) (q (q (w 0x59c498810902e2 0x7342f581f11182 0xe2448589cf1c1a 0xfc41f681bd0706) (w 0x1c7c378889f1006 0x59e3818075195a 0x7c6346809504b1 0x119412e806305a5)) (q (w 0x10ec4e485bd0b6a 0x13640a68d530bda 0x324c1318aa70d9a 0x69c75e884d0d4a) (w 0xf64679890b0606 0x2b5c6bc89c316ba 0x1ee45698a9d1752 0x1bc444f8895113a)))))) (q (q (q (q (q (w 0x1d4656871f16b6 0x18e2bf870313aa 0x270c67982a90365 0x1e245698a9d15ae) (w 0x1bc444f8895113a 0x275403a871f00c6 0x4c17685b080c7 0x32b42f684d91386)) (q (w 0x176c00787270b5e 0x15fc03186f90baa 0x9c10b81671056 0x37741674063814e) (w 0xc0428840a79bbe 0x19bc3708062829b 0x93c65540638dbe 0x20ac33781cd195a))) (q (q (w 0x1bc444f880307e2 0x18c14a86df004e 0x19bc10581c482cf 0x15fc14f420b8dbe) (w 0xa9437888950416 0x1b7c337882b0416 0x270a105c06302ce 0x18c14a820b0026)) (q (w 0x276a031c6e102ce 0x20c1f68373002a 0x1a640318027195a 0xe0c04183ec82cf) (w 0x82e2e584ec8107 0xcb210bc15b07c1 0x1bf413183591602 0x1ca42b9853b0da2)))) (q (q (q (w 0x3c27786ab0f7a 0x32c46ba820b042e 0xfc41f681bd06e6 0x227c44a8803153a) (w 0x1c0c1f180750dde 0x59c04186f10b96 0x1b8434c802700c6 0x14ec44c849e804f)) (q (w 0x17dc00a88c50a6e 0x1d44ed8cad0c62 0x1b7c0be866e802b 0xd5c37f408380c6) (w 0x4c1ec830302cf 0x32b4377853b1626 0xf640b3401380ea 0x193429d889917b2))) (q (q (w 0x2ff400981c90a6e 0x5403a8cad0dde 0x2dfc43d89d08027 0x6cc1ec826f1392) (w 0x72429b864d1386 0x22745d48013109a 0x1d465686f1112a 0x18c36f80270cde)) (q (w 0x1d418d86e10106 0xc6c03a40138d32 0x18e05389d0804f 0x4a041c68b0409) (w 0x136c25340138dc2 0xfa444185f509d2 0x1f14418887f00be 0x15fc6c587c30e9a))))) (q (q (q (q (w 0x59e54e8ad31a06 0x7120bec3731801 0x7cc42041b3843a 0x242c4e181a7050a) (w 0x69e381801305b6 0x27220e2c37b0e15 0x276c4858b8509e6 0x32b4695820b93a2)) (q (w 0x2254438889f0eaa 0x272210bc0750de2 0x20c427485eb0a7e 0x362c4558e0b1136) (w 0xba44ea857f02ce 0x225454e82e305ba 0x59e378889d15ae 0xfda10ec9910585))) (q (q (w 0x9666b883010d5a 0x1d04764811d1a0d 0x10244ed425d800e 0x98e34c884d1b26) (w 0x1d4656814d042e 0x98c36f884d0d4a 0x6cc337414d8d32 0x53441541b38dbe)) (q (w 0x1a620a6c6e10366 0x26fc007416782ce 0x29c0d341b38df6 0x5340b38b5b0de2) (w 0x69e42680750026 0x19340d38083066d 0x1b7c337884d0d4a 0x1b0c32b89c88107)))) (q (q (q (w 0x382c109895f0cfe 0xb6c378889513a2 0x4c0a6884d0d4a 0x20c10e808300ea) (w 0x1b7c009807502ce 0x3062041c6e1029a 0x1a2c00786fb0baa 0x1a941d680a7066e)) (q (w 0x20e041882a829b 0x1d4322864905f9 0x9c0414167939a 0x276a013c6e10d32) (w 0x82a041c0271a2a 0x180c1f181ef0922 0x2254438889f0eaa 0x9c0418075195a))) (q (q (w 0x19ba041c6990de2 0x5601386df002a 0x29cc53085f71189 0x20c31f864502ce) (w 0x9c36f8075002a 0xf7422a40158dc2 0x3a041c2870d4a 0x17142cf85730b26)) (q (w 0x14ec27e862b1a36 0x231c2e587031182 0x1a94031872e82cf 0x225454e81670b96) (w 0xba41f180150de2 0x9c00982db00ea 0x7244e94063909a 0x32b403186350c7e)))))))) (q (q (q (q (q (q (q (w 0x18e370802700ea 0x16c19340bd817a 0x1054455841915d6 0x291c1578a5904ae) (w 0x2884326867f056a 0x1a94062877b0d8e 0x227454e8ba9017a 0x1c0c16d86f1112a)) (q (w 0xb8c16e83e3002a 0x13f436f8a011496 0xba43778063067e 0x56013801300ea) (w 0x18d431f877b0945 0x18c19f84fd002a 0xb6c03a86ef05d2 0x2d7200ac0270026))) (q (q (w 0x25fc031c5cb0106 0x19bc00982db195a 0x213401386df002a 0x561dd849a8027) (w 0x4e37080131395 0x17146ba818d001d 0x9e182853703ee 0x1a941ee8591001d)) (q (w 0x287476c8a0c80eb 0xd4c44f8789175a 0x109444e8ad7038e 0x20e0e3889f00e6) (w 0x10ec2308bb70a19 0x31603787c8817b 0x2d6416a8595001d 0x5b409a41679256)))) (q (q (q (w 0x25c03b8081031e 0x5b61858da10b4a 0xe2426285870531 0x3120c6c89d15ae) (w 0x227c3aa819b063e 0x15429641a789b6 0x2f43a841ef94de 0x524210819b04a6)) (q (w 0x1e2400985010a16 0x66e44e8ba9113e 0x19a0c6c1d70319 0x25c164420b853a) (w 0x87625e800e842f 0x200c54e8ad70415 0x225444e83bb078a 0x7343788e8f113e))) (q (q (w 0x27244e189310706 0x1b84105c00713aa 0x14c413f81671ace 0x21344158cad0026) (w 0x4c0b38d6684a7 0x12a46c44257995a 0xaf40d3885d0f76 0x380c20e80ff1db2)) (q (w 0x270c472838303ba 0x140438f851f1392 0x2b5c44f8803000e 0x225454e85e3113a) (w 0x32b400981670de2 0x14c413f82570dc2 0xa5400985350332 0x8943528ac50526))))) (q (q (q (q (w 0x20ac656884d04a6 0xb040548b98834f 0x94e65686a51832 0x116409a852b01b5) (w 0xcbc11182610f5e 0xae414983110732 0xedc1f783730c16 0x44c1de850104a6)) (q (w 0x1b4460c4263995a 0x87c6b6834d0666 0x3b64089848504c6 0x2b5c4858a1d06a6) (w 0x227c44e818d1006 0x270c49885eb0de2 0x359c00389d51392 0x69c29a816704fe))) (q (q (w 0x32b4009884d0a62 0x3a131c82b0dc2 0x1b5460c8d55013a 0xe8409a8333044e) (w 0x242c00d842d0a06 0x1c4e186f1031a 0x32b400985011ad6 0xa4c10f8d670dc2)) (q (w 0x98c11286a5158a 0x69c42683bd04fe 0x20ac656801302ce 0x27637089fe8037) (w 0x6ca0d3c5350025 0xedc60c86fb0816 0x27fc2ff83ad01b2 0x2134298801b0c6a)))) (q (q (q (w 0x69c17286e10026 0x213413f897f04ae 0xa4c2e0809c81b3 0x36411286a5158a) (w 0x4c42685310036 0x90c0b140d9995a 0x32b46ef85ff0b46 0x213429880d9013a)) (q (w 0x6e00985010036 0x36665683bd0391 0x6e009852f0035 0x109a0d3c1a70a1d) (w 0x136c3d5882d0086 0x2f476c80ff01c2 0x2eb456386bd1dbe 0x1404285838303ba))) (q (q (w 0x1ee43c486490026 0x225454e889f0eaa 0x6c1e9889d15ae 0x225454e8e1b12fe) (w 0x3544003801b07a6 0x20c370837c8367 0x32b41e98b35000e 0x72437089d48393)) (q (w 0x6cc6a883e30036 0x4c2988257034e 0xddc0cd41b39056 0x19240ee8ac704f6) (w 0xf4c44f87891006 0x27d44ed801b00e6 0x4c0b3851d14f6 0x72665680070366)))))) (q (q (q (q (q (w 0x4c0e48167145d 0x9946b341c9995a 0x1c7c0ac851f1322 0x32b40d981c90036) (w 0x37ca0acc0130a62 0x4740cd87ab0cea 0x2eb46fd827b017a 0x4c280850b1dbe)) (q (w 0x147c4c8860300e6 0x2b5c5d4889f0f12 0x72600d86f1113a 0x3c2ff856702c5) (w 0x135402980ab0816 0x32b4280852d0372 0x78c00682d680a7 0x3f43bb8810801b))) (q (q (w 0x34405e800112d2 0x2b1c76f8bad0336 0x142c4e185eb031a 0x4fc00380130a02) (w 0x147c4c8860300e6 0x22745d4889f0f12 0x600d86490de2 0x14c2968d6b009d)) (q (w 0x10b428181a1026a 0x230c499849d001a 0x7740ed8bd7038e 0x140400081c9037a) (w 0x264432480070026 0x6656801b0a3e 0x26445ae85a31099 0x4656801b0a3e)))) (q (q (q (w 0x35440ac81b3034e 0x14bc41580130a62 0x60c00940018026 0x42ed85d5001e) (w 0x102c449400d8dc2 0x27fc0c882ca8037 0x4c37089cf0416 0x175400785df0b96)) (q (w 0x3422f80010bb6 0x14e13f884c809f 0x644388404f809e 0xef44b940bd8e96) (w 0xc2c259840701a3 0x169445b84d91126 0x236467b85f30226 0x1bc444e818d15ae))) (q (q (w 0x239c46d80bd039a 0x117c2ef85af000e 0x3c0278535001a 0x4c00085db0baa) (w 0x12cc0688678817b 0x2304485830b0886 0x176c2ea800f0dc2 0x17cc26c8bb10026)) (q (w 0x227456b85f10ae6 0x42d781c70de2 0x1bc444e8ad716be 0x4027800d0b5e) (w 0x163c04e40bd817a 0x42ed85d5001e 0x1b8442a409d8026 0x117c38f809d017a))))) (q (q (q (q (w 0x172c4158001009e 0x12027c0530002 0x10c49f400583ba 0x20c09189d48087) (w 0x14c4a1804280a7 0x3842b9801b001a 0x2eb435e85f101ba 0x176c2d78013158e)) (q (w 0x1c00085df0baa 0x227c3aa87b90f12 0x227456b8895153a 0x13c32481a70de2) (w 0x2cc0168364801b 0x64c04b85a5090e 0x22ec48084f7061a 0x6f40e981c7000a))) (q (q (w 0x2642002c13f001e 0x3406e85730036 0x2d7c0028ac70be2 0x69c378889d15ae) (w 0x16bc009871f0a3e 0x42ef85d50bb6 0x20ac027864908be 0x14c46a880010b96)) (q (w 0x86c52140018026 0x363e788ee800b 0x32a021c0011409 0x13e0f18da1015a) (w 0x13c400740538616 0xc2c6d0804f0107 0x2b600089dc813b 0x1212059cd291049)))) (q (q (q (w 0x16cc27085e904aa 0x31cc0188176817b 0x1c6c0cb86cd096a 0x1e0c56b87168063) (w 0x41a065c7ff1002 0x32b404980951c8e 0x2d6430a8aaa81a3 0x87457540fd995a)) (q (w 0x41e1b9837f160e 0x5664018755052d 0x58e02d81e30139 0x5de4e986e313b9) (w 0xdcc1ba863b020d 0x41e6568b790572 0xc07e876702ed 0xe7410087f28307))) (q (q (w 0x28b44888419160e 0x2d64279849714ce 0x27643738a85118a 0x60e65685730306) (w 0x91c0a5816311a5 0xc07e89de82c7 0x19943548a70831b 0x1a3c5838639073a)) (q (w 0x2d6424b8a671222 0x31b46568635118a 0x65e2b9818313b2 0x28b44ec84f318d9) (w 0x234a0cbccad032e 0x14e402808900a6 0x3a044c8731a0d 0x1b34357819b895e))))))) (q (q (q (q (q (q (w 0x27c2eb86cb0d86 0x1044e889310d12 0x27244e981070c72 0xc0c686e713aa) (w 0x1c5bc82f30a7a 0x60c0cb8cad0c6a 0x41e2b985750afa 0x32b416a892b1349)) (q (w 0x28fc0c6cc6d0307 0x2a120cbc573020e 0x65c4ec41a18dc6 0x6360c689d8832f) (w 0x14cc4e580fd173d 0x3f60cb81070ae6 0x75c39b87f51001 0x65e3448456820f))) (q (q (w 0x372c075810713b1 0xe045098a770a3e 0x28b44918183150a 0x4a609489d8834f) (w 0x3a720d3c531034d 0x28fa0d9c0eb0702 0x15cc4918581034e 0x16040ab41a781fa)) (q (w 0x175430241578006 0x32b45ac8aab05aa 0x6e40838a428373 0x28ec47783811ba2) (w 0x1c3f18157122a 0x14f424a81cb069e 0x14cc0d380fd0ae6 0x147c6e540fd834e)))) (q (q (q (w 0x2fd40b14157947e 0xc1c3b641a79cbe 0x46c18a8c308393 0x2b5c50e882d0392) (w 0x380c3ff88010f06 0x27620e4c1dd0706 0x284c53b81c90782 0x18241c741cb945a)) (q (w 0x33242b5882d0c0e 0x2b5c13682330676 0x20041068a991696 0x24d43ef87fb0ffe) (w 0x8060ee81250706 0x110420982190291 0x36f46648ab709b6 0x30643df8aeb0e82))) (q (q (w 0xedc1df83b918de 0x49406e80e10402 0xf8c4ec8355034e 0x4fc5418a1314ee) (w 0x299c28183bd03ba 0x11f414982950b82 0x251c2ef8ac5044a 0x28b435986a50396)) (q (w 0x15cc54281570a62 0x15fc51f85770b06 0x3f454185871246 0x1bca092c60d195a) (w 0x1bac1ea41a7871a 0x14cc11c85330397 0x8062bf812501fa 0x187a105c6e30471))))) (q (q (q (q (w 0xbfc34682210d6a 0xc0e58a728433 0x3f409282010a66 0x2f8435e8c2e81fb) (w 0x21bc26d85bd0f12 0xf140ee801515d6 0x282a00ac1c90776 0xe0c00a82e3041e)) (q (w 0x560ee8a1314ee 0x4961d681911221 0x27640db8a670fe6 0x29dc00a89470a06) (w 0x147c6e58a2d1456 0x5651f89230a62 0xd440db8c4d146d 0x28ec50f83e307aa))) (q (q (w 0x14cc09f87030afe 0x161c2c18577002a 0x5429e80fd0afe 0x15fc2c385830aee) (w 0x15dc00a816901fa 0x147c2bf85870b06 0x15cc0c6401581fa 0x166a0b4c0151506)) (q (w 0x1c620c8c8030f12 0x2b4c2ff864d0d12 0x17ec5fb878114ce 0x80607981dd145a) (w 0x28ac107ccad09e5 0x248c53882010437 0x2a0c0b48a3f0b02 0x682100c0fd002a)))) (q (q (q (w 0x28b45fb8a67118a 0x83c0d0421d8ae6 0x80410e85811246 0x545418169147e) (w 0x634541416981fa 0x63600a8573147e 0x1dd2100c0e71459 0x694469869f05d2)) (q (w 0x8b41b981b1095e 0x2a1401c8041086a 0x193446286891c56 0x80453385ff1d16) (w 0x10606e850b1506 0x8b207cc51f01f1 0x38ac01880390762 0x3e45338e8b0d12))) (q (q (w 0x2a0c020894703c2 0x15cc10d80dd0a16 0x23ec00a8a8301fa 0x6342c0892302d2) (w 0x299c4628a2a8063 0x3f42b98a2d1526 0xc40c680151506 0x248c00a8a830436)) (q (w 0x1ac4538818d0b02 0xc0dc814e8063 0xc00a857314e6 0x6e452140398062) (w 0x1b8c020c5331482 0x158c30b40f98ae6 0x5a604f86cd104a 0x5401880f90071)))))) (q (q (q (q (q (w 0x197c344816881f3 0x2de41438acb02d3 0x63665685730372 0x29a40d2c3511899) (w 0x26b20c6c3e3031a 0x15cc29e81b90dc6 0x6c42cc82ac8363 0x1504285818d0c06)) (q (w 0x6e43718004831b 0x3e4285818d0fba 0x3f400a80310072 0x560b980058ae6) (w 0x52018c0f30791 0x14e40b940158a72 0x3e600a860c8073 0x296c07ec52f147d))) (q (q (w 0x3a0b9c005002a 0x17340f386111bb2 0x6341a48b4c831b 0x2ba404f83730dee) (w 0x28b40398bf714ce 0x63647d80f30a6e 0x96c6d083490f6d 0x300c0fb830b0b9a)) (q (w 0x23ec07986cf11a6 0x299c20c8bf90363 0x63429b8a2d0032 0x2a0a0c6c50b11f6) (w 0x2fdc53388c50db2 0x346c46986cf0f02 0x79e29b8a2d0b96 0x23ec0f380d90d65)))) (q (q (q (w 0x15cc0b980f9150a 0x3e600a800514b6 0x3e20b9c087042d 0x540028a5b0a76) (w 0x2a141e4894681f3 0x3ac1c085cb0b9a 0xc20f3c92311f6 0xedc0d140318702)) (q (w 0x251c0188a851b4e 0x1e0436788d31c6a 0x28b42c58a8314f2 0xe042978537147e) (w 0x79c49188fb03a2 0x540028a5b01f2 0xb6c1f540318ae6 0x296c29d803081f3))) (q (q (w 0x1cd2002c005002a 0x2fdc02240158afe 0x2c2c0b4800312f6 0xd7c0ec820b02a2) (w 0x15cc29980050a3e 0x82c00a88208063 0x5638f85330062 0xc6539857f1471)) (q (w 0x1020ecc38b0645 0x2c2c0b48a6b17ee 0x147c0dc835f13ee 0x10600285730e06) (w 0x1040dc815113ed 0x32020c0050ae6 0x239c47f8ecf0a66 0x3600285730082))))) (q (q (q (q (w 0xc600181cb0061 0x10621f84470985 0x5400685330061 0x1834006c003025a) (w 0x540c18a84802b 0x234a018c00d0ae6 0x26945ae410b8216 0x5a66568b0b0fde)) (q (w 0x16044918015150a 0x296c2b98031147e 0xc6006800513e6 0x72e55b8cc90291) (w 0x24c1ca856d031d 0x44400581f51772 0x2a1413f86b28017 0x3400289f3002a))) (q (q (w 0xff40538a708127 0xe944ec83570dd6 0x4466568b5d0606 0x444533817f13b1) (w 0x14c451688fb14ee 0x446656892f128e 0x1cc00d80dd06b9 0x15fc51f8531145a)) (q (w 0x24bc4a381c70ae6 0x161c491800513e6 0x104328401b995a 0x2f845a8886f0242) (w 0x3bc0e380730be6 0x84c0bf835d01c2 0x284c53b801b14ce 0x28b403985770b06)))) (q (q (q (w 0x71c2bf8a3f0a62 0x144f9892f128e 0x6e65685871246 0x25c06480490115) (w 0x7d4186800b0326 0x6c26c84e711a6 0x16bc4d285d50bb6 0x144f9892f0222)) (q (w 0x23ec0498531145a 0x5454285871246 0xc4541857f147e 0x32b4006857314b6) (w 0x8145ec8bcc8017 0x18d43208a710d4a 0x24c2988a2d0016 0x15fc51f8015150a))) (q (q (w 0x296c4f980311506 0x2e6568005001a 0x1e2a006c44d13b1 0x16a435940158836) (w 0x144f9800b1456 0x248c2c580fc8037 0x144f9800d1506 0xd5c44740318016)) (q (w 0x30c41264041995a 0x1634575823705be 0x6d400a846b087e 0x1e14581882303b2) (w 0x251c0e185fb0f02 0x346c26c88d30082 0x284c53b85731aca 0x15ec47d80f300e6))))))))) (q (q (q (q (q (q (q (q (w 0xc42978a3f0b12 0x6c320800d1506 0x144f98537145a 0x172c0d040158016) (w 0x560058a71002a 0x299c1d680751455 0x23ec2978a3f17ee 0x14dc00d8015145a)) (q (w 0x2e00585390016 0x28fa00ac1a913ed 0x4fc0ab401b9b96 0x28aa020c00b0063) (w 0x1042c0892302d2 0x144f985731506 0x15fc00d400594b6 0x4fc28f8a5b000a))) (q (q (w 0x14ec00540058016 0x16005815d000a 0x2e20d8069197d 0x1acc00dc27f1455) (w 0x16942cb800e8083 0x24e4978c6c8093 0x234c63384e71811 0x2b4c6fe40c9945a)) (q (w 0x2a0a07ec8670042 0x2a142ef81671666 0x140d98107128e 0xe040ee8a1314ee) (w 0x23ec49180eb13e6 0xf440c14107995a 0x3940c2411196b2 0x48c3ed87950302)))) (q (q (q (w 0x41c51f83f91a56 0x27cc1c081dd000a 0x39647d892301d6 0x20742f885791d7d) (w 0x2c0c400886f068a 0x7743c087870f12 0x35455f41078702 0xf403480d599ae)) (q (w 0x390c0838e290296 0x55e075838103ba 0x2a0c2f885af02cd 0x1e043c4867710de) (w 0x3520b3ccad000a 0x35650980050a3e 0x17c42bc85c906dd 0x564617881c82ff))) (q (q (w 0x1d140bf886f1006 0xf403480d50236 0x2a140b38e290296 0x29dc002851f02ae) (w 0x3ac1c081dd1426 0x16bc17c40d593e6 0x55c2f881a3150a 0x284c53b80050a3e)) (q (w 0x2a0c1c08be903ba 0x39406a8a3f1792 0x23ec02089f31246 0x60a06aca2d14b6) (w 0x140c0b140e58b4e 0x1d2474e8781128e 0xb9c2fa411b8706 0x2a74400886f0be2))))) (q (q (q (q (w 0x55e3c087870f12 0x3c6a480d10315 0x78c027816d0102 0x722027c30b0a06) (w 0x13c4a383c10b6a 0x3b6446985af09b2 0x146d985f10bea 0x2a0c0ee8a1314ee)) (q (w 0x46c06e8b6701ca 0x2a140728a830706 0x27cc0ee80050dce 0x13dc39d404f94b6) (w 0x125c488868f160e 0x1b9c5428b590dea 0x3cc5e480c91506 0x774002804f147e))) (q (q (w 0x32b45168a5b13e6 0x20b40ce8028809f 0x3b642e483530392 0xa60ee81570be2) (w 0x10406a804f13b1 0x3b1c51f404f91f6 0x3ac4f980050a62 0x20ec07a878e8103)) (q (w 0x17d467784df0932 0xa5c23c85170be2 0x2c0c569880110de 0x7743c087870f12) (w 0x20ec3c740d581e6 0x139405c880302b2 0x11ec2f885f51096 0x1740328cd701fa)))) (q (q (q (w 0x14c06a85690296 0x1428f81990bae 0x117c0ee8a1314ee 0x1b9c5e48a8301e6) (w 0x14c6a1894680a7 0x2f24541820f150a 0x142988a3f01e6 0x20449189f303ba)) (q (w 0x10452d88fb009e 0x7ac1ab82c48083 0x2ebc083894713e6 0x19dc4378a851506) (w 0x52c3c0878902ce 0x1451680c900e6 0x74c0208a1314ee 0x32b447d80eb14b6))) (q (q (w 0x242027c9230a62 0x3944a38a85038e 0xa8a029ccad0a36 0x1c1c76c8aeb04be) (w 0x1ed443781d9036a 0x1e143c48b03153a 0x52c2d985bb0f02 0x2cea02ec0730506)) (q (w 0x28aa032ccad06ae 0x2e66568091925e 0x2466568091009d 0x2d741d283570809) (w 0xc340fa85af150a 0x71c064828300ba 0x14c5418091128e 0x284c53b8005145a)))))) (q (q (q (q (q (w 0x13c0208a5b11f6 0x14e4f98531195a 0x39426d80bd1509 0x20044378a830bea) (w 0x52c3c3878902ae 0x1451680730506 0x14c40ee8a1314ee 0x10452d88fb00a6)) (q (w 0x24c4f94053809e 0x10da02ec9d9195a 0x34c44498d370066 0x1fbc2d383a915d2) (w 0x1f1c1e683248067 0xa7c43781c500ce 0x2eb43c08789153a 0x1cc07080ef0246))) (q (q (w 0xcc54189d9038e 0x14516805d128e 0x27cc06e8a1314ee 0x71c6528bae8067) (w 0x296c29880328123 0x24e0728a2a8067 0x22bc26d88030179 0xe0c3858b69172a)) (q (w 0x299c2af800e817b 0x276423f81b70316 0x140c2ef80d11776 0x234c0f180bd150a) (w 0xe0c5d68c1f0232 0x140498a8302ae 0x28b40ee8a1314ee 0x4840c84093995a)))) (q (q (q (w 0x7745d7809110de 0x2f64818df88123 0x21bc09088030e82 0x55c1c18029175a) (w 0x24454280e51506 0x28b40398093128e 0x7745098a77000a 0x3bc07080330a62)) (q (w 0x23ec027805301ba 0x17ea014c04114b6 0x13e079803397ba 0x42c533405383a6) (w 0x3b41b9817900ca 0x27cc002805301e6 0x23ec52d8b5b1506 0x1960148a3f0082))) (q (q (w 0x1e04048c40313b1 0xa3c6b88a6715ea 0x1944a385bf150a 0x2d6c54180f313e6) (w 0x28fc02088fb14b6 0x202032ccad0052 0x14029806507c6 0xa451f8a5b0082)) (q (w 0x174491405391f6 0xce4048405d80a6 0x296c002805d128e 0x17647d8029147e) (w 0x2a12027c1dd009d 0x11c2032c20f0252 0x2762040c0f3000a 0x9f42b487bf1992))))) (q (q (q (q (w 0x29dc3fe8781078e 0xdfc1078a851426 0x14027806506ea 0x3cc0ee8bc91506) (w 0x14c491805d0102 0x296c47d8029147e 0x1a345ae40298082 0x19844db86cb134a)) (q (w 0x319c6f24041995a 0x48c3b8404f91a6 0x14e47d80f313b2 0xa4a02eccad151d) (w 0x32b41ce4065995a 0x24665683a08103 0xfda049ccad101d 0x32b465940c9995a))) (q (q (w 0x386656843c81ab 0xf3a072ccad16b9 0x32b422d40ed995a 0x3d6656846281df) (w 0x127207eccad17b1 0x32b43ac4107995a 0x46e65683708217 0xa3a094ccad0aa1)) (q (w 0x32b410a4157995a 0x58e65686ba82b3 0x2fb20b3ccad1c8d 0x32b423f416d995a) (w 0x606656888e82ff 0x93a0c1ccad10d5 0x32b40af418b995a 0x2ee65680ba82bf)))) (q (q (q (w 0x1992015ccad0055 0x32b4138418f995a 0x64e65687528323 0x1aa05fccad017d) (w 0x32b4289406b995a 0x676656892e8333 0x14120d0ccad05dd 0x32b41da41a3995a)) (q (w 0x6ce65684748353 0x148a0daccad08f9 0x32b416341b7995a 0x71665683668387) (w 0x7f20e4ccad05ed 0x32b418041d9995a 0x75665681d483cf 0x9620b8ccad02e1))) (q (q (w 0x32b403141eb995a 0x1408f892280c7 0xa44f9800d1506 0x16c215411f91f6) (w 0x13c0918095028e 0x6740c88339128e 0x2ccc1b986e7150a 0x7e42978a3f01e6)) (q (w 0x345418005023e 0x23ec4f983090052 0x13e014853713b2 0x29c208fc52f0051) (w 0x19fc27e830d0682 0x26c463a88d30dc6 0x18bc0c08a851246 0x2fdc0298a67128e))))))) (q (q (q (q (q (q (w 0x141ab811f147e 0xa44f9800d1506 0x28b447d804f00e6 0x14e1818040809f) (w 0x13e0148537009d 0x234a0a3cbc7147d 0x13bc36786cb0616 0x6453c8eb90f02)) (q (w 0xa4344852f147e 0xe4c51688fb009e 0x2a0c08f81468303 0x23ec0028181028f) (w 0x60602789230702 0x23ec5168e9718f9 0x7d408f8a3e83eb 0x14491818114ce))) (q (q (w 0x14bc00c411f809e 0xa400281470b42 0x6608f88fb009e 0x3cc20c8ca70361) (w 0x23ec002852f147e 0x299c0a3804f0052 0x13c002811f0032 0x28fa00cca2d11f6)) (q (w 0x744075852f0066 0x13c01480051246 0x28fa00cc8fb0032 0xa42d0852f031a) (w 0x140a38019009e 0xa429b88fb009e 0x27cc13f8c6c8033 0x28fc0888c6c8053)))) (q (q (q (w 0x7245498a668067 0x248c019850b01ee 0x372a019c9f3145a 0x13e00c851f027e) (w 0x2a0c0278b5b147d 0x276435980290066 0x3e45e640299246 0x36bc51f80a1076e)) (q (w 0x1acc63681110d4a 0xa44918a5b03ae 0x3ae1e087ec8067 0xce019804f0631) (w 0x3de35983bd13b2 0x1f6c58c88490061 0xcc3268a671146 0xe045168019000a))) (q (q (w 0xa407b86b31246 0x14fc00c853b13b2 0x1b4c09e40298032 0x2d643e581688063) (w 0x139c0ef8b688067 0x16dc0c48a1481ef 0x2d943fe80bc81f3 0x27ca05ec383039a)) (q (w 0x3da00dc6b30036 0xf43ea40f78706 0xcec23284670c96 0x17bc30187e1103e) (w 0x10ec11984130866 0xaac26c8ddf0c3e 0x33453387930566 0x3ac4043809d045e))))) (q (q (q (q (w 0x5cc06881e9076e 0x2f4c06e80f711a6 0x2d5c0da80651506 0x1a942ef8bbb044a) (w 0x284c00281e11456 0x6c1de86210052 0x1acc4ec8a2d14b6 0xf600c8535147e)) (q (w 0x284583816d1799 0x24d204ec6a51b5e 0x27454183210ffa 0x251c0e683c118da) (w 0xa429a8a3f007a 0x276452d801b077a 0x2a0a01ec6b30032 0xf04636809d0162))) (q (q (w 0xf409b8947039a 0x141de89d90036 0x296c35980290032 0xf605c80288037) (w 0x1acc53384091455 0x6a04ec0190a6a 0x274050ca2d01ce 0x27cc00c8535147e)) (q (w 0x29c56e409d807a 0x92c54280f90bbe 0xa40f086b30dce 0x234c4ec8019026e) (w 0x2f4c60f8a6701ba 0xe0c29a8a3f0142 0xf44f9809d1506 0x296c5168019000a)))) (q (q (q (w 0xcc515403d8036 0x1a9410340338052 0x13645c6409d81fa 0x308401f809500b6) (w 0x138c2e4881b0322 0x11c05188d306e6 0xc743d8881f10ce 0x360c54982751172)) (q (w 0x193453382130832 0x2a1407e809d0c6a 0x284c002851f0dce 0x7cc359862114ee) (w 0x27640198a830052 0x27cc0278a3f0032 0x296c00d803d128e 0x219c17a4029945a))) (q (q (w 0x102454180bd0642 0x29dc509860d150a 0x299c51f81cd145a 0x140278a3f0142) (w 0x251c00d8a5b0d66 0x6429d8029007a 0x145a00cc0190a7e 0xd2c0d3401b96aa)) (q (w 0xce079898c8053 0x5600180290029 0x1482014c003029d 0x120c36588b509e2) (w 0x230c33f871d0616 0x2a5415f87cd06e6 0x211c3aa8823186a 0x3cc5c88cdd1096)))))) (q (q (q (q (q (w 0x27ac299863913ca 0x147c0a8835f11ce 0xa201ec5e502aa 0xfe00c80298dd6) (w 0x11e001815113d9 0x1042027c00313a5 0x12dc423820d1046 0x290c079841919ba)) (q (w 0x2b2c31c86e311fe 0xd2c18481170a66 0x5f4486409582aa 0x2544e1409d8cfe) (w 0x6400a803f009e 0x2c646f64015800a 0x2a5411087db0c3e 0x1a2449983730316))) (q (q (w 0x2f5c01e8d0115aa 0x6e407985211386 0x239c4fa89e516b2 0x554299804702a2) (w 0x9b41248826807b 0xdcc28a861e807f 0x3cc10c868d0442 0x1f3404e88c2808f)) (q (w 0x30d415f8807152a 0x211c106881f0eaa 0x337425b840d1096 0x11c4f58b910c72) (w 0x19a4499818b05fe 0x270c4f280f313c6 0xf40a888e713da 0xf60aa85330006)))) (q (q (q (w 0xf40a8853913d1 0x5600c8005002a 0x11bc5308bf71471 0xc0bb403d8006) (w 0x2742014c0190052 0x14cc00c409597ee 0x2860ab8ad4813b 0x1b3437d819b0d95)) (q (w 0xfd42a683030d1a 0x2502051c65f0316 0x274c51c8a730cd2 0x71c101814a8163) (w 0x1bac4e589311c96 0x28405180b11be2 0x28608b80730006 0x1bac04ac0951395))) (q (q (w 0x11408b80a1007a 0xa400a8003013a 0xf600c80390032 0xf40d285331131) (w 0x276a00ac019002a 0x13a01ec9cb047e 0x62c2ce404f8dc6 0x28e448e8047184a)) (q (w 0x7bc558404793a6 0x33c42e1844f0da6 0x2765ac818b0bbe 0x187a050cd6d0765) (w 0x12b4258888d04ce 0x2740508cc31d1a 0x11c43c0814b00b6 0x204266804708ee))))) (q (q (q (q (w 0x2b54344818f0d5a 0x17941f180030372 0x31340aa853303ba 0x28e45e48a72808f) (w 0x11c01e86eb0103 0x11e29985e50006 0x250469581931239 0x339c42581230eaa)) (q (w 0x28e4079841919ba 0x7745138a6113a6 0x4409d84b8813b 0x12b42d68b7b062e) (w 0xa2417f86910d96 0x465ac818b0326 0x35c48a81231849 0x612050c9cb1272))) (q (q (w 0x30c43cb875d011a 0x33a4425806f0f9a 0x3374019800b0f5a 0x30c4858b7f1a82) (w 0x1bac4e889c91262 0x27400880a101e6 0xf8c5ac81b9000e 0x18040aa81dd0bca)) (q (w 0x1bac01e400b8006 0x2c008c0810bca 0x2e2998003008e 0xce00583e30349) (w 0x27437580951391 0xcc00585330006 0x6400280150052 0x5429980030022)))) (q (q (q (w 0x174400c80390032 0x1600c853d0032 0x12005c6e7009d 0x2d7a002c0190a82) (w 0x3462008cbbf1512 0x42c4a34015800a 0x353200cc5af0b72 0xbec02e402980fe)) (q (w 0xe625586328067 0x36541800d13e5 0x273400a80050b8d 0x1b344124005800a) (w 0x3ab4002403d813e 0x3a002c0150006 0x1514513401589ee 0x11ba023c0031472))) (q (q (w 0x10c002406f8dd6 0x1636f80048087 0x294203fc0ad1399 0x19ba040ca870002) (w 0x279a002c0050086 0x297a021c9f70002 0x291a046ca450002 0x28c204aca6b0002)) (q (w 0x245a04eca210002 0x290a04fc9270002 0xc2436440a18026 0x2b60098a048147) (w 0x13bc2e781c31925 0x1413c407580ea 0xf5c20580650163 0x17fc2d183ad0152)))))))) (q (q (q (q (q (w 0x7ac63640b9800a 0x141cd8862817b 0x33604781a68187 0xcf424440d7800a) (w 0x2e43f940e7800a 0x3ce370860c8173 0x1bb437080b9149d 0x1bec2ea87308173)) (q (w 0x2a1409286a5014e 0x2e43758a7101e6 0x29e37686e1149e 0x1fa05cc00503b1) (w 0x276436f80a70db6 0x19bc29980a7814e 0x1b2c26c8bee81e7 0x1a3434a83050826))) (q (q (w 0x3ab407940f7800a 0x23ea053c0a70006 0x141a180f38a1e 0x13fc26c82d881f3) (w 0x1114080819711de 0xbcc0db826d026a 0x3241cd80dd006e 0x16141ff840f0826)) (q (w 0x20e40538689104a 0x14b201bc0050726 0xdcc0b286d30e7a 0x9a4188832d0662) (w 0x209c0fd830b036a 0x13ec2b7807b0272 0x66429f83931072 0x124a03dc005014e)))) (q (q (q (w 0x13ec03d8135010a 0x20e405383130a7e 0x147407980050726 0xde33780f9006e) (w 0x4c4ec814d0fe5 0x1401b80a719a6 0x1ee05380ac806f 0x1552042cd930fe5)) (q (w 0x3ec47f4037806e 0x4c36d80050086 0x27ca021c037014e 0xdc02188fb01f6) (w 0x84201bce7b000a 0x10e00285710daa 0x8c42a783ab0269 0xe7c05940c9800a))) (q (q (w 0x15cc2bf8a830d12 0xe4c41c80a7147e 0x2f7c26540b3800a 0x3ce0028ad3153a) (w 0x3e619a83ff1b55 0x2a1451681d50fe5 0x1aa07ec0050dce 0x2baa035c00503c6)) (q (w 0x6544818a991a6a 0x32c67a83f10efe 0x130409183c10e2e 0x77476c85f107ce) (w 0x78c00b86528197 0x234c065894700d6 0x13642d780fd1b66 0x29c51f83e70be2))))) (q (q (q (q (w 0x1b9c54280b314ee 0x3ca065c00503ba 0x180c01280f386e6 0x29c51f83931072) (w 0x3cc02f4025800a 0x337c0128d7d110e 0x219c4018789153a 0x180c0ee80cb10de)) (q (w 0x28fc05983931072 0x592012c005014e 0xffc41380c900fa 0x8c4184833d066a) (w 0x141c98839014e 0x2a0c05e8a4e80bf 0x27cc01280b38c4e 0x140538a3f00be))) (q (q (w 0x28fc2bf80b2804b 0x3e202fc005014e 0x61c19740bd800a 0x4d46a48209015e) (w 0x8a4115811b02ce 0x2a140538a3f017a 0x142a789470b5e 0xdcc60b8c32815f)) (q (w 0x1b43148c69015e 0x7742f88a850d4e 0x4fc1f1835900be 0x2be01b807b13b2) (w 0x1f846ae8a9d09ad 0xf9c0ee8aad19ea 0x78c00b8cd4817b 0x234c05e8947020e)))) (q (q (q (w 0x13642d784c1015e 0x1a9c0ee83e70be2 0x29dc02f86e7150a 0xdc01280a7147e) (w 0x198422f89d9000e 0x7b2057c00500f6 0x9746c58cdf18de 0x200c3c48a9d04f6)) (q (w 0x77443788670042 0x12c06884868043 0x6b4104404b83c6 0x2ec4b3848b070a) (w 0x5c025802d026a 0x234c083806b03c6 0x28b428c8db3128e 0x17c405784d90b5e))) (q (w 0x1b9c542802107ce 0x77453b80a7147e 0x4fc1f1835900be 0x1ec4ec8007004a) (w 0x28fc0598005006e 0x1403d89d9014e 0x2f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114521721),(1,2040039),(2,53),(3,67),(5,2039935),(6,1117016410968490048),(7,14631420108),(8,3579091728798478155793),(9,17114497145),(10,119860794867857),(11,1117018612206149697),(12,631424380557510390777977233495),(13,257519336601517054287587475464),(15,1261025489527685125),(16,58654720877682477524893504246085132313),(17,5172628524015820398903995317010484),(18,5030604605698373044642158947401753),(19,42374172972746327403024976074647937065),(20,9150274191577006022776),(21,66800826248541567678816308),(23,15436791862),(24,8375821726792805507207),(25,1148524020670799912),(26,16711753921),(27,136354810568728),(28,574473397053909689020403974276),(30,1139538264443289764),(31,70126183868681498664402984),(32,5172628536409597716471350767779960),(33,1044961019242455188),(34,15436283928),(35,136896043450440),(36,121510330744989),(39,16711147574),(41,5172628536409597716471350767755384),(44,59848285179029953738506375),(46,140200686117036),(49,9408879932815282020528),(50,12483674284),(51,479138343962291096286975437379767795712031),(53,9408776313736076075144),(55,16710557720),(58,1148545463832322273),(59,79723788034088),(60,108312969494662),(61,1876089),(62,110510113611816),(63,69277353426998),(64,1134976383652405334),(65,119860794851473),(66,77078171616935695482814519),(67,84122371432488),(68,240180014953576495066407682068),(69,7379382251952721133609),(70,1008875593884500054),(71,136901613223976),(72,103915527053364),(73,106115557081140),(74,1026889992394014806),(78,900789202827526216),(79,702630819223224348),(80,116556689252436),(81,1071984268623224872),(82,136904768495668),(83,1876181),(84,127008761045032),(86,1736825),(88,124259512541371),(91,207993875794555023565875363844),(92,1148541612991119505),(94,263409090249937834414507373651563156032475856965410832),(95,77078245241767559322599596),(96,1531345376119529545),(97,16980418747),(98,1480779323962796200058800211902473),(102,136904566013992),(106,140202632265900),(107,16711983144),(108,1148544913673740328),(109,7748474770410060284051),(112,1148557007630098484),(113,139646433427511),(114,140202632290476),(115,959372834509135912),(117,4612122903329061986333),(118,9408839380623667994676),(119,1148524020200898612),(120,1044962121573064870),(122,1148557006153965620),(123,38552256977932877537799761169230331912),(125,12953264180),(127,14020088499305101885472),(128,84122639949876),(129,86321663205428),(130,117107988783156),(131,9408636702147627589684),(132,86321931657268),(134,6936804518167793008680),(135,86321663090740),(136,9408979024651468054648),(137,117108525670452),(138,117107988668468),(139,16711688264),(141,9408623198495705374772),(148,77078356084380280265588788),(150,15436873824),(151,2398355975300804935697),(152,15638011944),(153,9150553418602596302968),(154,9798992004),(160,402911604426740729721984663035303086448661),(169,2039895),(172,140204712665272),(173,9408852907918982635677),(174,2039961),(175,1148554807130456116),(176,3210116292387920879638),(177,140203370487985),(181,8053940326),(183,136904230830135),(184,77077101390495557019115572),(186,14228062292),(188,1139536613296578748),(191,12483698833),(193,1148544913673625793),(197,140202162356383),(206,1148536115432775837),(207,86440004095051986280595478),(208,8301904132363334688808),(209,140204712927447),(212,631419545149542004966206865460),(213,1148524020469530799),(215,140204511338671),(217,77077581258067244876169375),(218,12483698728),(219,574460400068223070638363279400),(221,17047683126),(224,16644882487),(226,614090199279714842849350058170),(229,8052809881137044397161287738605572),(232,9150287705672744706081),(234,9408879935013364596776),(242,8560081975006121230376),(243,1148557009174061108),(245,1148557008570081332),(248,69218124462921820847448209),(271,95118829191208),(273,90718635196456),(274,9408879931163329945640),(276,125905692565556),(277,125905155432500),(280,106115556941876),(282,1040449724912885926),(284,116556286443604),(286,136902151184436),(288,96218475716648),(289,127005338427432),(290,127004801294376),(296,1878069770600488980),(297,9408879931164336685096),(304,101716034101288),(309,6789194543930004275240),(310,8560118009300832780328),(313,8560118009300832550952),(315,9408974512256620175567),(319,1148544913002471464),(320,980563370873363775201135149088),(325,13422616648),(326,11806208971389683359769),(328,37782658519626953905217568),(336,1040432680737505320),(344,1071983719337238694),(351,99135754568056224505602065),(353,35187996393496),(373,32038674262801896899411984),(378,8215247431306696700396243467370527),(381,106114751766568),(388,12953460776),(389,11879456808),(402,18740379517029239962648584),(404,76473745600614878980382772),(405,37782658542155949306093600),(407,846777896961998900),(408,828760198978109492),(409,846774597487591476),(410,846777896022474804),(414,106115287646248),(417,101715093651496),(419,37782068079683264107937804),(420,9150296712871999447073),(428,1116998273120534569),(429,1135037413527888044),(436,1139541562978214089),(438,136894969708616),(450,828757449729155124),(457,15638241320),(459,106115557072948),(460,842263300809064500),(463,139100905775156),(465,139101174472756),(467,14362280022),(470,127008962699471),(471,1139511872674177076),(478,15638257704),(485,1441187618040832017),(490,1135023660840230966),(495,10330469445491778330632),(498,126456722620471),(499,106390084249001693230407705),(511,1022420481855488052),(523,1044961021591396497),(527,2398355975300804952081),(529,12987070831177568526368),(534,968361341596360756),(538,954875284611965060),(540,1008922878186553431),(548,1148557008301170740),(549,36890438121090861197796418195944579080),(552,981897982155620454),(553,1148544912062472232),(558,1035941177416278150),(564,1445708812404367385),(566,7121298999746991915048),(569,8560118007649551155240),(576,968358592548855860),(578,15053020595190753755202),(582,15033368672),(583,1008927826794635420),(586,16711614504),(594,1139536614906896436),(595,67798335410197147198151780023988142124),(597,1044961021390094500),(602,116561655931021),(603,31133566511757490439618580),(610,12987070831177568362525),(611,1067478469435760772),(612,1035942826683719814),(615,84628386289094863456772113),(617,29319845655362828647956497),(637,69823915646403678327701544),(641,1148538315798208669),(646,999917329072046230),(652,20771337609743357579739415999789916185),(658,2793753),(673,1753143),(675,65976335400984),(686,869298092712796223),(690,959370087072161844),(696,1044961022799355956),(700,12986944719391476154397),(721,127008962355252),(724,1148544913673560104),(745,1148542163887808564),(755,154487558414404),(765,693321382779867144933582512148),(768,15436906723),(774,16644038776),(776,1013431975707664541),(785,11806208971389616332832),(786,11806208975237504294929),(787,8322211925),(788,19647073881740212246355976),(798,257520848017068507604126605329),(823,1753174),(824,9150634525732254580777),(829,2109610781212689651809977171755033),(833,4612122911576070422557),(834,12987070831176628543513),(842,1044961020786090036),(846,138555176222816),(849,1148524020469325969),(851,77078171616883458881953831),(856,16643981415),(857,16644882552),(859,1139547607807819828),(860,136353804124263),(912,3995949158008944925021685810438169),(927,846774597486805013),(929,9298163434072474353694),(931,229254349103172),(939,3210116310531607601177),(944,129757876101284),(956,89464311009554755215458329),(961,3449113),(963,3514649),(964,3547417),(968,116556286296119),(969,1148538315932745878),(975,3514655),(983,1148545463832068262),(986,3481897),(998,13134568225872584286281),(1000,257515709381282286892631638024),(1003,9298199461219823001693),(1011,3547447),(1016,869299194304913553),(1017,136354877866039),(1025,3547457),(1028,8228216247351033626654),(1033,1441255788969967648),(1036,869298094524833937),(1038,11806353092076257116189),(1041,3481929),(1042,1139538264443338916),(1043,8560118009300698333224),(1050,1022420481855356980),(1052,125905154768936),(1062,1884281),(1070,2555846082063747991168796903096350),(1093,176477790969924),(1097,990910129817288852),(1128,15385147562958632165449),(1153,11806479192865621934111),(1167,24483625863555102978187268),(1168,7674633752569565028492),(1172,99135643833552435346219033),(1194,36572699560733811843211284),(1201,8523364151436311257238),(1203,7674638256168252850309),(1224,8412152194057900466201),(1230,99135643779503741924089881),(1234,9408956492909435781240),(1282,2080889),(1284,11806479192864682352657),(1288,29319845686869884097708052),(1318,1265580220472336404),(1329,881501563393400291938766487556),(1352,10921215611965601529864),(1356,3383607),(1358,3416445),(1363,140203706269907),(1368,126456656355462),(1372,1067469668241670228),(1374,9150310206077084893214),(1376,257511175503540295367743766536),(1378,1148548761762881695),(1385,3416405),(1386,9335174023512558469308),(1387,3514721),(1389,2535558721303479567159450793091080),(1396,139103590645948),(1397,262470492037476332793191841836),(1416,1139536614907257008),(1419,14362288214),(1426,10330505479785952755729),(1438,250091696365773224897927086088),(1443,11806479192864883712025),(1444,1878069770600489028),(1445,3449161),(1471,1026930671908069430),(1472,4612140932572992053308),(1486,15033172055),(1490,1022438075987951764),(1494,10330505466592283009046),(1515,864776896871931929),(1535,71334187369106840803901585),(1550,14362337334),(1562,3481957),(1567,17047404670),(1572,702645110458204181),(1574,16711983288),(1579,1607840598483181641),(1580,7674633752569565028488),(1581,227806659411078104409348145160),(1584,900799093062967305),(1586,14227791956),(1587,9150485859658302169097),(1598,102762421323924269040902169),(1599,15089819494548301324294),(1630,27808430103891370167140360),(1634,17047683198),(1635,3925101313739088702876491449669232917922283552),(1638,2031743),(1641,2081016),(1646,12544240884268099248148),(1648,1531276106215890964),(1667,10330613566177009647636),(1675,140202632265903),(1676,2031830),(1677,1013431976714281105),(1686,257520848017014461657402974216),(1690,1396146124343336982),(1693,12987070831176964505632),(1700,9150553421901131186296),(1705,1148544913740849353),(1706,9408884439714182652111),(1712,29319587400947447055491097),(1717,8523395679382683246727),(1728,12986944723789791436832),(1729,1878056576125411401),(1737,1148544913942175945),(1744,7563957791726800871560),(1753,12986944727637813633041),(1755,77078319204407881946759340),(1765,117106042126360),(1777,125907840344228),(1780,93695551328666361425813529),(1811,30528956037008634526957641),(1814,77078319190838247581622311),(1818,1013431976714297489),(1845,9150287705672744869909),(1846,9371648634557662142485),(1862,8265145769249046364316),(1866,16643981399),(1871,9150233644879191466009),(1902,10330505465492771381255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756140 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc2bf8ae91505 0x392016c0a7147e 0x6426c8a4f00a6 0x28fc2f88d3b0b5e) (w 0x1a8c4a34019814e 0x12e0ed81c711a6 0x394469822903e1 0x642d78a2d09ce)) (q (w 0x2a1402585f11a76 0xb40538a3f0dce 0x1454189f30462 0xb603d860c8033) (w 0x133c6f4855d11a5 0x6746c9894714e2 0x2eb2029c0050462 0x14c4a38a2d0246))) (q (q (w 0x2a140258d19033a 0x21bc3f38789005a 0x1c4ec80250032 0x5c4f98231006e) (w 0x156200cc00500f6 0x1411880a702f2 0x378c3da8a90804b 0x1b426789a50f0a)) (q (w 0xc3418188d301ca 0x62025c6a705b6 0x179400b89f3004a 0x5e03d8037027e) (w 0x28fc3ab8085149d 0x7ac5274019814e 0x29c51f86271506 0x17ec0624025800a)))) (q (q (q (w 0x52c1df829b023a 0x1e0440e8b47028a 0xe2412883470ffa 0x2a1400c8a2d004a) (w 0x74c0538a3f0dce 0xfc0d481aa8033 0x20e40ea8309067a 0x102029c0050cc2)) (q (w 0x48c0258a1109b2 0x62c18181b28083 0x1063308041128e 0x104527812b02c1) (w 0x27cc0e9858100a6 0x248c09f8e6b0032 0x1c01b89d9002e 0x1ec51f802d150a))) (q (q (w 0x26945274041814e 0xfc55886e91a2e 0x9b402684fb14e2 0xc2419e84ab104e) (w 0x1405388390726 0x13652685fa8097 0x2a1401280410096 0x644f981d3005a)) (q (w 0x4fc0538a3f1cd6 0xdc4ec80171246 0x57400bc07b000e 0x6600b8003008a) (w 0x8e429e86e90cdd 0x19ba016c6ef014e 0x5c01686270a7a 0x11741e1844a805b))))) (q (q (q (q (w 0x10d409480091486 0x123c2588e8d1466 0x8ec37680730da6 0xf430f89e517ae) (w 0xe8c1cf808f104a 0x2b5462680c30652 0x8e455c8a1f1482 0x1bbc00185e50c06)) (q (w 0xde00280a70cbe 0x187c51887211225 0xca40f58373073e 0x29c5178ad50d12) (w 0x14313866f0cbe 0x12e2098cbc8083 0xe7c30f85731cda 0x2b543448329007a))) (q (q (w 0x197c09f80a7150e 0xb6c15b4053800a 0x24941db80ed0cf6 0x12d43668d610e5a) (w 0x1a3434a85710826 0x25243a1818b0452 0x29cc71686410c52 0x1cc373805303d6)) (q (w 0x29c32f80030082 0x77401b86270cde 0x27d201bc00501ae 0x197c05280370d6e) (w 0x1cc0254037800a 0x187c2b98c4917ae 0xf41cf83a3011e 0x2b5462686890652)))) (q (q (q (w 0xdc4e589c913b6 0x6409f80a7005a 0xb600280170cbe 0x48c1e0841f0179) (w 0x8421183e70982 0x150a01bc1dd0afe 0x14f400b403d8a7a 0x5c001803d005e)) (q (w 0x14b400484c8807b 0xb6c08c80390d96 0x1cb41db867b064a 0x1a342b886cd0da6) (w 0x24e4404818b0452 0x1b9c51986291486 0x1bb432080730476 0xc11c8a1f01ae))) (q (q (w 0x774053865f0dde 0x1cfc65e4009800a 0x104c36a8c61054e 0x1a542b884170d96) (w 0x24dc0c582290d1a 0xf9c510803709b2 0x28c401086e90476 0x197c0018a29144e)) (q (w 0x35c373857f03ba 0x338201bc0050012 0x3a01cc14b0a4a 0x25c045861b0062) (w 0x248462c8967096a 0xe64032817f0156 0x1402181e3014e 0x2a7463f84a68063)))))) (q (q (q (q (q (w 0x2b6c09a87b10076 0xc4106822b0ef2 0x1cc09f8603085a 0x136c26c8d810c82) (w 0x8421185af07ce 0x1406e81dd0afe 0x21742ad80391cda 0x36cc6c084db11ae)) (q (w 0x844a583e70846 0x29fc53a8a530a32 0x15fc0ee813f0dda 0x5aa018c0730dce) (w 0x77428c86290476 0x2a74253403b80e6 0x5041718c7f0f62 0xedc1928ac1024e))) (q (q (w 0x217420b803901aa 0x136426d85af1176 0xf9c2118db31b02 0x2504010823b0c82) (w 0x1b9c2bf81dd1286 0x8600280730c06 0xedc3fe88130665 0x32f43968b4901ba)) (q (w 0x15c420986cd0daa 0x62c2ef82290d2a 0x154c28f803b0042 0x35c01b80730062) (w 0x17940ee80090afe 0x197c09f86ef0006 0x292004c005014e 0x241f24021800a)))) (q (q (q (w 0x840168003000e 0x5c00c865f007a 0x1406680168013 0xde02780168063) (w 0x3dc2098d2d1181 0x27742a9818b0d2a 0x190428c8931006e 0x270c0ee803100e6)) (q (w 0x27544e989c907aa 0xf401080091396 0x29c32f802d0e06 0x5c00185e5000e) (w 0x260028019027e 0xe1200bc0050661 0x141974019800a 0xc6002823c805b))) (q (q (w 0xcca01bc005072d 0x1419a4039800a 0xf600281128077 0x412020c0050201) (w 0x1408a4043800a 0x13e00282288097 0x242029c0050745 0x14049405f800a)) (q (w 0x21600283ae80db 0x10b2045c00507fd 0x140704091800a 0x25e00280ec8127) (w 0x2642052c005016d 0x1407740ab800a 0x2ce00280f4815f 0x41a05bc0050901))))) (q (q (q (q (w 0x1425240bb800a 0x316002811a817b 0x298a064c0050ac9 0x142d140cb800a) (w 0x3460028102819b 0x42206ac00502bd 0x1411840d7800a 0x386002810e81bb)) (q (w 0x174a015c0050055 0x1404740ed800a 0x3be0028838811f 0xd0a079c00501f5) (w 0x1419e40f5800a 0x3e6002883481ef 0x8a07dc0050445 0x1410f4023800a))) (q (q (w 0x406002810c81fb 0x6a2081c00508d9 0x142394105800a 0x42600281b6820f) (w 0xb0a085c00503cd 0x140b8410d800a 0x160028448821f 0x295c00180ad14b5)) (q (w 0x44e3758009014e 0x456089853b0a85 0x193447d80751409 0x1bac08a88f70006) (w 0x2c422840758226 0x2a43b080650d16 0x29c42ff80cd075a 0x29c37580ad01de)))) (q (q (q (w 0x192056c1130a72 0xda45888085059a 0x38409a40858186 0x27c4aa809c8163) (w 0x28405e80851cda 0x4fc05380130102 0x2040128a848103 0x14e41ac851f0dce)) (q (w 0x1872012c13f07c6 0x1a3400c84350116 0x62c04b8611009e 0x18a2027c5cb014e) (w 0x20609f89470692 0x248c73581d10099 0x28b40398081009e 0x28fc54286a70a6e))) (q (q (w 0xd6401286e700f6 0x4fc0538539015a 0x150c03a83e30226 0xfc168826c804b) (w 0x13607b83090146 0x13f43f8802b1c69 0x39406687f28057 0x27cc3738a850b96)) (q (w 0x94089853900f6 0x14e40dd40258a86 0x1c7c0048025139e 0x1d606e802c809f) (w 0x13e012804f1839 0x27640018539005d 0x273c02789dd0026 0x2600480a7004a))))))) (q (q (q (q (q (q (w 0x28fa012c69d1505 0x23452d404f8142 0x293c0098a5280f7 0x6840198404810b) (w 0x1ea019c0dd03f2 0x4c47f408b973a 0x13c400a408d91f6 0x12c09a4015818e)) (q (w 0x3ec00b40438086 0x3f403240178096 0x10405b803b06d6 0x9aa020c101026a) (w 0x25e07b82fb01fa 0x14e02983090205 0x4d402580fb0075 0x1d601e80748097))) (q (q (w 0x8d2025c0c90095 0x344058409f8486 0x29e1c48b808147 0x1f32005c00b1999) (w 0x179c1ef40ad98ae 0x2b4c06085fc8163 0x5243e8878109b2 0x24a205bc41900e6)) (q (w 0x31fc5a5848509ba 0x107c09787ff0242 0x162468d88d30c4a 0x2f650985730af6) (w 0x28fc735858b1679 0x316a060c923027e 0x28fc735858b0832 0x23ea061c923027e)))) (q (q (q (w 0x23ea063c9f301e6 0x2132064c08f01ea 0xfba066c6b10c42 0x247a068c3790772) (w 0xa6c05a801d0982 0x2d1c0a586850be2 0xd1c234878110ce 0x4fc73581d104a2)) (q (w 0x13c491858b0712 0x468c401d8016 0x36c03240b5940a 0x4d407e80a90a0e) (w 0x40401d80f90266 0x3245278a850046 0x8e00588fb01ae 0x219c0438db311a5))) (q (q (w 0x8c02f87470542 0x14d411c87d70832 0x14fc51680c914ce 0x22c352810b11f6) (w 0x29c45428a4f01b2 0x8e004800b019a 0x94c12283630081 0xa84083827300ca)) (q (w 0x234c2d780870616 0x1d1c4338db30be2 0x161c6e582390832 0x2a0c011892303ae) (w 0x1a940458a2d0216 0x299c1de80d90a7e 0x293c54280cd14e2 0x2400588fb0192))))) (q (q (q (q (w 0x28246634023816a 0x200443783cb01a2 0x16d42de87870f12 0x48c0ee8011164a) (w 0x67c06980a48023 0x2243cf806900c2 0x34d415d87e50102 0x344146838705d6)) (q (w 0xf0409181dd07de 0x29dc4ec89470022 0x1e201dc007016a 0x1245d28459019e) (w 0x18b43d781e5014a 0x8cc76e805b01e2 0xcec68383df003e 0x1fec3ff8a990f06))) (q (q (w 0x44469830b0076 0x1c4a381230782 0x7741de89d914ee 0x142c352810b1506) (w 0x14c4516803d02f6 0x2a1452780d900f6 0x8c06680b514e2 0x355400740118016)) (q (w 0xe415b86d50d26 0x17c0da80fb0136 0x8945628135018a 0x177c28180911ad6) (w 0x1a941de803d0022 0x140454280cd14e2 0x4600580b5149e 0x1e2454e81cb0501)))) (q (q (q (w 0x21bc43382e11006 0x36cc34180e901be 0x161c0ee84e709a6 0xfcc1df82ea803f) (w 0xee1c4881d01a2 0x15e42fa84db10b9 0x2a7456b80ff098a 0x7c01d87fd1002)) (q (w 0x8945628065052a 0x28b407589470bbe 0x248c2c383890a62 0x276453b80070022) (w 0x42c541802303ba 0x293c06c807b0d4a 0x33405a8a71150a 0x98401c40118016))) (q (q (w 0x1b5402f80a3005a 0x354c04f84530562 0x8c09f85590d4a 0x33453880d90022) (w 0x2c05a8a85149e 0xfcc14d803a805b 0xe24234801f068e 0xb4491801d1cd6)) (q (w 0x77454180110472 0x364352807b0216 0x29c44ec8a77000e 0x2d45278a85019a) (w 0x3a540058023027e 0x23c24a4007816a 0x172003c0070023 0x12c081807d020e)))))) (q (q (q (q (q (w 0x3dc1848131020a 0x1c05a89f3145a 0x76005804f19a6 0x39c36880fd017d) (w 0x7e07b807501ba 0xf6c0c580370205 0x2644d240238612 0x1443c9850d002a)) (q (w 0x19404b805700aa 0x3dc02581ab00ee 0x9fc30080ed0612 0x1404669800713e6) (w 0x90402c40158012 0x10c293852900ee 0x714263835b1126 0x1b444d2801709ee))) (q (q (w 0xdc35681af01ca 0x8c0ff801500da 0x9fc30080ed003e 0x31c09f85010222) (w 0x27cc07b8cd3015e 0x14a00ac009000e 0x42402540178166 0x36dc144803701fa)) (q (w 0x5c3748a71077a 0x3dc1848015149e 0x334c00380b513e6 0x74004845f0bca) (w 0x1ae200ac00b009e 0x296c2d48a710a5e 0x334c00380b513e6 0x560058015009e)))) (q (q (q (w 0xfc00ec0fd00b9 0x4c408281ab0206 0x27cc07b830904fe 0x334c00a850b0026) (w 0x207c15f401f800e 0x37440c874711a6 0x24533841914b6 0x32c17a87a4805b)) (q (w 0x211c5698c3510ce 0x39ac0618cdd00d2 0x15fc31c8123005a 0x2a0c0de8a71128e) (w 0x5c057827f0046 0x3dc09f8a1314ee 0x1c0638a5b13e6 0x142c0098a670832))) (q (q (w 0x28b4004801519a6 0x142c00989d9003e 0x5e68c801519a6 0x414026801d07f9) (w 0xc2407b813109f2 0x4c4f980170b52 0x334c00380150a16 0x28b463380c2803b)) (q (w 0x2bc55e8123003a 0x342f289d914ce 0x31c05c88d3039e 0x3dc00b80331246) (w 0x142c009800713e6 0x440048cd3002a 0x462a48cc4800f 0x2453386df0129))))) (q (q (q (q (w 0x1b842a340158016 0x276436f807e802f 0x151a00bc00b002e 0x2c5a00bc0170dde) (w 0x2aa00ec6df0002 0x1c00b801f8dda 0x2c4ee80238012 0x297c29b8c3e805b)) (q (w 0xb60058a31005a 0x240554033803a 0x147c2a14037800e 0x8c4ec4037806e) (w 0x296a011c0330a8a 0x8e01980230a8a 0x2c01186df0139 0x1ac6d080828067))) (q (q (w 0x2aa01cc1e30176 0x11c51180170dd2 0x1c0118033145a 0x14dc68c40178012) (w 0x11a00bc0170a8a 0xb400e8a2d0516 0x31941b64017802e 0x5e0058017009e)) (q (w 0x23fa011c623000d 0x297c00f800b0022 0x24003800b13ba 0x372a00fc01d0023) (w 0xb62a489d90dda 0x239447d85330a85 0x155a00fc01f005a 0x4fc22f86ef0002)))) (q (q (q (w 0x147c0a985568003 0x1c09f845f0156 0x7c000848d0012 0x3a52000c0170022) (w 0x2843c8401182a6 0x600089cb0016 0x2c4ee8a0501c5 0x4429783a6802f)) (q (w 0x2840ba4011803a 0x2c00080170022 0x297c01b89dc8003 0x2ac03d40118016) (w 0x7600380090016 0x28b200fc50b0001 0x334c00988fb0a7e 0x334c0098a4f003e))) (q (q (w 0x2764376801d003e 0xb600f8cd30026 0x19c57588d110cd 0x73414889030046) (w 0x8e00380010afe 0xce00380711a59 0x8c2de84db1c4d 0x8e00081cd0656)) (q (w 0x1f5c0118d830ff9 0x704352810b1506 0x299c5098a7713e6 0x7c0008cd30026) (w 0xa401c40378012 0x7c06b8013021e 0x234c0ef80328053 0x244541857f0052)))))))) (q (q (q (q (q (w 0x27cc01b89470126 0x23ec53386470832 0x7c0008cd30026 0x1aca014c0070012) (w 0xce00f8cd30026 0x42c541888b0045 0x29dc4f980330d4a 0x299c20c89d91426)) (q (w 0x42c08cd30026 0x2a0a011c01f0012 0x8c4a38093014e 0x27cc01489230b02) (w 0x334c0098a6713b2 0x293c00f80090002 0x7400f8cd30026 0xb4669801314b6))) (q (q (w 0x4c4ec86ed003e 0x14dc011c01f19a6 0x7c6698013145a 0x2f405840299a32) (w 0x299c20c8a770782 0x24003800100e6 0x2a9c4b18670805b 0x6435582771a92)) (q (w 0x56c0c58611001e 0x23ec1ac802d128e 0x27cc00280250a76 0x172c014845f0bca) (w 0x334c00989d90046 0x1600f8009000e 0x7c00981a31505 0x74403980c08033)))) (q (q (q (w 0x27cc002853b11f6 0x640098a670052 0x1c00f8cd30046 0x212002cd190012) (w 0x2ac09640198dda 0x147c2a08003008a 0x14e40028009000e 0xbc2a18023800a)) (q (w 0x1600280230006 0x3cc002402387c6 0x117c08b8cc4804b 0x72014c0050016) (w 0x4c53881830dda 0x45c04686eb0052 0x94002801f08be 0x2b400040298016))) (q (q (w 0x94037808c805b 0x44019c00b003e 0xcc74a801c8023 0x4600f80110026) (w 0x154c28f80ab02dd 0x2401980290022 0x46012801f000e 0x18c05b80271d3d)) (q (w 0x3944a383030246 0x28b43238033033a 0x172c00a80290026 0x1c00881f919a6) (w 0x7600f80050002 0x234c4a383db0055 0x248c06081cf037e 0x4400685cb003a))))) (q (q (q (q (w 0x4c516803300e6 0x1400a802919a6 0x640118007003e 0x150a005c00b003e) (w 0x2e008800b0a72 0x2762006c023021a 0x7c00580170026 0x12001c0030023)) (q (w 0x18f2009c0110062 0x23044e78b7f07aa 0x18d422f80dd1032 0x400981590042) (w 0x24005801f000e 0x17200ac011000a 0x1e4c1fe800f17fe 0x1aac08c843b00da))) (q (q (w 0x23040a1899d0d5a 0x139c3c488230d8e 0x211c33f820d09b2 0xb425b801b1096) (w 0xf544858c4918fa 0x274c4e789d116fe 0x3540ac81bd002a 0x5c010863502c6)) (q (w 0x45c337845f00e6 0x1c0068013000a 0x7c01280010016 0x10e400880030012) (w 0x4401a801f004a 0x14e40084001800a 0xc005802f0002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h91 h108 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4083,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1656 u128 128),Z2537⟩,⟨⟨Z179,Z3811,Z179,Z179⟩,⟨(R u21 Z1052 21),Z4161,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R u37 Z1880 37),Z2770⟩,⟨⟨Z488,Z3940,Z488,Z488⟩,Z1222,(R u121 Z2093 121),Z3155⟩,⟨⟨Z694,Z4014,Z694,Z694⟩,Z1512,Z2342,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z4104,Z922,Z922⟩,Z1732,Z2594⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,(R u21 Z1085 21),(R u37 Z1910 37),(R Z2829 u56 56)⟩,⟨⟨Z517,Z3956,Z517,Z517⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2192 u41 41) u44 44),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z746,Z4032,Z746,Z746⟩,Z1538,Z2371,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z968,Z4122,Z968,Z968⟩,Z1772,Z2657⟩,⟨⟨Z379,(R Z3902 u91 91),Z379,Z379⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z567,Z3974,Z567,Z567⟩,Z1433,(R u108 Z2259 108),Z3325⟩,⟨⟨Z781,Z4049,Z781,Z781⟩,Z1559,Z2408,Z3522⟩⟩,⟨⟨⟨Z150,Z3756,Z150,Z150⟩,⟨Z1017,Z4141,Z1017,Z1017⟩,Z1825,(R u120 Z2685 120)⟩,⟨⟨Z462,Z3922,Z462,Z462⟩,Z1190,Z2022,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z625,Z3993,Z625,Z625⟩,(R (R Z1470 u25 25) u61 61),(R u37 Z2291 37),Z3380⟩,⟨⟨Z804,Z4066,Z804,Z804⟩,(R Z1600 u91 91),Z2428,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4087,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2560⟩,⟨⟨Z186,Z3818,Z186,Z186⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u120 Z2790 120)⟩,⟨⟨Z497,Z3944,Z497,Z497⟩,(R u120 Z1226 120),(R u121 Z2109 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z702,(R Z4018 u91 91),Z702,Z702⟩,Z1516,Z2346,Z3439⟩⟩,⟨⟨⟨Z61,Z3661,Z61,Z61⟩,⟨Z927,Z4108,Z927,Z927⟩,Z1750,Z2639⟩,⟨⟨Z332,Z3876,Z332,Z332⟩,(R u85 Z1106 85),(R u37 Z1915 37),(R u120 Z2839 120)⟩,⟨⟨Z521,Z3961,Z521,Z521⟩,Z1325,(R u108 Z2203 108),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z753,Z4036,Z753,Z753⟩,Z1542,Z2375,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u91 91),Z4126,(R Z988 u91 91),(R Z988 u91 91)⟩,Z1787,Z2667⟩,⟨⟨Z403,Z3907,Z403,Z403⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3979,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1437,(R u108 Z2265 108),Z3331⟩,⟨⟨Z785,(R Z4053 u91 91),Z785,Z785⟩,Z1563,Z2413,Z3546⟩⟩,⟨⟨⟨Z156,Z3760,Z156,Z156⟩,⟨Z1030,Z4146,Z1030,Z1030⟩,(R Z1842 u44 44),(R u120 Z2690 120)⟩,⟨⟨Z470,Z3926,Z470,Z470⟩,Z1199,(R Z2034 u56 56),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z643 u5 5),Z3997,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1484 85),(R u101 Z2311 101),Z3386⟩,⟨⟨Z808,Z4070,Z808,Z808⟩,Z1620,Z2444,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z4092,Z896,Z896⟩,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58)⟩,⟨⟨(R Z272 u5 5),Z3854,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1069 85),(R u101 Z1896 101),(R u120 Z2794 120)⟩,⟨⟨Z503,Z3948,Z503,Z503⟩,(R u121 Z1268 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3192⟩,⟨⟨Z720,Z4022,Z720,Z720⟩,Z1525,Z2358,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z4113,Z934,Z934⟩,Z1758,(R Z2645 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3880,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1936 101),Z2849⟩,⟨⟨Z539,(R Z3965 u91 91),Z539,Z539⟩,(R Z1338 u122 122),(R u108 Z2251 108),(R Z3263 u123 123)⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,Z1546,Z2383,Z3509⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,Z4131,Z996,Z996⟩,Z1800,Z2676⟩,⟨⟨(R u1 Z408 1),Z3913,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨Z605,Z3983,Z605,Z605⟩,(R Z1441 u91 91),(R u108 Z2269 108),Z3337⟩,⟨⟨Z789,(R Z4057 u91 91),Z789,Z789⟩,Z1579,Z2417,Z3551⟩⟩,⟨⟨⟨Z160,Z3776,Z160,Z160⟩,⟨Z1039,Z4151,Z1039,Z1039⟩,(R u108 Z1846 108),Z2697⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,Z1214,(R u120 Z2047 120),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z648,Z4001,Z648,Z648⟩,Z1496,Z2325,Z3413⟩,⟨⟨Z814,Z4074,Z814,Z814⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,Z4100,Z904,Z904⟩,Z1726,(R Z2589 u122 122)⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,(R u21 Z1078 21),(R u37 Z1906 37),Z2798⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,Z1288,(R u108 Z2154 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z724,Z4026,Z724,Z724⟩,Z1532,Z2365,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z944,Z4117,Z944,Z944⟩,Z1763,Z2650⟩,⟨⟨Z372,Z3896,Z372,Z372⟩,Z1129,(R u101 Z1940 101),(R u120 Z2889 120)⟩,⟨⟨Z547,Z3970,Z547,Z547⟩,(R u59 Z1361 59),(R u108 Z2255 108),Z3321⟩,⟨⟨Z775,Z4044,Z775,Z775⟩,Z1554,Z2389,Z3515⟩⟩,⟨⟨⟨Z139,Z3747,Z139,Z139⟩,⟨Z1012,Z4136,Z1012,Z1012⟩,Z1811,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z449 65),Z3918,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1180,Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z612,Z3987,Z612,Z612⟩,(R Z1445 u91 91),(R u108 Z2275 108),Z3372⟩,⟨⟨Z794,(R Z4062 u91 91),Z794,Z794⟩,Z1588,Z2424,Z3568⟩⟩,⟨⟨⟨Z174,Z3783,Z174,Z174⟩,⟨(R u21 Z1046 21),Z4157,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,(R u120 Z1218 120),(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),Z4008,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1504,Z2333,Z3422⟩,⟨⟨Z819,Z4079,Z819,Z819⟩,Z1649,(R u108 Z2474 108),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4084,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1657 u128 128),Z2541⟩,⟨⟨Z180,Z3813,Z180,Z180⟩,⟨(R u21 Z1057 21),Z4165,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u37 Z1882 37),Z2771⟩,⟨⟨Z491,Z3941,Z491,Z491⟩,(R u120 Z1223 120),(R u121 Z2096 121),Z3158⟩,⟨⟨Z695,Z4015,Z695,Z695⟩,Z1513,Z2343,Z3434⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,Z4105,Z923,Z923⟩,Z1734,(R Z2617 u49 49)⟩,⟨⟨(R Z323 u5 5),Z3868,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1086 21),(R u37 Z1911 37),(R Z2830 u56 56)⟩,⟨⟨Z518,Z3958,Z518,Z518⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2197 108),Z3251⟩,⟨⟨Z747,Z4033,Z747,Z747⟩,Z1539,Z2372,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z969,Z4123,Z969,Z969⟩,Z1773,Z2661⟩,⟨⟨Z400,Z3903,Z400,Z400⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z587 u44 44),Z3975,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1434,(R u108 Z2261 108),Z3326⟩,⟨⟨Z782,(R Z4050 u91 91),Z782,Z782⟩,Z1560,Z2409,Z3524⟩⟩,⟨⟨⟨Z151,Z3757,Z151,Z151⟩,⟨Z1020,Z4142,Z1020,Z1020⟩,Z1831,(R u120 Z2686 120)⟩,⟨⟨Z463,Z3923,Z463,Z463⟩,Z1193,Z2024,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z634,Z3994,Z634,Z634⟩,(R u85 Z1475 85),(R (R Z2299 u41 41) u61 61),Z3382⟩,⟨⟨Z805,Z4067,Z805,Z805⟩,Z1606,Z2430,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4088,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u120 Z2791 120)⟩,⟨⟨Z498,(R Z3945 u91 91),Z498,Z498⟩,(R u120 Z1227 120),Z2117,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z706,Z4019,Z706,Z706⟩,Z1518,Z2348,Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,Z4109,Z929,Z929⟩,Z1754,(R Z2641 u123 123)⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R u120 Z2840 120)⟩,⟨⟨Z522,Z3962,Z522,Z522⟩,Z1328,(R u108 Z2205 108),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z754,Z4037,Z754,Z754⟩,Z1543,Z2376,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z4127,Z989,Z989⟩,Z1791,(R Z2669 u56 56)⟩,⟨⟨Z404,Z3908,Z404,Z404⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3980,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1438,(R u108 Z2266 108),Z3333⟩,⟨⟨Z786,(R Z4054 u91 91),Z786,Z786⟩,Z1565,Z2414,Z3547⟩⟩,⟨⟨⟨Z157,Z3762,Z157,Z157⟩,⟨Z1036,Z4147,Z1036,Z1036⟩,(R Z1843 u44 44),(R u120 Z2691 120)⟩,⟨⟨Z471,Z3927,Z471,Z471⟩,(R Z1205 u56 56),(R Z2035 u56 56),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z644 u5 5),Z3998,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3399⟩,⟨⟨Z811,Z4071,Z811,Z811⟩,(R Z1627 u28 28),Z2450,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4097,Z898,Z898⟩,Z1712,Z2580⟩,⟨⟨Z284,Z3858,Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),(R u120 Z2795 120)⟩,⟨⟨Z504,Z3949,Z504,Z504⟩,(R u121 Z1271 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3204⟩,⟨⟨Z721,Z4023,Z721,Z721⟩,Z1527,Z2359,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4114,Z936,Z936⟩,Z1759,(R Z2646 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3881,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1937 101),Z2850⟩,⟨⟨Z542,Z3966,Z542,Z542⟩,(R Z1339 u122 122),(R u108 Z2252 108),Z3317⟩,⟨⟨Z772,Z4041,Z772,Z772⟩,Z1547,Z2385,Z3510⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1001,Z4132,Z1001,Z1001⟩,Z1801,Z2677⟩,⟨⟨(R u1 Z411 1),Z3915,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨(R u108 Z609 108),Z3984,(R u108 Z609 108),(R u108 Z609 108)⟩,(R Z1442 u91 91),(R u108 Z2271 108),Z3338⟩,⟨⟨Z790,(R Z4058 u91 91),Z790,Z790⟩,Z1582,Z2418,Z3563⟩⟩,⟨⟨⟨Z161,Z3778,Z161,Z161⟩,⟨Z1040,Z4152,Z1040,Z1040⟩,(R u108 Z1849 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z475,Z3931,Z475,Z475⟩,(R u120 Z1215 120),(R u120 Z2049 120),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z650,Z4002,Z650,Z650⟩,Z1500,Z2329,Z3417⟩,⟨⟨Z815,Z4076,Z815,Z815⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z906,Z4101,Z906,Z906⟩,Z1727,(R Z2591 u122 122)⟩,⟨⟨Z290,Z3862,Z290,Z290⟩,(R u21 Z1079 21),(R u37 Z1907 37),Z2799⟩,⟨⟨Z513,Z3953,Z513,Z513⟩,Z1305,(R u108 Z2156 108),(R Z3209 u122 122)⟩,⟨⟨Z740,Z4027,Z740,Z740⟩,Z1533,Z2367,Z3462⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨Z945,Z4118,Z945,Z945⟩,Z1765,Z2651⟩,⟨⟨Z374,Z3897,Z374,Z374⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u120 Z2892 120)⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,(R (R Z1362 u25 25) u28 28),(R u108 Z2256 108),Z3322⟩,⟨⟨Z776,Z4045,Z776,Z776⟩,Z1556,Z2390,Z3517⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨(R Z1013 u28 28),Z4138,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1813,Z2681⟩,⟨⟨Z455,Z3919,Z455,Z455⟩,Z1182,Z2016,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z618,Z3988,Z618,Z618⟩,(R u21 Z1449 21),Z2276,Z3373⟩,⟨⟨Z795,(R Z4063 u91 91),Z795,Z795⟩,Z1589,Z2425,Z3569⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,⟨(R u21 Z1048 21),Z4158,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z480,Z3937,Z480,Z480⟩,Z1219,(R u120 Z2056 120),(R u121 Z3143 121)⟩,⟨⟨Z671,Z4011,Z671,Z671⟩,Z1507,Z2335,Z3427⟩,⟨⟨Z820,Z4080,Z820,Z820⟩,Z1653,(R u108 Z2479 108),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4085,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1658 u128 128),Z2553⟩,⟨⟨Z181,Z3816,Z181,Z181⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4166,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨⟨Z495,Z3942,Z495,Z495⟩,(R u120 Z1224 120),(R u121 Z2102 121),Z3178⟩,⟨⟨Z697,Z4016,Z697,Z697⟩,Z1514,Z2344,Z3436⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,Z4106,Z924,Z924⟩,Z1735,Z2630⟩,⟨⟨(R Z326 u5 5),Z3874,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1912 37),(R u120 Z2837 120)⟩,⟨⟨Z519,Z3959,Z519,Z519⟩,Z1315,(R u108 Z2198 108),Z3253⟩,⟨⟨Z748,(R Z4034 u91 91),Z748,Z748⟩,Z1540,Z2373,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z972,Z4124,Z972,Z972⟩,Z1774,Z2662⟩,⟨⟨Z401,Z3904,Z401,Z401⟩,(R u21 Z1141 21),(R u37 Z1962 37),(R u120 Z2908 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3976,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1435,(R u108 Z2263 108),Z3327⟩,⟨⟨Z783,(R Z4051 u91 91),Z783,Z783⟩,Z1561,Z2411,Z3525⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,⟨Z1024,Z4143,Z1024,Z1024⟩,(R Z1839 u44 44),Z2687⟩,⟨⟨Z465,(R Z3924 u91 91),Z465,Z465⟩,Z1194,Z2026,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R Z639 u5 5),Z3995,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1481 85),(R u101 Z2304 101),Z3384⟩,⟨⟨Z806,Z4068,Z806,Z806⟩,Z1608,Z2435,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4089,Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3823,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u120 Z2792 120)⟩,⟨⟨Z499,Z3946,Z499,Z499⟩,(R u120 Z1228 120),Z2135,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z718,Z4020,Z718,Z718⟩,Z1519,Z2353,Z3446⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,Z4111,Z930,Z930⟩,Z1755,(R Z2642 u123 123)⟩,⟨⟨Z335,Z3878,Z335,Z335⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨Z524,Z3963,Z524,Z524⟩,(R Z1336 u122 122),(R Z2222 u123 123),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z764,Z4038,Z764,Z764⟩,Z1544,Z2377,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z4128,Z990,Z990⟩,Z1797,(R u120 Z2674 120)⟩,⟨⟨Z405,Z3909,Z405,Z405⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨(R u108 Z601 108),Z3981,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1439,(R u108 Z2267 108),Z3334⟩,⟨⟨Z787,(R Z4055 u91 91),Z787,Z787⟩,Z1570,Z2415,Z3548⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨Z1037,Z4148,Z1037,Z1037⟩,(R Z1844 u44 44),(R u120 Z2692 120)⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,(R Z1206 u56 56),(R u120 Z2043 120),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z645,Z3999,Z645,Z645⟩,(R u85 Z1490 85),(R u101 Z2317 101),Z3403⟩,⟨⟨Z812,Z4072,Z812,Z812⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z4098,Z899,Z899⟩,Z1723,Z2586⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z505,Z3950,Z505,Z505⟩,(R u121 Z1280 121),(R (R Z2142 u41 41) u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z722,Z4024,Z722,Z722⟩,Z1529,Z2361,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z4115,Z941,Z941⟩,Z1760,Z2647⟩,⟨⟨Z365,Z3886,Z365,Z365⟩,(R u85 Z1112 85),(R u101 Z1938 101),Z2852⟩,⟨⟨Z543,Z3967,Z543,Z543⟩,(R Z1340 u122 122),(R u108 Z2253 108),Z3318⟩,⟨⟨Z773,Z4042,Z773,Z773⟩,Z1550,Z2386,Z3512⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1010 u28 28),Z4133,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1808,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z417 1),Z3916,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨(R u108 Z610 108),(R Z3985 u91 91),(R u108 Z610 108),(R u108 Z610 108)⟩,(R Z1443 u91 91),(R u108 Z2273 108),Z3339⟩,⟨⟨Z792,(R Z4059 u91 91),Z792,Z792⟩,Z1583,Z2420,Z3564⟩⟩,⟨⟨⟨Z172,Z3780,Z172,Z172⟩,⟨Z1041,Z4153,Z1041,Z1041⟩,(R u108 Z1855 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z476,Z3932,Z476,Z476⟩,Z1216,(R u120 Z2051 120),(R u121 Z3132 121)⟩,⟨⟨(R Z668 u69 69),Z4003,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1501,Z2330,Z3418⟩,⟨⟨Z817,Z4077,Z817,Z817⟩,Z1633,(R (R Z2461 u44 44) u64 64),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4102,Z908,Z908⟩,Z1728,(R Z2592 u122 122)⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z2804⟩,⟨⟨Z515,Z3954,Z515,Z515⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2168 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z743,Z4029,Z743,Z743⟩,Z1536,Z2369,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z946,Z4119,Z946,Z946⟩,Z1770,Z2655⟩,⟨⟨Z375,Z3899,Z375,Z375⟩,(R u21 Z1131 21),Z1958,(R u120 Z2897 120)⟩,⟨⟨Z556,Z3972,Z556,Z556⟩,Z1431,(R u108 Z2257 108),Z3323⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1557,Z2391,Z3519⟩⟩,⟨⟨⟨Z146,Z3752,Z146,Z146⟩,⟨(R Z1014 u28 28),Z4139,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1814,Z2682⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,Z1187,Z2018,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z621,Z3991,Z621,Z621⟩,(R u21 Z1455 21),(R u37 Z2278 37),Z3375⟩,⟨⟨Z796,(R Z4064 u91 91),Z796,Z796⟩,Z1595,Z2426,Z3570⟩⟩,⟨⟨⟨Z177,Z3800,Z177,Z177⟩,⟨(R u21 Z1049 21),Z4159,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,Z1220,(R u120 Z2057 120),(R u121 Z3144 121)⟩,⟨⟨Z678,Z4012,Z678,Z678⟩,Z1510,Z2340,Z3428⟩,⟨⟨Z823,Z4081,Z823,Z823⟩,(R Z1654 u128 128),(R Z2485 u128 128),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4086,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2554⟩,⟨⟨Z184,Z3817,Z184,Z184⟩,⟨(R u85 Z1060 85),Z4167,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1889 101),(R Z2777 u56 56)⟩,⟨⟨Z496,Z3943,Z496,Z496⟩,Z1225,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z698,Z4017,Z698,Z698⟩,Z1515,Z2345,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z4107,Z926,Z926⟩,Z1737,Z2636⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u120 Z2838 120)⟩,⟨⟨Z520,Z3960,Z520,Z520⟩,Z1316,(R u108 Z2201 108),Z3257⟩,⟨⟨Z749,Z4035,Z749,Z749⟩,Z1541,Z2374,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z983 u91 91),Z4125,(R Z983 u91 91),(R Z983 u91 91)⟩,Z1775,Z2663⟩,⟨⟨Z402,Z3906,Z402,Z402⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3978,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1436,(R u108 Z2264 108),Z3328⟩,⟨⟨Z784,(R Z4052 u91 91),Z784,Z784⟩,Z1562,Z2412,Z3545⟩⟩,⟨⟨⟨Z155,Z3759,Z155,Z155⟩,⟨Z1026,Z4145,Z1026,Z1026⟩,(R Z1840 u44 44),Z2688⟩,⟨⟨Z469,Z3925,Z469,Z469⟩,Z1196,Z2029,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R Z640 u5 5),Z3996,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1482 85),(R u101 Z2307 101),Z3385⟩,⟨⟨Z807,Z4069,Z807,Z807⟩,Z1614,Z2437,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4090,Z894,Z894⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z271 u5 5),Z3830,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u120 Z2793 120)⟩,⟨⟨Z502,Z3947,Z502,Z502⟩,Z1229,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z719,Z4021,Z719,Z719⟩,Z1521,Z2354,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4112,Z932,Z932⟩,Z1756,(R Z2644 u123 123)⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R u120 Z2842 120)⟩,⟨⟨Z538,Z3964,Z538,Z538⟩,(R Z1337 u122 122),(R u108 Z2250 108),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z766,Z4039,Z766,Z766⟩,Z1545,Z2382,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z4130,Z995,Z995⟩,Z1799,Z2675⟩,⟨⟨Z406,Z3910,Z406,Z406⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨(R u108 Z604 108),Z3982,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1440,(R u108 Z2268 108),Z3335⟩,⟨⟨Z788,(R Z4056 u91 91),Z788,Z788⟩,Z1575,Z2416,Z3550⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨Z1038,Z4149,Z1038,Z1038⟩,Z1845,Z2693⟩,⟨⟨Z473,Z3929,Z473,Z473⟩,Z1213,(R u120 Z2045 120),Z3052⟩,⟨⟨Z647,Z4000,Z647,Z647⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3412⟩,⟨⟨Z813,Z4073,Z813,Z813⟩,(R (R Z1629 u28 28) u64 64),(R Z2457 u44 44),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4099,Z903,Z903⟩,Z1724,(R Z2588 u122 122)⟩,⟨⟨Z288,Z3860,Z288,Z288⟩,(R u21 Z1077 21),Z1905,Z2797⟩,⟨⟨Z507,Z3951,Z507,Z507⟩,(R Z1282 u91 91),(R (R Z2143 u44 44) u58 58),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z723,Z4025,Z723,Z723⟩,Z1530,Z2362,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z4116,Z943,Z943⟩,Z1761,Z2649⟩,⟨⟨Z369,Z3895,Z369,Z369⟩,Z1128,(R u101 Z1939 101),(R u120 Z2886 120)⟩,⟨⟨Z545,Z3969,Z545,Z545⟩,Z1358,(R u108 Z2254 108),Z3319⟩,⟨⟨Z774,Z4043,Z774,Z774⟩,Z1553,Z2387,Z3514⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1011 u28 28),Z4134,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1809,(R u120 Z2679 120)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3917,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1171 85),Z2009,(R u121 Z2944 121)⟩,⟨⟨(R u108 Z611 108),(R Z3986 u91 91),(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1444 u91 91),(R u108 Z2274 108),Z3341⟩,⟨⟨Z793,(R Z4060 u91 91),Z793,Z793⟩,Z1587,Z2421,Z3566⟩⟩,⟨⟨⟨Z173,Z3782,Z173,Z173⟩,⟨(R u21 Z1044 21),Z4156,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u108 Z1862 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,(R u120 Z1217 120),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),Z4004,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1503,Z2332,Z3420⟩,⟨⟨Z818,Z4078,Z818,Z818⟩,Z1638,(R u108 Z2472 108),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4103,Z920,Z920⟩,Z1729,(R Z2593 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3864,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u37 Z1909 37),Z2806⟩,⟨⟨Z516,Z3955,Z516,Z516⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2170,Z3211⟩,⟨⟨Z745,Z4031,Z745,Z745⟩,Z1537,Z2370,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,Z4121,Z962,Z962⟩,Z1771,Z2656⟩,⟨⟨Z378,Z3901,Z378,Z378⟩,(R u21 Z1132 21),(R u37 Z1959 37),(R u120 Z2898 120)⟩,⟨⟨Z565,Z3973,Z565,Z565⟩,Z1432,(R u108 Z2258 108),Z3324⟩,⟨⟨Z778,Z4048,Z778,Z778⟩,Z1558,Z2392,Z3521⟩⟩,⟨⟨⟨Z149,Z3755,Z149,Z149⟩,⟨(R Z1015 u28 28),Z4140,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1818,(R u120 Z2684 120)⟩,⟨⟨Z460,Z3921,Z460,Z460⟩,Z1188,Z2020,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z622,Z3992,Z622,Z622⟩,(R u21 Z1461 21),(R u37 Z2285 37),Z3376⟩,⟨⟨Z797,Z4065,Z797,Z797⟩,Z1599,Z2427,Z3572⟩⟩,⟨⟨⟨Z178,Z3810,Z178,Z178⟩,⟨(R u21 Z1050 21),Z4160,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1879 37),Z2753⟩,⟨⟨Z486,Z3939,Z486,Z486⟩,(R u120 Z1221 120),Z2059,(R u121 Z3150 121)⟩,⟨⟨Z693,Z4013,Z693,Z693⟩,Z1511,Z2341,Z3432⟩,⟨⟨Z825,Z4082,Z825,Z825⟩,(R Z1655 u128 128),(R u121 Z2516 121),Z3616⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
