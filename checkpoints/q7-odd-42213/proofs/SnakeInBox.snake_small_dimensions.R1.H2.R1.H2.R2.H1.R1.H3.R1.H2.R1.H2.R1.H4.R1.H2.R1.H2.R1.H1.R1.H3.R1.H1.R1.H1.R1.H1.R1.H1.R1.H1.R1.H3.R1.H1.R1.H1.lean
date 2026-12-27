import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2728200 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 100067638165556) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123428) (lf 5436448837) (lf 17114783927)) (node (lf 114910844559501) (lf 106114751733905) (lf 1540282755446259734) (lf 17249050873)) (node (lf 10805780631) (lf 101716973658265) (lf 1843297) (lf 3424567)) (node (lf 53330676293649) (lf 106115691405495) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 5436465223) (lf 8389615675)) (node (lf 29138736029715) (lf 1482805) (lf 9224371956933029675162) (lf 3293443)) (node (lf 1286173) (lf 9224227824150620029082) (lf 130307497435301) (lf 3260743)) (node (lf 8264866511433774596240) (lf 7084410014100092207262) (lf 16040960233) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 125358687682646) (lf 13355901063) (lf 13355901063)) (lf 7449468943) (lf 1712209) (lf 14020088513050138345532)) (node (lf 12147990677) (lf 846776247694688404) (lf 123709890863261) (lf 3490073)) (node (lf 86441664234464075638292494) (lf 106115557187765) (lf 9076870068535266394310) (lf 3539287)) (node (lf 810742502202318980) (lf 141300197728417) (lf 958547) (lf 100066027552796))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 1794259) (lf 14093884496544365527102)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 52232909938719) (lf 3162411)) (node (lf 35736342749213) (lf 7084401006900703232156) (lf 136904835915945) (lf 3457383)) (node (lf 127005338427527) (lf 56630687883271) (lf 1859795) (lf 123155906297886)))) (node (node (node (node (lf 9798992004) (lf 125356405981236) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034107016) (lf 7315497029) (lf 9372063017957162926262)) (node (lf 7674638256168252850316) (lf 1466419) (lf 2040023) (lf 17249050817)) (node (lf 1269787) (lf 136902151184537) (lf 1585320401457250336) (lf 3391803)) (node (lf 106113677910169) (lf 106115691372703) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 6375989319) (lf 17114833147)) (node (lf 29139004465157) (lf 11363716799950764785684) (lf 68725987057741) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 1062975421309026468) (lf 3244363)) (node (lf 29139809902597) (lf 11806208975238779502624) (lf 16040927409) (lf 100065759117336))) (node (node (node (lf 13745036271623) (lf 136354475212896) (lf 13745036271623) (lf 13745036271623)) (lf 12819226791) (lf 123709085573265) (lf 141304224653501)) (node (lf 47830433718291) (lf 1396149973036711974) (lf 16980353181) (lf 3490077)) (node (lf 122606352326807) (lf 139100906021045) (lf 9076870068535266164902) (lf 3408225)) (node (lf 30239724216359) (lf 9445602264933595545760) (lf 1007667) (lf 123155772080156))) (node (node (lf 918828892453707908) (lf 106114751783081) (lf 1810643) (lf 9445881521099197104318)) (node (lf 118209782145171) (lf 101717107974313) (lf 123710025195679) (lf 3326251)) (node (lf 53328528793625) (lf 1564735) (lf 16712016041) (lf 3211631)) (node (lf 1035927981531652230) (lf 126458200178887) (lf 8389599349) (lf 138549069316126)))) (node (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 15906513101) (lf 8121122920)) (node (lf 1812111379) (lf 3959873587) (lf 2039961) (lf 141303956119745)) (node (lf 10404369013426366930962) (lf 94905178124558541550665754) (lf 1859683) (lf 3440961)) (node (lf 88521223381137) (lf 140200686117023) (lf 16040911023) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 1753174) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14027448519) (lf 17114816699)) (node (lf 10537312403) (lf 101716973740181) (lf 15101305051) (lf 3178761)) (node (lf 103914386137229) (lf 35738221977629) (lf 61029808136231) (lf 3178833)) (node (lf 99517413531813) (lf 1441187618913386528) (lf 17248886993) (lf 125354526933016))) (node (node (node (lf 9740061023700435124228) (lf 136354743648356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 14027432081) (lf 1153060609606779068)) (node (lf 47830433718279) (lf 11437260579116744491030) (lf 53332690034775) (lf 3522847)) (node (lf 105014032031887) (lf 139101174472885) (lf 57731273498665) (lf 3375461)) (node (lf 56628540137479) (lf 1613893) (lf 13651140117477859147826) (lf 138548935098396))) (node (node (lf 96217938927759) (lf 12953460911) (lf 1810581) (lf 17249067261)) (node (lf 7895918115861830975622) (lf 106115288719513) (lf 140202833862815) (lf 3375413)) (node (lf 18143888220177) (lf 35738356211759) (lf 1639370194458083372) (lf 3539315)) (node (lf 57727649128457) (lf 745549) (lf 8389566517) (lf 105564391079976)))) (node (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 15906611405) (lf 1153058410315186360)) (node (lf 14161207443) (lf 12148170899) (lf 16846135515) (lf 3195139)) (node (lf 120407194820755) (lf 16845873339) (lf 1876069) (lf 3227973)) (node (lf 123708011454621) (lf 105015642808479) (lf 140203773452495) (lf 1179664))) (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (lf 4228259887) (lf 16040714439) (lf 68726792364093)) (node (lf 99516071190661) (lf 103915996881045) (lf 139103053766813) (lf 3375385)) (node (lf 8117414157133615939724) (lf 68723839311901) (lf 131407277777095) (lf 3408215)) (node (lf 125906229469349) (lf 141300197744801) (lf 1153052362329948336) (lf 139648178307096))) (node (node (node (lf 92918464454789) (lf 138555109113976) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 6107619411) (lf 1720444884832075870)) (node (lf 47832446984199) (lf 101717107859607) (lf 53332690001951) (lf 3375401)) (node (lf 8191210140627843072142) (lf 103915996946589) (lf 136904835916005) (lf 3506533)) (node (lf 127005338443943) (lf 125358017388676) (lf 2023603) (lf 100066161770526))) (node (node (lf 113811198828687) (lf 11879686313) (lf 1761367) (lf 141304358969537)) (node (lf 1261025489527685140) (lf 136901614297241) (lf 140202699579551) (lf 3506485)) (node (lf 53330676293661) (lf 69823350956063) (lf 15906676909) (lf 3219847)) (node (lf 10920940892388331913224) (lf 1794253) (lf 16712130775) (lf 125355600674856))))) (node (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 6241787981) (lf 16577781975)) (node (lf 6493974569610265067656) (lf 12953460905) (lf 14430036119) (lf 141304224751841)) (node (lf 10268893321) (lf 136901614280873) (lf 1585320401457348688) (lf 3473719)) (node (lf 88521357631633) (lf 106115691405471) (lf 1135037413527748780) (lf 3506557))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 6376005711) (lf 8523833435)) (node (lf 15944596496389) (lf 33538661720085) (lf 1810525) (lf 3326211)) (node (lf 33537051025429) (lf 1548349) (lf 1062977070778040516) (lf 3342663)) (node (lf 1351717) (lf 9371810785588751483038) (lf 17248936173) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 53331750395921) (lf 14020088509751603462204)) (node (lf 12147925125) (lf 846777897163456660) (lf 139103322218653) (lf 3522841)) (node (lf 86441664369572614550798358) (lf 106115557187741) (lf 9076870068535266394278) (lf 3277149)) (node (lf 1026915284316102788) (lf 106115288670369) (lf 958515) (lf 105563585773596))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 1728659) (lf 9445881521099734106334)) (node (lf 100615582834823) (lf 9076653869361651826838) (lf 69825364418639) (lf 3195179)) (node (lf 53328528793629) (lf 9298023808194401697964) (lf 16712016101) (lf 3539303)) (node (lf 127005875298439) (lf 1468229558850871302) (lf 1859763) (lf 125354929586206)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 163831125229612) (lf 7315628109) (lf 2039929)) (node (lf 7674638256168252850312) (lf 3691421747) (lf 1761433) (lf 141304224555201)) (node (lf 17044376608787) (lf 7084382990303170461848) (lf 1585320401323032608) (lf 3350935)) (node (lf 106113677910161) (lf 140200686117047) (lf 1648378493358686254) (lf 3441023))) (node (node (node (lf 4764852231) (lf 136352327729216) (lf 4764852231) (lf 4764852231)) (lf 15906218149) (lf 7449731143) (lf 16980599003)) (node (lf 10182836931262867980292) (lf 11363716796102272647188) (lf 53332555702301) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 1062977070777794724) (lf 3260747)) (node (lf 55528894308389) (lf 1441187619047702576) (lf 17248919785) (lf 1245208))) (node (node (node (lf 22541666164743) (lf 138553498501216) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 14027448465) (lf 139104127525053)) (node (lf 30238650343447) (lf 1396149973036711958) (lf 139103053652125) (lf 3408159)) (node (lf 122606352326799) (lf 139100906021021) (lf 9076870067985174806694) (lf 3490145)) (node (lf 30239321546759) (lf 9445602264933595480224) (lf 811091) (lf 125354795368476))) (node (node (lf 1171471) (lf 97318524493969) (lf 1728709) (lf 9445881518900173848766)) (node (lf 100615985488007) (lf 101717107974297) (lf 140202833862871) (lf 3178801)) (node (lf 35736342749201) (lf 35738356244535) (lf 1941613) (lf 3285391)) (node (lf 1384489) (lf 117661570228358) (lf 8121131109) (lf 139648580960286)))) (node (node (node (node (lf 4630683653) (lf 1490998) (lf 4630683653) (lf 4630683653)) (lf 12483674284) (lf 14832738501) (lf 991336)) (node (lf 10134659219) (lf 3691405331) (lf 136354475983000) (lf 17248821441)) (node (lf 87421711769747) (lf 12819341499) (lf 6913040483) (lf 3506497)) (node (lf 106113677893785) (lf 105015911309471) (lf 17114718415) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 1835104) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 14966989007) (lf 16846119099)) (node (lf 12147925139) (lf 103915996995749) (lf 123709890977949) (lf 3211529)) (node (lf 6936696433977169445004) (lf 68723839311925) (lf 13208364209916567371846) (lf 3211601)) (node (lf 95119098552453) (lf 106115691421857) (lf 1153052362330144976) (lf 126454038577176))) (node (node (node (lf 92918464454791) (lf 139653278580836) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 15101206673) (lf 1139548160517701820)) (node (lf 47832447000599) (lf 101717107957927) (lf 69825498701915) (lf 3178789)) (node (lf 7010483411371519295630) (lf 106115557073053) (lf 66527500754985) (lf 3391845)) (node (lf 10847144907794660253702) (lf 178125984538628) (lf 2056439) (lf 139648446742556))) (node (node (lf 113810124972175) (lf 11879702673) (lf 1613973) (lf 141304359002337)) (node (lf 7896026205551422750854) (lf 136902151184567) (lf 140202699612375) (lf 3391797)) (node (lf 35736342732825) (lf 35738356211743) (lf 1639378441399271468) (lf 3252619)) (node (lf 10920940892388331929636) (lf 745551) (lf 7852564533) (lf 1376296)))) (node (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 14832738445) (lf 2056315)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 14832853147) (lf 3227907)) (node (lf 981886983952629915) (lf 16845889723) (lf 107598678076773038304280644) (lf 3293509)) (node (lf 106113677861009) (lf 140200551833775) (lf 140203773452463) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 2064508) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 13893165199) (lf 14020088513050675347548)) (node (lf 12147957909) (lf 846777897163571364) (lf 15101305037) (lf 3408153)) (node (lf 8117414155484147122316) (lf 33538661785629) (lf 128108608413863) (lf 3424599)) (node (lf 99517413499013) (lf 106115557171377) (lf 1153052362061512880) (lf 86871887822876))) (node (node (node (lf 92919001325701) (lf 139654620758136) (lf 92919001325701) (lf 92919001325701)) (lf 26941189333009) (lf 5839151123) (lf 1720444884832075838)) (node (lf 87421443301523) (lf 7010591510958326464662) (lf 69825498701903) (lf 3408169)) (node (lf 8191210140077751713934) (lf 139100905971885) (lf 128108608659625) (lf 3539301)) (node (lf 100616656707719) (lf 1630279) (lf 2056419) (lf 105563719991326))) (node (node (lf 1187857) (lf 106114751766673) (lf 1540282755446358086) (lf 17249067233)) (node (lf 1261021641035644936) (lf 106115288703145) (lf 140202699514015) (lf 3522869)) (node (lf 35736342700049) (lf 69823216705591) (lf 16980484301) (lf 3375485)) (node (lf 101716705222823) (lf 1794255) (lf 16712130743) (lf 126455112319016))))) (node (node (node (node (node (lf 1204357) (lf 1474612) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 7315529805) (lf 16577781943)) (node (lf 7674566190327676371080) (lf 11879653521) (lf 9076798001593970114710) (lf 141304224751809)) (node (lf 10805780617) (lf 106115288604825) (lf 12986944728738600452128) (lf 3506487)) (node (lf 106113677910173) (lf 140200686117051) (lf 1957999) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 7449747535) (lf 8523833403)) (node (lf 29139004497941) (lf 11363464594523139899412) (lf 68725987057755) (lf 3350935)) (node (lf 51129505521685) (lf 35738222026805) (lf 1062977070778040484) (lf 3162443)) (node (lf 29140078370853) (lf 1581121) (lf 16040960177) (lf 92369177608216))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 1513254010252525584) (lf 141304224768221)) (node (lf 1237015) (lf 1499191) (lf 16980353229) (lf 3195163)) (node (lf 86441664369572614550765582) (lf 139101174472891) (lf 8781695141208057757862) (lf 3318163)) (node (lf 1026919682631049348) (lf 7121298999747529801888) (lf 1007715) (lf 1277980))) (node (node (lf 112711552966797) (lf 11215841098488869093392) (lf 14698602707) (lf 9445881521099734106302)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 69825364418591) (lf 3244331)) (node (lf 18144022437905) (lf 9298023808194401632412) (lf 15638241449) (lf 3309933)) (node (lf 819750800968704134) (lf 127008023109831) (lf 1728691) (lf 126454441230366)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (lf 1433773) (lf 14027432133) (lf 8121122920)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 2040033) (lf 17249018081)) (node (lf 32437673631771) (lf 4228358203) (lf 15101206689) (lf 3375425)) (node (lf 123705863954577) (lf 106115691307167) (lf 17114718439) (lf 3506559))) (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 5302181903) (lf 16980598971)) (node (lf 99516071190675) (lf 11363716799950764670996) (lf 68725987057693) (lf 3547567)) (node (lf 103914386186381) (lf 68723570860085) (lf 1892455) (lf 3293515)) (node (lf 55528894275589) (lf 1441187619047702560) (lf 15906709713) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 15101206733) (lf 1153060609606910172)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3440927)) (node (lf 87421577519247) (lf 106115557138605) (lf 1908841) (lf 3514795)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 811059) (lf 126454307012636))) (node (node (lf 9961593105863934074886) (lf 11879702697) (lf 1728661) (lf 9408965512754617893054)) (node (lf 118209782210711) (lf 136901614297269) (lf 140202833862863) (lf 3211569)) (node (lf 53328528793617) (lf 35738356244511) (lf 68726792429645) (lf 3342703)) (node (lf 57727649128487) (lf 126457663250566) (lf 8121131061) (lf 98967321215016)))) (node (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 15906480325) (lf 17249018041)) (node (lf 12013707411) (lf 12282405043) (lf 6376104027) (lf 3162371)) (node (lf 102815008792731) (lf 12685107379) (lf 15504023779) (lf 3522881)) (node (lf 106113677893777) (lf 140200551866551) (lf 17114718383) (lf 86871082516496))) (node (node (node (lf 11208302727) (lf 1867876) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 16040730831) (lf 1144052860663316666)) (node (lf 99516339658901) (lf 103916265447589) (lf 16980353243) (lf 3211535)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 13208364209916567371814) (lf 3244369)) (node (lf 125905692598437) (lf 106115691389105) (lf 1153052362330144944) (lf 136349643374616))) (node (node (node (lf 92919001325703) (lf 136354877866086) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 1008921229322190992) (lf 1153060608667254972)) (node (lf 47832446984211) (lf 105015777091751) (lf 53332690001999) (lf 3211559)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 66527500738601) (lf 3424613)) (node (lf 100617059377319) (lf 15369609413) (lf 2023651) (lf 92369580261406))) (node (node (lf 113811198713999) (lf 106114751766697) (lf 14832672917) (lf 141304359002305)) (node (lf 1253401) (lf 101717107875993) (lf 140202699612319) (lf 3424565)) (node (lf 53328528777241) (lf 69823350956087) (lf 16980484325) (lf 3449251)) (node (lf 10920940888539839889416) (lf 181425459019852) (lf 17114800375) (lf 117659019165736)))) (node (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 8707854109071898083468) (lf 8523849851)) (node (lf 1220629) (lf 12282388627) (lf 14967070875) (lf 3252619)) (node (lf 981886983818403986) (lf 12550824091) (lf 107598678076773038304280612) (lf 3342661)) (node (lf 123708011454617) (lf 140200551833759) (lf 140203773255855) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 2080894) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 16040845519) (lf 14020088513050675347516)) (node (lf 99516339626117) (lf 846777897163571348) (lf 16980386013) (lf 3424537)) (node (lf 8117414157133615890572) (lf 68723570810925) (lf 127008828350631) (lf 3473751)) (node (lf 125906229502117) (lf 106115557105825) (lf 1153051262549885104) (lf 92369446043676))) (node (node (node (lf 92919001391241) (lf 139654889193596) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 6107586579) (lf 1720444884831944766)) (node (lf 100615582834835) (lf 9076653869361651925158) (lf 69825498701855) (lf 3457321)) (node (lf 1318945) (lf 139100905971869) (lf 16712016103) (lf 3359079)) (node (lf 127005875314855) (lf 56630687948871) (lf 2056403) (lf 1294366))) (node (node (lf 44532435656713) (lf 12953460909) (lf 1540282755446358038) (lf 17249067201)) (node (lf 1261025489527685128) (lf 106115288703129) (lf 9371954918371161194702) (lf 3359031)) (node (lf 53328528744465) (lf 69823216672815) (lf 16980484269) (lf 3391869)) (node (lf 128104447385737) (lf 14631420108) (lf 17114783975) (lf 136350717116456))))) (node (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 5436448781) (lf 16577650871)) (node (lf 7674638247921714299016) (lf 12953460881) (lf 1843415) (lf 17249050849)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 1585320401457348640) (lf 3522871)) (node (lf 123705863954589) (lf 106115691372719) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 2617319431) (lf 125357211287616) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 5436465167) (lf 8255135803)) (node (lf 29138736029701) (lf 11363716799950764785700) (lf 53332555816989) (lf 3416479)) (node (lf 51131384569877) (lf 35738222026781) (lf 1044961022799544484) (lf 3195211)) (node (lf 55528357437477) (lf 35738356260913) (lf 17248936169) (lf 98966247473176))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 15101206735) (lf 141304224653533)) (node (lf 30238247673875) (lf 34638307581975) (lf 14832738461) (lf 3277083)) (node (lf 105014166282395) (lf 103916399665309) (lf 9076843046387410583718) (lf 3375457)) (node (lf 1368103) (lf 9445602264933595545776) (lf 1007699) (lf 117658213859356))) (node (node (lf 918828892453732493) (lf 11215908654132681342992) (lf 14698569875) (lf 9445881521099733975230)) (node (lf 100615985488019) (lf 106115288719541) (lf 140202833862875) (lf 3309867)) (node (lf 35736342749209) (lf 9298010295745849426076) (lf 136904835899561) (lf 3342701)) (node (lf 1035923583082487942) (lf 127008023044231) (lf 1126035161941164210) (lf 136350046027806)))) (node (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 14832771277) (lf 991348)) (node (lf 1543675923) (lf 3557187603) (lf 1843353) (lf 17249018049)) (node (lf 10404368998033204142098) (lf 4094124083) (lf 9445746397716005126304) (lf 3408193)) (node (lf 123708011454623) (lf 140200686117039) (lf 16040911055) (lf 3539327))) (node (node (node (lf 4764917767) (lf 139650862661696) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 7449862223) (lf 17114816731)) (node (lf 99516339626131) (lf 103916265447603) (lf 12839492372788972978204) (lf 3383707)) (node (lf 103914654638229) (lf 35738221977645) (lf 61029942616103) (lf 3342667)) (node (lf 10773348923201055662084) (lf 1441187619047604256) (lf 15906709681) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 12819226767) (lf 123709085556881) (lf 1153060609606910140)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 1826911) (lf 3490079)) (node (lf 122606218076311) (lf 106115557138589) (lf 66527500755045) (lf 3539297)) (node (lf 56627600613383) (lf 9445602263833815416992) (lf 679987) (lf 136349911810076))) (node (node (lf 87420906365063) (lf 106114751783057) (lf 1810629) (lf 141304359002361)) (node (lf 118209782145159) (lf 106115288719529) (lf 123710025097375) (lf 3326257)) (node (lf 53330676293663) (lf 69823350956091) (lf 68726792429613) (lf 3482023)) (node (lf 26940786647049) (lf 126458200121478) (lf 8389566565) (lf 100066832859176)))) (node (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 13758931085) (lf 16712016057)) (node (lf 10403111059) (lf 12550840499) (lf 14967087323) (lf 3187075)) (node (lf 120407194837147) (lf 12685107355) (lf 15436906723) (lf 3547567)) (node (lf 123705863938193) (lf 140200551866527) (lf 16040714415) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 1884262) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14966972615) (lf 2072701)) (node (lf 10537345173) (lf 101716973625493) (lf 14832853149) (lf 3277077)) (node (lf 8117414157133615939732) (lf 68723839311917) (lf 13208337187768711561254) (lf 3359063)) (node (lf 99517145063557) (lf 106115691389089) (lf 1071986469257216176) (lf 138548666662936))) (node (node (node (lf 84122371432581) (lf 139653412798566) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 1728595) (lf 2089087)) (node (lf 47832447049751) (lf 105015777091735) (lf 69825498701911) (lf 3309863)) (node (lf 8191210140627843104910) (lf 139101174472861) (lf 15638257893) (lf 3457381)) (node (lf 96218610196615) (lf 15369543813) (lf 2023635) (lf 98966650126366))) (node (node (lf 113811198697607) (lf 97318390276241) (lf 120960373522580) (lf 17249067257)) (node (lf 10330320810210796666888) (lf 136901614297257) (lf 140202699579599) (lf 3473717)) (node (lf 53328528777233) (lf 69823350956079) (lf 15906676941) (lf 3187075)) (node (lf 10920940892388331929608) (lf 1695949) (lf 16712130791) (lf 123156577386536)))) (node (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 1695823) (lf 8389615707)) (node (lf 15944596496403) (lf 837769598330101906) (lf 16846119067) (lf 3260675)) (node (lf 981886983952621714) (lf 16845856923) (lf 107598678058756990325784612) (lf 3227975)) (node (lf 123708011454609) (lf 140200551768223) (lf 1144045712428351662) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 8781650092566125265038) (lf 14020088513050675216444)) (node (lf 10537312389) (lf 828761849185206420) (lf 15101304989) (lf 3473689)) (node (lf 1302559) (lf 68723570810909) (lf 131407143297191) (lf 3490135)) (node (lf 125906229436549) (lf 141300197728433) (lf 1007733) (lf 98966515908636))) (node (node (lf 86321394720901) (lf 35737416605737) (lf 1761491) (lf 1720444884026638398)) (node (lf 87421443301511) (lf 9076653869361651925142) (lf 69825364451415) (lf 3522857)) (node (lf 18144022470681) (lf 139100905906333) (lf 15638257833) (lf 3408231)) (node (lf 127005875364007) (lf 47834057990151) (lf 2056371) (lf 117658348077086))) (node (node (lf 44533509398537) (lf 11879686289) (lf 1540278906820018198) (lf 141304358772929)) (node (lf 1261025489527668744) (lf 136902151184565) (lf 8265145767599913156766) (lf 3408183)) (node (lf 53330676293657) (lf 69823216672799) (lf 15906480301) (lf 3416479)) (node (lf 6789194545579406164104) (lf 1679437) (lf 17114783959) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e1ee84d508f5 0xcc432984c90f9d 0x176417148618646 0xd6416142db85b6) (w 0xb7a171c0bd0376 0x6dc1614863852a 0x187432e4865817a 0x4ca434c37f10cf)) (q (w 0x84a435c2270452 0x19721c2c385071e 0x1dfc3a9438f8b8e 0x1abc39b84808ea7) (w 0x21be07e886d8d72 0x1364240487189b2 0x21d617e82bc90e7 0x1bf243bc7870e6d))) (q (q (w 0x21ee35c88798f0e 0x1df2434c4dd10d1 0x21fe3a4887d8efe 0x15b425485070c76) (w 0xdf40e482c89103 0x1b4c37281af0416 0x1a5434d86970d3a 0x178c2a141af8002)) (q (w 0xc5c08f46d38bb2 0x1ae2441c135027a 0x221e23e888590ee 0x222632e85c90595) (w 0x1aa4355878b0e0a 0x11f2354c73b0e7e 0xa2c165488b8b9e 0x18a4326488d81ae)))) (q (q (q (w 0x22463c38784911f 0x2bc09948938ef6 0x29415448958226 0x173c2e08331112f) (w 0x21ce06688729133 0x226e34286831049 0x226c42586911059 0x212e2e9864c8d23)) (q (w 0xe0e1c1838d0425 0x1eac44dc4911071 0x18a433a8650913b 0x22863bf870e913f) (w 0x228e33c866f1059 0x228c42e8685105d 0x22963bc87269147 0x1d1a453c6290ca1))) (q (q (w 0x22ae3c288a98f0e 0x1bd2456c48f1065 0x19d441546f58eea 0x228e451885910b6) (w 0x1cf63b0876f0e79 0xb7a457c8790de1 0x2042458c601073a 0x1fba3f8c7f105ea)) (q (w 0x1fc63f882f1060a 0x1d2a454c8a90e6d 0x22ce389874b8e9a 0xea445ac8a10de5) (w 0x171c32c48b7854a 0x22ee314864e9173 0x183a45ec3750cb9 0x1c3245fc2c90b86))))) (q (q (q (q (w 0x1de436248c18f0e 0x230e43c870c8d8b 0x170c38886f50559 0x84a45bc8b70752) (w 0x2ec3df48c58362 0x23262ec82bc918f 0xf3a465c2750425 0x1bf416448cd8506)) (q (w 0xab42e182a4919f 0xab605d8804854b 0x1b22468c5750ca9 0x1d1439646ab8d56) (w 0x1b2610583f50dce 0xd141aa85950425 0x2cc14c82bc91a7 0x235e059800891ab))) (q (q (w 0x183a46cc1b10585 0xd4432848db8bd6 0x82c35286e891bb 0x237e30082de8dd3) (w 0x1942470c5cd0a3d 0x18b410948e386ba 0x239e2f6860e91cb 0x84a463c0b7118d)) (q (w 0x1dfc37948e98442 0x132c2bd865491d7 0x23b61ae82bc8997 0x1e12477c3950425) (w 0x22d41d848c19182 0x23ce141820891e3 0x1d7247ac56b0ca9 0x188c32e475d8f0e)))) (q (q (q (w 0x1b9e373820a8c47 0x11f2261c4c311c5 0x1cdc3c288f7871e 0x4aa47cc7470d5e) (w 0x181c170412b895a 0x23b614a88ec8c0f 0x23ee0c98357079d 0xeb247ec3e51061)) (q (w 0x1bf416648ff9186 0x1bd43c046fd8d5e 0xcfc31f82a90deb 0x24062f880a5095a) (w 0x18fa3c0c7750f01 0x30c46b46f58dea 0x224e449863c91af 0xf12481c5830b6d))) (q (q (w 0x1df2482c2490486 0x241e1d688a19142 0x179a24ec49d09f9 0x1bd415349098c66) (w 0x1bd62f8833f095a 0x1da2485c16f0f45 0xddc2c583f5114a 0x1cee3ba873a914b)) (q (w 0x1c02486c6290cc5 0x243e3c587018eea 0x1a6a488c65d0592 0x244e00086e50ee6) (w 0x24561a4835b0425 0x219c32c83770b15 0x21fc31f49178c3a 0x231646282be9233)))))) (q (q (q (q (q (w 0xafa48dc28b054d 0x135c23d491d852a 0x248614b8212923f 0x84a491c28b0591) (w 0x1972492c34b06be 0x1a9435149279156 0x1a9614c809a8d47 0xaf41c982270425)) (q (w 0x24a614a8863057e 0x179a495c0af0011 0x1d3439f492d8536 0x84a497c7050e7f) (w 0x68c15549318536 0x21fe43f850a9267 0xeb249ac3810791 0x18fa49bc5071166))) (q (q (w 0x22d41d64907920e 0x141a49cc2a9116b 0x8942d949199232 0x22a4283493b8b76) (w 0x24fe4978480927b 0x250612181fb03c9 0x90c4a1c6310425 0x10dc2dd893b0cc6)) (q (w 0x17dc24483eb0862 0x251629f853b0086 0xec44a3c8a10c79 0x252e49782cc9293) (w 0x2536069828b0902 0x253e1f584310b75 0xbcc4a8c1e50486 0x10c4a849538086)))) (q (q (q (w 0x21c6066887092a3 0x16cc12b856b1291 0x14fc29d84310b76 0x20142f8833307d6) (w 0xbb4410817f0086 0x14fc4a9861d12a2 0x253a4a4c83d0a76 0x14fc021894903f6)) (q (w 0x1ab436149498a76 0x1eac24489488d87 0xd4c1c14949928a 0x25460c283cf079a) (w 0x14ec2fb89490c31 0x1a7434d80009293 0x1a7635788ce8d37 0xf1a467c6bb01fd))) (q (q (w 0x26a4a9c2490486 0x10442c14955893e 0x5524abc5b50b76 0x13c07e4959822a) (w 0x1196232890892b7 0x16da4aec6e90ed9 0xb7a4afc4410ad6 0xa5415d49319262)) (q (w 0x1b7e35686de92c3 0x22383c6ad0e0d 0xaf443289638532 0x25960ec821290cb) (w 0x82a356c6ad0df5 0xbb448e46fb9226 0x1b96372820a9227 0xfd22e2c5c50a35))))) (q (q (q (q (w 0xd0410947298e52 0xd641a3821292cf 0x21961818865068f 0xb0c15e81b712c5) (w 0x177c18c88c492c7 0x19dc340885c918b 0x794316892c90bb 0x24ec12181fb0426)) (q (w 0x45c250492d8b76 0x1aea4b4c62f09ea 0xaf24b5c6f30efe 0x89c15e496d8042) (w 0x25c62e488bc92df 0x218a4b9c2ed12c1 0x1604292497585da 0x25de06582ce8b03))) (q (q (w 0x25e60bf81750f85 0x3f24bdc5c90cb9 0x1a54000497d90f6 0xdfc4bb46958d2e) (w 0xaf4010892a8d2f 0xa54176834712e6 0x1b763b786dc9257 0x5d4283497f8d7e)) (q (w 0x260e4a5847e9303 0x25d24c2c0c50901 0x24aa4c3c0c506d2 0x21940f2492b83be) (w 0x262606780fc90cb 0x1af2438c16910e1 0x1dd638886bd8eea 0x247a4c5c373059d)))) (q (q (q (w 0x199249ec4d7127a 0x3343ec498d8c52 0x264624483ea931f 0x253a4c9c04311fa) (w 0x90c4c9899588f2 0x264e29d853f0086 0x249418b822f06c1 0x179c23486510c9a)) (q (w 0x162c1b7895c932f 0x257632c865d047e 0x14fc29d80431329 0x6ac05288b69333) (w 0x1f7441a87c506f2 0xc8c4928805107a 0x11a44cb865102b6 0x16cc49685750bba))) (q (q (w 0xb544c682d305b2 0x56e0bf825703ca 0xc8c357870d0761 0x11a448f86510e6e) (w 0x1ffc49684570bba 0x10ec218843702b6 0x263423c83db07d6 0x95c02181e505aa)) (q (w 0xbb43d5853d02fe 0x1864021899303ca 0x26642fb853f0a76 0x7ec4ca415b9042) (w 0x186429f804302b6 0x20c20adc53b0bee 0x56e0ad81fb8912 0xbcc4a08489129d))))))) (q (q (q (q (q (q (w 0x10c2fb861902b6 0xe3a0adc53f0a76 0x1e1448f8481130e 0x56a21dc4d70e6e) (w 0x18dc42e415b8d02 0x11dc00d800888af 0xafc10485e50532 0x235c4b181b10446)) (q (w 0x6dc23180088037 0x248446b82bf0bce 0xfec43284cd0036 0x231424483eb07ee) (w 0x7740ec830312c6 0x235c29e853b0bee 0x1d1c283401b8086 0x18d430a866a88d3))) (q (q (w 0xfec0ad853f0bee 0x1cde02183eb086e 0x240c42ec3d70a4d 0x179c23188658012) (w 0x17dc15782b50e6e 0x56c29e853f0a76 0x90c1248211041a 0x10c1f5843107ee)) (q (w 0xafc14c8864855f 0xfac21883f711ae 0x240df89028e6f 0xfdc2f3846310cb) (w 0x1cdc15983eb0862 0x56c1068243055e 0x10c29d853f0a7a 0x19dc31a47378bee)))) (q (q (q (w 0x17dc15786190e6e 0xfec108815b0a76 0xabe244804307d6 0x14fc29d8615129d) (w 0xa6443247378086 0x14ec39b82bd0586 0x8340ad88d70a7e 0x10c41fb82af0486)) (q (w 0xabe021848907d6 0x1cde1d8877501f9 0x1abc38683b11041 0x95c418883d0876) (w 0x240df85830b6e 0x25e433685e708c6 0x84c1a083190626 0xfdc21884371256))) (q (q (w 0x89c244832307d6 0xbb414a8913057a 0x235c00d82af03ca 0x10c28085f707b6) (w 0x1eac29e853f0a76 0x29c07f401b82b6 0x18f412b895e855f 0x1d1c3bd83b10a12)) (q (w 0x32c37e443b8e1a 0x160e08981368a7b 0x1abe15485c90c7d 0x1a9e35386f30efa) (w 0x1bce24088a90a11 0x222432c0cd0fb9 0x1a3c41048b784fe 0x24860ad883a918b))))) (q (q (q (q (w 0x1ffa495c13b0f75 0x20f23fac7f509ae 0x19dc47ec8fd09ae 0x1eac0bf87490a0e) (w 0x250633b883c925b 0x1dfc3be863f0c3a 0x24842f88333125a 0x118c14e85e68efb)) (q (w 0x1da43c28916925b 0x1c9c21d87790f0e 0x20f447e83f50c3a 0x129433b841f0a5a) (w 0xccc2f8877d0952 0x5fc29f853b1242 0x44c04d443b8f56 0x10ec402409b8162))) (q (q (w 0x20ea00dc8c50036 0x26440ad801b1292 0x1be4357401b8086 0x2120adc5f10f06) (w 0x124400d443b80ae 0x14ee34085ba8037 0xa9a357c6851041 0x58c48c477d916a)) (q (w 0x179a3c1c5f1067e 0x20a18ec31f063a 0x17c21d431f8496 0xc5e18b83628877) (w 0x259a1b1c2630761 0x22bc1544785869a 0xebc46182ce8f0f 0x23f64a2883c916b)))) (q (q (q (w 0x23f248bc2ed0c31 0xde432e48fd9282 0x173428e492189ca 0x16d24a2c2ab1283) (w 0x1e12208c5bb0822 0x25261e683c904de 0x193c2ef82210575 0x1c4045494f844a)) (q (w 0x156428a854692bf 0xc07849638bee 0x18409e4967800a 0x1d563c08754930f) (w 0x1e0614a896d12e5 0x25b61e782210585 0x84a4c9c04f0f31 0xaea4cac34306a6))) (q (q (w 0x265e10782970386 0x2666020804305c1 0x4724cdc5150a85 0x9c41e6499d8936) (w 0xf3c1c38994933f 0x265449a49a1879a 0x268413e82710426 0x1d663a68758926b)) (q (w 0xe0a4d0c56b0c9d 0x268e1e483cf04fa 0x79a3b0c76f0ec1 0xb7416f824301c6) (w 0x16141ed854a934b 0x1d5e3b78756934f 0x1e141c182430799 0x9ec1c1476f869a)))))) (q (q (q (q (q (w 0x9524d4c3c9079e 0xe0c13789ab80e2 0x26a41a687850ede 0xe1c13e82128edf) (w 0x26b61e483cf0702 0x18324d7c1df05b9 0xe0410949b18bd2 0xc8608a83209367)) (q (w 0x26d6300838b05b9 0x26de00b80190585 0x193a4dcc553106d 0x91447449bb8aea) (w 0x26f601b854691d3 0xaf4161829711d1 0x176c33249bf879e 0x270e2fe854b1383))) (q (q (w 0xafa4e2c5e30575 0x91c33249c78bc6 0x1a8e35180009393 0xb824e5c2710f09) (w 0xe1c3c249cd83c6 0x5624e7c3cf079a 0xc4c1d149d180e2 0x23be1cd88ee8747)) (q (w 0xafa1b2c21106c9 0x93416e49d3837e 0x18a41cd866513ab 0x92417049d78c02) (w 0x14d24ecc29510c6 0x18144d745358a26 0x218c4ec83a293b7 0x25be4b782be8747)))) (q (q (q (w 0x3ce002800301e5 0x218a38ac7170e29 0x24a41d149dd91de 0xe8e14a82bd13b2) (w 0x218a494c60113b9 0x24524eec38b0c02 0x19924ebc29513ae 0x1d6436049df9286)) (q (w 0x278601f82dc8eb3 0x278e1aa83450425 0xd9e106821106cd 0x1b424f2c5150a81) (w 0x224c43346d18e2e 0x224e30e89208e2f 0x19ac33385951285 0x20ec19c87c49243))) (q (q (w 0xa5407088b093cf 0x273c4e589ac9163 0xd3413e83ce939f 0x19342ed852893d3) (w 0x84c1cb866693d7 0x26fc1e449ed9286 0x174c33549bf86a2 0x35c40c46698cd2)) (q (w 0x8a40e1466b8fca 0x17ec4ba49ef803a 0x245e2fd891692eb 0x22c24eec2e713b9) (w 0xbb43c048b185d6 0x10ee0c8843a8f03 0x253a4f8c0d71315 0x62c4d4494f86b6))))) (q (q (q (q (w 0x22062f788809353 0x1dba3c1c4ad0f05 0x1a84000476f8316 0x1a6634c80008d43) (w 0x82a000c69f0001 0x1b8c105469f8dc2 0xc4638483108417 0xfd2370c72507e9)) (q (w 0x1cac1fa46e38e4e 0x1c9639683f48e13 0x17421fac72f07e9 0x1dfc18845d18ee2) (w 0x1b063a686c08623 0x1a7a367c74d0d9d 0x1ddc370469f8eee 0x1a663bc86988dc3))) (q (q (w 0x1b8a105c7790415 0x1dcc38c46e38ef2 0x1c7e3b9871e8e33 0x2390c76b0e41) (w 0x1dac38440018ed6 0x1c6e3a2871a8e13 0x1c92350c7450d41 0x1c2c37747258e8a)) (q (w 0x1c2e0d589448ddf 0x1c9e0d588e1054d 0x1c9a395c5551069 0x1c9e2f988eb0ea6) (w 0x1cb607180dd0011 0x1cbe1b980d70595 0x7743a2c6050a8d 0x1e3c38382ca8e9b)))) (q (q (q (w 0x139c27683fc8ed7 0x1dce11786508ee3 0x1b223bbc8ef11bd 0x147428f821b0812) (w 0x199c12883a08ef3 0xafa3bfc629121a 0xdcc40948df836e 0x17b440448e18fba)) (q (w 0x7742a149458bd6 0x1d5c28e49f38b1a 0x132432a49f58dee 0x9bc13d89b293ef) (w 0xf324d9c3cf0792 0xf4423b49f9870e 0x27ee01082ba87a3 0x84c4cbc997052e))) (q (q (w 0xf3c1e4894f048a 0x894472494f937e 0x199a112c6550ca2 0xd444a748e58c52) (w 0x8411581c2929f 0x19442ef82bb057a 0x265c15e40218caa 0x9bc1094997852e)) (q (w 0x31c34d427b84f6 0x188e2698622818f 0x14d24fec0a301fd 0xa5c19049ff839a) (w 0x134e26985069403 0x1942501c5cf0595 0x435b4a058c5a 0x134e25384d28d6f)))))))) (q (q (q (q (q (q (q (w 0x3f2503c2210385 0x10643284a098196 0x283604f86a09417 0x20a507c3910795) (w 0xb7a508c06f00c2 0x33c0634a1385ce 0x33e06582ca818f 0x1d1c38388911111)) (q (w 0xda41e548898e9e 0x105c00f83d8942b 0x285e060813d08ee 0x22ea50cc6210c7d) (w 0x19f45074a1b8cea 0x99c34f86ea941f 0x1114370873084cf 0xf4c351871c8d3f))) (q (q (w 0xaf2375c0130dc3 0x26aa398c29505ce 0x19c448649ab8732 0x287e1ce88e4943b) (w 0x190a377c6ef07e9 0xca450c4a218432 0x288e0c58a0e9433 0x15b420085c50c75)) (q (w 0x2ae35b80aa8b8b 0x14d2017c02f0a6d 0x14ca11bc23b046e 0xba214c429085e) (w 0x16342dd402d805a 0x10be289851a805f 0xfc61f983f10889 0xfce40e86891021)))) (q (q (q (w 0x1a6c3a1809f095d 0x194228dc7290e12 0x197229ac2c10bbe 0x1932312c36f0c4a) (w 0x109432c46b78ad6 0x284a40ec4db0a12 0x8c0044a13852a 0xca41b683ac944b)) (q (w 0x18e631c83ac86db 0x70a513c1df05c9 0x12c4c44a298afa 0x4600881f49313) (w 0x19b2510c21b1441 0x32c1664a2b8b1a 0x28be2c9890c945b 0x28c61ad857d1175))) (q (q (w 0x28ce039844b0111 0x1e7e3c984c90f3d 0xf2a453c671114d 0xe440c2892104fa) (w 0x1d942b84a358cfa 0x1db42c545718e4a 0x1db639586128ecb 0x28de12c825f0dcd)) (q (w 0x150a51cc5550c25 0x28c251dc59103be 0x1db441c4a3d8ce2 0x189631286c88edb) (w 0xb2a036c6b500d9 0x1ad643c889112e2 0x24824b8c3af0e1a 0x277a51fc67d070a))))) (q (q (q (q (w 0x19f413e8271070a 0xd3c060873093bf 0x290e448865c9483 0xf2a4bec97d059d) (w 0x14da522c2870316 0x144c2a889ff0856 0x161432c4a47839a 0x3f443d86969493)) (q (w 0x150412682129497 0x15f42ed862d0a8e 0x292a526c6550ca2 0x243c4344a4b8196) (w 0x193a34bc697149f 0x12243b64a518c5a 0x25843c081c28edb 0x16442a4478185da))) (q (q (w 0x24542be864e92c3 0x187448c4a538426 0x150a52bc4dd14ab 0x19dc2c686630bb6) (w 0x176c2a04a598aba 0x29642c6801b0cc6 0x1d8a52cc6770aba 0xce448347638e0e)) (q (w 0x251c1d64907895a 0x296e43d82ce928f 0x1f7252ec69d0db1 0x141a27cc83d09f2) (w 0x1b740fa48b39166 0x3de36080f694bf 0x3f2530c66f1175 0x7de0fb897f92fe)))) (q (q (q (w 0x1dbc4a482510f09 0x84a3b7c18b1352 0x1ae24a4c27d04e2 0x28c41c2453d8a7a) (w 0x1f743b787989463 0xb044f781328edf 0x2996139808894c7 0x299e38688790595)) (q (w 0x1ad2450c8a10761 0xdd44b846b586ea 0x22d60e688b492e3 0x29824fdc9fb0579) (w 0xc8c4d04a0b9416 0x141c45586589343 0x29a630e86589157 0x223a535c0630279))) (q (q (w 0x222536c57b098a 0x1992537c27300e2 0x1e02538c595073e 0x26ba3c0c2ed13ae) (w 0xd1c15e49af8732 0x1db44184a738182 0x193c11589728edb 0x19bc31489d70f02)) (q (w 0x1794160478185da 0x11d41604a7593de 0x27ec51482ba94ef 0x28a62e985d90c9e) (w 0x29e606583730595 0x142253dc41507b1 0x74416644298852 0x1b9c37286a1018e)))))) (q (q (q (q (q (w 0x10942108532818f 0x5404444298852 0x12b43e24a7d8116 0x27ce2af89f294ff) (w 0x150a4c5c0cb1315 0x195c2a088fd91fa 0xccc31e4a818bea 0x2a1604b811e9507)) (q (w 0x224045801500d1 0xe141a6896c802b 0x18044c640698cfe 0x2a1e2ba864c92db) (w 0xd144f1894913f1 0x18144e64a89935a 0x17f42c689de939b 0x26f601a89bc9517))) (q (q (w 0x11f2546c5c708f9 0x1832454c5071152 0x169450d4a8f8bda 0x26342ca89e3078e) (w 0x137430e87829523 0x2a4e33a898c8f07 0xf22544c6891511 0x22a254ac9e9070a)) (q (w 0x190a54bc9190b8e 0x25bc0e1487f90fe 0x1840464a99857e 0x15e40de85249537) (w 0x2a7e2fb8618953b 0x17dc550c55d0c31 0x150400d85429547 0x5bc26c85088037)))) (q (q (q (w 0x2a9e28a8524954b 0x19dc554c5630c31 0x156428a85229557 0x1c41218082955b) (w 0x275612889d4955f 0x25d2558c1e312c5 0x278614a85fb13c2 0x2a42559c6811551)) (q (w 0xfc0f34a319462 0xd0c13d8950956b 0xd5c264889e8687 0x249e493850692a3) (w 0x17dc2ac85150035 0x17dc2ac8618956f 0x16be2d783c69573 0x14ce240873d0a65))) (q (q (w 0x212e2ba884b1565 0x21a39ec73d0a6d 0x21e12781c3136e 0x23921a1c3431351) (w 0x90c0f349a98bea 0x5240a78134936f 0x134422c88a8829f 0x28841d84abb894a)) (q (w 0x17a43074a21866e 0x2af6069847e8bd3 0x179a466c2fb1199 0xdfc0a14abf8a2a) (w 0x21a426e878f0da2 0x2b060ba850a90d3 0xb0c15e82991449 0x2b1605280f89587))))) (q (q (q (q (w 0x11da563c17f01f1 0xdd43544ac39586 0x1a1446e4ac989ae 0x2b362ca86689597) (w 0x143a567c25302b1 0x16343314ad188a6 0x13b43344ad38bfa 0xd5c32a4ad58b26)) (q (w 0x2b661ab865095af 0x2b6e0dc82fb0585 0x19a256ec52108ed 0x194a56fc59309f6) (w 0x18a42614ae18992 0x2b8e3148a708987 0x3e2572c6ad0eb5 0xaf2442c47f110a))) (q (q (w 0xa2c0674ae785fe 0x26a633789a8819f 0x22f2574ca670759 0xdfc06748bd8c3a) (w 0x2bae3678704819f 0x32c53c83730286 0x2bb62ba852494f3 0xaa2577c5db1501)) (q (w 0x81a578c28b0be2 0x183a579c055060a 0xe0c1e24af58b7e 0x2be62d283ca95ef) (w 0x2bae0a18aeb0595 0x4da57dc1730759 0x59c1d64afd869e 0x2942580c37315ff)))) (q (q (q (w 0xa041e74a518aea 0x139c31784a08503 0x10cc21a86688943 0xa2c1ba82ca9607) (w 0x1144031808c960b 0x2c1e17f8618811b 0x16d2571c67115c5 0x5e41d64b098b2e)) (q (w 0x2c3626c85069617 0xeb2587cb030b71 0x1a1c4684b118662 0x15d4338864c9627) (w 0x1a0430c4b158c52 0x12f4339888e962f 0x2c6e0ee82e09633 0xafa58ec55d162d))) (q (q (w 0x28ba58fc1b9015a 0x8a40e04a2f89da 0x18041ce82e49643 0xba40dc891c9647) (w 0x2c9e19983ac964b 0x2802594c88b0599 0x84c4a18347072e 0x2cae13f82731403)) (q (w 0x2cb626080630269 0x2cbe0dc82970575 0x16d2465c2691195 0x1954492859104da) (w 0x76413682069663 0x2cd630282dc9667 0xfd259bc5fd0a81 0x1522205c40b092a))))))) (q (q (q (q (q (q (w 0x70259cc58d0bfa 0x148c1138b3b8046 0x176c59fc525167b 0x1a042ba88d10c9a) (w 0x2d0e28a874c9683 0xa5417680c1057d 0x6040b78794968b 0x242e0bf890a968f)) (q (w 0x2d261ab86890ca9 0x2d2e23180b30d49 0xb2a4b6c8ef12d9 0x21dc43c80d31116) (w 0x8bc1898212969b 0xa7a5a7c6510c9a 0x2b1204ac0950562 0x156c5a1415f82be))) (q (q (w 0x2d0e21083e28563 0x2d461ba84d711ed 0x2d4e23e85c10c1d 0x2d561ec840d0b6d) (w 0x2d5e25683391231 0x8125acc0c311bd 0x266a00bc1b7002e 0x22e423e499b83be)) (q (w 0x2d6e02780fe9173 0x11f25aec1890791 0x135c5a94b5f8b82 0x16342fe898c96a7) (w 0x2d8e487865a96c3 0x15a45b2c6770c31 0x187426b865896cf 0x2dae33c8b0696d3)))) (q (q (q (w 0x255a4b0c1d912c1 0x2bda5b6c67d0b1a 0x5c407f4af78312 0x1e141c2899e82e3) (w 0xfaa4cfca9513d2 0x2c3254ac5430872 0x16345404b6f82d2 0x23d619188f496e3)) (q (w 0x247a5b9c46f1559 0xc145ae4b7587b6 0x2dde264865096bb 0x12ba5bcc26b12bd) (w 0x171c48f4b7b8806 0x266a5bec81d0842 0x269c45c499b8c0a 0x19dc55049a78902))) (q (q (w 0x2dc62ae8b709543 0x16d42de84350b3d 0x132e1ab84ca8b3f 0x2d824f0c2ed13c1) (w 0x17d45b54b618ce2 0x2a862fe8aa096d7 0x288a265c6890995 0x17f452c4a23850e)) (q (w 0x6e2fb801a94b3 0x26ba4f9c5fd13e5 0x1a0442549af8c0a 0x2cce2af8b329097) (w 0x2c7a596c1971659 0x157c4b04b1f8602 0x282e3148a0a92c3 0x241a4e7c2e7139d))))) (q (q (q (q (w 0x19f44cf490782f2 0x29e60b38a78933f 0x1712385c5f30e15 0x17f451545c58bde) (w 0x28c633e8a309457 0x2cc233ac6751521 0x17542a44a918abe 0x17d455545458a8a)) (q (w 0x2aae14c8b1e8a93 0x282a4ffc55113fd 0x158c5a04a0b8cde 0x171620185c4963f) (w 0x104e20984170271 0x144c0d585f30a3d 0x28360518a0c882f 0x195429a85dd15b9))) (q (q (w 0x3041ae84c90ca2 0x11dc0118a7a95bb 0x238c29a86550bba 0x14d626480c106ba) (w 0x1eaa471c9b90fe5 0xb437d4b319326 0xa9c11c830d011e 0x248c16681f30556)) (q (w 0xa2c38386df0d5a 0x86415346fb839a 0x1b7c35686fb03e6 0x7ca37dc1cd0516) (w 0x154411b823f14ba 0x1a8211bc9ff039a 0xb34009802d011e 0x1d4c43c82ab0a3e)))) (q (q (q (w 0x17cc36d86d911d6 0x15440d585130516 0x34155402d839a 0x1bee14586ad0df6) (w 0x1474007840907a5 0x7d437d875b0a3e 0x17cc373871b005a 0x8dc28981cd0aa2)) (q (w 0x1742016c1ab0516 0xf4a11bc62708ba 0x102422ec7290e32 0x174411b86e08ba3) (w 0x1474204821b005a 0x17cc37d875b0a3e 0x7d401481f3148e 0x144c0e685510a6e))) (q (q (w 0x17460d682aa846f 0x73e0e7804b03e9 0x2b42313c6731219 0xbdc30c46e18cf6) (w 0x15a458b46fb8bf6 0x21e443b8b288e33 0x291e2b486fa8e37 0x17cc1558ae50a3d)) (q (w 0x287e3008a1e94bb 0xb26186830f0591 0x179a186c0550011 0x1952187c6290c02) (w 0x1baa1adc57d06b6 0x23e07f80fd011e 0x19a568c0c908f9 0x9623780250836)))))) (q (q (q (q (q (w 0x1f742f784ad14ad 0x20ec3e2883d106a 0x93452bc66500cf 0x9423b83d70f0a) (w 0xecc1de83c103fe 0x16c0ae819b0312 0xd3419185df0bb2 0x6dc161834f06a2)) (q (w 0xbf45ac85e50176 0x2ca646583cc804b 0x26c448c84d71085 0x1f142f784ad0c3a) (w 0x5dc4d8879c9087 0x20ec41a87c51086 0x16c40f48a6f107a 0x82433e854d0abe))) (q (q (w 0xc59483bf03fe 0xd3c1a88323036e 0x3cc1c1829701e6 0xb0c1a68b59052a) (w 0x92c0ab45b1836e 0x133424b849b0f0a 0x16c400f84770836 0x179459483bf03fe)) (q (w 0xa540798383052e 0xd341a8834f16b2 0x217200fc1b70586 0x7c08340f38aca) (w 0x12440798833004a 0x16c0db89c70916 0x11da00fc2fd0176 0xa0c0ff4025899a)))) (q (q (q (w 0xafc14c8009007e 0xefe1ec847681e7 0x267c31a83f90932 0x182220dc34106a2) (w 0x157c20d85e7133e 0x137426c88448837 0x1f7c26b87ea8933 0xacc20d44998932)) (q (w 0x13361a088ca8837 0x106c28b8b330f09 0x38c01f84cd15e6 0x40c07981010916) (w 0x2ec17e801f0922 0x267c0b1806681e7 0xd4419187c50fba 0x2406d841b869e))) (q (q (w 0xbf400f810101e6 0x2406f841a81e7 0x7c17e80f308c6 0x232c0ff40f38202) (w 0x2aac0dc8009007e 0x7c17e810301e6 0x75c3c240f38682 0x15408383bd03fe)) (q (w 0x2aac0dc81038012 0x3cc00f82fd0176 0xafc14c8102877b 0x40e00f82fd0176) (w 0xd3c1a8832314ad 0x14e421c83e88837 0x2bcc20d8253008a 0x175c2ee800903ae))))) (q (q (q (q (w 0x165c1f480448837 0x125c1df425384a6 0x19a266c4ff07f2 0x95403b84cd0cd2) (w 0xd3c1a8832304a6 0x106c0048b3303ae 0x7c46587850916 0x6240ae83bd0682)) (q (w 0xbf408383c10766 0xefa033c0bb01e6 0x2d2c08d83f90936 0x624033807788c6) (w 0x7c17e80bb020e 0xef4079834f0682 0x961ec802480cf 0x19f42db84fd159d))) (q (q (w 0xf3420c840f0237 0x46a1d9c3f705fa 0xecc23b8415081a 0xe0c1e6802507ee) (w 0x118c5a580770232 0x4140fe80550012 0x40c3c288cb00ce 0xd041a780f3077a)) (q (w 0xbf405d834d06a2 0x22a202ac48b003e 0x205c42087e301ae 0x19e30685c10bd6) (w 0x226c03bc9b11075 0x24140048af30a9a 0x2ec17e82bd0532 0x20ea079c6890506)))) (q (q (q (w 0x153444d806714fe 0x64c00481d715e6 0x19f424c80f302ba 0xa6456d801f0d12) (w 0xa5c109848b0e62 0x6c41418af7057a 0xbf402a80bb0586 0xfdc1fd802481e7)) (q (w 0x96004804507d2 0x128c44d849900cd 0x2ccc2a6802511ba 0x4141c2824f040e) (w 0x254c0ae81930202 0x2bdc07988cd078e 0xa5c0d882830426 0xb0c2ef85e50532))) (q (q (w 0x15456d82bd0e62 0x122c00f82fd0176 0x5dc3dd401f9066 0x5b43c940258f2a) (w 0x2432012c02502c6 0x130428740458cde 0x299c1d54055889a 0xb3a079c3750516)) (q (w 0x11f2081c37f01ae 0xf8a08cc0cd09c2 0x178423b411b8e46 0x1424201850682db) (w 0x7f624b84fe83af 0x1eb21a0c37915fd 0x11121a7c4890922 0x1b8c364873304c2))))))))) (q (q (q (q (q (q (q (q (w 0xeae3408a4684c3 0x16fc4bd816f1271 0xece1bc84dd0cba 0xef635086d703a5) (w 0x1d0a1e0c8e71139 0x10941f4cb7b0e12 0x294283850903ae 0xeb4389874b0782)) (q (w 0x1374433865f02de 0xece1d983790c46 0x1ea43db85fb162d 0x7742ad85428783) (w 0x1c541d6440f8a2a 0x5bc1bc83b30f1e 0x1474204857286f3 0x6ac2f98513082e))) (q (q (w 0x14434a86b08767 0x1162fa8044882b 0x10662fa85f710ad 0x248a20dc6a307e9) (w 0x6ac155444596c6 0x13364698a92892f 0x138610380190401 0x4f229cc5df0c99)) (q (w 0x15122b9c231045e 0xbac4ec45b192ca 0x83410883608c13 0x135426887288c47) (w 0x2e417589d28c6b 0x1a56477866c8c9b 0x2d62358c6051635 0x34c16546d785d2)))) (q (q (q (w 0x181420746e38516 0x1c2601b83ea881f 0x1492391c5570a85 0x1c7c1f147338ab6) (w 0x73449143e38e52 0x1eb60e689768e3f 0x19e633c85f50cc9 0xa9c1bd821f0059)) (q (w 0x21e4475828b0e3e 0x1d4c28e86d90eba 0x154428981ab0db6 0xb7455a82de843f) (w 0x1fae360815e8db3 0x1c6a0f9c21f03e5 0x34c240484181a6 0x46e351811a9087))) (q (q (w 0x211617283db1309 0x23362928b3b0a45 0x2a4a46ec0d508f9 0x34c4b849058bfa) (w 0x12024b8c4d702fe 0x290a4c2c4d71592 0xebc307870d0b7e 0x143e25f850e938f)) (q (w 0xb72501ca031579 0x17cc0f94a57852a 0x7ce2a881cd0356 0xeba533c5530c25) (w 0xa8c1d84a9382fe 0x23fe47f86e28547 0x2b24445876b0cbd 0x2ad626b80d306ea))))) (q (q (q (q (w 0x261444585311221 0xdd455a84d71592 0x22cc1d8453181a6 0x1dae445876a9167) (w 0x34c45e8acf8d52 0x17cc15348bd86ea 0xc8c1544adb8356 0x210e26b884295e7)) (q (w 0x196257fc28d054d 0x28da26dc4db0b0e 0x28dc1d84b1b8d42 0x69c12f81f89677) (w 0xa74073809a834f 0x134350409b88c6 0x1a6a5a5c0ff1683 0x1a8a5acc6e50396))) (q (q (w 0x218a5b1c0c901a2 0x1041f5486385d2 0x2c9e0bf8b2696f7 0x1b9a4c0c4ad1301) (w 0x1cba5bfc37706de 0x2e0626c80d71116 0x79a06cc0d90d35 0xe740ac803b0496)) (q (w 0x1eea5c1c1871646 0x2e163e087d31646 0x29a25c1c4f11705 0x10ae271847b0856) (w 0x19a223dc4f10dc1 0x2e261ce8b878cf6 0x1b925c5c56f0c79 0xd4c4904b8d84be)))) (q (q (q (w 0xcdc5c54a35946a 0x1edc33984c29717 0x1e9c3d787b90f42 0x1ede45887e08987) (w 0x23b605a82eb11d9 0x151a3dbc7b71029 0xe1c1094b8f83c6 0x2e4616f83878702)) (q (w 0xa92008c00d0021 0x6ba5c9c1a5065e 0x6be0d5828b034a 0x155c2c68515166d) (w 0x2e5630082e4966f 0x2e5e3e083571021 0xea2196c32d15fd 0xbf416141238246))) (q (q (w 0x2bfe01d81e68753 0xa92590c01d1641 0x1c8a5ccc1a50676 0x1c8e2fe85150b1a) (w 0x148a3dbc7b70f5d 0x166c3134b9b8bb6 0x155c29146278bfa 0x67403483c8973b)) (q (w 0x4941d6406985fa 0x14545ce4125824e 0x201c3db884c824f 0x1eec45887d28f6f) (w 0xdc43734b9d8f82 0x9cc2c889aa973f 0x157c59c49ab83be 0x2e862bc85249673)))))) (q (q (q (q (q (w 0x232a5d1c565036a 0xe061e783c90702 0xd144f188cb13f1 0x29c44f643818702) (w 0x2e961cf8acc93f3 0x144c28e4ba7922a 0x2eae1cf82129753 0x1b9a5d6c02908fd)) (q (w 0x1e4a192c325065e 0x2e9c453479382f6 0xd1c46c4ba78ce2 0x1e4246cc39b11de) (w 0x12407e4baf82d6 0x9b413c82128093 0x2ece066815e9763 0x4dc03081150425))) (q (q (w 0x84a5dac925027a 0x13fa5dbc3990726 0x2ee6472898d087a 0x2eee27a84fb07f9) (w 0x1e8405780bd0011 0x2efe14e86b0977b 0x157c2c682790b69 0x2f0e14a86b09783)) (q (w 0x2f1635885e30e99 0xe0a0e9c23d03a5 0x9d65ae83cf04ea 0x22304c6050c11) (w 0x2f1e0738b5d81d6 0x84a10ec21d054d 0x2f124accbb712b2 0x15d45cd4bc58abe)))) (q (q (q (w 0x8025cdca870aca 0xf2a0e2c4e1038a 0x2a542a344e19292 0x2e441d14a958ac2) (w 0x81a5c8c29512de 0x84c13c8bc98e12 0x1b4c3a682510872 0xa6c2f182db0ac2)) (q (w 0x1b2213cc5fb05c2 0x158454f4bcb842a 0x6d60da8580979b 0x36e06d80df0011) (w 0xff206fc5910a85 0x1cf455e44b38966 0x2f3e06980f88e7b 0x16e25e8c4ef07f9))) (q (q (w 0x2454325826d0b2e 0x2f5627a83fc97a7 0x2a1a508c0531421 0x15942924bd78d0e) (w 0x16041094bd98aea 0x90c48a8b2f138a 0xb0a2c0c2050412 0x160205ac0b5068e)) (q (w 0x9dc50845818372 0x27160b488a884ef 0x1a1456585d30c31 0x271626c89c49423) (w 0x15942c0805b0619 0x1304259430d9556 0x160628a8bd88967 0x255a555c5f516cd))))) (q (q (q (q (w 0x2b2e4ca83530b2a 0x1b4c21c8bb11791 0x7743588bc50536 0x2d9e02380fa965f) (w 0x14ca5e2c5850a89 0x22271c4e307ba 0x77454a45338226 0x2f264b580f8952b)) (q (w 0xb925edc9990011 0x17ec54a4bdd8732 0x2f7e0b380f8952b 0x4d25f0c5670df5) (w 0x159c30c4be3822e 0xf841ee841a8acf 0x2f161ed8bc48837 0x1aec39c8bad01f5))) (q (q (w 0xdac5cf473981a2 0x166c1cf898c973f 0xe0c5944bad8bfa 0x62413a8355068a) (w 0x9a6134822484eb 0xa6c594c0df0425 0x18145db82e50bc6 0x135c50f885a97cb)) (q (w 0x287e26c87e7099e 0x2f9e4b089251499 0x2f7a5f4c6b901f1 0x24943284bdf819a) (w 0x2fb60c1808297d7 0x8da524ca490035 0x6a40d74bef8eba 0x252e4a5847c835f)))) (q (q (q (w 0x213a5f8c2450449 0x2fba5f9c55d0ac6 0x14743ad87510dbe 0x2fbe14585130356) (w 0x23922d4c5a913bd 0x2fd63148665087a 0x2d6a4adc17d12b5 0xd1413d4b5b82fa)) (q (w 0xe240c589b3079a 0xbfc1a88a2884f7 0x254c36c49b38d0a 0x23d4385495385ba) (w 0x6bc155470b854a 0x23d62be8384835f 0xe0a514c57d11dd 0x2fde32783c70afa))) (q (q (w 0x23d65b088f51175 0x211a5fcc5850b69 0x24123fbc7f70aaa 0x15543d849058b36) (w 0x2ff60dc858097f7 0x278c1aa83851209 0x13861c184e0920b 0x712134c2690795)) (q (w 0xa920e2c2ef03aa 0x16444f14bff92d6 0x300e52889489803 0x84a5e0c57d1781) (w 0x176c316801b0b22 0x15f41094c058afa 0x18b451d8655180f 0x84a604c6510bb6))))))) (q (q (q (q (q (q (w 0x157441c4c0b872e 0x15f411185b4981b 0x257e139895e981f 0x37c608c2430b69) (w 0x30564bd82aa9827 0x24941af859512d9 0x2ea62a88ba8982f 0x25ea608c24d1821)) (q (w 0x16844b6497b9182 0x175459f89ba8b43 0x158c34085750ba6 0x30660b987c8967f) (w 0x88646682210a49 0x12e631584b90ca5 0x16825e2c1c71789 0xe5c5d545a18afa))) (q (q (w 0x2a9e2ab8aa69757 0x29262ed861b1491 0x25b216ac2d50a89 0x27d41534c1b8b36) (w 0x11f24fac3230ad6 0x12c07e4c1d925e 0x2f760ef8bdc983f 0xa9a610cb4d0d71)) (q (w 0x25ec49c41a5834a 0x25ee3028bdc9273 0x193236bc2950dad 0xba45e1464d852a) (w 0x28be3398a2e9787 0x11ea20bc551082d 0xbfc508447b831a 0x28ee3028a3a9423)))) (q (q (q (w 0x174208cc4590231 0x180434a4bdd8be6 0x2a0e2f88a828d2b 0xe0213ac30504e9) (w 0xc04186438185de 0x30162ae8c04861b 0x168260bc671182d 0x19fc03445a18b56)) (q (w 0x16ae17488d880d3 0xeca129c59104a5 0xe4451a43b38aa2 0x23662a88bee8cff) (w 0x8da51ac55f165d 0x19f456542378356 0x2cbe2af8be69597 0x1484561800314f5))) (q (q (w 0x177c32985e508ee 0x30416184c9057a 0x2b7429a452186ba 0x9de0c182768a6b) (w 0x94a10fc5f3043d 0x19f433f4253849a 0x19fe2f988d88bcb 0x2b2a46cc0cd1389)) (q (w 0x17dc58e49c586ae 0x2b2e4cc8ab09587 0x189e4728627169d 0x301a1cbc39714a5) (w 0x2b7632886550c5a 0x6e45ec4925924a 0x2f66457871e963b 0x2f9e3ae86dd046d))))) (q (q (q (q (w 0x27cc3a68b7510b5 0x174c2ef82e493e7 0x13a62748bd096eb 0x2dea5e8c5db0ca5) (w 0x103c1588a350872 0x2edc4e88958881f 0x14de3b1853692b3 0x55237ec6fd0d71)) (q (w 0x23ac60a49d1822e 0x28d6386870f1122 0x1e8249cc9390759 0x260a5bdc17902fe) (w 0x1736069873d0b9a 0x17d4486859307f9 0x2eea39ec4cf0cde 0x2b8c4fc89151416))) (q (q (w 0x19bc2fa86290fba 0xd244cb49f9947a 0x15642cc8a808693 0x30740814a818a2a) (w 0xe825f7c4e501ae 0x48c0a14c078626 0x1c1443c86cf0e1a 0x2d34386412382c2)) (q (w 0x1fca60eca93182b 0x15543f1472b8e56 0x2fec3d245558faa 0x1ffc2a9885697f7) (w 0x15f4607864e9847 0x19c45b0858d11de 0x174c06f4c0f8c52 0x17542f182de984b)))) (q (q (q (w 0x145459e8aa6984f 0x2d845e088ee967b 0x153c4054bc18ce2 0x10841f148099012) (w 0xb941b4865e87c7 0x151c2a285e30b0a 0x247c23e83db018a 0x135c30288771122)) (q (w 0x245450282128cbf 0x20d42a78836940b 0x2ccc38485b09853 0x1942599c2110b22) (w 0x1a7c2844c2b8bb6 0x1d2c40e8b5b03ae 0x1bc437c88910d82 0x3344434b5b8556))) (q (q (w 0x197c3784c2d97be 0x249419181df054a 0x30be30284c91812 0x75c28484d307c5) (w 0x21dc3a58739123e 0xa9437886f911d6 0x14b461787c50662 0x2d6a1f1c4d702fe)) (q (w 0xf8c2e785c708b2 0x1fcc41a81ab0be6 0xf8e26b817f100a 0xe3c32c881d1149) (w 0x171c3a7878f03ae 0x303c1f1883c8e73 0x2296340883887c7 0x123441943e387c6)))))) (q (q (q (q (q (w 0x2492617c83916b7 0x30ba4d5c4c91356 0x1d4c38543e387c6 0xf8a385c1ab11d6) (w 0x2b0a1f1c7ab181a 0xe941f1881b0616 0x221e44380f887c7 0x28d45494c31818a)) (q (w 0x3245e482aa946b 0x20744ae4c33851e 0xc944788b9292bb 0x28d4350837716fe) (w 0x12c26b817f1866 0x32444348f1809a 0x21b407c488788b6 0x28d65bf893890db))) (q (q (w 0xf8c2ba8b73163d 0x13141fe43e39072 0x204a5c9c4b516e7 0x20843428a9f05e6) (w 0x1e5c34089aa953f 0x5a440889790fb6 0x157454f49ab82fa 0xbcc41243e387c6)) (q (w 0x17dc30c848d102a 0x233a348c6370d22 0x132456b48cf8e16 0x2b5e482889e953f) (w 0x20e261ac5910b75 0x9bc11243e387c6 0x1dcc44742258796 0x17b440247738c52)))) (q (q (q (w 0xf8e1f18c378c1e 0xe7461cc5990cd9 0x20bc588880e9877 0x1422417c369073a) (w 0xa241724b1196fa 0x2dde5bb87a096fb 0x30f602f80bf0279 0x13bc61fc07302b1)) (q (w 0x564219808a89df 0x2fc41e74c4180e6 0xda45be4bf18792 0xcc449b82a916fb) (w 0x310e41587cf143e 0x310c37dc5610df5 0x9e2621c1dd0c0a 0xeb213cc1dd05ee))) (q (q (w 0x20ac43082a916fa 0x774302871504f2 0x1f9c61d885a90c3 0x133c26b827907fa) (w 0x191c430874f0a0e 0x3140668c430c8a 0x12d4251860508f2 0x191e2648979098a)) (q (w 0x30e2430c6fb143d 0xff43f3885b105e 0x218432284570f9e 0x141c5b784cf09ae) (w 0x1b0436187130e9e 0x13144bc864701f2 0x181425184c9096a 0x1f9c2be8bb688af))))) (q (q (q (q (w 0x3345ba86b105ee 0x19162ef81dd018a 0x1ae443b8891134d 0x20ac42d817f01f2) (w 0x218431486450df6 0x181461586550ca2 0x1043a6464583ba 0x2142323c561152a)) (q (w 0xc9435081ad0aea 0xaa42be8213046a 0xa2414d86530556 0x20ac30282e516ea) (w 0x8cc2e78932835b 0xff439d806513e6 0x150c32e84390f16 0x176c30d862b0e9a))) (q (q (w 0x2ec419886530f9e 0x135c49c857d0abe 0xe745db839310b6 0x3443f381ad06d2) (w 0x181406280cd0192 0x6b6415817f03ba 0x135c23e84590e71 0x21dc5e0882b10b6)) (q (w 0x6b407c86b90d86 0x115c1d5882b02fe 0x1f9a0d6c3e30a5a 0x77406280cd17ca) (w 0xac40da83db110a 0x21440bf85150ab6 0x17042f983ab1056 0x216a0d6c3e3035a)))) (q (q (q (w 0xb9459183691272 0x173c61687e71862 0x2142119c2a90512 0x5fc11985f30b02) (w 0x181443086fb1056 0xac615281a303ba 0xc4c1c9c2450425 0x191c11185e3166a)) (q (w 0x158417b82790402 0x2f0442d445783ba 0x774302823309ae 0x1454399423382fe) (w 0x20ac11985f310a2 0x68c158864908ae 0x11e40d68323054a 0x60c5bc41ad87c6))) (q (q (w 0x14e4117821306c2 0xda43ce82e50536 0xc8c1d883ad00fe 0x31425184410c8a) (w 0x141c28487e7008e 0x5fc5ef80ff01f2 0x181443086fb1056 0xe3c32f423383ba)) (q (w 0xb74451836909ae 0x191c07c85e302fe 0x158417b8279018a 0x22440ee860508f2) (w 0x1d2c38782330926 0x1bc437c88eb0d82 0xf8c31b8479035a 0x6b41d58848835b)))))))) (q (q (q (q (q (q (q (w 0xeac40641ad87c6 0x19420d6c3e3035a 0x6b44094233980a 0x20e434186fa835b) (w 0xac4246881a8563 0x1bea0d6c3e3035a 0xac623c84930d0a 0x103c1aa81c513c5)) (q (w 0x18141778c090506 0xac42af868b097a 0x1a145e641c588f2 0x71440d82b1860e) (w 0x6b661b83e3035a 0x16142a286d31089 0x171c1c7865906d2 0x21dc30284d70cbe))) (q (q (w 0xcd437341c59122 0x13c431342ef864e 0xe3e31485fd0ce6 0x103e0d688e70f4d) (w 0x1ea420783ab0f69 0xef20d6c3e3035a 0x2f1445c43e388b6 0x160a207c8430e36)) (q (w 0x123441544578162 0x11f41be83e28b03 0x34c43b8b4d0e36 0x1f9c1c7885a87c7) (w 0x2f7c1c7c4bd091a 0x21e4397838e8b07 0xa2c2c085830d72 0x17045798a0a871f)))) (q (q (q (w 0x133c27a847d07fa 0x213433789a917ea 0xa9410b83b08b03 0x16043f0432f865e) (w 0x160e61b8c2e8b03 0x189e0d680d3158e 0x20f2322cc371071 0x1d0a324c0d3160a)) (q (w 0xc42578b430e42 0x75c28484591132 0x133c23e84810a0e 0x16040bf86491352) (w 0xda41c786450bee 0x1b8c1668b050e5e 0x23ac43c88770e9e 0x189c35d86b90d86))) (q (q (w 0x30dc069852d0c6e 0x103a1c7c1ad0516 0x135c06988771122 0xe3e1c78820881f) (w 0x1a2c41c83071799 0xe0c3448268895f 0x30f422b800904ee 0x1e743f383570992)) (q (w 0x5d40be81690f9e 0x212406980f902ba 0x17441f1417d895e 0x156c01885c110a2) (w 0x103c38d884308fa 0x1aec35c88eb10ee 0x14b442484d702fa 0x12bc14581eb01a6))))) (q (q (q (q (w 0x3e443d86e282fb 0x21245fa817506d2 0x2b5c3e784bd1726 0x228c42d85fd12a2) (w 0xe3c1d282b102fa 0x6b461b80d30c6e 0xdcc0b388fe82fb 0x5f60be880484d3)) (q (w 0x20e213bc5f3092d 0x6b4162830b1586 0x6ba1c7c17d186e 0xdec23e85c108b6) (w 0xa2c16681cb09ae 0x2b5c5fa8b92835f 0xdee28085828397 0xe0c03782310105))) (q (q (w 0x89461e83b50012 0x13241a18a9f08ae 0x264c3e287dd06ae 0x5d40b480470d0a) (w 0x3ee07d80f902ba 0x6bc5a6422581a6 0x1ae4475887910ee 0x135c11281af8d76)) (q (w 0x72c41e422581a6 0x1b8c1b486850bee 0x89407d86b910f2 0x5f406987f31066) (w 0xdec1c78645035a 0x239c3da40fb900a 0xcc45bb417d8f4e 0x3ec3d541ad8646)))) (q (q (q (w 0x72e2648bea81f7 0x7740ec89250f81 0x8c631583fc844b 0x24921a1c3d507f9) (w 0x7740e2437b83be 0x115e23c8492871f 0xb6a24bc55f071d 0xd7c5f244af8082)) (q (w 0x16060688c1e8ab7 0x210a2e8c0d316a1 0x21dc38d83e30062 0x1f221f1c4d701a6) (w 0x11a21c7c7c1071e 0x1f244bc838f09ae 0x26421c7c4a30992 0x5b421883d90006))) (q (q (w 0x37c2bd85750a76 0x2cbc2c883d984da 0x8943e089251522 0x12341c78681148e) (w 0x3ec05285f7013a 0x89632282b10ac2 0x1b7438982a303f1 0xa8e07e86bf0d82)) (q (w 0x29240ef81cb0f89 0x135c0528891038a 0x164413985ba838b 0x1fcc3e28993124a) (w 0x142407e84a30882 0xe3e26b80a50a0e 0x156a234c17f1355 0x1f143ee8c0906f6)))))) (q (q (q (q (q (w 0xe3c25180c5019a 0x1ae43a384690a0e 0x1a042ae830b038a 0x17dc2c184d71586) (w 0x89407d80a50c8a 0x8961198b48838b 0x1a443e08b970992 0x1a14561855d05e6)) (q (w 0x29432281c5074a 0x243c47b41c581f6 0x135c1ba8b051592 0x2cbc0ec83d88467) (w 0x16442ae85f71522 0xdee34084c9124a 0x29342dd84310461 0x132c1ab82710ca2))) (q (q (w 0x24942c8837b0616 0x2b0c2fb87c90992 0x8c6246855d0d02 0xe3e158837b0f85) (w 0x1a0426483570449 0xe3c18587c5044b 0x27456182310466 0xb1407d80a50c8a)) (q (w 0x28da0e2c1c501a6 0x8c61d883ad06de 0x72a0e2c1c51009 0x72a119c629175a) (w 0x18a426487731836 0x15ec27383fc871f 0x263a1eccad3145e 0x1c34580446981a6)))) (q (q (q (w 0x206c3f38b4d0646 0xda426786511056 0x13244a8838f0466 0x18a43388b6115a6) (w 0x714473885b0f9e 0x20f2119c0fb014a 0xdec185438f838a 0x303a1bdcac3044a)) (q (w 0x13ec022453b8aba 0x2d3a2bdc5990ab7 0x15ec5b085839726 0x15ee3378629175a) (w 0x1f8440a82691049 0xfdc1fc84fe84d3 0xc8c1bd826887f3 0x1f1426489510ca2))) (q (q (w 0x18a4337853b0af6 0x29404e848d071e 0x2dca119c23301f6 0x29c45a784f509f6) (w 0x18a43388b6115a6 0x8cc0e2880f0bfa 0x2c6433983d884d3 0x71440785fd0c52)) (q (w 0x30541d6438f8466 0x200c4b683231002 0x18a456b87730ca2 0xe3c40384d902d2) (w 0x163433882690fae 0x8cc4078b6106d2 0xac08d43d9838a 0x1b4443b814510e6))))) (q (q (q (q (w 0x1d1c22d80a3083e 0x23643df84ff0e9e 0x128c26484b516de 0x2d84569836907b2) (w 0x201c0b484d90ce2 0x9a43eb80cd071e 0x18a407d852d08f2 0x28e0e28233101e)) (q (w 0x3ee26f845908f9 0x2ed20e2c45b11b9 0x28c0be42698306 0xdf40e4892282fb) (w 0xe3e305889c86fb 0x2efa0bec0a302fa 0x5f217ac2f501ba 0x1bc04243d9915a))) (q (q (w 0x6ac4a08ada8a77 0x1c9c04e83d08af7 0x1ba43b243d18e16 0x18b42be84e08bfb) (w 0xb02270c6510caa 0xa3c37546278386 0x1bf407c428f854a 0x1916069828b039a)) (q (w 0x1d8413b80a9046d 0x1bfc38188eb0dba 0x241447a46498516 0x227c46986688cab) (w 0x29b41fe8b9309ea 0xff232ec39115be 0x2c3c27f465f896a 0x192e33484b50c96)))) (q (q (q (w 0x23ac43b8b5f0551 0x29407c86bb0d72 0x19ce14580d302ea 0x11f444585c10551) (w 0x1aec35c88eb10ee 0x155c59e468381f2 0x2e62345c5750d0b 0x1da434c820b0152)) (q (w 0x171c33082410b16 0x120423e842d0056 0x1b3c39f878f028a 0x1c1c085810d11d6) (w 0x223457586ff0e0a 0xae145837f01ae 0x334054c0a50d05 0x1b8c3f587048217))) (q (q (w 0x5d4322424181ae 0x58c085442d814a 0x162e6148a8e8217 0x11e42ca864b162a) (w 0x232c1c289e30a02 0x162a322c355068a 0x162e31486451376 0x17b42c588e30c21)) (q (w 0x24fc446458b8caa 0xaa2f6c37f01ae 0x562015c4d702c6 0x1c46208153093a) (w 0xd8418a830e893b 0x118458a87730a2e 0x24fc397430f896a 0x1842322c28b01ae))))))) (q (q (q (q (q (q (w 0x192c58a89451012 0xe144a482130b2a 0x14041a88355068a 0x23221a2c4790caa) (w 0x2ee4249880505fa 0x286c2be8479070a 0x227c25a84710a02 0xbec1e34345868a)) (q (w 0x34c4ad46118506 0xbec0d882ba8c97 0x14a653b85288cab 0x2fdc1c185df0ca9) (w 0xd4414182fb0c22 0x21e443b8b808cab 0x16242c3806c8d07 0x1e3c3308699028a))) (q (q (w 0x134025804f0d9e 0x1c1438385c708b6 0x7343d68bef1496 0x1332036c0cd06fe) (w 0x2982266c355070a 0x17d426683850afa 0x16263788ada8b0f 0x140588a7b08ed)) (q (w 0x179c18a829f06c2 0x12d42308773111e 0x2b0c2a4851707fa 0x29b42fa86290616) (w 0x2d841878bb88163 0x2c460b86230b06 0x17d4248850108f2 0xc542f340b18c52)))) (q (q (q (w 0x2c543b9851706c2 0x2d845dc84b508c2 0x188c603830f8c52 0x11dc0028a7a862b) (w 0x20a002c095053e 0xdec3848131025e 0x142f385170b62 0x13fc127845508c2)) (q (w 0x9b43bf898d0b76 0xd2c58a888f0b2a 0xc54264892506be 0x2c42b48a471556) (w 0x29b4248850108f2 0x1942002c6290bea 0x1631480051726 0x2562be82230b71))) (q (q (w 0x1bfc4758adb1069 0x2c614587f30e3e 0x1fec5f986830b11 0xa2c05888290fca) (w 0x16ec409855d0ad2 0x305c1b483a1048a 0x2541b084c9162a 0x17d45fa83230626)) (q (w 0x142c980450866 0x19440e5830e8163 0x2ee44c684b50b2a 0x10cc04a412f8c52) (w 0xa4c0488a78812b 0x1ef433987a48123 0x1eec33987a28263 0x1f3433987b28397))))) (q (q (q (q (w 0x1f1433987aa849f 0x1ea408587c08527 0x2f52085c2930fb2 0x18a45a789a915be) (w 0xa7e2fa8ae314da 0x12d41fe85930ab5 0x162214fca6d053e 0x73406987cb0e36)) (q (w 0xc3e14581310ce6 0x1f943e6802b0ff5 0x16bc32743158832 0x40e32481028697) (w 0x7343dc87a10f62 0x93c09881cb061e 0x11e424c832306ae 0x9061bf8240849f))) (q (q (w 0x1b7c356801104ed 0x6ac33f8ba90eb6 0x73414585f30aa2 0xc543f988350023) (w 0x194432784c90ad6 0xc3e2fb85d3049e 0xc5619180a9172d 0x1f045d4875902bd)) (q (w 0x194432784c90ad6 0x5a42f981ab062a 0x205c40c87ef019a 0x17dc18787d90f52) (w 0x12641d285d30bf6 0x30042a2430f88f2 0x1c6c24081c707b6 0x1f2a18ac0d710ee)))) (q (q (q (w 0x2b6c42983618056 0x14b42ae83150de2 0xd5c12781310396 0xa2c23c84990646) (w 0x1ef412087a48397 0x1e82120c7ff0faa 0x7343dc87a30206 0x1b60b4806c8207)) (q (w 0x126421687d30f76 0x40c3d8424f88f2 0xac3d04103849e 0x9da015c7b90f46) (w 0x57e052815f12d6 0x1f74069828b0f8a 0x214c1b087e2849f 0x904081802b049e))) (q (q (w 0x1f8c03687b08057 0x11e424c801110a6 0x284053811a80db 0x2d3435c80f91312) (w 0x17b41bf8169083e 0x1f943d9866b07fa 0x18ac3f9806d10ae 0x132c5a486510ad6)) (q (w 0x72c01584c9044a 0xae23c8499058a 0x222a036c5cf123d 0x33435c815f10ee) (w 0x12643ee87c51766 0x1fcc3d5883508f2 0xbcc1c389528207 0x19442be85df1026)))))) (q (q (q (q (q (w 0x132411283571692 0xae187802b0206 0x148c19185db1375 0x1324179846f0216) (w 0x15d42b18b3f1566 0x11e424c802b163e 0x31c1f1402b8922 0x1c6c5a68bdd047a)) (q (w 0x1aec35c88eb10f2 0xcac069888701f2 0x4c405281750676 0x1fd43de87f90f4a) (w 0x31e14584790ffe 0x2940ba8bc904ed 0x3e2085c7c50207 0x135c0528175035e))) (q (q (w 0x34c08588530f96 0x31e14580c7071e 0x13240c2835709c1 0x204a063c0c70217) (w 0x264c07f411b8bf6 0xbcc37c827b0d82 0x2941918813054a 0x177c4a9413182ea)) (q (w 0xbcc1c486190696 0x6ac29681311026 0x20d43f9811b0f8a 0x20da098c0c7071e) (w 0x4c440982f31586 0xff2063c10b018e 0x42e2de85b5086a 0x148c2ed89bb0776)))) (q (q (q (w 0x2acc25a84c508de 0x2c7c2ba8563167e 0x1244063802a8263 0x268456d402b8262) (w 0x1942063c28b0022 0x2dd4144853913ea 0x3fa098c5f305ca 0xcc4052815f97fe)) (q (w 0x72e2648ad8835f 0x212c112c46f0a45 0x1c6c5f4423d8aea 0x2e6c31583428483) (w 0x18ac543424f950e 0x2ab42c7846f0686 0x14da13dc575156e 0xc3e4c182cd0b96))) (q (q (w 0x79423880030c4d 0x7961248915140a 0xc562fa82ff1461 0x48c0a1810d146d) (w 0x12c56386cf141a 0x262c4be86b90e0a 0x27e426c83730d06 0x25e43f987c5039a)) (q (w 0xc5406988210a6a 0x11bc295410d871e 0x15d42b189bb056a 0xefa091c629162a) (w 0xfac1fe8003096a 0x2b1c2a2809d086e 0x178c2f086b903ca 0x2dc45b0858d0d06))))) (q (q (q (q (w 0x20dc4fc8a590aba 0x208451e8a6d08f2 0xe162831501a6 0xa091c1230a91) (w 0xe091838f021a 0x48c00187811025 0x17342e7830e8007 0x16b404381a0821b)) (q (w 0x193c5fb8a530afa 0x2b9c16185df13de 0x2c1c4a48471078e 0x253c4d983490042) (w 0xd4417f84910a6a 0x48e2ea823c810f 0xbfc04385631566 0x2b9415241439042))) (q (q (w 0x25b404a890c83cb 0x2b4a04ac5930c02 0x2ec43a423d89ce 0xc5627d8ba4861f) (w 0x84a195c9e315b9 0x18b40da8bb11612 0x93c2b285750bb6 0x734069810c836b)) (q (w 0x93e3c386e2821b 0x6be0b981ab035d 0xcee3f980111009 0xd261b98c2117bd) (w 0x21e443b83db1405 0x3f40e386b90a8a 0x28121a5c0d312fa 0x9c44f1436186b6)))) (q (q (q (w 0x31e5ec80c686f7 0x302a1a2c65d0689 0x2e9a1d0cadf062a 0x236c41a43bf89ea) (w 0x834139801487c7 0x10d651c87f2883f 0xeba21bc4ab0a15 0x10d441a44cb84b2)) (q (w 0x138632e858a886b 0x20841a2c60b0689 0x1dac47b44ff8542 0x14de1bf80d70d52) (w 0x18a456f8315072d 0xff45c983be862b 0x1fb43ea8a6d062a 0x5bc58643158ffe))) (q (q (w 0xefe3418747072f 0x170c2df81ed1221 0xdd44e3860f0c26 0x221c5a541ed89ae) (w 0xddc2654539941a 0x132e46d884686ef 0x56044822d0029 0x176c1aa83511199)) (q (w 0x8b62ba8a8711a2 0x15d41a88b3d1015 0xff42c785b48ab7 0x239c2ad8c0311c6) (w 0x208411684b5098a 0x1fcc309854d0aa6 0x11da2a9c4350aea 0x238a15cc9eb0572)))))))))) (q (q (q (q (w 0x165c309854d1826 0xae61b082b90686 0x176c2e985750fda 0x2344543862b0bba) (w 0x299c405455b91ce 0x239c468857d8d16 0x177431582b90ab6 0x2a1c46885d30bb6)) (q (w 0x1a0c3a342b98aea 0x2e4c04a83970fde 0x25625187ff062a 0x308a18ac5971229) (w 0x90c2188b030a8a 0x16d42d98915048a 0xff418a86130a9a 0x131425a85750afa))) (q (q (w 0x25615c88e7012a 0x15d404a88bb1079 0x15345fc8658812b 0x224430786130b7e) (w 0x141c459874704ae 0x9cc00a424589ae 0x1e7c48a80790896 0x6043df8b930f76)) (q (w 0x9140ae816f02f2 0x132425186370646 0x15044714015898a 0x17042a6893d07b6) (w 0x22ac2c2860f0c26 0x107c109407989ae 0x14a42258073037a 0x1efc5c987bb0f3e)))) (q (q (q (w 0x5740b781790302 0x176c2ef861b00f2 0x544dd8a510ba6 0x132426288e7012a) (w 0x18dc2a982b90946 0x84a00ac4350aea 0x54419407984e6 0x2560ba8bce802b)) (q (w 0xf32122c07302ad 0xe1c137819b05e2 0x5a40128b970f42 0xd541ab813f02c6) (w 0x177435b425793c6 0x9be3a983d10af6 0xae650b8a750279 0x6ac56d828f0e4d))) (q (q (w 0xbc60268b62851f 0xaba18ac04d13f9 0x21dc58842af809a 0x1cec48f43879122) (w 0x142440e84210f16 0x97c1d8439789ae 0x1a244104335866a 0x115a1e8c501002a)) (q (w 0x9cc24e441f8c16 0x181417583a2886b 0x201440983d70e5a 0x239c0f68523055a) (w 0xe94471883d0a2a 0x5433883d10a9a 0x1fcc1f185750a02 0x158c26))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(1,633902378470289130479564890199),(2,42540468506039162220476710706572173399),(8,3984960646211910934569),(10,76470756885751331660947488),(11,70124486754712069675851909),(13,9187550532977523703905),(15,1008912431551160473),(16,633901773084911518939671339176),(18,711654512695975969),(21,42540448223629558089136891046180610101),(22,886396201694690895436865437737),(23,9445881511203122577584),(34,1148557009912447198),(36,10330320810210796642311),(42,9445746397714998100125),(51,37887338766183215169562917377028096032),(52,77077322904563873509220500),(54,12618144956902162350131),(59,16912425064),(60,102266461061265),(67,633901773859710818624304750760),(70,7563957791726800871560),(71,84627611588889214233673734),(72,28412155085388391460806675),(74,84628386433217747979804692),(77,100615985537171),(81,9335092931777203462169),(84,232759023736076107085114449942),(85,1918587496001439842308),(88,348491518001472812678794164992594875703349),(90,6789217066326187810969),(99,5192923331756370241040753789149225),(103,11437553313092724842521),(108,14647106637931078631428),(109,87421443301508),(111,9076843046387410395302),(121,38385793119740276307787798),(123,15827450544176243048456),(125,1540300897656692758),(129,250093206342352544623625445398),(133,9445795942809330090160),(134,31435871731111196889522201),(140,1540281106178498585),(141,16712130614),(145,9335174033409505534136),(146,11806335077677747380245),(147,129757876101316),(149,703187724824897537175839735820),(151,42540468506038256190293872179255083166),(152,23386847576436467489284855750439322128950657196068),(161,77380587629357028879958080),(167,67405731727066671241920652),(173,15790975927630359339028),(175,18135842811238431282331656),(182,124809335308436),(184,10330307299411780313096),(190,1139537711398584407),(210,93091568025196665124528169),(211,89464348029149190027550728),(214,633901773896261945780009869336),(215,30527775260712291088408584),(218,9445872514449094181033),(226,1540282755446136851),(229,1153060609606557853),(231,89464348038143194538647559),(233,10847144917140509089798),(235,1585320401457225760),(242,1607818055877165076),(249,38387195256937462955900969),(251,257506036793998641153001570312),(253,2039894),(254,8265145769249180598430),(261,216057927548972),(270,93091568245876895357747245),(271,89767428043307229095829545),(272,71335183677961894102442152),(274,1062977070778040541),(278,77380587552798586611179688),(280,122113314269277611589181472),(281,76473081297118850762317849),(283,7261835529744121302002566739337220),(286,9445881521098727366875),(288,232759023551541112353339916308),(290,67103020796430335752749201),(295,2352974934330993486388430870093844),(297,8818507533770757832839),(299,5192923314532350133499667027337247),(304,222853690697250030531020988462),(307,2361444477154332344336),(308,76472675441731484377055377),(311,567642168494886399007921864577201291567145),(314,9445872482559229943961),(315,11363649242107862130708),(316,9187518997881305768086),(317,9445872513349716844641),(320,77378373745326615426236561),(327,8458527407222744255625150104674310),(329,386283235017275738174574223413),(335,1153061709319970975),(337,17281282433064296493189876022012715016),(338,1387141674136010772),(342,10268876852),(343,10330415394599735599109),(344,1139547610426122409),(348,564567155771003225575670390932),(356,1396149423549374502),(362,71939646596761015520010423),(365,855785096552431766),(369,828761848849604741),(375,1819489987679600669),(376,15089828488003660734473),(378,1040432130579177619),(390,1139536611954204825),(391,869298094323679385),(392,126035017979635242799349786),(394,10330361346456203501573),(395,9298023808193998979227),(398,1108009767241474203),(399,53199193175658590463164552),(400,75564874335441879278280861),(402,1819489987679658030),(405,1153060607593291950),(406,11363757363134139375652),(407,96725429056282854917668884),(410,11806208965891655467037),(413,6641584530653377765431),(416,11806488200064943775769),(417,125908712800453),(418,633902378470036895910318497844),(419,103915996954781),(420,28412966787176825497002004),(421,4827787959666002072814074915397640),(423,16710811672),(429,1153060607593193645),(432,1153060607593193646),(433,11806208974137992675345),(434,9298023808193663434908),(435,1135011022027219100),(438,11806479192865621934111),(443,11806488200064071442464),(444,4685909879624235917343),(445,139101174472881),(446,11437553313092724973609),(448,9445872482560169549984),(449,106115691282591),(450,140200686117036),(451,1022644862607760090003017424928),(455,2039832),(457,105015844151468),(459,871548175553122928988525289504),(464,1153061706232332447),(465,628947895979257966596365402260),(468,7121289988698641997972),(469,139104932520105),(473,901327947572958998693593579561),(478,30829305680793252013326340),(479,3579082729298489434143),(480,75264192389006769999233048),(488,9334809172561395114048),(492,1139537711398125655),(497,1867897),(500,37480131907819716311875612),(504,184724061036560),(505,1157525168114368566),(506,224306412503116),(508,1008928926440464542),(517,1837528577726980174),(519,1022608598670229528097451335705),(520,1153052362061488304),(521,7564052382712339865754),(522,1475820599486753849348),(523,13134545706772720951337),(524,136905774579814),(525,31133160660864922755940356),(527,123155503849559),(532,886471457437845056170932953120),(533,115465033918169381509677135),(534,255044967753895187331483410457),(535,107598678076773038438522948),(538,42207532655818064186526380050776989832),(539,12986944721041012031517),(541,7674552683927042113669),(546,38387896273748508990152742),(555,136354475475031),(558,405366852517666820),(562,9076816018191838306482),(564,819741999438700567),(573,1148541614802854033),(587,124830114095224165166227543),(588,1144031963700273247),(590,345764107516461582118808967110381446242440),(592,9408852908469007302810),(599,7342659926432953974919),(601,123709890871453),(604,1139540462795194525),(609,45943830283361617287807000),(613,125359358943328),(614,1148557009710751933),(617,12987079838376621506589),(621,14093884496543895789647),(624,633902378470036895910318497845),(625,314470019275912684101796749334),(628,123710025072799),(631,68009715161141307633746065),(636,122609975935006),(639,633902378469982852714790051904),(647,9445746397715199426717),(653,2515249074903823188992562502352900),(656,139100570427549),(664,314473646016451012195346997273),(665,716158662817661060),(666,140754468380829),(667,572008835561480223),(668,8215069164313893013730370202574854),(669,62870046294216368882516103),(670,10367317894894614470681),(674,1071984270166769830),(676,140204444524728),(682,8412471989218493407262),(691,9445854497301805334697),(696,4021840617514677665836),(697,8744747577974843482260),(704,10330568516987066195975),(707,1148557009912078527),(719,77380624464302782478155950),(720,1148557009107099831),(724,1148553160547639473),(725,77076068480927015890034836),(738,114861087508177387602452557),(744,945889557857517472536567668761),(754,9408947485158948462749),(756,1024121),(766,4095636594410358423596),(771,7932928714643804045462),(772,8523220020303169265814),(776,9445602264933595521193),(786,7748194933777994114737284432904236),(794,1783478785128718412),(796,96718677746132252401057824),(802,28412966809700322802835487),(803,75264155684703895750516887),(805,84628386433217748785111057),(806,1031424932129742981),(810,9445872482560035332255),(815,139103053660364),(820,1153061708313116862),(825,240188780588128432159266676761),(826,9408979023550479843512),(828,9408965514403885097150),(833,15237447501881062907935),(834,8707903660211597377704),(842,9408965508355497320620),(843,38388006895662306659917849),(844,216055242866692),(845,218254266122244),(846,1860020734655873062),(847,405368501919383568),(848,222652312633348),(849,224851335888900),(850,7748447747163028619411),(851,126035128903311657187844116),(852,12655038443398636167190),(853,3514653),(854,3547445),(855,141304224751680),(858,15237582613718174720022),(862,3449113),(864,3514649),(865,3547417),(866,3219739),(868,3320765255823988736044),(872,3547423),(875,100617462030469),(876,609136019573626447386241253544),(878,3481897),(879,3547433),(880,9408852909568585629841),(881,11437373172956055117849),(882,217707194990636),(883,222105241501740),(884,224854020571180),(885,342311506240749574),(887,167681563672652),(889,29319919505397767626555414),(890,37783433305389451108974621),(893,1153058409308151977),(896,3449143),(899,3547447),(900,117661570228361),(901,8458398706495535807934369781587988),(906,3547457),(907,314474553411877577907929333820),(908,1139547611432681641),(909,15237433991081509568534),(911,11437445230550093045801),(913,140203236565158),(914,222657145061452),(915,126034354072493372836585513),(916,217709342736460),(917,125355600846953),(918,100615582834820),(920,869298094457921684),(923,19647258394216945212899336),(925,3449175),(926,9408979025201425121375),(927,3514711),(930,8560329705973257527462),(933,3514721),(934,8560329705973257527465),(937,3416421),(938,3121509),(939,3481957),(942,3383655),(944,3481959),(945,2941239),(950,15301525545),(951,9445602261634589638672),(952,140202833862860),(954,2629913),(955,9408668240540568223894),(956,484581366410975945541715262895598315356196),(958,287221736446443471758726299680),(961,4686035998005518393373),(962,106115557138606),(969,5756032705080064180249),(987,67704494910301063121977368),(1016,833250047998476328),(1019,8412724196295184293984),(1028,8486529193585601749044),(1056,15237433991081509568537),(1070,1044961022799282309),(1071,12618036870511105556559),(1073,9076653868811761819798),(1074,86867257270295),(1075,1720444885033271358),(1076,314474552489265612859512143894),(1077,6383316631413488566420),(1078,28412966809682178847457300),(1079,28412966809682178847457288),(1080,3579060201952221798408),(1081,12618009843414641926169),(1083,3383639),(1084,3383607),(1086,3416445),(1087,309520072655047512638869700640),(1088,37783433323428041827393568),(1089,544759509646406076895413289100),(1091,3468379716618840866835),(1092,13023973324872827199510),(1093,1540282755446104086),(1096,3383679),(1097,14093884498192089227295),(1098,56826191963905616159858828),(1099,93091568025196665124397081),(1100,11363568183911840456729),(1101,1253496),(1102,983064),(1104,1715907196182986784),(1106,17249050744),(1107,140204712886460),(1108,29319919527919614859411478),(1110,1253472),(1111,2548021),(1112,1148518522441425049),(1113,29319919527907518755242016),(1114,255035295425001063863829135382),(1115,7674624745369370738828),(1118,38388006882169101775986713),(1119,1396182409099534374),(1120,3137857),(1121,2629943),(1122,17249017920),(1123,84122639171612),(1124,1112492474403037332),(1126,71335183677961894102401192),(1127,348491185024795319409847518080364775112712),(1128,1153060608197492924),(1130,103366442524819),(1131,12147925126),(1133,991333),(1135,6789217068525546537093),(1136,100066161860671),(1137,126455112474729),(1138,9445881522749001416894),(1139,991285),(1140,105015844151461),(1141,3416373),(1142,1139511323186667673),(1143,140200551833772),(1144,1416255227243600064410412915697991340018270217),(1145,8560158546095726952584),(1147,115465033918152339079282710),(1148,13023973324874504978454),(1149,77380587377133459179020441),(1150,616568497283720817802066059390),(1151,215421214167891416914290016281),(1152,37783433305389451108917273),(1153,623993719446414914264226988204),(1155,37783433390982034291671069),(1156,9076816018191502762162),(1157,711652310518341665),(1158,9445881522749001547998),(1159,3137847),(1160,38387896201690914952200230),(1161,1121496924677243028),(1162,139100905971886),(1163,1153058409375260853),(1164,309521886338924840862301519904),(1165,11363716799950899028004),(1166,828762948898160788),(1168,9445881518899099844780),(1170,1153060607593136285),(1171,38387896215219308503482400),(1172,9408668240540769550486),(1173,544750442628953971534915158044),(1174,1126035161940942995),(1175,2810167),(1176,74355948497810652302508182),(1178,9445602261634724921501),(1179,29319919527907518889558048),(1181,1153052362061512877),(1185,140204578291884),(1187,309521886338974364513270726688),(1188,12953534641),(1189,28412966863738020437475350),(1190,28412966809694825110355993),(1193,42540285907390561996526975170991505576),(1194,75868175800576053846638739),(1195,77380550686333686760472748),(1196,549700692145356836058130727057),(1197,10330613552982870114321),(1198,63477776521383864298703544457057632288),(1199,7674633752569565028488),(1200,1108012515215138985),(1201,1121523316177813670),(1202,1040433780048076967),(1203,963857191877664901),(1204,9408830389920510238877),(1205,2531609),(1207,828761849185280148),(1208,38386973832963681350451225),(1209,1121499673590669476),(1210,1121500773102297238),(1211,11437260579115939127321),(1213,8523220018653901873302),(1214,18740379517029239962648584),(1215,1337586683192983560),(1216,12987070831177568067609),(1218,38386973832966430800666646),(1219,66497856833787026402869393),(1222,9445881522749001547966),(1225,79167588868105),(1226,106115557081245),(1227,8412562077158187901096),(1228,9076694401758298259591),(1229,8781695141208258961583),(1230,995397782700515474),(1231,1148524020201070752),(1233,9445602263833815285919),(1234,4990042272347147856988088550359193),(1238,9445602263833815474336),(1239,8523224525002509770911),(1240,8389599336),(1242,9408708773487305965734),(1243,1035925232349929606),(1244,126451958226985),(1245,1153060609606852796),(1246,9076843046387410083975),(1247,77380587377133459514589332),(1248,9445881518900173889726),(1249,77380661366797577248817318),(1250,77077581316609641717039261),(1252,77380661420849018577494191),(1253,106115557138609),(1254,8523224525002509566087),(1255,1153027619761332384),(1256,67103463518288104782012566),(1257,8449437547608159715461),(1258,9076874545743393079471),(1259,77380661434328480975610037),(1260,9076626847213997645974),(1261,8523251547150365376687),(1262,1148524020133961878),(1263,1148553160883183793),(1264,1121500773102297223),(1265,139101174472878),(1266,9076870068535266418886),(1267,138548934615101),(1268,9445602261634590810272),(1270,77380661402821424854696095),(1271,125355601207437),(1272,11437373174605322436639),(1275,1153060608666992797),(1277,846777897163571333),(1279,13208364209366676987945),(1280,9408654724793481027741),(1283,1026918033095172228),(1284,10330424396851120906248),(1286,1823973793681547270),(1287,9408708775685859311775),(1288,9335174025162362724533),(1289,9076667383459068944534),(1290,9445602263833278414911),(1292,14020088509750529499195),(1294,1148557009711120606),(1296,940931148534666665823371108384),(1297,1148524020469325969),(1298,108312969494662),(1299,74357461157846294518423702),(1300,1148557009106755767),(1301,1148555359436914878),(1302,11437229051169768464409),(1304,9408979023550479794357),(1305,7637744768021773295756),(1306,67128589940388416613102240107168268308),(1307,1819489987478298665),(1309,1044962122311065775),(1310,140204712566957),(1311,1148553159809441964),(1312,106115154485405),(1313,1860056473280430142),(1314,9445602264933595340945),(1315,140754199961769),(1319,11474446839726003904543),(1322,314474553190431072933779046432),(1323,9076653869361651949734),(1324,1148554809681100897),(1325,1265545583842869270),(1326,257522057164172478927826354196),(1327,15680200859556904206344),(1328,1148557009912430780),(1329,4624854909797813294788254985568404),(1330,7674633752568625479820),(1332,1720444885033402462),(1333,66498484090639526938181777),(1334,140754603188429),(1335,7674633752569565028492),(1336,9445881521099733590175),(1337,828761849185288349),(1342,7674638256168252850309),(1343,85770296369245),(1344,1148554809681158351),(1345,14020088513050138124341),(1346,981886983952621719),(1347,1153060609606852828),(1348,1139516820946346144),(1349,140203236270257),(1350,1540298698834763798),(1353,11806353092076257017881),(1355,2535588431865492539136796390588438),(1356,68915560935102388437680260),(1357,62870636653085369849487496),(1358,1044961022799421613),(1359,1153060608667033757),(1360,140204444541112),(1361,140754200355000),(1362,12986944724889504325663),(1363,129757876101284),(1364,1153058410315161784),(1365,140204444156073),(1366,1121526065091354820),(1367,52896666541324006669254792),(1368,9187519006128649724039),(1370,38387453493357689371549721),(1371,1121527164602982497),(1372,1153058409308528824),(1373,4612122917624860639254),(1374,12617964804669589348377),(1375,9224480049372071608498),(1376,12986944727638283100185),(1378,10330415389651731947542),(1379,10330613566177009647636),(1380,103670074941846170930438166),(1381,616568497025452864129841119367),(1382,1153061707239112879),(1383,115759333124481663594061846),(1384,12617996332616565071891),(1385,1153061709118496990),(1386,1153061707440578750),(1389,11363649245956354228265),(1391,1153061706232479903),(1392,1139548160517439645),(1396,19647332235249081641074710),(1398,1139538264443338916),(1399,9408970018003512787175),(1400,11363757332347545362452),(1402,1007737),(1403,58337607600936672474423449),(1404,77380071066462727657980064),(1405,11806208975238779346969),(1406,66498041337256560517398676),(1407,1035923583082487951),(1409,1153061706366836926),(1410,11437553318590417379350),(1413,11806353092076257116189),(1417,1139536614907412668),(1418,140204712960220),(1419,1139547611433074872),(1421,19647184611749197334495236),(1422,1139536614974202025),(1424,98967322140813),(1425,9408663734191356371094),(1426,1031424932129874068),(1427,96718677692073663508422681),(1428,74357498236005666696560806),(1429,9408654726441876037777),(1430,8301958157414907936913),(1432,83572547723273),(1433,574474001590633498625774551209),(1435,140203236565190),(1436,1148544911861424294),(1437,122113313990051685778923552),(1440,14942047361034562379782),(1442,1121496924677243037),(1443,711647912471830561),(1446,15237433991081979469849),(1447,9445872513898734149806),(1449,12618144970096973111318),(1450,71939794175233697900789892),(1451,309521886338924840860489351197),(1452,143617668984422448746939432964),(1453,2039904),(1454,824246153117843588),(1456,140204712976574),(1457,1842020078028251140),(1458,1148554810687815864),(1459,1261083213888143380),(1460,14093884498193632993367),(1461,1148554809747972277),(1462,631425590922509368908993396908),(1463,12986944727638752878617),(1464,140204444541154),(1469,702645111263600673),(1471,1819524072808636460),(1473,5172583969358076896419974768468118),(1474,440756830163169145189180882972),(1475,1148548761964495038),(1476,9408911458013143294111),(1477,114852565098911131977130029),(1478,14610114072242869878825),(1479,74357498236005667501957255),(1480,76775866172376166591283348),(1481,16980353230),(1482,9408695262138332397718),(1486,54709649410832983379918876),(1487,1819489987813892140),(1488,1044961022799356068),(1489,125909249401001),(1491,9408979010358152175775),(1493,140200551743647),(1495,5608458752490387791896),(1496,12483698857),(1499,105015642783903),(1501,140202699489439),(1502,6678405983748827086872),(1505,1040432131384615062),(1507,100615985488004),(1508,1391629878721429524),(1509,6382978816356022435886),(1512,1139540463332327612),(1513,633901772826603069157905178793),(1515,1139548160047980764),(1517,74356280539203979342659716),(1520,1153058409173934249),(1521,66499000473372251483439244),(1523,8621046651157975999391358970568708),(1526,53198602834803988945272968),(1528,77380587498735597725876384),(1530,9445881522749001294014),(1533,8412471985919958523928),(1534,1139537714687156393),(1537,9445872502352050094257),(1542,15638257784),(1544,1153051262549614759),(1547,1148557005885464733),(1548,8264843959344669401113),(1550,240188780588150954005828599833),(1554,9261310487124505911462),(1555,1022421581367271574),(1556,126459139006569),(1557,1153060608063275196),(1559,983136),(1561,287228385206301860954808418323),(1562,9445777927860393476271),(1563,1474681),(1567,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728200,get4 s2728200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x540f6c1790f89 0x12e41fe452987a2 0x23342db835d0896 0x9a410682730b22) (w 0x5bc0c087dd0f32 0x145429183d5002a 0x14a426480b711c6 0x15341e883e30aea)) (q (w 0x140420f40158c26 0x16441954015802a 0x141c22084a30b76 0x1382134c6890a12) (w 0xf4641e832b8d12 0x95c13a83810fb1 0x9212bc15d074a 0xc1413a82570502))) (q (q (w 0xa0c47d868902ba 0x7c41040258d12 0x2c944094257900a 0x362140c805055a) (w 0xc0429040d581aa 0x34c56240d98f8a 0x29c05086a2860b 0x1084253851a8703)) (q (w 0x142428381d70902 0x18d4221843687ab 0x1a64359805107aa 0x146006809f0d36) (w 0x2aa1eac6890ca9 0x34014805108b6 0x3f407c847d0902 0x19c4195834480a3)))) (q (q (q (w 0xf461e8880e868b 0x14c220fc5370fb9 0x19c427f443795ea 0x30a418687aa8887) (w 0x11f6309852d002a 0xf5425cc4d7083d 0x138600a8821107a 0x184a27fc4431026)) (q (w 0x10cc486451b9852 0x2e4c2ea8bd30b26 0x18a458e8b151376 0x5428d85218ce2) (w 0x10dc41e45298a5a 0x30dc294847d09fe 0x95c3d544379026 0xa8400a850104af))) (q (q (w 0xda447c4529986e 0x184426b846904d2 0x20641a883d50506 0x138440883f3103e) (w 0x5431b84430a52 0x10dc61b86130a9a 0xfce46d884e84d3 0x141c19184a30ca1)) (q (w 0x110e3868747075a 0x11a63d9830d07e5 0xf8a270c8db0f61 0x30dc00a846917fa) (w 0x14841f94469886e 0x1ae402843f3802a 0x1ad4028c8890d52 0xfcc42b84d706ea))))) (q (q (q (q (w 0xa8400a81eb0c6e 0x2d3422143f381a6 0x2d845698369099e 0x142221c6290ce2) (w 0x34c26b8375081e 0x236c5fe885280a3 0x18dc1f9844300a2 0x184c2a6801503d6)) (q (w 0x2ff440b43f38542 0x11a41f9881911b6 0x30dc00a843704d2 0x184c473880884d3) (w 0xf4413a84b887e7 0x20843d586890656 0x2a7a195c015100a 0x5d441087c50d12))) (q (q (w 0x13fc1f985750656 0x107a195c81304d2 0xd1413a883d0932 0x208400a84790d12) (w 0x95a13ac32b02fa 0x9d412bc5010542 0x944084275802a 0x95c0be82750fe2)) (q (w 0xcac134801503d6 0x1f8c1ea8826804b 0x28c0b48bfd11b6 0x54195802501ea) (w 0xc343d9402584d2 0x546148c3708fa 0x9a4012817f0c26 0x2ff406c84e084af)))) (q (q (q (w 0x5fc0bc8257186e 0x961348015004a 0x3661b0826d1869 0x146c16288e70501) (w 0x11e42498015004a 0x2212bc5010c16 0x2f0c24982f501c6 0x182c23c8c370dae)) (q (w 0x5401282570a02 0x184a012c833002b 0x34c582425791c6 0x9d6230896884d3) (w 0x14da140c0eb05c9 0x28444342f589ca 0x3441f08480861b 0xd1622d8ad08657))) (q (q (w 0x1a1c25e81b517ad 0x6d612b851b004a 0x132a12bc01507b2 0x1eac2478015802a) (w 0xa060f1828087a3 0x80a1eac21106c1 0x15145998709056a 0x3645d88591088e)) (q (w 0xf544b2855f06c2 0x150a06cc68706b6 0x16443288c2b0ba6 0x295a06cc36101b2) (w 0x80e0ee82e90c0a 0xd6c1ea896501b1 0x1cac1e880f50146 0x12f40da84790d0e)))))) (q (q (q (q (q (w 0x56309854d002a 0x155c2ba8c111849 0x2454343851517ae 0x540da82571626) (w 0x20e200ac025097a 0x5444d40258d5e 0x20dc19d88348147 0x6d600a883881b3)) (q (w 0x201441e8375018d 0x31e41b88350fe6 0x15ac2168a9f0f89 0x20cc41080d90f56) (w 0x9405187f3106e 0x19d206cc805002a 0xbcc2fd802b0b0e 0x20e441988211026))) (q (q (w 0x201406c8015004a 0x1d1c5a681ac804b 0x132439e85070526 0x2fd445383690946) (w 0x14058890b07f6 0xe942fa8629053e 0x28c0da883314da 0x186c2984005804a)) (q (w 0x20cc3d5883d018e 0x28c0128005106e 0x164028015114a 0x2c40978a2914c1) (w 0xae2fa8479053e 0x2c636d88eb04dd 0x97c35d87530765 0x31e2a882a301fa)))) (q (q (q (w 0x4c40e380b103e9 0x1f741cc80c7018a 0x1a843b3832506f2 0x18dc05080a70d46) (w 0x17cc2a881ab0a26 0x6bc3e284c902fe 0x132449288cf046a 0x5fc2a881af0f8a)) (q (w 0x3ac02f80088163 0x1c424e808301ce 0xde43ee83990306 0x249411a8273064a) (w 0x2843e286a10992 0x31e41e8833014a 0x97c35083251469 0x31c4788c3304b2))) (q (q (w 0x2c4023804d1662 0x17ec2f981ab08f2 0x1eac0bf80151072 0x2c6419883d09ae) (w 0x34402583e110dd 0x20f426b80b1018f 0x5441c83a50056 0x204c41987ab02fe)) (q (w 0x20d43f98837000a 0x20e434080250146 0x20e2002c805002a 0xae00a8025891a) (w 0x12443d24005800a 0x34c4c240a38ffa 0x36623883608163 0x34c2988ac91519))))) (q (q (q (q (w 0xdbc36440eb89ae 0x69c1bb84d303ae 0x1b74389874f11ee 0x1b0436188771122) (w 0x3f41ee86b90d7e 0x135c0ba855110de 0x276406c83a2825f 0xbbc1b78b3a81b3)) (q (w 0x22441bb853911ee 0x1d1c38a86c310ee 0x109427141318e9e 0x134c28481d70d3e) (w 0x4bc025804f0262 0xbb42fd80d9018a 0x20f426b80eb1026 0x144c0a180870006))) (q (q (w 0x5d43f988350aa2 0x12443d585350f8a 0x1441980151072 0x5441c8681106e) (w 0xbbc1d640058056 0x354564402b86ee 0x1a8419386e5038a 0xddc19a802b075a)) (q (w 0x142015c17909ae 0xa8405187ef02fe 0xa418a802a80a3 0x2c438686b901fa) (w 0x5e41ba840f01a6 0x1443e287ab1026 0x245c29a80150c6e 0x142ae849102fa)))) (q (q (q (w 0xa60da88330d02 0xa441980031079 0x6d4340849102fa 0x12440be4003800a) (w 0x6d400186810286 0x5441c848d000a 0x9ac18f81fe8007 0x64402f81b7016a)) (q (w 0x274a002c30100ba 0x168453040298186 0x196a015c91713ae 0x163c4f240519182) (w 0x28e340827a810f 0xfaa058c1c916b1 0xb842c784831332 0xc8206ac5430a8e))) (q (q (w 0x208a06cc5d30bb2 0x59c3ca412f802a 0x5943cb413182f6 0x23320a1c1310fb6) (w 0x190a0b2c5250452 0x9d20bac6410b7e 0x120c1f74191896e 0x3f400680f8834f)) (q (w 0x14542ac8540835b 0x183444e41af8bee 0x7fe1aa8382838b 0x10e59b80430e45) (w 0x1a7a0d2c33d0349 0x1a3c4e7422984ba 0x976521870c84af 0x2522135c33306f1))))))) (q (q (q (q (q (q (w 0x9be36c83cd0536 0xd8a139c09301e1 0xa2c127427582f6 0x9ee2b488f2849f) (w 0x26ea149c575154d 0x121214fc6290ce2 0x19a42ee859307da 0x2c9a151c5ff0cce)) (q (w 0x2f9c37b42b586d2 0x2a4a177c28b0de2 0xccc574431f9186 0x23a41e743278516) (w 0x1354364433b8792 0x11da1aac4a9094a 0x11fa1b0c4a311ae 0x32c4ad43798b8e))) (q (q (w 0x277401f89b48767 0xaf2173c29505ce 0x6041b140bb8176 0x8e41b5835486c7) (w 0xec41d6850b0a12 0x144c2a8842886ab 0x2840d58c3287a3 0x7e64bf81f887ab)) (q (w 0x2aa2043c3e5010d 0x25ac07e43d98d1e 0xf621f0c0d31236 0x148a1ecc5fb05e6) (w 0xfb62b183e58aee 0xfbe2f883330ef9 0x131c1f9c4b707f9 0x24c04b813287f7)))) (q (q (q (w 0x29419f82a4883f 0x47e24d811e8853 0x1bb4068804904c9 0x8e4373820b0d42) (w 0x4f2024c3b1075a 0x6ba18bc135062e 0x6be28a841911fa 0x2dba20cc4d714a9)) (q (w 0x254a216cb4d0e8e 0x270400d44378646 0x16444ab44438bea 0x219a1a9c99506a6) (w 0x135c0698447959e 0x9c44f18c0288b7 0x21e301808684e3 0x10e59b804307d5))) (q (q (w 0x1b22234c3750cb5 0x1a24138447790be 0x13dc2ff8a1c84e3 0x155c043447d8b26) (w 0x11fe25b8be2810f 0x12161a185770839 0x243224dc67114d9 0x18a43338b4f04a2)) (q (w 0xe1a25bc671093b 0x88c1c9438789ae 0x5e45ab42238626 0xfdc21889028627) (w 0x29cc13689611666 0x15a4244801b0bc6 0x22721c9c5f70606 0x7162f781c50a9e))))) (q (q (q (q (w 0x24221fbc00f07a5 0xb64352443188ce 0xb9216cc295057a 0x18140ef899b04a2) (w 0x10e407483ea84a3 0x1c3a2854305ca 0xa5423185e70636 0xb6221cc6050a2a)) (q (w 0xc7418c84390166 0x145430284630bce 0x2a7410942d9852a 0x77e16c851503be) (w 0xb8410982b71741 0xb6414a809304a2 0x946302851503be 0x6f4292822f0581))) (q (q (w 0xb640ef82511652 0x77e14a85150c0a 0x11841a183e507f9 0x104172831b0bce) (w 0x84c14a853f07d6 0x181428a8a3b153a 0x2174004422f8b1e 0x9440df800884a3)) (q (w 0x151c15bc1e304a3 0x181428a81df045e 0x145415b8542845f 0x8be117860503be) (w 0x77e28a81df04a1 0x94630283e7171d 0x155c28a822f03be 0x8be302828083bf)))) (q (q (q (w 0x2732140c1670f75 0x1ddc1d142b781c6 0x1f8216cc29512de 0x23a20b5c79b02d6) (w 0x101436443198536 0xec41d686430472 0x5c218dca211432 0x160434d4171814a)) (q (w 0x15640d7431d862a 0x65e0cb86e0835f 0x74e16581d30599 0x8fe433823f14d1) (w 0x69a08ac11502ad 0x14b40d741a78082 0x6360c684ee835f 0xaa13dc30704f5))) (q (q (w 0x17c40d2402b8cde 0x8de1458236834b 0x8b2165c18312b1 0x284619422d8d12) (w 0x90606982408747 0x10b21f2c40307d1 0x30415c43e789b2 0x35630280d48573)) (q (w 0x982147c8eb051d 0x89c09e42298452 0x8f2113cb21062e 0xd9211ec67b0c5e) (w 0x125431f4261841a 0x23041a043178c3e 0x15fc20e43419126 0x5fc06988a886cb)))))) (q (q (q (q (q (w 0x4a40bb879887d3 0x5540ac810900de 0x17c419f88968253 0xfae05c83a882ef) (w 0xbbc007800d14b9 0x73410f891b03ea 0x360d585130516 0x2992007c2f31269)) (q (w 0x2e8c109440388a6 0x1be220ec5e30536 0x5ec0fb40f781ee 0x29c11b442d809e) (w 0x1b7437f88eb04ee 0xb3411bc7030ec2 0xa5417488de8873 0x3560ee80d488cf))) (q (q (w 0x1ae4361874f070d 0x1a3c18489a2892b 0x19dc2c684428613 0x18bc27a86668973) (w 0x151401e8254897b 0xba0f0c55703c2 0xa54303402f8cfa 0x3e417880fe8997)) (q (w 0x8fe26b823e85e3 0x23c178871d07ed 0x22f2047c5810dd6 0xa4457443f789ae) (w 0x9fc03c43298652 0x2e2c215862480f3 0x21f443b889106ee 0x1d3c3a487470e2a)))) (q (q (q (w 0x2e2a215c61d0bde 0x17bc19b825f1142 0xddc460823e866f 0x1c4c3a58386847f) (w 0xdd458543878e1a 0x10e540804289a7 0x22da270c755085d 0x12b456044e380c2)) (q (w 0x140c202863a89cb 0x18c04444058952 0xf244e583cc89df 0x265c4a444ff8d1e) (w 0x140e141835104e2 0x1bd2010c8d10041 0xbf44cf451b8c3a 0xd444024521900a))) (q (q (w 0x14c600a883a8a53 0x147c28e8409011d 0x4e009845c811f 0x102628a85571539) (w 0xd444df847117e1 0x55c0968a6e88bb 0x2e22096c0710306 0x222c574451f8b1a)) (q (w 0x14de0bf8ac909ae 0x12b43e280c115f9 0x21a449381090946 0x126441d81690c3a) (w 0x1234244845d1066 0x32c4cf883d06d2 0x27a427f83830fba 0x204c3d582ff0d1e))))) (q (q (q (q (w 0x426248880504ae 0x1c5a027c04f04cd 0x2be453042578c3a 0x99e2c384cd131a) (w 0x99a21cc1cd0871 0x13a133c5f50d1e 0x7d410d837d0592 0x7cc10f8237001a)) (q (w 0xa2c0d585510022 0x14f41d9400d839a 0xa2c11b871e8023 0x1f743c1883c809f) (w 0x20ec13783890716 0x2a2455187c506ce 0x17ec00789ad148e 0x3e34782a105e6))) (q (q (w 0xe0c1c685790b3d 0x1ae432541f3876a 0x135c0fac0d30e36 0x86e522879903f6) (w 0x1a5c3ee87f30d1e 0x15c210fc00f1026 0x116431e81a5080a 0x1dec378874707ba)) (q (w 0x34c38d894d1296 0xa2c244883109ae 0x9be0e6861d0be2 0xc8c4d181f3043d) (w 0x20d43ee856304de 0x20dc0e6800d0d2e 0x3c409868f074a 0x195c3f981090be2)))) (q (q (q (w 0x87c1b48444801b 0x2adc2c28591132a 0xa2c30e89010f8a 0x7ea0f9c00f1026) (w 0x87e145891109ae 0xda434b821b0fb9 0x86e347861d043e 0x86c10fc3bb06a5)) (q (w 0x1f143f9863703e6 0x204c145861d1202 0x30343478aa3001e 0x116c41841f38c16) (w 0x7ea137c4890437 0x1e644ad86b9081e 0xda416383cb050e 0x1a3c28c821f04de))) (q (q (w 0x187448087c50c6e 0x87e3058c0d0516 0x9ba110c5a50441 0x265411083cb06d2) (w 0x20d455b85150b22 0x2a8c60681f3043e 0x187448087c5001a 0xa2c34782a10c16)) (q (w 0x1fcc084800f1026 0x6be2c681ae801b 0x19e4581862f07f9 0x16ec2088579070a) (w 0x17d434789df0b6a 0x2540fd41f38ac6 0x2940bb86f90d82 0x25614589950f8a)))))))) (q (q (q (q (q (q (q (w 0x5c60bb896b02e1 0x1f1419080110fb9 0x2cc44a185e302e2 0x9f44a482210f32) (w 0xa2c15083cb050e 0x4f2008c5950fe6 0x274030845107e6 0x5dc07c8b310f8a)) (q (w 0x16f447586c112fa 0x1bfc38281690196 0xe1438f87dd0af2 0x441b483b50722) (w 0x7cc2ca8593012a 0x158c0d78837039a 0xa2c34788350a92 0x20f43f9800f1026))) (q (q (w 0x265450a804e8023 0x2562c68595106e 0x296403584cf0289 0x20dc0b480cb0106) (w 0xe1402787dd00c2 0x13e14383690722 0x2dc456d82ef106d 0x19e41e585db0646)) (q (w 0xa2c023804d009e 0x13e3478287012a 0x20dc37b81cd14bd 0x27145b88adb0a9a) (w 0x19e41e585db0646 0x6ac28c828b0d1e 0x1f740b48a0880d7 0x254027806b0722)))) (q (q (q (w 0x1792027c68f050e 0x192c3ee883109f2 0x1f72035c83d0766 0xf2c511836912ee) (w 0xc8c05080a70162 0x2b6c13b81a5065a 0x1b2c36688eb0e02 0x1ac3cc8287009e)) (q (w 0x17d42f8828b0d1e 0x15ca027c1ab107a 0x1224507843303fa 0x2db40178a590b6a) (w 0x20dc606858d1516 0xcb4191809d005a 0x1d7456d8277034a 0x13c35d86b911d6))) (q (q (w 0xa2c280868f0c16 0x146441e85f10c6e 0x2964151402d8356 0x1f7427c83910252) (w 0x34c06586ab1062 0x5dc08186f9018a 0x1f14052833f095a 0x3441e8011005a)) (q (w 0x204c145868f0fe6 0x360848491001e 0x20f41b485f90435 0x15a455583cd0c32) (w 0x1a3c00683070506 0x36084800f1026 0x20c43e284d70ce5 0xf3c2fc832306ae))))) (q (q (q (q (w 0x1a3c18382830e32 0x42a008c267107a 0x9c42ba84b5098a 0x1a3c0018563045a) (w 0x20ec008802d83f6 0x4240078813001a 0x10a2006cb5b071e 0x204a007c7f30356)) (q (w 0xcfc5788011948e 0x7a2027c0a50d1e 0x8041e380350492 0xaa40d1832304f6) (w 0xac4409828b0556 0x1a3c027883b0756 0x2942b48283060e 0x20c42fc8618809f))) (q (q (w 0x15a437c86c1060a 0x44035c3070d1e 0x1a3c0ae85f3009e 0x2a1c2ba82248023) (w 0xa2c03581771076 0x159c40985d30baa 0x574008883517c2 0x4634783070ad2)) (q (w 0x1a3c58b85d30395 0x34c1bf8446809f 0x20c424c8813107a 0x20ec2448a471556) (w 0x61441987dd009e 0x15a400887c50332 0x2cc2008c68f060e 0x5dc07e87c5032a)))) (q (q (q (w 0x1bfc38288eb0d82 0xa2c06981cd059a 0x4643bc404f82ba 0x23ac3a98877065a) (w 0x1aec35c83dd04b6 0x3344ad887103f2 0x6543ee87991662 0x144c2f8815d030a)) (q (w 0x1b04047406b8356 0x3c37b86f90eae 0x6ac1ea806b0f8a 0x186441a854d0a26) (w 0x13c40985fb07b2 0x2a8c4198831106e 0x1a3c0ae848d0912 0x342f880110fe6))) (q (q (w 0x34c0fd404f8922 0xa2c0e68237059a 0x1434419406b906a 0x33a017c4b9005e) (w 0x1f140c287dd149e 0x33a047c28b0a36 0x1f143ee800f115e 0x23c4198199031e)) (q (w 0x1ac41b802f107a 0x443f988350356 0x5dc06580f6801f 0x1f143ee8b31014a) (w 0x5740cc818f033e 0x2f240bb402f8516 0x1ae065828b014a 0x28b2047c64b03f5)))))) (q (q (q (q (q (w 0x20f40d78837039a 0x23c35c8879019e 0x1ac3e281950f32 0x5c2035c28b02ba) (w 0x62c3e287991662 0x20cc03587dd030a 0xa2c30b800f005e 0xbcc1e183b71026)) (q (w 0x3400887f3009e 0x44016400f8922 0x1eac007883b001a 0x171c493400f8922) (w 0x2842008c4d71152 0x4425180210ad2 0xd4428183c706d2 0x1f72010c2ff0d1e))) (q (q (w 0x1fca016c18505ea 0x1dbc32583230c22 0xda41bf86c31232 0x22a4493874f0b82) (w 0xb43e284ad1302 0x34c010883b0c3a 0x135c17f868f02ba 0x10da010c48d1066)) (q (w 0x17bc493891906d2 0xc41d861d095a 0xf6452387c5106a 0x204c2fd82951482) (w 0x123441984d70042 0xbfc3478aa302ba 0x73412040218f56 0x3c40598a98805b)))) (q (q (q (w 0xa544ee82e712ce 0x15b4200842e805f 0x141439a83f10d3e 0x12b403d809f063a) (w 0x17bc0ae87c50342 0x13e41987dd09b2 0x13c32581950f31 0xf7435c87470ea2)) (q (w 0x7340868841005a 0x1f7426c802f1026 0x153441d8aa3106e 0x152441a87f316d6) (w 0x28c4555848d1066 0x5743d5883d0bea 0x1244006802108f2 0x3c40282ff0d1e))) (q (q (w 0x204c0e381f4805b 0x5240a58a1304aa 0x1e1451f8595099e 0xe443b783c7069a) (w 0x1234419802d027e 0x2dac55585a90fe6 0x1a3c010883d0bea 0x3c40287ab05fe)) (q (w 0x360fd8491001a 0xb6a007c28b0871 0x20ea010c0350066 0x3c45c8402d8bd2) (w 0xfaa017c5d708c6 0x5441f404f8376 0x1cec03682a680d7 0x2da43c7878b0d5a))))) (q (q (q (q (w 0xc94118406d8be2 0x107406a407b86ee 0x14542ac8a3b05ee 0x78c2578ab0811f) (w 0xa741f78a2506d2 0x68c0ef88050512 0x2c62fb8aca812b 0x1264189846f1255)) (q (w 0x3a404980e7012e 0xda40288b268197 0x2c400480cb05be 0x20f430e826b012a) (w 0x149434281650046 0x17dc2d186150a46 0x23c2f88b710b0a 0x5fc2ac85150036))) (q (q (w 0x24b2028c1df100a 0xff4239846b12aa 0x103430e826b0196 0x1a140b2883d144a) (w 0x2dc42fb85250b7a 0x88440285f10b1e 0x145400d81df011e 0x10c41fe40958ab2)) (q (w 0x2c41eb80088163 0x2542bc85770426 0x6c2c78a3b0bee 0x1f1a04ac5590a2a) (w 0x68c41e813b00da 0x15ac292868502ca 0x186c24f8947120e 0x11bc2358343157e)))) (q (q (q (w 0xb941ed836908e6 0x78c1288ab10082 0x2dc42c285f7012a 0x23c19985f10b1e) (w 0x5fc2ac85150036 0x25602881df100a 0x84c31984610bcd 0x2ab41f6857907fa)) (q (w 0x163c51d85f7012a 0x2562ac85150036 0x20c3e381830fbd 0xf4036826b0a36) (w 0x103422a8251137a 0x59451281a3107a 0xf6c29185250b7a 0xb4c10989630af2))) (q (q (w 0x254144829d0536 0x14042fb80511572 0x163c51d8b710b0a 0x6c04782210666) (w 0x77c40285590a2a 0x14942398226807b 0x15ac25181830a46 0xd8c541863f0f22)) (q (w 0xc4c38a887d0f42 0x135c3d1878f0f12 0x1ee430e826b16d2 0x17c41d284910f4a) (w 0xf41a788050666 0x156400d8585011e 0x77c41d851516e2 0xf632382788037))))))) (q (q (q (q (q (q (w 0x208440980a30035 0x274200dc81307b2 0x6c5ad405189ea 0x1d34241803c8037) (w 0x17dc16e82db0bc6 0xf62b081dd05ee 0x2aa047c3450639 0x6b407c85c70626)) (q (w 0xd143a786c31152 0x5fc283874710ee 0x2c61cd89da812b 0x4ca065c2d50885) (w 0xd1c09e40cf823e 0x3de215839681ab 0x204a081c5910725 0x5f441841098df6))) (q (q (w 0x157448b84891076 0x42e4098aa305f2 0x2d6c2ae839d0971 0x1e244ae41299026) (w 0xf7c350413f8e92 0xa9437386c9014e 0x129409f88eb065a 0x246419b823f1102)) (q (w 0x17c4199817f07aa 0x20140d584d70c3a 0x17f42e780f6828b 0x4fc475832d15b6) (w 0x51403683371102 0x2464252823f0356 0x17c430e833302fe 0x20d4036c4d7100a)))) (q (q (q (w 0xe3c00d852d1042 0x2a8c179810b03f6 0x15745ad8813122e 0x3dc08487f281ef) (w 0x4a43ee40f7907a 0x110437940f781ee 0x23bc065893b07b6 0x204c2ae858d0972)) (q (w 0x7ec06684d91546 0x2d6c1c780f702d2 0x9ac41040cb907a 0xbcc08580f70196) (w 0x157448b88051546 0x259a065c81316b6 0x29cc16c8a99135e 0x32a07bc2950182))) (q (q (w 0x1a0441d4109918a 0xad2094c0cb0217 0x2d6c24b803d0e1a 0x4a40fd81091026) (w 0xf403687f2807b 0x14b41508835071e 0x7ec0848b5b0036 0x6c4081403d8252)) (q (w 0x6c07b8b4514e6 0x32c347868116b6 0x17dc40982ed052a 0x17bc18987c50922) (w 0x11e4084801b106a 0x18740fd8b5b09ae 0x6e01e88050252 0xf659388c110cd))))) (q (q (q (q (w 0x32c33b801b1079 0x1b6577866c8037 0xa9c1d882170091 0x21e447586c10e1a) (w 0x2840bf86ff0e0a 0x1262f88333014e 0x1ba4541840b0c7d 0x135443e887706f2)) (q (w 0x21bc35d86b9042e 0xc407e83e10e6e 0x12416683bd004e 0x17c447f837106d6) (w 0xa2c0bf80d30666 0x12e2013c0a70142 0x158447f804986d2 0x6c41e882102fe))) (q (q (w 0x3de18f86e28197 0x17dc2cc84fb00d9 0x6c02480f680db 0x4f40a3813a8093) (w 0x296207bc4c700ca 0x2eac07b83fd09f6 0xf9207bc1910972 0x191455281190842)) (q (w 0x3dc3f483bf09b2 0x1b8c382873f0e96 0x32c1918049074e 0x9c3e8809d0ac2) (w 0x6c0f5883d1042 0xa8411980a50a5a 0x6441fe402781ea 0x226439287d107fe)))) (q (q (q (w 0x21b455e84d509a2 0x1b436a81d30062 0x14b43f48b9f0416 0x8cc0bf856103d6) (w 0x1aec47580f50542 0xa2c166868310ee 0x1b8c1b5837106d2 0x34c56386b910f2)) (q (w 0xccc57840318036 0x1c4c19780310093 0x2b1c35d86c111d6 0x20f400d80d3004e) (w 0x2a82013c82102fe 0xca2018c8050606 0x9c018406d86d6 0xc1c5504027907a))) (q (q (w 0x249a013c83d004e 0xc626e837f02c6 0x118455f82b30ca5 0x55a065c62b096a) (w 0x280207bc071073e 0x40e07b813300c2 0x42641083f71075 0x20c208cc90f08d1)) (q (w 0x6c244883b07ee 0x1c6441e8b5b071e 0x20142fb83031542 0xe05180028253) (w 0x1d4404a86390a39 0x12c0f881ef0e1a 0x17bc1a58b4d183a 0x20d42888369099e)))))) (q (q (q (q (q (w 0x2dc42c684b914b2 0x42441d883d0086 0x1fcc41880d30006 0x2d6c0bf801b0912) (w 0x2084094855d071e 0x8cc0fd4003801a 0xe3c07a80030542 0x187408c8b048087)) (q (w 0x28e0068820812b 0x2bc2021c0431075 0x28a084c0f912d6 0xe3c02181fb07ee) (w 0x87431e40438036 0x2d6a08cc5f1067a 0x2d6a021c83d0086 0x34550830b004e))) (q (q (w 0xa840fd80430cae 0xb141c780f50006 0xc0c40240038036 0x9e1ba83268037) (w 0x29f2021c1730f25 0xbfc402407980f2 0x4ee1b088048253 0x30fa09fc9fb1009)) (q (w 0xdec1e4414589f6 0xc5c18d4147879a 0x52e06088048293 0x49e2ba8343024d) (w 0x11da0abc5f10d4d 0xec42e7828d0472 0xaa419784a5164e 0x23ac0ab88770e26)))) (q (q (q (w 0xccc35d86b90d82 0x20120b1c17f0be2 0x12a40ab416592ea 0x20120b4c6bb02c6) (w 0x58c07f41718532 0x129448c416382fe 0x19dc56f41778c3e 0x30606080d482fb)) (q (w 0x201206ac39d0979 0xd64402418585fa 0x63e0d888048317 0x20120cac2bb1009) (w 0xb8c4024199857e 0x68615e8804833f 0x20120d1c2ed1009 0xb0440241a5869a))) (q (q (w 0x6c61618804835f 0x20120ddc8951009 0x2bc40240bd817a 0x2b60568804815f) (w 0x2012059c0b31009 0x30c40240b98172 0x71e17d88048187 0x20120e5c3011009)) (q (w 0xba440241b7836e 0x78e175880483a7 0x20120f4c2951009 0x6e440241ef852e) (w 0x6f60de88048373 0xc2a0dfc1bf1009 0xa840e041f18542 0x7ce1ae88048383))))) (q (q (q (q (w 0x20120fac9731009 0x244c40241f9868e 0x80648b880483fb 0x201210bc8b11009) (w 0x2454402421b92de 0x87e4948804843b 0x2012110c9971009 0x1cc44024225947a)) (q (w 0x8b65398804844f 0x2012118ca311009 0x298c402423393c2 0x5e00b8804846f) (w 0x201211cc91d1009 0x2cac402423f968a 0x9261ad88048483 0x201200fc01f1009))) (q (q (w 0x1b5c40242518a6a 0x96e326880484ab 0x2012133c8631009 0x1a4402426b91da) (w 0x9be5c8880480d3 0x2012138cba71009 0x2f0c4024277977a 0x9ee304880484f3)) (q (w 0x201213eca011009 0x2e7440242838b56 0xa364648804850f 0x201205ac0b51009) (w 0x80c4024295861e 0xa5e15c88048407 0x2012002c0051009 0xea4402402b8056)))) (q (q (q (w 0x2ee05d88048533 0x201214ec8d51009 0x2a7440242a185b2 0xa601488048547) (w 0x20120efc1df1009 0xfac40242a58996 0xaa62338804854f 0x2012155c45d1009)) (q (w 0xbc402404f809e 0xac62048804805f 0x2012065c0cb1009 0x30440241038206) (w 0x7e44c3827c8183 0xad614182028567 0x40e08180f703f1 0x1c4443b86bd011d))) (q (q (w 0xcd45bf408f8e1a 0x1c94394808f1616 0x12ac25384d702f2 0x1a6c5068886811f) (w 0xdbc5bf86e50b02 0x2c2c19a8377062a 0x5e40478387092a 0x27c443408f89ae)) (q (w 0x17042e38312813f 0x1560c380548573 0x61e33183b90cd9 0x4f20cdc19b0a41) (w 0xcc457440cf819e 0x7fc4d142bb8516 0x16d20a3c689028e 0x55a0ffc98d0446))))))))) (q (q (q (q (q (q (q (q (w 0x422111c33f095a 0x23bc332410981a6 0xbc42c08380857b 0xae0d1802a857f) (w 0x6ba160c67b15a9 0x17c51942c3837a 0x131c53542c78482 0x17c05e813c8593)) (q (w 0x108c1998148827b 0x1f403f83b08293 0x24219843a80fb 0x56408b811309fa) (w 0x1a8403d411782a6 0x1340af4153855e 0x73c0a9404d814e 0x57e38a86c30dbe))) (q (q (w 0x6820e7c2090fe5 0x6e43f942098bc6 0xabe24588308373 0xaaa027c1a5009d) (w 0x6fc15341a58d12 0xa9e3b182d0837f 0x257c1208a9b04f9 0x6140c481468557)) (q (w 0x152c2d38546828f 0x71401b803510aa 0x36c0048851020e 0x252457b804f037a) (w 0xa7414a81ef0676 0xa3414c818901ea 0x51c42c81850412 0xdc39589b0806f)))) (q (q (q (w 0x61457b818f037a 0x281c00a883b0532 0x252206dc299055e 0x6f40d08af703de) (w 0x7c14c818501b6 0x2bdc110894881b7 0x61406d804f037e 0x68201bc037003e)) (q (w 0x27241e3404f8bbe 0x27fa06dc3850426 0x163442a81cd054e 0x10cc22a41478b0a) (w 0x51c0c385b907f2 0x63c1b488510fe6 0x36c1e381bd0456 0x66c33e894901ae))) (q (q (w 0xdc3f3881b0a42 0x13c14682af08f2 0xa2414c8069030a 0x3414a81e903de) (w 0xa34118802c80d3 0xda034c069030a 0x35c22340378612 0x11e424c88130fba)) (q (w 0x1f8417a881481b7 0xf141b480db028f 0x20f411381ef1292 0x69441d8037052a) (w 0xde0348185055e 0x29fc03340db8202 0x12b401840678e56 0x187440d87e70f9e))))) (q (q (q (q (w 0x7844dc89b08063 0x40630e892706d2 0x12b43e082f50f75 0x2410982530202) (w 0xc403381bf037a 0x7c3f981470932 0x57423c883d01b6 0x1a401b81890326)) (q (w 0x25240b881e9055e 0x4200fc29903de 0x206c42487e701ae 0xf1c2518369002a) (w 0x20ec344883d0ca2 0x7bc0f48949003e 0x6240ae8185009e 0x2ec1578069006e))) (q (q (w 0x3401b8105030a 0xcec0f782948023 0xa64008819d0d26 0x14a40164011830a) (w 0x46156889b0022 0x14ca00fc2050fe5 0xc60ac815500de 0x7a416e81d503f1)) (q (w 0x15c041403783a6 0x374125800900be 0xdc4d282dd01c6 0x62c0fc88ef043e) (w 0x2ec0f1860103d2 0x85c3ca81e303d2 0xde32b82c5050e 0x9f402f8019155d)))) (q (q (q (w 0x39c0fe821b0012 0x8cc0b282dd04ee 0xe7430081e90346 0x90c228808880af) (w 0x18c26380c100e2 0x19e028814507fa 0xe7430081e905ca 0x13ec1fd814e80d3)) (q (w 0x1a407684928107 0x242c3c88b7b00ae 0x5e40b78181006e 0x13ba01bc15d0a02) (w 0x114c0454057889e 0x91c24f869480d3 0x4d44418771041a 0x1c040844f0182))) (q (q (w 0x65a003c14b097e 0x1c04280630ee2 0x33a003c4bf00d2 0x83c0c58061083e) (w 0x1eec002800880d3 0x1eac01b88ac800b 0x99c0388afe806f 0x2e14278839d02b2)) (q (w 0x7a416280430f76 0x59c300865702ba 0xff2040c03702e6 0x2e1c27384ed00ae) (w 0x26dc1cd824b049a 0x1304060405783ce 0x57427384ed07fa 0x4c447780610736)))))) (q (q (q (q (q (w 0x21425f8196810b 0x4c40ae8057172a 0xdc0f480811706 0x18425f80c080af) (w 0x1a044c8ef0736 0x22417280350076 0x7a45c1813100ae 0x20401b860102ba)) (q (w 0x67c05780088077 0xb8410f828303b6 0x20401d81d304ce 0x2c8a01dc60103d2) (w 0x1e6c3f0839d00ce 0x5740f4803b0f92 0x5cc0b3817f02f6 0x12f41fe403b806e))) (q (q (w 0x13c433d82c100aa 0x5fc4198601073a 0x69c21f4055806e 0x13b422480750b3a) (w 0x4dc25083fd03f2 0x9cc04b8099165a 0x1a02bc9670012 0x12fc02b80390066)) (q (w 0x20cc02a8131090e 0xdc07a817f0076 0x19ec4f6400782ba 0x91201cc4f10c02) (w 0x12ec25883fd023a 0x267407b4055841e 0x15401c40578422 0x11ec1ce84f100ae)))) (q (q (q (w 0x1c02187bb01ce 0x59c0b9803b1066 0x1e0ae803702fe 0x1c01bc4f10a3d) (w 0x2a1410782bc8073 0x7e44f78133009e 0x78c05b80b1016a 0xee0ef860103d2)) (q (w 0x1304032844d06c9 0x62c54287710826 0x176c47783950cc6 0xfc020854b1386) (w 0x8f433d803b01e2 0x1c300815d0b1a 0x5c154403b8072 0x7a459c855f17b6))) (q (q (w 0xec0ee81d30c02 0x21ac0d84017800e 0xb5c1cd88ef03f2 0x50c5d787a28077) (w 0x139c27683fd165a 0x8dc0fc859b170e 0x37404b82b50076 0xe940f480170126)) (q (w 0xe400381df02ba 0x5cc0b087a2802f 0xec14087a08077 0xe400b848f007f) (w 0x1664318866c802f 0x4f409984b3023e 0x166c5c3404180be 0x130a020c04103f2))))) (q (q (q (q (w 0x59c021c7b50bd2 0x140400380030cae 0xe400b80e50076 0x1a447780408077) (w 0x1e8c0048131017a 0x3a4077803f0076 0xe400b80e509d6 0x5e003860102ba)) (q (w 0x242c3f081670f5d 0x1e422883fc8073 0x40c318814d058e 0x2f40c880831456) (w 0x5fc3cd8bc700be 0xe41ce815d02f6 0x184a01dc007002e 0x80c01d87b517f6))) (q (q (w 0x77c0018039073a 0x8b201dc017000e 0x7a401d81e30162 0x5bc3dd403b800e) (w 0x5843e4404182f2 0x3d410b80410f6e 0xec00b8657058a 0x2dec60c87ae8083)) (q (w 0x5c01d8041009f 0xfc01b804e802f 0x289c0fc403b800e 0x12fc2878297010a) (w 0x7a4098867b08a6 0xdc13c81df0c02 0x10c0ae8007002e 0x1c00186570a02)))) (q (q (q (w 0xff201bc03b0242 0x1e440a282b3098e 0x4843d782770302 0xfe01c815d00a2) (w 0x6ec00480bd0591 0x1e6c0a2806107fa 0x7e401f817b02fe 0x8bc4bd805104fa)) (q (w 0xec01b8039073a 0x1c00b815d03d2 0x78c30082a0806f 0x5e1d28017006e) (w 0x5c05c80ad0011 0x1c01b81e3056e 0x86c5db400783d2 0x212200bc1e90042))) (q (q (w 0x86247816f0922 0x38401084910fcd 0xde5a3816a8043 0x95403587f700ed) (w 0x8412d80e502de 0x123c07180dd0012 0x142aa860c8077 0x1f843f181790bd6)) (q (w 0x96c01b80210076 0x38407180dd0012 0x17ec1374005891e 0xde0bc88c68043) (w 0x26c201dc1ed1159 0x6043cc805d11c6 0x574135883b020e 0xec0f4822d04f6))))))) (q (q (q (q (q (q (w 0x22b401b81e3000a 0xe640388116807f 0xfc3f3879d002e 0x123c0f4848b045a) (w 0x840ae81070302 0x78c00288ad006e 0x20ca002c03b000e 0x16247800502de)) (q (w 0x1f740b380078f56 0x8601a853a802f 0xd63c8817f0f35 0xde0bd81810f5d) (w 0x1f1201dc17b0f31 0x1600287ab02e6 0xc4165818b0279 0x4f40108008807f))) (q (q (w 0x13a40318a6f03f2 0xb940c684b3007e 0x4e2010c45303d2 0x138c51981510966) (w 0x2edc0fc806104fe 0x84a01fc4530732 0x138c06c806314de 0xc4037802109d2)) (q (w 0x114c09e8009178e 0x18c2744021807e 0x7e409680710806 0x45403c403188a6) (w 0x13a40c68073178e 0x10622984c10966 0x8408980af026d 0x1401f80310082)))) (q (q (q (w 0xec003400582ba 0x1c0bf8833000a 0x180406a4005802e 0x5e01b8034800f) (w 0x20a010c3750a6d 0x19c40ff4031817e 0xbe22f802e806b 0x1fca01bc5690fe5)) (q (w 0x15943f9403b8366 0x1062af87f2807f 0x1fca021c2f70fe5 0xa143f94051838e) (w 0x15e13687f280ab 0x1fca02dc05b0fe5 0x14c3f9405980b2 0x1760db87f280a7))) (q (q (w 0x1fca030c1d30fe5 0x7643f9406583aa 0x1a60ee87f280cf 0x1fca035c1db0fe5) (w 0x6c3f9406f8396 0x1c610387f28037 0x70a03ac1eb03cd 0x7ac0e0407783d6)) (q (w 0x2060f581f080f3 0x149a041c33302d1 0x2d92042c03f0372 0x16040a940898bea) (w 0x22049c70f0d76 0xb6c496809780d6 0x26602185fb184e 0x3a056c8650f55))))) (q (q (q (q (w 0xc64038400f81a6 0x84a057c2db05c2 0x6e411c40b180ca 0x2de01b8b16816b) (w 0xcaa044c0370111 0x11c432840b989ae 0x1440d881950bbe 0x19c06f40518a52)) (q (w 0x8c03c40678082 0xfc0dc852a8047 0x2bc01d809680f3 0x1ac07782a48077) (w 0x1cc1fe406b80c2 0x1884148831080e7 0x1bb4362820b021e 0x62c161409784ca))) (q (q (w 0x2ee0f78464815f 0x126c23e865f096d 0x2f62f4883b0bfe 0xb2060c9b90c25) (w 0x13dc27983fd0936 0x1cc045402d817a 0xff2039c183011a 0x234039808b8896)) (q (w 0xb441e407380aa 0x15d45e88aec817b 0x33e2a68c291076 0xb6c10a829b0161) (w 0x60c03940b185be 0x35652d8ac680e7 0x2dfa06bc4891071 0x24c2058c3690162)))) (q (q (q (w 0x79420b40d9976e 0x148a06dc8350356 0x2a1c2ed8aed0046 0x8e34085630aea) (w 0x2206ec25d0759 0x524285405380a6 0x21f4389874f0a0e 0x17c435d86c10d86)) (q (w 0x38604180f881bf 0x2a60bf83310151 0x229a070c17f01c1 0x37c07f40e3982e) (w 0x37e0bf80a5095a 0x21f40508119012d 0x1bfc127823b11d6 0x9a41ba80f3012a))) (q (q (w 0xccc2f8828b01a6 0xdbc58d40958c3a 0x1f4203869e812f 0x1d2c387812b09ca) (w 0x37c0ad81570d56 0xcc426884d5095a 0x1c5403e40df814a 0x75c375841680fb)) (q (w 0x1d043a7875b0172 0x2840d5855102be 0x1dd44ad40b982fe 0xe6421a40e584ea) (w 0x3a633888e481cf 0x241a071c4c901c5 0x1c943648b9f0c42 0x1360d4804c81db)))))) (q (q (q (q (q (w 0x24dc45980d1012d 0xafc1e883f4812f 0x3be35d87490ebe 0x9c26f817b0129) (w 0x34c1998341117a 0x17c23f8072812b 0x35c418405f80b2 0xd0c0b683ec81e3)) (q (w 0x1c1ce817d07fa 0x28c41c40f38cee 0x39c01d80d881ef 0x14a01dc055039e) (w 0x20ca01dc03b00b2 0x1c1c39f878f0ba2 0x3c407b82690e0a 0xc8c26488a680a7))) (q (q (w 0x23845dd80e880ab 0x1543e2405986d2 0x5fc02c82bb11fe 0x17d441d88330936) (w 0x34c41c80f7107a 0x1ca02ac05301e2 0x5c360819116ce 0x42437c804f0072)) (q (w 0xccc06980f50092 0x13545e589208093 0x1f420a4059899e 0x21bc37981d10e82) (w 0x106c02c894d0902 0x5f40c883fd07fe 0x2aec1b4837111c2 0x1f140bf832700da)))) (q (q (q (w 0x2940508833106e 0x20f42fa8049014e 0x3c406988390006 0x14c02a80f70666) (w 0x12742c9865e8093 0x11624d85f5008a 0x9601280491025 0x942fd80430c31)) (q (w 0x9a012c839006e 0x1a0441d881301a6 0x3dc41c80f1004a 0x5cc04a8814804f) (w 0x3dc41d802702fe 0x3c4012868d0d02 0x9433b883d1072 0x42c01240279072))) (q (q (w 0x2c04c40499072 0x2c416f86a10bbe 0x156001883680a7 0x1e341d884db0451) (w 0x12043a0873f0e2a 0x29c050841b0de6 0x12a40bb861d01c2 0xdbc19985f10832)) (q (w 0x14a039c4d7007a 0x1cc06280c901a2 0x9c02a80430bf6 0x135c01e83691072) (w 0x20cc07880f70092 0xf641c80250d1a 0xec5e380bf00bd 0x13c01c80170136))))) (q (q (q (q (w 0x3d406b803d02ba 0x1a3433b80f7006e 0x9c02185fb004a 0x9433b883d1072) (w 0x15441c40179072 0x9e0758812804b 0x2d6c07b802501e2 0xd0c1f640399072)) (q (w 0x152441a403b87fa 0x3c409403d907a 0x20401c80f1007a 0x3d400b8839001a) (w 0xe1c03d400f804a 0x8a01cc3f50d42 0x1a0426489f706be 0x25a011c5751072))) (q (q (w 0x2a404f808f009a 0x10e26b817f0662 0x5c41a80230f89 0x12a45b180388047) (w 0x5dc02680c901a2 0x17c419980730832 0x24a01cc4d702fe 0x2e426483a30e16)) (q (w 0x1f142f981ab0aa2 0x9441c86810046 0x3dc02184d702fe 0xe441d80f1002e) (w 0x3dc0788025002e 0x12141fe4023985e 0x8e011883c804b 0x37c11187491301)))) (q (q (q (w 0x5da01cc17f014a 0x1354009404389a2 0x3bc1478727018e 0x27407988350aa2) (w 0x1f141fd83ff00aa 0xccc02180170072 0xff424d883b0be2 0x19dc003839d02fa)) (q (w 0x5fc41c800f0046 0x36a009c0f101ee 0x114403183d3004a 0x20c17889930e3a) (w 0x1f141fd801302c6 0x20ec199804d0072 0x5f41fe83ff0936 0x5c078839d000e))) (q (q (w 0x19dc07b817f00aa 0x1e41c800f0046 0x1b440a0836d0221 0x1bcc3a084270e2a) (w 0x106c1fa86c710e6 0x10c1c084a90002 0xccc0708a97009a 0x1f14071883b0be2)) (q (w 0x136405480c7061a 0x3d400387dd015a 0x3c40078055002e 0x20e401180f702fe) (w 0x48c5544001985e 0x239c000889c800f 0x3e097882c8003 0x20c2009c087024d)))))))) (q (q (q (q (q (q (w 0x2f44184017802a 0x9629784688047 0xe600081f315c1 0x226c24580171075) (w 0x84c00080ba8087 0x21c03380850686 0x430185150562 0x34c5648b528093)) (q (w 0x13e3448050809b 0x40678475035d 0x22fc2df802480a3 0x1c3443c88910c1e) (w 0x184c028832309a6 0x13c410402586ea 0x178c01c87c5004a 0x20cc03c88370bb6))) (q (q (w 0x15d401f804915da 0x5401181b9090e 0x2200ac0011076 0x1ac05a80290166) (w 0x204c00081e900c2 0x5641d8017002a 0xa4a011c0430f55 0x15d430180130196)) (q (w 0x5441d80c10002 0x4e41c883b002e 0x10f45c940158912 0xa7c58a8045006a) (w 0x19bc2fa85750ac6 0x20dc0138832802f 0x4a4013c821004b 0x1a042b180070402)))) (q (q (q (w 0x8c000848d0006 0x20ec00980151062 0x1c00b883c800f 0x1ed2003c0131076) (w 0x17a400340138bd2 0x5e2f182a2802b 0x2ba00ac0151071 0x52011c0010296)) (q (w 0x8a01ac8310912 0x400a8563002e 0x29c42ed803a802f 0x64400b827d0742) (w 0x5e00080150cee 0xf2011c38f0029 0x400a801b0a32 0x8c01a8003004a))) (q (q (w 0x2bea01cc015091a 0x1f144f382cf1186 0x9201dc0d3039a 0x540018023091a) (w 0x12c5a0403f806a 0x25f426c8a370122 0x23843ee88b501aa 0x10e0bf81cd01a6)) (q (w 0xffc02c82b907d1 0x12b40be84bd07fa 0xec3e2836906e2 0x2aec0368043002e) (w 0x1c31b8b5b02fe 0x20f433b85f501a6 0xd401c803f0046 0x204c00a8055002a))))) (q (q (q (q (w 0x5c0518014802f 0x1f7404d8b5c802f 0xa840d083230682 0xd600081e90296) (w 0xda445480c502c9 0x1f1406e84ad0572 0x187426b803513ce 0x1431b8519007a)) (q (w 0xf6424480231062 0x17ec0d181e90052 0x40038015002e 0x52002c0150146) (w 0x1a72002c00516b6 0x241c1d6870d0b92 0xaaa003c1790672 0x66200ac0010306))) (q (q (w 0x40d040178002 0xa6000814a8047 0x30a01ac0010165 0x40f440398002) (w 0xf600081f48077 0x86a01fc00103f9 0x410e40458002 0x12e00082248093)) (q (w 0x8b2027c0010155 0x411940518002 0x166000813e80a7 0x90202fc001047d) (w 0x412440618002 0x19e000825080c7 0x9c2035c00104dd 0x401540738002)))) (q (q (q (w 0x1e6000813a8057 0xa8203dc0010539 0x4017407d8002 0x20600081a2805f) (w 0x4200dc0010035 0x403740118002 0x6000805c80df 0x20d202ec26100e9)) (q (w 0x141f14075800a 0x16400440839072 0xe4004405980f6 0x400b4009806a) (w 0x1fc07e40358072 0x1c3435c8509075e 0x5fc1ba86b51112 0x1fe0fd808280f7))) (q (q (w 0x226a042c83b036a 0x4e04280130bd2 0x3e23c804d001d 0x75c07d84250ddd) (w 0x2224354850904ca 0x8403d82190476 0x25c455a837502fe 0x8606984d71056)) (q (w 0x4c01085e9001d 0x226c3da400f80fe 0x2142009c07f0a62 0x7a010c005038a) (w 0xb84396800100b6 0x215403486050082 0x206c037803b0042 0x3c00985e90f6a)))))) (q (q (q (q (q (w 0x3d422b807e8003 0x3e1c780018002 0x1fc1628003004d 0xf02007c001001e) (w 0x4e00d80370922 0x2dc41085fb0049 0x1fc001801b1076 0x4e000800f0026)) (q (w 0xbc03c856b16a9 0xda41cc803304ae 0x1944ea82dd00e2 0xc8c20c881300d6) (w 0xd4028802300ae 0x17bc01480f50cae 0x7e00284d700ea 0x46c00f803b1025))) (q (q (w 0x7e0bf80370036 0x1d42f783130f89 0x187426b801f0043 0x403f8821071e) (w 0x2e32000c00f0026 0x8d449b88b306de 0x135c1918049011e 0x11403b400f82fe)) (q (w 0x7e1c780828027 0x9603f82c50049 0x31c04f869b001d 0x5fc26b88370f8a) (w 0x11401180770016 0x20401d8003007e 0xc8c01e400b800a 0xda430d807701ba)))) (q (q (q (w 0x11c402985e700c6 0x2c01c800908da 0x19c409803b0bf6 0xc28b84d70d02) (w 0x9441d800502fe 0xc000807f003e 0x204a004c8210106 0x135c010400b87ee)) (q (w 0x2fb43cc400f8c3a 0xda416e82430496 0x259c00e801901ca 0xc8c03b80c501ba) (w 0x144011804500d6 0x204007802900be 0x5fc005803b0bf6 0x11e432b801f01ea))) (q (q (w 0x20c000807f09ae 0x208400280090c3a 0x1fc00884568003 0x20cc000800d0002) (w 0x1400980168003 0x2e24680828013 0x17402c40018002 0xec001805305ba)) (q (w 0x1ca001c5fb0102 0xe845c983fd09ea 0x3e24d86710096 0x1a0c1a4870d0249) (w 0x461b984d907ce 0x1ae404881ad009d 0x136400886830692 0x27c2008c17f01a6))))) (q (q (q (q (w 0x13640e8832b125e 0x100427040118022 0x17bc2b6887f02ea 0x1a7c2b7887e8027) (w 0x12b419c85ef01da 0x6000883c802f 0x66041801b0112 0x641b881c9000d)) (q (w 0x64131842c800f 0x33426c8a968037 0x182c01684928043 0x8e000801f01ea) (w 0x1db400780110fb9 0x22a007c0050032 0x60c0308015011a 0x1b242e283548023))) (q (q (w 0x1d4c43e87130e9e 0x1b0c12f8259074e 0x7dc4be86bb0d82 0x1db4069817f01fa) (w 0x4200ac0050032 0x4c00b40118322 0x1f144f384ad000e 0x10c00a80470022)) (q (w 0x20ec2f7806d1576 0x6c1ee8799001e 0x204c06981cd021a 0x1db40bf88350aa2) (w 0x154419801f0146 0x6400080231072 0xc44b34007800a 0x1f41cd8acd003a)))) (q (q (w 0x17c01480510012 0x20401d86770bea 0x843ee40098032 0x1f144f3839d095a) (w 0x20ec2f780090006 0x1db423c80070056 0x20e400680a302fe 0x3d441a88330046)) (q (w 0x1400c8001003e 0x16 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h81 h100 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have good : Claims4 f s2728200 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4034,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1037,(R u37 Z1906 37),(R u121 Z3038 121)⟩,⟨Z395,Z1225,(R (R Z2195 u44 44) u59 59),(R u120 Z3301 120)⟩,⟨(R u108 Z598 108),Z1434,Z2435,Z3575⟩,⟨Z797,Z1580,Z2797,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4067 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨Z462,Z1288,Z2325,Z3325⟩,⟨Z671,Z1496,Z2586,Z3647⟩,⟨Z825,Z1600,(R u120 Z2886 120),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1145 21),Z2011,(R Z3182 u64 64)⟩,⟨(R u106 Z504 106),(R Z1339 u122 122),Z2370,Z3437⟩,⟨Z746,Z1527,Z2641,Z3724⟩,⟨(R Z930 u81 81),Z1648,(R u57 Z2917 57),Z3945⟩⟩,⟨⟨Z287,Z1196,(R u121 (R u106 Z2096 106) 121),(R Z3237 u59 59)⟩,⟨Z544,Z1391,Z2395,Z3517⟩,⟨Z780,Z1547,Z2682,Z3789⟩,⟨Z981,Z1785,(R u121 Z2942 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4042,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1041,(R u37 Z1911 37),Z3050⟩,⟨Z403,Z1235,(R u108 (R u106 Z2252 106) 108),(R u120 Z3305 120)⟩,⟨Z618,Z1439,(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨Z809,Z1585,Z2824,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u121 Z3132 121)⟩,⟨Z476,(R Z1311 u28 28),Z2343,Z3333⟩,⟨Z694,Z1504,(R Z2592 u122 122),Z3665⟩,⟨Z897,(R Z1627 u28 28),(R u120 Z2892 120),Z3924⟩⟩,⟨⟨⟨Z146,Z4138,Z146,Z146⟩,(R u85 Z1166 85),Z2046,Z3199⟩,⟨Z516,(R (R Z1363 u28 28) u59 59),(R u106 Z2374 106),Z3456⟩,⟨Z757,Z1533,Z2645,Z3759⟩,⟨Z941,Z1655,(R u57 Z2925 57),Z3952⟩⟩,⟨⟨(R Z298 u69 69),Z1213,(R u108 (R u106 Z2144 106) 108),Z3261⟩,⟨Z554,Z1422,Z2412,Z3525⟩,⟨Z784,Z1553,(R u120 Z2691 120),Z3820⟩,⟨(R Z988 u81 81),(R (R Z1812 u97 97) u100 100),(R u57 Z2947 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R (R (R (R Z3076 u28 28) u44 44) u59 59) u188 188)⟩,⟨(R u1 Z411 1),(R u57 Z1248 57),(R u108 (R u106 Z2265 106) 108),Z3309⟩,⟨(R Z643 u5 5),Z1470,Z2488,Z3616⟩,⟨Z814,Z1589,(R u120 Z2839 120),Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4104 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨(R u106 Z492 106),Z1317,(R u106 Z2356 106),Z3351⟩,⟨Z714,Z1512,Z2613,Z3689⟩,⟨Z920,(R (R Z1632 u28 28) u64 64),(R u120 Z2902 120),Z3932⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4145,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R Z3207 u122 122)⟩,⟨Z521,(R Z1367 u59 59),Z2383,Z3467⟩,⟨Z764,Z1539,Z2651,Z3775⟩,⟨Z956,Z1712,(R (R u57 Z2929 57) u59 59),Z3959⟩⟩,⟨⟨Z334,(R u120 Z1217 120),(R u108 (R u106 Z2156 106) 108),(R u120 Z3292 120)⟩,⟨Z560,Z1426,Z2418,Z3563⟩,⟨Z788,Z1558,(R (R Z2776 u53 53) u56 56),Z3841⟩,⟨Z1008,(R u37 Z1875 37),(R u57 Z2953 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R Z3100 u122 122)⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),(R u101 Z2310 101),Z3319⟩,⟨Z657,(R u85 Z1482 85),Z2541,Z3635⟩,⟨Z819,Z1596,Z2849,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4111 u36 36) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),Z3178⟩,⟨Z499,Z1331,Z2365,Z3432⟩,⟨Z721,Z1516,Z2626,Z3718⟩,⟨Z924,Z1642,(R u120 Z2909 120),Z3939⟩⟩,⟨⟨⟨Z179,Z4165,Z179,Z179⟩,Z1187,(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64)⟩,⟨Z532,Z1375,Z2389,Z3508⟩,⟨Z775,Z1543,Z2675,Z3782⟩,⟨Z969,(R (R Z1761 u97 97) u100 100),(R u121 Z2938 121),Z3965⟩⟩,⟨⟨Z346,(R u120 Z1221 120),Z2170,Z3297⟩,⟨(R (R Z588 u28 28) u44 44),Z1430,Z2427,Z3569⟩,⟨Z793,Z1563,(R u120 Z2792 120),Z3868⟩,⟨(R Z1015 u28 28),(R u101 Z1891 101),(R u121 Z3028 121),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,(R u37 Z1907 37),(R u121 Z3039 121)⟩,⟨Z400,(R u120 Z1226 120),(R u108 Z2205 108),Z3302⟩,⟨(R u108 Z600 108),Z1435,(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨Z805,Z1582,(R Z2804 u117 117),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨Z470,Z1305,Z2329,Z3327⟩,⟨Z677,Z1500,(R Z2588 u122 122),Z3651⟩,⟨Z883,Z1603,(R u120 Z2887 120),Z3919⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2026,(R Z3184 u64 64)⟩,⟨(R u106 Z505 106),(R Z1340 u122 122),Z2371,Z3439⟩,⟨Z747,Z1529,Z2642,Z3746⟩,⟨(R Z932 u81 81),Z1649,(R u57 Z2918 57),Z3946⟩⟩,⟨⟨Z288,Z1199,(R u121 (R u106 Z2100 106) 121),Z3258⟩,⟨Z546,Z1392,Z2399,Z3519⟩,⟨Z781,Z1548,(R u120 Z2684 120),Z3792⟩,⟨Z982,(R (R Z1788 u33 33) u36 36),(R u121 Z2943 121),Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1913 37),Z3052⟩,⟨Z404,(R u57 Z1239 57),(R u108 (R u106 Z2253 106) 108),Z3306⟩,⟨Z619,Z1441,(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨Z811,Z1586,(R (R Z2829 u53 53) u56 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4076,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨(R Z484 u42 42),(R Z1312 u28 28),Z2344,Z3337⟩,⟨Z697,Z1506,(R Z2593 u122 122),Z3666⟩,⟨Z898,(R (R Z1628 u28 28) u64 64),(R u120 Z2896 120),(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨Z149,Z4139,Z149,Z149⟩,(R u85 Z1167 85),(R u120 Z2047 120),Z3204⟩,⟨Z518,(R (R Z1364 u28 28) u59 59),Z2375,Z3462⟩,⟨Z759,Z1536,Z2646,Z3762⟩,⟨Z944,Z1656,(R u57 Z2926 57),Z3953⟩⟩,⟨⟨Z300,Z1214,(R u108 (R u106 Z2145 106) 108),Z3262⟩,⟨Z555,Z1423,Z2414,Z3545⟩,⟨Z785,Z1554,Z2753,Z3823⟩,⟨Z989,(R (R Z1813 u97 97) u100 100),(R u57 Z2948 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4053 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1936 101),(R (R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64) u188 188)⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),(R u108 (R Z2274 u100 100) 108),(R u120 Z3310 120)⟩,⟨Z645,(R u85 Z1475 85),(R u57 Z2490 57),Z3618⟩,⟨Z815,Z1591,(R u120 Z2840 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4105 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨(R u106 Z495 106),Z1319,Z2359,Z3352⟩,⟨Z718,Z1513,(R Z2615 u59 59),Z3690⟩,⟨Z921,Z1635,(R u120 Z2906 120),Z3933⟩⟩,⟨⟨⟨Z173,Z4147,Z173,Z173⟩,(R u85 Z1171 85),(R u120 Z2057 120),(R Z3209 u122 122)⟩,⟨Z522,Z1369,Z2385,Z3488⟩,⟨Z771,Z1540,Z2656,Z3776⟩,⟨(R Z959 u17 17),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u121 Z2935 121),Z3960⟩⟩,⟨⟨Z335,(R u120 Z1218 120),(R u108 (R u106 Z2158 106) 108),Z3293⟩,⟨Z564,Z1427,Z2420,Z3564⟩,⟨Z789,Z1559,(R (R Z2777 u53 53) u56 56),Z3854⟩,⟨(R Z1011 u28 28),(R u37 Z1879 37),(R u57 Z2955 57),(R (R Z4022 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u101 Z1940 101),Z3105⟩,⟨Z455,(R u121 Z1274 121),(R u101 Z2311 101),Z3321⟩,⟨(R Z668 u69 69),(R u85 Z1488 85),Z2562,Z3639⟩,⟨Z820,Z1597,Z2850,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4112 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R Z3179 u64 64)⟩,⟨(R u106 Z501 106),(R Z1336 u122 122),(R u106 Z2366 106),Z3433⟩,⟨Z722,Z1517,Z2630,Z3719⟩,⟨Z926,Z1643,(R u120 Z2910 120),Z3940⟩⟩,⟨⟨⟨Z181,Z4166,Z181,Z181⟩,Z1188,(R u57 Z2080 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z539,Z1388,Z2390,Z3509⟩,⟨Z776,Z1544,Z2677,Z3783⟩,⟨Z970,Z1765,(R u121 Z2939 121),Z3966⟩⟩,⟨⟨Z353,Z1222,(R (R Z2191 u44 44) u59 59),(R u120 Z3298 120)⟩,⟨(R (R Z589 u28 28) u44 44),Z1431,Z2428,Z3570⟩,⟨Z794,Z1566,(R u120 Z2793 120),Z3873⟩,⟨Z1020,(R u101 Z1895 101),(R u121 Z3029 121),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4038 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,(R u37 Z1908 37),(R u121 Z3040 121)⟩,⟨Z401,(R u120 Z1227 120),Z2222,Z3303⟩,⟨(R u108 Z609 108),Z1437,(R Z2457 u44 44),Z3578⟩,⟨Z806,Z1583,Z2806,Z3880⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u57 Z3118 57)⟩,⟨Z471,(R Z1309 u28 28),Z2332,Z3328⟩,⟨Z684,Z1501,(R Z2589 u122 122),Z3661⟩,⟨Z894,Z1606,(R u120 Z2889 120),Z3922⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,(R u85 Z1157 85),(R (R Z2034 u36 36) u56 56),Z3187⟩,⟨Z512,Z1341,(R u106 Z2372 106),Z3443⟩,⟨Z749,Z1530,Z2643,Z3756⟩,⟨(R Z934 u81 81),Z1653,(R u57 Z2923 57),(R (R Z3949 u36 36) u100 100)⟩⟩,⟨⟨Z293,(R Z1205 u56 56),(R u121 Z2102 121),Z3259⟩,⟨Z548,Z1393,Z2401,Z3521⟩,⟨Z782,Z1550,(R u120 Z2686 120),Z3816⟩,⟨(R Z983 u81 81),Z1808,(R u121 Z2944 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R (R (R (R Z3073 u44 44) u59 59) u64 64) u188 188)⟩,⟨Z405,(R u57 Z1242 57),(R u108 (R u106 Z2261 106) 108),(R u120 Z3307 120)⟩,⟨Z621,(R u21 Z1449 21),(R u108 Z2479 108),Z3614⟩,⟨Z812,Z1587,(R u120 Z2837 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u37 Z1971 37),(R u121 Z3138 121)⟩,⟨Z488,(R Z1314 u28 28),Z2345,Z3339⟩,⟨Z705,Z1507,Z2594,Z3668⟩,⟨Z903,(R (R Z1629 u28 28) u64 64),(R u120 Z2897 120),Z3930⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,(R u85 Z1168 85),(R u120 Z2051 120),(R Z3205 u122 122)⟩,⟨Z519,(R (R Z1365 u28 28) u59 59),Z2379,Z3463⟩,⟨Z761,Z1537,Z2647,Z3763⟩,⟨Z945,Z1657,(R u57 Z2927 57),Z3954⟩⟩,⟨⟨(R Z323 u5 5),(R u120 Z1215 120),(R u108 (R u106 Z2147 106) 108),Z3263⟩,⟨Z557,Z1424,Z2416,Z3546⟩,⟨Z786,Z1556,Z2770,Z3825⟩,⟨Z996,(R (R Z1814 u97 97) u100 100),(R u57 Z2950 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1937 101),(R u108 Z3097 108)⟩,⟨(R u65 Z440 65),(R u121 Z1265 121),(R u37 Z2278 37),Z3317⟩,⟨Z647,(R u85 Z1478 85),(R u121 Z2516 121),Z3619⟩,⟨Z817,Z1592,(R u120 Z2841 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4106 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u101 Z1987 101),(R Z3155 u117 117)⟩,⟨Z497,Z1325,(R u106 Z2361 106),Z3384⟩,⟨Z719,Z1514,(R Z2616 u59 59),Z3691⟩,⟨Z922,Z1637,(R u120 Z2907 120),Z3937⟩⟩,⟨⟨⟨Z175,Z4151,Z175,Z175⟩,Z1180,(R Z2059 u100 100),(R Z3210 u122 122)⟩,⟨Z528,Z1372,Z2387,Z3500⟩,⟨Z773,Z1541,Z2662,Z3778⟩,⟨Z967,(R u106 Z1755 106),(R u121 Z2936 121),Z3963⟩⟩,⟨⟨Z336,Z1219,(R u106 Z2161 106),Z3294⟩,⟨Z565,Z1428,Z2424,Z3566⟩,⟨Z790,Z1560,(R u120 Z2790 120),Z3861⟩,⟨(R Z1013 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3026 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),Z1957,(R u57 Z3106 57)⟩,⟨Z459,(R u121 Z1277 121),(R u101 Z2317 101),Z3322⟩,⟨(R Z669 u69 69),(R u85 Z1490 85),Z2563,Z3641⟩,⟨Z822,Z1598,Z2852,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4113 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R Z3180 u64 64)⟩,⟨Z502,(R Z1337 u122 122),(R u106 Z2367 106),Z3434⟩,⟨Z723,Z1518,Z2636,Z3721⟩,⟨Z927,Z1646,(R u120 Z2911 120),Z3943⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,Z1190,(R u57 Z2083 57),(R (R Z3234 u59 59) u64 64)⟩,⟨Z541,Z1389,Z2392,Z3512⟩,⟨Z777,Z1545,(R u120 Z2678 120),Z3784⟩,⟨Z971,Z1782,(R u121 Z2940 121),(R (R Z3969 u36 36) u100 100)⟩⟩,⟨⟨Z371,(R u120 Z1223 120),(R (R Z2193 u44 44) u59 59),(R u120 Z3299 120)⟩,⟨(R (R Z590 u28 28) u44 44),Z1432,Z2429,Z3572⟩,⟨Z795,Z1571,(R u120 Z2794 120),Z3874⟩,⟨Z1031,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3036 121),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u37 Z1909 37),(R u121 Z3041 121)⟩,⟨Z402,(R u120 Z1228 120),(R u108 (R u106 Z2250 106) 108),(R u120 Z3304 120)⟩,⟨Z612,Z1438,(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨Z807,Z1584,Z2823,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1962 37),(R u57 Z3124 57)⟩,⟨Z473,(R Z1310 u28 28),Z2333,Z3331⟩,⟨Z690,Z1503,(R Z2591 u122 122),Z3663⟩,⟨Z896,Z1608,(R u120 Z2890 120),Z3923⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,(R u85 Z1159 85),(R u120 Z2045 120),Z3198⟩,⟨Z515,Z1358,(R u106 Z2373 106),Z3446⟩,⟨Z753,Z1532,Z2644,Z3758⟩,⟨Z936,Z1654,(R u57 Z2924 57),Z3951⟩⟩,⟨⟨(R Z297 u69 69),(R Z1206 u56 56),(R u121 Z2109 121),Z3260⟩,⟨Z550,Z1421,Z2411,Z3524⟩,⟨Z783,Z1551,Z2688,Z3817⟩,⟨(R Z985 u81 81),Z1811,(R (R u121 Z2945 121) u122 122),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R (R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64) u188 188)⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u108 (R u106 Z2262 106) 108),(R u120 Z3308 120)⟩,⟨(R Z640 u5 5),(R u21 Z1452 21),Z2485,Z3615⟩,⟨Z813,Z1588,(R u120 Z2838 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4078,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨Z491,Z1315,(R Z2354 u42 42),Z3341⟩,⟨Z709,Z1511,Z2601,Z3670⟩,⟨(R Z906 u17 17),(R (R Z1631 u28 28) u64 64),(R u120 Z2898 120),Z3931⟩⟩,⟨⟨⟨Z158,Z4141,Z158,Z158⟩,(R u85 Z1169 85),Z2052,(R Z3206 u122 122)⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),Z2382,Z3465⟩,⟨Z763,Z1538,Z2649,Z3764⟩,⟨Z946,Z1658,(R u57 Z2928 57),Z3958⟩⟩,⟨⟨Z331,Z1216,(R u108 (R u106 Z2154 106) 108),Z3291⟩,⟨Z558,Z1425,Z2417,Z3551⟩,⟨Z787,Z1557,Z2771,Z3830⟩,⟨Z1001,(R (R Z1815 u97 97) u100 100),(R u57 Z2951 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u108 Z3098 108)⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),(R u101 Z2304 101),Z3318⟩,⟨Z648,(R u85 Z1481 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3620⟩,⟨Z818,Z1595,(R u120 Z2842 120),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4107 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),Z3158⟩,⟨(R u106 Z498 106),Z1328,(R u106 Z2362 106),Z3417⟩,⟨Z720,Z1515,(R Z2618 u59 59),Z3716⟩,⟨Z923,Z1638,(R u120 Z2908 120),Z3938⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,Z1182,Z2064,Z3211⟩,⟨Z531,Z1373,Z2388,Z3505⟩,⟨Z774,Z1542,(R u120 Z2674 120),Z3780⟩,⟨Z968,(R u106 Z1758 106),(R u121 Z2937 121),Z3964⟩⟩,⟨⟨Z345,Z1220,(R (R u106 Z2168 106) u122 122),(R u120 Z3295 120)⟩,⟨(R Z586 u28 28),Z1429,Z2425,Z3568⟩,⟨Z792,Z1562,(R u120 Z2791 120),Z3866⟩,⟨(R Z1014 u28 28),(R u101 Z1889 101),(R u121 Z3027 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),Z1958,(R u57 Z3111 57)⟩,⟨Z460,(R Z1282 u81 81),(R u101 Z2322 101),Z3323⟩,⟨(R Z670 u69 69),(R u85 Z1493 85),Z2565,Z3645⟩,⟨Z823,Z1599,(R Z2858 u117 117),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z2009,(R Z3181 u64 64)⟩,⟨(R u106 Z503 106),(R Z1338 u122 122),(R u106 Z2368 106),Z3436⟩,⟨Z724,Z1519,Z2639,Z3722⟩,⟨Z929,Z1647,(R u57 Z2915 57),Z3944⟩⟩,⟨⟨Z284,Z1193,(R u121 (R u106 Z2093 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨Z543,Z1390,Z2394,Z3515⟩,⟨Z778,Z1546,(R u120 Z2680 120),Z3786⟩,⟨Z980,Z1783,(R u121 Z2941 121),Z3971⟩⟩,⟨⟨Z372,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),Z3300⟩,⟨(R (R Z591 u28 28) u44 44),Z1433,Z2430,Z3574⟩,⟨Z796,Z1572,(R u120 Z2795 120),Z3875⟩,⟨Z1036,Z1905,(R u121 Z3037 121),Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
