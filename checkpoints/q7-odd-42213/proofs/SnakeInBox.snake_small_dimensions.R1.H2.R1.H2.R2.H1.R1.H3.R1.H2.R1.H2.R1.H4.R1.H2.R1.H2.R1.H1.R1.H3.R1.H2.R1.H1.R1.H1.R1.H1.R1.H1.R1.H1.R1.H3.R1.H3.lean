import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s790526 : Store4 := (node (node (node (node (node (lf 155653) (lf 5436465225) (lf 3473751) (lf 155653)) (node (lf 720660063086346376) (lf 13208337187768711561254) (lf 109961632350236) (lf 720660063086346376)) (node (lf 4228259887) (lf 16577781943) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705591) (lf 3227941) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 40134925950983) (lf 136903761928345) (lf 3359079) (lf 40134925950983)) (node (lf 2214846489) (lf 66528037642281) (lf 1490998) (lf 2214846489)) (node (lf 132504104607889) (lf 16779018428) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115489988768) (lf 3309867) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1220629) (lf 1826911) (lf 3375481) (lf 1220629)) (node (lf 10773348927599370608644) (lf 1639371844329504812) (lf 100067638165556) (lf 10773348927599370608644)) (node (lf 1482900) (lf 925761) (lf 1482900) (lf 1482900)) (node (lf 12027736546106405347334) (lf 3244349) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 3691192343) (lf 1876069) (lf 92369177608216) (lf 3691192343)) (node (lf 10920940888539839889416) (lf 132507192107241) (lf 126456722931776) (lf 10920940888539839889416)) (node (lf 4228341787) (lf 3211535) (lf 4228341787) (lf 4228341787)) (node (lf 5436448837) (lf 3408201) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 2483101701) (lf 132505178546321) (lf 3318163) (lf 2483101701)) (node (lf 10404368998033204142098) (lf 1108016365787996358) (lf 1294366) (lf 10404368998033204142098)) (node (lf 3154436111) (lf 16712122600) (lf 3154436111) (lf 3154436111)) (node (lf 106115691372703) (lf 3211559) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 79791760533807327459983364) (lf 6376104027) (lf 3178861) (lf 79791760533807327459983364)) (node (lf 2214830097) (lf 132506789404873) (lf 1884262) (lf 2214830097)) (node (lf 3959873587) (lf 14093884496544365527102) (lf 3959873587) (lf 3959873587)) (node (lf 4899512325) (lf 3375413) (lf 4899512325) (lf 4899512325))) (node (node (lf 1677893637) (lf 778271) (lf 3539321) (lf 1677893637)) (node (lf 56628540153895) (lf 1957999) (lf 126455917625396) (lf 56628540153895)) (node (lf 34638307581975) (lf 3227907) (lf 34638307581975) (lf 34638307581975)) (node (lf 12101532530700077023300) (lf 3211583) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 84022336846697872777953286) (lf 13134568226422340206628) (lf 109961363914776) (lf 84022336846697872777953286)) (node (lf 15570641032) (lf 1085497268139327664) (lf 126457259802696) (lf 15570641032)) (node (lf 94905178124558541550665754) (lf 3211543) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5167947789) (lf 3195211) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 4630814725) (lf 186923151294484) (lf 3195235) (lf 4630814725)) (node (lf 85837127663781805736280076) (lf 57731273498697) (lf 105563719991326) (lf 85837127663781805736280076)) (node (lf 1450033) (lf 2056315) (lf 1450033) (lf 1450033)) (node (lf 1581121) (lf 3408169) (lf 1581121) (lf 1581121))) (node (node (lf 13825605775) (lf 1810525) (lf 3342703) (lf 13825605775)) (node (lf 106113677910169) (lf 132506789388489) (lf 98967321215016) (lf 106113677910169)) (node (lf 29140480991253) (lf 1148555359906676926) (lf 29140480991253) (lf 29140480991253)) (node (lf 11953940561512800755716) (lf 3522869) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 83417800140907063963435012) (lf 778333) (lf 3342715) (lf 83417800140907063963435012)) (node (lf 10846928735012546469894) (lf 13503584177088541343790) (lf 105565330604086) (lf 10846928735012546469894)) (node (lf 1396149973036613654) (lf 3350935) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 119311039013061) (lf 3178821) (lf 119311039013061) (lf 119311039013061))) (node (node (lf 18143619768341) (lf 15839592677) (lf 136349643374616) (lf 18143619768341)) (node (lf 163831125229612) (lf 203417839222834) (lf 126459138850916) (lf 163831125229612)) (node (lf 11658630518499183001628) (lf 3522841) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 5436465223) (lf 3342673) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 4764917767) (lf 22952001606) (lf 3391845) (lf 4764917767)) (node (lf 1318945) (lf 57731273269289) (lf 131951999451166) (lf 1318945)) (node (lf 26941055115281) (lf 1702429936633724986) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115624304816) (lf 3162411) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 1543675923) (lf 761885) (lf 3391859) (lf 1543675923)) (node (lf 29139809902597) (lf 136905372803273) (lf 125355600674856) (lf 29139809902597)) (node (lf 11363464594523139899412) (lf 1040449) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6912811079) (lf 3506487) (lf 6912811079) (lf 6912811079))) (node (node (lf 30238247673875) (lf 761889) (lf 3408255) (lf 30238247673875)) (node (lf 22542605918217) (lf 1974385) (lf 131953610063926) (lf 22542605918217)) (node (lf 16510279830) (lf 3547567) (lf 16510279830) (lf 16510279830)) (node (lf 745551) (lf 3211591) (lf 745551) (lf 745551))) (node (node (lf 1261025489527685128) (lf 1892455) (lf 92369446043676) (lf 1261025489527685128)) (node (lf 4094009381) (lf 16712130791) (lf 139653412798566) (lf 4094009381)) (node (lf 12685058205) (lf 3522845) (lf 12685058205) (lf 12685058205)) (node (lf 5302181903) (lf 3490133) (lf 5302181903) (lf 5302181903))))) (node (node (node (node (lf 155655) (lf 5436448841) (lf 3490135) (lf 155655)) (node (lf 972865490711134356) (lf 13208364209916567142438) (lf 125354795368476) (lf 972865490711134356)) (node (lf 3288719375) (lf 2039929) (lf 3288719375) (lf 3288719375)) (node (lf 69823216672815) (lf 3309861) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 22541666164741) (lf 16644776136) (lf 3408231) (lf 22541666164741)) (node (lf 2214846481) (lf 136904835916005) (lf 1572928) (lf 2214846481)) (node (lf 3691421747) (lf 15839494332) (lf 3691421747) (lf 3691421747)) (node (lf 1613893) (lf 3326251) (lf 1613893) (lf 1613893))) (node (node (lf 1677893651) (lf 778331) (lf 3408249) (lf 1677893651)) (node (lf 30239724216359) (lf 1639370194458083372) (lf 105565196386356) (lf 30239724216359)) (node (lf 12617949332) (lf 3162371) (lf 12617949332) (lf 12617949332)) (node (lf 1646665) (lf 3277117) (lf 1646665) (lf 1646665))) (node (node (lf 3691175955) (lf 59930162520133) (lf 98966247473176) (lf 3691175955)) (node (lf 10920940892388331929608) (lf 132507192074417) (lf 131954281152576) (lf 10920940892388331929608)) (node (lf 8254906427) (lf 3522833) (lf 8254906427) (lf 8254906427)) (node (lf 6241787981) (lf 3457353) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 4630585349) (lf 1786067) (lf 3408225) (lf 4630585349)) (node (lf 10404369013426501156891) (lf 1908841) (lf 92369580261406) (lf 10404369013426501156891)) (node (lf 4228243471) (lf 16712122584) (lf 4228243471) (lf 4228243471)) (node (lf 140200686117047) (lf 3227943) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 79791760605864921497911300) (lf 8255152219) (lf 3244397) (lf 79791760605864921497911300)) (node (lf 2214797329) (lf 136904835915977) (lf 1966192) (lf 2214797329)) (node (lf 3691405331) (lf 1148555360443678942) (lf 3691405331) (lf 3691405331)) (node (lf 6778626117) (lf 3391797) (lf 6778626117) (lf 6778626117))) (node (node (lf 3556974613) (lf 8523604059) (lf 3187075) (lf 3556974613)) (node (lf 56627600613383) (lf 69826572574823) (lf 131953475846196) (lf 56627600613383)) (node (lf 1396149973036711974) (lf 3252619) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 12101532526851584983048) (lf 3326271) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 100615985504407) (lf 13134550210374361710628) (lf 125354526933016) (lf 100615985504407)) (node (lf 385069) (lf 1007715) (lf 131954818023496) (lf 385069)) (node (lf 1548349) (lf 3375385) (lf 1548349) (lf 1548349)) (node (lf 7315628109) (lf 3244363) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 1543577607) (lf 22817767444) (lf 3309923) (lf 1543577607)) (node (lf 52231030448159) (lf 57731273498665) (lf 109961766567966) (lf 52231030448159)) (node (lf 26941189333009) (lf 8523833435) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738356260897) (lf 3457321) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 1187857) (lf 761947) (lf 3457393) (lf 1187857)) (node (lf 106113677893785) (lf 132506789388457) (lf 100066832859176) (lf 106113677893785)) (node (lf 1387141674136125476) (lf 1148553160883421374) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 13691846853) (lf 3359031) (lf 13691846853) (lf 13691846853))) (node (node (lf 99516339658901) (lf 6376103969) (lf 3416479) (lf 99516339658901)) (node (lf 10847144912193109417990) (lf 13503584176538181550126) (lf 109963377180726) (lf 10847144912193109417990)) (node (lf 12752183446) (lf 3416479) (lf 12752183446) (lf 12752183446)) (node (lf 8560262142083443769540) (lf 3227973) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 13745439023113) (lf 15571132612) (lf 139648178307096) (lf 13745439023113)) (node (lf 3288703013) (lf 2056439) (lf 131956697071716) (lf 3288703013)) (node (lf 106115557138589) (lf 3162395) (lf 106115557138589) (lf 106115557138589)) (node (lf 6376005711) (lf 3375445) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 4765048839) (lf 188022797156374) (lf 3457381) (lf 4765048839)) (node (lf 18144022470673) (lf 62129454227529) (lf 139648580960286) (lf 18144022470673)) (node (lf 62125695672361) (lf 2089211) (lf 62125695672361) (lf 62125695672361)) (node (lf 106115624304800) (lf 3195179) (lf 106115624304800) (lf 106115624304800))) (node (node (lf 3422724115) (lf 6241755165) (lf 3506547) (lf 3422724115)) (node (lf 55528894308389) (lf 136905372803241) (lf 126455112319016) (lf 55528894308389)) (node (lf 1387141674136010772) (lf 991345) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 4899528711) (lf 3522871) (lf 4899528711) (lf 4899528711))) (node (node (lf 1677910035) (lf 1585318752055590944) (lf 98965710602256) (lf 1677910035)) (node (lf 57727112241189) (lf 62129856946257) (lf 139650191573046) (lf 57727112241189)) (node (lf 4228358203) (lf 3383707) (lf 4228358203) (lf 4228358203)) (node (lf 181425459019852) (lf 3227975) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1261025489527668744) (lf 57731273252903) (lf 98966515908636) (lf 1261025489527668744)) (node (lf 7315234853) (lf 16712130743) (lf 139654083887216) (lf 7315234853)) (node (lf 1564735) (lf 3522847) (lf 1564735) (lf 1564735)) (node (lf 7449862223) (lf 3539285) (lf 7449862223) (lf 7449862223))))) (node (node (node (node (lf 141838207991812) (lf 7583965257) (lf 3539287) (lf 141838207991812)) (node (lf 1269787) (lf 135255904026855) (lf 126454307012636) (lf 1269787)) (node (lf 7449485359) (lf 25233924200) (lf 7449485359) (lf 7449485359)) (node (lf 69823216672799) (lf 3326245) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 22541666230281) (lf 14564262040) (lf 3457383) (lf 22541666230281)) (node (lf 18143888220177) (lf 128108608659657) (lf 1638472) (lf 18143888220177)) (node (lf 3959857203) (lf 8523735103) (lf 3959857203) (lf 3959857203)) (node (lf 5167980613) (lf 3178801) (lf 5167980613) (lf 5167980613))) (node (node (lf 3556941843) (lf 778319) (lf 3473785) (lf 3556941843)) (node (lf 56628003282983) (lf 16175177957) (lf 109963242962996) (lf 56628003282983)) (node (lf 12617949332) (lf 3187075) (lf 12617949332) (lf 12617949332)) (node (lf 44535120453701) (lf 3309885) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 3691241495) (lf 55531981545509) (lf 100065759117336) (lf 3691241495)) (node (lf 10920940892388331913224) (lf 1085498367919587536) (lf 139650862661696) (lf 10920940892388331913224)) (node (lf 3959840795) (lf 3490067) (lf 3959840795) (lf 3959840795)) (node (lf 6241755205) (lf 3490121) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 2483200005) (lf 6241689621) (lf 3490145) (lf 2483200005)) (node (lf 10404369013426366930962) (lf 62129454243941) (lf 98966650126366) (lf 10404369013426366930962)) (node (lf 7449600047) (lf 136905708339416) (lf 7449600047) (lf 7449600047)) (node (lf 140200686117023) (lf 3309863) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 24740957921293) (lf 12765696389844770185242) (lf 3342701) (lf 24740957921293)) (node (lf 4362346521) (lf 136904835915945) (lf 2031736) (lf 4362346521)) (node (lf 11289668611578937106450) (lf 1148555360443678910) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5167947781) (lf 3473717) (lf 5167947781) (lf 5167947781))) (node (node (lf 3557007381) (lf 6376087583) (lf 3219847) (lf 3557007381)) (node (lf 56628540203047) (lf 62129856897071) (lf 136351522422836) (lf 56628540203047)) (node (lf 1396149973036711958) (lf 3293443) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 12101532530700077023240) (lf 3350935) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 10604445847) (lf 13134568226422339960868) (lf 126454038577176) (lf 10604445847)) (node (lf 483373) (lf 1007667) (lf 136352864600136) (lf 483373)) (node (lf 35738221977645) (lf 3408153) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906480325) (lf 3293515) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 4764803079) (lf 22817570836) (lf 3342691) (lf 4764803079)) (node (lf 86441664369572614550798350) (lf 62129454243913) (lf 125354929586206) (lf 86441664369572614550798350)) (node (lf 62125695688745) (lf 8523833403) (lf 62125695688745) (lf 62125695688745)) (node (lf 4362477601) (lf 3506473) (lf 4362477601) (lf 4362477601))) (node (node (lf 26940249612297) (lf 6241869853) (lf 3482023) (lf 26940249612297)) (node (lf 29140078370853) (lf 136904835899593) (lf 105564391079976) (lf 29140078370853)) (node (lf 1387141674136125460) (lf 1040505) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1630279) (lf 3408183) (lf 1630279) (lf 1630279))) (node (node (lf 1237015) (lf 778321) (lf 3359103) (lf 1237015)) (node (lf 1384489) (lf 140203907735783) (lf 125356540198966) (lf 1384489)) (node (lf 16510337207) (lf 3482023) (lf 16510337207) (lf 16510337207)) (node (lf 8560262138234951729288) (lf 3293509) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1261025489527685140) (lf 15839568068) (lf 86871887822876) (lf 1261025489527685140)) (node (lf 4094042157) (lf 16779231442) (lf 139653278580836) (lf 4094042157)) (node (lf 12953559221) (lf 3244315) (lf 12953559221) (lf 12953559221)) (node (lf 6375989319) (lf 3391829) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1122313) (lf 22952001558) (lf 3506533) (lf 1122313)) (node (lf 2214846493) (lf 66527500738601) (lf 1376296) (lf 2214846493)) (node (lf 91882494649641645491191824) (lf 16779149532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 869299194305052832) (lf 3244331) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 1812127763) (lf 14832853149) (lf 3539315) (lf 1812127763)) (node (lf 55528088969221) (lf 136904835670185) (lf 131952670539816) (lf 55528088969221)) (node (lf 1540277) (lf 8121098305) (lf 1540277) (lf 1540277)) (node (lf 6912860231) (lf 3359035) (lf 6912860231) (lf 6912860231))) (node (node (lf 2080579607) (lf 6913040483) (lf 85772107743256) (lf 2080579607)) (node (lf 26940786663433) (lf 62129856946225) (lf 109964048269376) (lf 26940786663433)) (node (lf 4094124083) (lf 3178761) (lf 4094124083) (lf 4094124083)) (node (lf 1695949) (lf 3342663) (lf 1695949) (lf 1695949))) (node (node (lf 119307280507029) (lf 13208364209916567371846) (lf 100066027552796) (lf 119307280507029)) (node (lf 7315365933) (lf 17114783975) (lf 7315365933) (lf 7315365933)) (node (lf 35738356244535) (lf 3178789) (lf 35738356244535) (lf 35738356244535)) (node (lf 14966972559) (lf 3359063) (lf 14966972559) (lf 14966972559))))) (node (node (node (node (lf 1409359877) (lf 101553901283135817486237712) (lf 3359067) (lf 1409359877)) (node (lf 50029859676187) (lf 135255501365446) (lf 139648446742556) (lf 50029859676187)) (node (lf 4228243495) (lf 136905708339416) (lf 4228243495) (lf 4228243495)) (node (lf 96114251527134608856825886) (lf 3162407) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 40134926082057) (lf 16644776088) (lf 3539303) (lf 40134926082057)) (node (lf 2214830105) (lf 136905372803303) (lf 1867876) (lf 2214830105)) (node (lf 3557187603) (lf 69826438225983) (lf 3557187603) (lf 3557187603)) (node (lf 6778593349) (lf 3309875) (lf 6778593349) (lf 6778593349))) (node (node (lf 1946361877) (lf 1040479) (lf 3506553) (lf 1946361877)) (node (lf 30239321546759) (lf 131957302001868) (lf 125356405981236) (lf 30239321546759)) (node (lf 1499191) (lf 3195139) (lf 1499191) (lf 1499191)) (node (lf 40136939708425) (lf 3326269) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 3691175943) (lf 13134568226422340206660) (lf 105563317338136) (lf 3691175943)) (node (lf 15570698409) (lf 1085498367650955440) (lf 125357748158536) (lf 15570698409)) (node (lf 8254873627) (lf 3178773) (lf 8254873627) (lf 8254873627)) (node (lf 7315497029) (lf 3162443) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 4630683653) (lf 22817767492) (lf 3514795) (lf 4630683653)) (node (lf 1286173) (lf 66527500755045) (lf 100066161770526) (lf 1286173)) (node (lf 7449468943) (lf 16712007896) (lf 7449468943) (lf 7449468943)) (node (lf 140200551833759) (lf 3375401) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 9961593105864873598982) (lf 14967087323) (lf 3285391) (lf 9961593105864873598982)) (node (lf 106113677910173) (lf 136905372803301) (lf 2080894) (lf 106113677910173)) (node (lf 1482805) (lf 1148555360443547838) (lf 1482805) (lf 1482805)) (node (lf 6778560517) (lf 3506485) (lf 6778560517) (lf 6778560517))) (node (node (lf 3556941829) (lf 8523604047) (lf 3309947) (lf 3556941829)) (node (lf 56628540137479) (lf 13503521126143398363182) (lf 139650057355316) (lf 56628540137479)) (node (lf 1396146124410372118) (lf 3326211) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 12101532530700077006856) (lf 3547567) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 1253401) (lf 129757943210180) (lf 131951596797976) (lf 1253401)) (node (lf 483375) (lf 811059) (lf 139651399532616) (lf 483375)) (node (lf 11658630518499585654812) (lf 3490073) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15906611405) (lf 3342667) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 2617434119) (lf 6375923735) (lf 3375461) (lf 2617434119)) (node (lf 7010483411371519295630) (lf 62129454243881) (lf 126454441230366) (lf 7010483411371519295630)) (node (lf 35737416605737) (lf 8255135803) (lf 35737416605737) (lf 35737416605737)) (node (lf 869299194305052832) (lf 3522857) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 82209907429036952849072140) (lf 761933) (lf 3359091) (lf 82209907429036952849072140)) (node (lf 55528357437477) (lf 136904835899561) (lf 109962437656616) (lf 55528357437477)) (node (lf 1387137825643986964) (lf 1040497) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5302198343) (lf 3473719) (lf 5302198343) (lf 5302198343))) (node (node (lf 17044108140563) (lf 778273) (lf 3383707) (lf 17044108140563)) (node (lf 26940786663461) (lf 131957436235982) (lf 126456051843126) (lf 26940786663461)) (node (lf 135252682399894) (lf 3514795) (lf 135252682399894) (lf 135252682399894)) (node (lf 647245) (lf 3342661) (lf 647245) (lf 647245))) (node (node (lf 1261021641035644936) (lf 129757943210180) (lf 1277980) (lf 1261021641035644936)) (node (lf 7315267629) (lf 17114800375) (lf 131956831289446) (lf 7315267629)) (node (lf 12953559197) (lf 3326235) (lf 12953559197) (lf 12953559197)) (node (lf 7449731143) (lf 3473749) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 22541666164743) (lf 22951804950) (lf 3539301) (lf 22541666164743)) (node (lf 18144022437905) (lf 57731139051561) (lf 1474612) (lf 18144022437905)) (node (lf 132504104607913) (lf 16779149500) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115624206496) (lf 3260715) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 10109040946669330530323) (lf 121510666272924) (lf 3252619) (lf 10109040946669330530323)) (node (lf 10773348923201055662084) (lf 1941613) (lf 139649252048936) (lf 10773348923201055662084)) (node (lf 12617949332) (lf 991297) (lf 12617949332) (lf 12617949332)) (node (lf 6912794631) (lf 3178813) (lf 6912794631) (lf 6912794631))) (node (node (lf 1677910023) (lf 194620404039779) (lf 1245208) (lf 1677910023)) (node (lf 10920940892388331929636) (lf 111225344864161882050265136) (lf 125357211287616) (lf 10920940892388331929636)) (node (lf 8254890043) (lf 3326217) (lf 8254890043) (lf 8254890043)) (node (lf 1794255) (lf 3375433) (lf 1794255) (lf 1794255))) (node (node (lf 119307817394325) (lf 13208364209916567371814) (lf 105563585773596) (lf 119307817394325)) (node (lf 3288719399) (lf 17114783927) (lf 3288719399) (lf 3288719399)) (node (lf 35738356211759) (lf 3195173) (lf 35738356211759) (lf 35738356211759)) (node (lf 1712209) (lf 3408215) (lf 1712209) (lf 1712209))))))
set_option maxRecDepth 65536 in
private def p790526 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86227ec1b90431 0x106227fc1bd048a 0x12c09a441988a6 0x5cc09f45018246) (w 0x141622b83fc8a07 0xbbc0a743df87be 0xd5c21283b90502 0x86c200840306aa)) (q (w 0x86e0dc82990192 0xdac1aac4570765 0x12c0918075029a 0x60c061814a8a0f) (w 0xdf41ce80bf01e2 0xd0c1a483450696 0x18403a40bf800a 0x142e282836a8a13))) (q (q (w 0x48c0a6450d843a 0x115c22a450f80ca 0x132c16284c688ab 0x144e0ba84e48a23) (w 0x9f228ac3110651 0xc6c190451784ba 0x146e15e830e8a33 0x14761fe845707e5)) (q (w 0xbdc27782b909f5 0x25a28fc30b061e 0x5d428c4097831a 0x148e28e82148a43) (w 0x10de1ad843705e1 0x55a292c4350801 0xfd2293c2ff031e 0xad4238452988a6)))) (q (q (q (w 0x1032238c46908d6 0x149c268440d881e 0x2c404b452b89ca 0x14b618d831e812f) (w 0x1a223ac0b308e9 0x884266406986d2 0xbdc1844369898a 0x14c608f81a08a5f)) (q (w 0x4da299c3b30295 0xb1419145358246 0xe8420483ec8a6f 0xc2a29cc0f103b6) (w 0xaf4186453b85f6 0x2c40c6819e8a7b 0x3c41a883a2833f 0x14fe29084868747))) (q (q (w 0x9aa2a0c2ff02ad 0x5e4190454385de 0xeae22983aa8a8b 0x151e1fc840f075d) (w 0xfda2a4c215026e 0x8542a5c41b086a 0xc6c2a2454d84d6 0x15460bc813e8a9f)) (q (w 0xfe22a9c2f7060d 0xafc1914555881e 0x108622b84208aaf 0x3c22acc2ff02b1) (w 0xbdc18543a18742 0xd6c1fe821c8ab7 0x2cc0bb81a08abb 0xd5c20182188abf))))) (q (q (q (q (w 0x158618d832a86af 0xe742b1c43f0691 0xff410c4565800a 0x158c1f5456786b6) (w 0xfaa2b1c1db000a 0x91c10c4569887e 0xfd422983e08ad7 0x52a2b7c1c90adb)) (q (w 0x2ec13545718246 0xd3e1a8834e8ae7 0xd461a983f5041d 0xee4201c40f0805) (w 0x8e402682128aeb 0x15e617c83088aef 0x15ee26f81a709b9 0xf922bac575029d))) (q (q (w 0xd641b843e5881e 0x15f60d3820e86e3 0x122bfc04708f5 0x14ca1a4c34b0692) (w 0x14742b5434b86b6 0xfd4109435b8426 0xb960ff82e48a67 0x131a2c0c02500f1)) (q (w 0xe5a2c1c4c5034e 0xd641dd439786b2 0x161602585348777 0x3c21acc3590761) (w 0xe7407843b18aca 0xfae1f581da873b 0x722219c4350865 0x4da14dc1a70536)))) (q (q (q (w 0x10d41f145658096 0x15fe025857e87c7 0xdb22c3c56d0429 0x8dc10745898a52) (w 0xd141a180048b17 0xd161a985328687 0xe4a1a9c2390425 0x142c10f4393886a)) (q (w 0x87a285c0610a12 0x162403a45338aea 0x163e023858d8426 0x542196c31b0659) (w 0xcdc265459182f6 0xdce22583728b27 0x132a2cac247097d 0x8e41ad45978682))) (q (q (w 0x10741364599809a 0x884186459b881e 0xecc22b838e8b3b 0x167e22b84168767) (w 0x168609b82ef04d1 0x84a2d1c1a70429 0x8522d2c21d0a3a 0x14ac24845a78af6)) (q (w 0x108a295c05500ba 0xf7c0e545a988a6 0x16b62a582668b57 0xfd22d7c4350849) (w 0x160c10a43f58b52 0x166c1fc45a98386 0x106e21a841a87f3 0xc3617c82a30619)))))) (q (q (q (q (q (w 0x10d610a8041027d 0x166e10e85050881 0x16c617f818b02a9 0x13aa2d9c2c5063d) (w 0x167c1fe45b58372 0x6e40d3821f04d6 0xbf414343fd84ba 0xd3e1a78004850f)) (q (w 0x167e26c80650931 0x55a2dbc25d04fd 0x161c0e545b98602 0x16ee12e82808b0f) (w 0x62c2a045bd8372 0x1094292821c8b7f 0x14961ef81cc884b 0xdea0a9c18902a5))) (q (q (w 0xfe4107437b879e 0x76c2b483d287f3 0x1ac29343d38362 0xcc4179833280d7) (w 0xcce17d83088663 0x16f2281c0530a05 0x18429545698522 0xd361a680048a57)) (q (w 0xfa002c3470009 0xe64078403f86ca 0xd961cd80f0868f 0x4b2078c39f01e1) (w 0xef40b4412d874e 0xe661f381da82d3 0x76a1cdc3e903b5 0xfbc0ed439f87da)))) (q (q (q (w 0x8b6203822c83b7 0x97a1d3c41504bd 0x104c12f43bd8822 0xf9e21c82f084bf) (w 0xbc21f4c43d05e1 0x114418c42f18876 0xc66227831887db 0x8b20b4c45702d1)) (q (w 0x114c1f3422d88ae 0xdbe207836e87cf 0xde201fc40f007d 0xf3c1b14379879e) (w 0xe1e225838686c7 0xe621a3c44b068d 0x11341bf43998896 0x16226800486ff))) (q (q (w 0xe6a1b2c44d06c9 0x11341de439b889a 0xe0621f8380877b 0xf6a1c5c43f0715) (w 0x10bc07843cf887e 0xf5620483d481e3 0xe7a1a6c4090699 0xf341e5439f8812)) (q (w 0xe161e683848797 0xd7a1bbc3cd06ed 0xf341e3435f879a 0xf3614883fc878f) (w 0x9b21edc0bb0b41 0x150c09943ef8176 0xff61d584190176 0x1322203c3bb0299))))) (q (q (q (q (w 0x1322204c4c50372 0x13ba207c4cb0596 0xc72208c4f5034e 0x32c1d84413858e) (w 0xc6c1974415818a 0xb2c064827e885f 0xf404442cb84ba 0x22606485b6807b)) (q (w 0x84a21cc23303b5 0x4ac0a6443b84a6 0x83a02cc059087b 0x8c42ab443f8466) (w 0x136c0c6848e8897 0x6240c5849a889b 0x15c03a444d889a 0x7bc19040578086))) (q (q (w 0x9c0d381ce889f 0x114e0c6819c88a3 0xb020cbc189032d 0xe921ccc3990852) (w 0x9b208ec11d068e 0x6040a543a5801e 0x150e07b82c088af 0x158222bc12908ad)) (q (w 0x63c217455785aa 0x40407f81508b43 0x170600c82808b7b 0x41608280ff0b6d) (w 0x1ea0a1c1750285 0x1112011c0230092 0x97418282690836 0x7d40fd827c8b87)))) (q (q (q (w 0x170600b85c083f7 0x61a2e2c3710891 0x2f41d245c782c6 0x17260ba813c874b) (w 0x9b60f281eb04d9 0x172e1f580430691 0x17362a183a30859 0xc722e7c1eb04cd)) (q (w 0x9c0e645d1857e 0xd460f083508ba7 0xa4c04481f70501 0x109a2eac0c904ba) (w 0xd2c1c744278776 0x113e227852c8697 0x8c411c854508f9 0x10742aa820e8a8b))) (q (q (w 0x5fc066814a8baf 0x6bc0248210819b 0x82e10582f48423 0x11e217ac2c50639) (w 0xf440d845d982e6 0xa9c18443d18686 0xfe22eec2f90bb7 0xabc18443f9834e)) (q (w 0x1786112830a8bbf 0x10842b445e38572 0xbe415183088bcb 0x16c02f834e8bcf) (w 0x17ae0ed821d0bd3 0xa442f6c1a70a99 0x16b410a45ef84ba 0x17ce11482128be3))))))) (q (q (q (q (q (q (w 0x1d22fac061043d 0x151c09a45f7815a 0x141422083048bf3 0xc8e0bb83228bf7) (w 0x17f618d81770641 0x10120cfc11f033d 0xea409a4407880e 0x2cc04145ff886e)) (q (w 0x180e16282708c03 0xb5e17b82d70655 0x14f2302c28b0611 0x8c428c453d8442) (w 0x182618d82f48c0f 0x852305c29d0609 0x5ac28045f98bf2 0x183e15c83088c1b))) (q (q (w 0x1742308c2bb0611 0xf9a2e8c2670462 0x110c18246138262 0x185e02585088c2b) (w 0x53c0be80390761 0x15aa066c14b019a 0xbe42ce4619837a 0x6e406c81ca8b3b)) (q (w 0xbf4144461b8ad2 0x5e423f428985aa 0x114027834e8c3b 0x53c00d821e8c3f) (w 0x112422083bb0a0a 0x7c40e0462180ce 0x1d42e283048c47 0x185629486148b8b)))) (q (q (q (w 0x9403d46258426 0x189e2d7827e804b 0x66a2bac5750439 0x18ae0ba86298162) (w 0x18b616a82fd0659 0xcba0d9c1ed0365 0x15542bb41ed85fa 0x152c2be462f875e)) (q (w 0x18c618983e68a97 0x4ca319c16b0895 0x5dc2d9463582d6 0x176e17e85da8c6f) (w 0xa122ddc28f0b75 0xbdc197428585f2 0x1676155859c8c73 0x170a165c2970595))) (q (q (w 0xc6c227428f851e 0x114614f8450889f 0x2222e1c2f70bbd 0x78c1a840898526) (w 0xd46157860283c7 0x8430f8439041d 0x7240e582030402 0x8cc11b81da8873)) (q (w 0x15ce12e85728c77 0xec2309c6130429 0x4040ad80390b82 0x53c06f81370266) (w 0xeec1cb83590ae2 0x4ca1d8c0c90246 0xd641d880df01ea 0xec60648123072e))))) (q (q (q (q (w 0x414086834b01bd 0xd2e04480c90526 0x3c2e080390699 0xd5409b826b029e) (w 0xe441c783ab0832 0xa4c05d825d0246 0x1c09b463d8192 0xec609183590762)) (q (w 0x9a40f382dd0a85 0x37c1d8841f04d6 0xd1c214863d01c2 0x97406482930742) (w 0x22405d81230696 0xd2e18b83e8868f 0xd1c1a581e70731 0x9ac13482dd01ee))) (q (q (w 0x2242ea83b1083e 0x32414980e101be 0x151c09d42dd84ba 0xc7c118816b0426) (w 0x5e409e434b863a 0xfa61fa85688763 0x106c1fac61b04d5 0xfcc1fb842107c6)) (q (w 0x18ea30dc25d0afa 0x18f62be82150c3e 0x168231fc2bb0665 0x143403a45a185fe) (w 0x56c0ae814a8a1b 0x9740dc827c82b7 0x9f6030807682bb 0x13ea0f6c31b03d9)))) (q (q (q (w 0x158a320c33b05ea 0x87410c805b037a 0x19160dc821e8c87 0x191e031812b029d) (w 0x1461a1836700a1 0x6dc10c81f30399 0xd9e07980c0839b 0x166e030859b0c15)) (q (w 0xf6a2fdc5fb0439 0x112422183590832 0x872324c04b060a 0x702325c05d049a) (w 0x124326c34f07ba 0x15c03c8075002a 0x1240d6821480af 0x7041ec839b000a))) (q (q (w 0x24c0a880590036 0x14a428285f500ae 0x110412683bb06e2 0xc142fd84490886) (w 0x93c29c405780ba 0xe3406840938496 0x34601c85c1069a 0xab415e85b509ed)) (q (w 0xd0c1ae41ad8576 0xc2417b84da849b 0x17b21c6c33306bb 0xbe427c439b84ba) (w 0x18428645c185ee 0x13ea327c0470bdb 0x194e19c86518682 0x195610081b70391)))))) (q (q (q (q (q (w 0x6e40dd861f074d 0x1a600280688caf 0xfaa32cc03900a1 0x158a32dc2450486) (w 0x1840a6465d834a 0x744137414d8246 0xfac1e781c083a3 0x197e064857084df)) (q (w 0x1da330c04b0c49 0x324071466386e2 0x60407e83468ccb 0xeac091865f0266) (w 0x9a41c7842106aa 0x97405d83910832 0x199e06f83478526 0xfaa334c0610bf5))) (q (q (w 0xd2402882350476 0x16ec10b8150846b 0x3e407e82688477 0x32405d86668cd7) (w 0x69c2b946678526 0x19b605c80e48ae7 0x87a014c24d0051 0x166a126c1bf00ce)) (q (w 0x11241dd80c90476 0x57211dc4410842 0x186a16dc29b05b6 0xf7c14d459b8532) (w 0xb2e21082ca87bf 0x19be05e81af04d5 0x32e06581bf0b75 0x22a338c0150be9)))) (q (q (q (w 0x35c099408b82c2 0x17c03b46738ae2 0x6c0714675803e 0x19e60e080150cef) (w 0x17ec10c80190cb1 0x196618284410a0a 0x2f600380bd01c9 0x17a41a781bf043d)) (q (w 0x5960b2822c8cf7 0x173e0d585cf041d 0x16dc2dd81f705a1 0x10c42a1828f01ae) (w 0x190a082c105085a 0x14141a483eb03f6 0xbf42b041fb8842 0xc042ab42fd85aa))) (q (q (w 0x87c00f867687d7 0x172a2abc5e9069e 0x15f40dd81e30452 0xf94221852908a2) (w 0x78e0fa8049088e 0x76c114c1ab041d 0x324323856288a3 0x6bc338826f0b77)) (q (w 0x9f42f981e5034e 0xdc41dd8213042a 0x7d422185290892 0x1414030821d0bea) (w 0x19322e5c3050882 0x10c02481f503c6 0x14a4119821283c7 0x187233bc3050886))))) (q (q (q (q (w 0x594096461d82ea 0x16fc23f416585da 0x5122dfc48708fa 0x11c020867d8c3a) (w 0x173c0fd86770cff 0x110419f825d0cde 0xc1422184190a52 0x7ee2fd805f00b6)) (q (w 0x136a2a7c54f09c9 0x113428c84f90b72 0xcd430e85bf0a9e 0x16e611c823100aa) (w 0x14a4109805d067e 0xc140fd85fb0886 0x39407f80d283f7 0xcfc33e45bf81c2))) (q (q (w 0x7ec30ec0470082 0x19de12985c483f7 0x171433ec5e90c75 0x14a41098253048a) (w 0x6bc2e2c3050886 0xc142218529042a 0x6e00d80e08d03 0x1a0e02f801f043e)) (q (w 0x7ec19f867f0d01 0xf24325818683f7 0x43419381db0252 0x19ec2e7814f000a) (w 0x324065823b0112 0x14a422483bb04ba 0x7d421084430832 0x1414030821d0bea)))) (q (q (q (w 0x10c02483050882 0xf240c3423b8b96 0x4042e783650126 0x4a407180b700ae) (w 0x1a0c0dd815105de 0x78c0638621003e 0x11241cb83bb0476 0x172c22184190a52)) (q (w 0x18410e85f503ea 0x7ec18284410a0a 0x6bc33e401f867e 0x4fa02bc213042a) (w 0x15c02080470bb2 0x55c18084bb037a 0x15402e848b0312 0xcfc25a85fb0432))) (q (q (w 0x110428284430a52 0x1a0400f84b3060a 0x55e02081428127 0x7c19f84b50126) (w 0x27c045803e8127 0xac02c812b014a 0x76c1bb835f069e 0x7940d381af0ce2)) (q (w 0x854284827d0be6 0x8742fa81f50426 0x90c0ed402b80c2 0x7d412e867b0b9e) (w 0x1414030821d0bea 0x1660c681ec807f 0x90412485950916 0x124021803f0976)))))))) (q (q (q (q (q (q (q (w 0x24c030821d0056 0xdc429484190a0a 0x110c22084470776 0x7c25a83050892) (w 0xcd4272401f867e 0x18426880550a4e 0xae2fd805d0922 0x10dc06080ed0259)) (q (w 0xe241c1822b0b7e 0xe9c01381b70bd6 0x17a41e88005069a 0x86402f805b00c2) (w 0x39201fc1e50a0a 0x2c0088023032a 0x8a045c1b907a2 0xac045803f015a))) (q (q (w 0x4bc109821503ca 0x14a4224839706e2 0x110428282190886 0x17ec02f805b060a) (w 0x22e0f0825a8057 0x34a049c20f07a2 0xd9c06080e301d6 0x1874015409f8b7e)) (q (w 0x65c26d402b803e 0x8c429083350936 0x39404c811102ea 0xf4400580110046) (w 0x11241cb83710372 0x17402f805b00c2 0x110428282190bf6 0x14a4109821503ca)))) (q (q (q (w 0x1842dc83050886 0x84c0c885fb00ba 0x29618284430a52 0x16c01f81b907a1) (w 0x794282821900be 0xac0ab80a4807f 0x7cc0ed402b803e 0x16c2f483d10ba6)) (q (w 0x94c01140a5842e 0x111c1f2801f014a 0xdc433a802b0be6 0x84c10a81e50892) (w 0x19dc18284430a52 0xc1422185290426 0x168427240a58056 0x91c19f84d10922))) (q (q (w 0x174030802b0482 0x30605280410286 0x155c1a783670d05 0x94401540eb870a) (w 0x5e418d84868257 0x10da096c53705ea 0xe0c04f41798632 0x61e002834d0712)) (q (w 0x138a03cc25700f1 0x740ea82b10676 0x19941b380e08323 0xd3432683830192) (w 0x13740c88078832b 0xdc426f81db034a 0x3ac10f81f5036a 0x29402480430182))))) (q (q (q (q (w 0x11241cb84410a0a 0x83c0d1812f003e 0xc1422185290256 0xc0c113802b0486) (w 0x38a00fc33f00de 0x7a015c0e106ce 0xf4200fc0a502ae 0xf4a03cc00b038e)) (q (w 0x1dc0fa800b038e 0x2c03d40a5843e 0x11241b885c504a6 0x110c29482150426) (w 0x17cc05240c1860a 0x84c10a81e5043a 0x7e00f849c814b 0x3ae0b780f10785))) (q (q (w 0xafc265811105bd 0x133c191862d033a 0x2bc0c48177066a 0x132431181f70986) (w 0xf7431d833f034e 0xe5c2f4803f0c86 0x17c22284330892 0x130422085050432)) (q (w 0x17ec02e848d00c2 0x8dc1198231042a 0x14a4109823908f6 0x8a01fc3050886) (w 0xdc4109803f04b2 0xc1422185290892 0xcb417184528047 0x133c265817705fe)))) (q (q (q (w 0x7fc19a833b03a6 0x10fc12d81a30b06 0xfe0c480af0466 0xcec267862d0995) (w 0x62432184c9066a 0x8c024833f0986 0xc14220850500be 0x17424680610982)) (q (w 0x6ac2c540f18bf6 0x14a4130803f01e2 0x1bc18182270886 0x123403084c1036a) (w 0xcfc261857f00ba 0x8642fd802300e2 0x11042828447081a 0x18ec049403f860a))) (q (q (w 0xfc04f81b9037a 0x141a683890706 0x12403880730bd2 0x14a422483970046) (w 0x184223840d0886 0x8642fd805f00b6 0x8e18284410a0a 0x494335833f02dd)) (q (w 0x98c2b2813b078a 0x6bc32480bb069a 0x16c20c844906b2 0x8542bb85fb00be) (w 0xc1422185290096 0x1e412c807a807f 0x85411b803f0093 0x17c011804b0426)))))) (q (q (q (q (q (w 0xdc42fd821900b6 0x141422185290892 0x66a011c3050882 0x634057803f82ee) (w 0x3042bf833f0986 0x91c124848d099e 0x302038c01f0046 0x7c01180710096)) (q (w 0x18b419d84bc8047 0x12d40c48335097e 0x6bc32184bb067e 0x1414119821503ca) (w 0x110c29482130882 0x184259805f060a 0x3042fd805d0916 0x8c00f84b10096))) (q (q (w 0x86402d805f0092 0x8540f280c10bf6 0x8c258804b0426 0x11041b885290a0a) (w 0x7c18284490886 0x1260298550803f 0x3241e8801101c1 0x158a029c0790372)) (q (w 0xa1a02dc1a9036e 0x31429c405f854a 0x153c23f4071837a 0x1ee0af843680e7) (w 0x8e4118833f00e5 0xcfc2614073866a 0x17c27b407380e6 0x14fa02fc4f309d6)))) (q (q (q (w 0x17f423d40938a06 0xcd422f8093099e 0x1cc11c8231003e 0xc1422185290426) (w 0x24e154828880e7 0x4ea04fc1130739 0x10da057c0b501ea 0x69402d86570626)) (q (w 0x61a060c045034e 0xb02062c00f034e 0x2ec1ed813b01fa 0xfbc31983fc81e3) (w 0xdc01440f5841e 0x48c05a80be806f 0xe2c2df40bf8176 0x1c6070839d00e2))) (q (q (w 0x44e27f84fd07a5 0x6dc0dc839f04bd 0x4ac1cf81788257 0x5dc2684157836e) (w 0x62c251417988fa 0x46c08a839c830f 0x46e0f582c2822b 0x27a0c3c1870a81)) (q (w 0xb1413a409f8232 0xb1415882768233 0x64601485be8313 0x3160dc81c70189) (w 0x41e08381090129 0x37c08181010129 0x40e1bd8397020e 0x25201bc03701c5))))) (q (q (q (q (w 0xa4086810f0136 0x193420a80e30b6e 0xd241ce81d9010e 0x8540f283d08137) (w 0x57c1f641078426 0x2e429a41098456 0x42c017410f809e 0x19341688088805f)) (q (w 0x10da085c34f0862 0x584048419782c6 0x27c094815b0296 0x6540648029006a) (w 0xf440eb81e90c9a 0x11ba01ac349041a 0x56e041846b0232 0x49c0ab807b0269))) (q (q (w 0x8540b0c12b00b6 0x8cc11b863b0c3e 0x1540ad419d836e 0x96c19d80990082) (w 0x84c10781a3038a 0x10342248359033a 0x642218529088e 0x110428285fb0432)) (q (w 0xc0c0e18223060a 0xf4403c866c82b7 0x10dc089825e833b 0x2d41e3816f02be) (w 0x4d409b83d707aa 0x141400081270362 0x49407f80708003 0x43c057813701c2)))) (q (q (q (w 0xf4403c819d0172 0xe5c106833f0002 0x14a42bb844906b2 0x141410c80190886) (w 0x56c2fd83050882 0x34a000c2370466 0x4c404680df0206 0x252038c397024a)) (q (w 0x10dc1f6816702c6 0x1a412c837b00e2 0x141c4834906ea 0x24c27840718072) (w 0x17e02f82f509ce 0xb7c02f864109e9 0xc441f680ed0236 0x97c0388123086e))) (q (q (w 0x13fc0f881f703f2 0x10b41a68231036a 0x141410c80190072 0x4c404f819080bf) (w 0x141c48349024a 0x58c12c809480e3 0x1c421b83ed02ce 0xe41a6825f00d2)) (q (w 0x4240b1867280e3 0x1c4091843707da 0x13fc0fc805f04be 0x13c30f834d0c76) (w 0x8cc00082150072 0xd641bd83970776 0x15dc22284330892 0x86400c84430a52))))))) (q (q (q (q (q (q (w 0x17ec18284410a0a 0x624271400182b6 0x5dc240405f89ba 0x12ac038c1890b66) (w 0x12bc18d84a700be 0xc1422185290aee 0x83c0d1833b067e 0xc1422185290002)) (q (w 0x600f833502b6 0x133c26386090995 0x128c0ba843480f3 0xc14221852900f2) (w 0x4039820d0676 0x1e619a8231067e 0x1a41e8809d0115 0x640078039018a))) (q (q (w 0x104041845e8117 0x88c12d809900aa 0x86418181c3038a 0x14a410784410a0a) (w 0xc14223840d0886 0x403980790bf6 0x2a4014408d803e 0x75c0f0819504b6)) (q (w 0x1964045808d07a2 0x83c10c800f0032 0xe5c2948505081a 0x110c22084470072) (w 0x7c18285fb0892 0x603c800100e6 0x1e623d86370995 0x5d4045c5b309b1)))) (q (q (q (w 0x3c419e816e811b 0xd3c1a4842d0782 0x6bc07e8127024a 0xf6c09b813b046e) (w 0x2ec2bb8213042a 0x3f419d82c0812b 0x8dc10683ef07fa 0x6404a861f085a)) (q (w 0x110428282190bf6 0x106422483590a52 0x16fa057c3050886 0xc7a05ac0e5020a) (w 0x12bc18d818702f2 0x96c311828f057e 0x1a405a80290146 0xf7405d839700aa))) (q (q (w 0x28e00c80050712 0x138c2bd809309c1 0x24c25440b589ca 0x3160c6862c8127) (w 0x12bc04984e90926 0x19416e80b50956 0x98419a80a30246 0x15dc223840d0842)) (q (w 0x11419f861f036a 0x17ec00c8095009e 0xd6422085050432 0x2ec20c8449072e) (w 0x2bc10781ab0afa 0xc142218529003e 0x5c2049c33b0002 0x52401e8169067e))))) (q (q (q (q (w 0xe1c1e380d300ca 0x1734214842d06e6 0x3dc07f80190a86 0xbbc175825d0676) (w 0x2f433783a501c2 0x8e432c8007001a 0x400f8233046e 0xe5c2fd809300e6)) (q (w 0x86422184190892 0x3618284410a0a 0x26c016866b0121 0x5940438437062e) (w 0x76c103825d020a 0x27412d81f10c46 0xf741a6842100d2 0xb600c834f07e2))) (q (q (w 0x132426580c50919 0x98405a84af0286 0x19419f81b50082 0x6bc0d58659005a) (w 0x34294857d041e 0x111c20685050432 0xdec1bc84430832 0x1cc01c8449072e)) (q (w 0x404983050882 0xf62fd801f066a 0x25c19881fd0061 0x50c267848d031a) (w 0x128c116845f010a 0xa40a5803305da 0x42c33282c9021a 0x4142dd80890192)))) (q (q (q (w 0xb4032803d09fe 0xeec02a8041066a 0x11241bc837b072e 0x111c20684210832) (w 0x19640d5833f0afa 0x3410781af069e 0x6400084430a52 0xc1422085050432)) (q (w 0x1cc2fd8039003e 0x12aa000c33b0126 0x582006c31b05ea 0x168424a40198376) (w 0x36006802d89aa 0xc60d281bb00b5 0x6a019c1a30231 0x14a407a401b802a))) (q (q (w 0x168424c40398832 0xfac24b403d89b2 0xbf426b405b891e 0xd24065805b0b42) (w 0x90401c81ab0cb6 0xc1422184410842 0x11402784ab0492 0x5c00980e08073)) (q (w 0x8a2009c01b043e 0xf200bc1db04da 0xb4118820f0066 0x12bc1248241001a) (w 0xd24215400d848e 0x9b40d7812701e2 0x2ec1098215026e 0x6c01c84ae8037)))))) (q (q (q (q (q (w 0x3428280bb0026 0x10640008441072e 0x11241ac84430a52 0x93c00b402d860a) (w 0x6c30f802d0496 0x400680bb0026 0x14a42248359072e 0x110428284430832)) (q (w 0x62c217400d860a 0x135426f801785fe 0x3619d800c8037 0xd2400c8063043d) (w 0x914123865b07a6 0x84c10a85f303ca 0x43c28284430a52 0x1884220844906b2))) (q (q (w 0x193200cc3050246 0xb610b814f0192 0x13da019c05f09bd 0x1c42cf84fb00b2) (w 0x35c16f8033094e 0x58c16981330ae2 0xc441f680ef02be 0x48c0a383a7086e)) (q (w 0xcec16840398862 0x32432f8283021a 0xcfc016821f0072 0x68c0d281e103ce) (w 0x90c32d863b041e 0xd242188245048e 0x6402680450c3e 0x14a41dd80010482)))) (q (q (q (w 0x10cc21085050886 0x11241ac810f088a 0xc1409186210882 0x18ec1144019801a) (w 0x187c1a482450cb6 0x6405d8535008a 0x34091810f0c42 0x14a422483590002)) (q (w 0xcba006c3050886 0x72a00cc2ff0316 0xa0a010c1bb0042 0x944109402d8192) (w 0xc1422185290073 0x5c261403d8002 0x123202dc4cf0982 0x90426784c10b42))) (q (q (w 0x124202fc2470492 0x50c23384e500d6 0x1344226862a80d3 0x1a60348465091e) (w 0x924020805f067e 0x400f803d048e 0x18c21e401f801a 0x4400580e0807b)) (q (w 0x193202fc647069e 0xaa038c00f0062 0x1ce0638015802a 0x19c0638015043d) (w 0x472002c37f000a 0xe042de809f01e6 0x4c03986790252 0xf6403880310c42))))) (q (q (q (q (w 0x11241cb83bb000a 0x5600784410a0a 0x19e409483810229 0xc41ec862100e6) (w 0x11241cb800500e2 0x1c600784410a0a 0xa406e8457013d 0x50c01940738692)) (q (w 0xd3c0ed81a50676 0x1040008243048a 0xce06a800f0346 0x19c10f80710029) (w 0x1104282800d0066 0x90c122801f060a 0x132200ac0d50002 0x123426184cf00b2))) (q (q (w 0xf2c2e384368067 0x1661ec83dd077a 0x694095819702ad 0x87c06180590382) (w 0x18c01d8647007a 0x3401980150006 0x141422483bb0482 0x92400f83050882)) (q (w 0x41218247048a 0x4340a5401581aa 0xb414082d105de 0xbc01b403b8192) (w 0xec10b803502a2 0x7a401480a90676 0xde40ed81e1034a 0x91c122824906c6)))) (q (q (q (w 0x10c402880010486 0xac002836100be 0x1084126834306fa 0xeec32384410a0a) (w 0x3c064800d0046 0x7c1828449072e 0x83a002c01501aa 0x110c294800504a2)) (q (w 0xe406a8001060a 0x418284430a52 0x4a403d400581aa 0x1619f8004801f) (w 0x128200ac1c1043d 0x1a402d401f8b62 0x41208249048e 0x10406a8023001a))) (q (q (w 0xc1422185290426 0x18c2dd8014801b 0x4041d040038006 0x4a40a880b70cf2) (w 0x31c00980cb043e 0xc1a480670c42 0x90c32d839f079e 0x11241cb83bb048a)) (q (w 0x182c22084210a0a 0x15f410781af0356 0x3430584430a52 0x94400280d50002) (w 0x619f80d50002 0x10c0d5867b03b5 0xe1088213041e 0x11ca002c2c905cd))))))))) (q (q (q (q (q (q (q (q (w 0x1882006c4cf0cc2 0x67c26540138246 0x7cc0e44015891a 0x1474322402383ea) (w 0x5140b984868053 0xae0208473008e 0xca017c50f0915 0x14a428280030286)) (q (w 0x10418284430882 0x14a4228400388be 0xc1400984430c3e 0x64001804b08ca) (w 0x91412186250636 0xe25782410492 0x504263833b00f1 0x10422f80470096))) (q (q (w 0xe00186250636 0xc006802b0c49 0x6000849c8007 0x18a2006c0b108e9) (w 0x11dc2448177031a 0x6630a85768027 0x9242e4849f0026 0x9a2001c4af0006)) (q (w 0xc251402b84ba 0x6ec10f4003867e 0x117402684628067 0x19c01940358afe) (w 0xe12880028067 0x12d201bc06d02b1 0x85200bc4b3002e 0x11342a040398ade)))) (q (q (q (w 0x15402e84a10a56 0xcfc001845f0bf6 0xec334845e8077 0x7c251403b8006) (w 0x4c00c8014807b 0xcec2fd80650b92 0x4001803b007a 0x1282000c33f0946)) (q (w 0x8e424340038ab2 0xcd400084ae8027 0x5629484348003 0x18c200cc1a90cb9) (w 0x9742e7403b874e 0x86201ec4190a52 0x1222021c1b90b56 0xd3c01d404782a6))) (q (q (w 0xee0d481a70032 0xcca028c141093d 0xfa42d44059857a 0xab42bc405b898e) (w 0x1a615b833280bf 0x1b610a85890a11 0x292014c0290af9 0xee4294836f0806)) (q (w 0xacc1384071876a 0x18c00c407b858a 0x9042b38416810b 0x77415f82d704ce) (w 0x8e42438413063a 0x90c04240878462 0x13f427f86450392 0x8d2042c0330372))))) (q (q (q (q (w 0x72c2be8023000e 0x14141f285550432 0x18c0338417083a 0x6e41cd83cd04d6) (w 0x14b2003c1a704ba 0x9aa011c44f058e 0xb2417240898bae 0x2460dc815d0392)) (q (w 0xc3a049c6630809 0x6cc13840958576 0x16b4107409784e6 0x12340c686388137) (w 0x15f432a863a813b 0x10041a7852907c6 0x13f4021800907fe 0x17441074007800e))) (q (q (w 0x15f428e80328013 0x10e16c86528067 0x178204fc5c90945 0x1bc19982fb057a) (w 0x25e15b80968147 0x12aa054c0010959 0x27c31f80af8682 0x26a058c4a10152)) (q (w 0x69c12e8091057e 0xfdc1f183f30842 0x95404240918afa 0x2d615e82248137) (w 0x4fa05bc2210a35 0x128c0ba853100fe 0x541ff407f812a 0x138c27e81a702ea)))) (q (q (q (w 0x1fc27b84eb09e6 0x5602f80b7012e 0x24203fc339013d 0x13bc27a80490026) (w 0xaec308852f0b82 0x26a009c0b7012e 0xfdc003850507c6 0x15f4019806307e6)) (q (w 0x97402480870052 0x16d4279831b034e 0xd0432984f709d6 0x15b42be400780de) (w 0x81412e80870536 0x137c0dc831b0092 0x13942bd84e109c6 0x4c00385c909ba))) (q (q (w 0x1fc02f80b7012e 0x144a003c0b10152 0x2542ad813d0ca6 0x8e42c74013844a) (w 0x27c05683b1090e 0xaf4297847300c2 0x2a403f80070026 0x92404e40078162)) (q (w 0xce426740138482 0x426682bb0a5e 0x47c0734029800e 0xaec01484c30067) (w 0xa60038001099a 0x13f203fc1d105d1 0x1314204820507be 0xc6c2978013057a)))))) (q (q (q (q (q (w 0x17c2648337099e 0x133426385970986 0x133a009c4cb0002 0x4c15b852f066e) (w 0x1c26680290996 0x14a430940078002 0x69c32283cd07fe 0x4c4135401384ba)) (q (w 0x14a420c83e7042a 0xdbc2aa80a48053 0x21e1d483af0a0a 0x2460d3852309f9) (w 0x69c10281b90071 0x25e31d820e8073 0xfdc28283e30109 0xadc184408587e6))) (q (q (w 0xaec15684f68137 0x41c0088214813b 0x27e1d58529026e 0x872052c2330061) (w 0xbbc09c40b1880e 0x2f610a85470a9a 0x31606781bf0a65 0x64c20283590a01)) (q (w 0x12c2f6821d0162 0x1402065c0610246 0x5fc1d583a302da 0x16341b6863b02fa) (w 0x2b42fb82450a0e 0x34e07c80ea819f 0x35e11c80a70b19 0x135a06ec3450769)))) (q (q (q (w 0xe9a075c09d0666 0x6a40d380ed869e 0x13ca077c5f90bfe 0x3aa034c63f00d2) (w 0x3ce02f80690122 0xd6c26a823105e9 0x3ac17981b90122 0xaec123805f0612)) (q (w 0x2dc23240eb89b2 0x14f427540f589a6 0x3d431f82fb08de 0x14a420c800881eb) (w 0x191400983ff0622 0x22009c25d034e 0x14a420c80290622 0x145c16680d08013))) (q (q (w 0x4c00484230ad2 0x13c0dc81a704ba 0xf8421182da8027 0x69c12e85f10012) (w 0x2761a0809c8053 0x17c26b40d18666 0x4c25540d181a2 0xd0403440f781aa)) (q (w 0x13ec035849880d3 0x3dc04880390492 0xbec185822500d2 0x1a606881c30c7e) (w 0x136426a80130051 0x136c17b86110136 0x3440dc80d500d2 0x4e19c80a9000e))))) (q (q (q (q (w 0x4c054834101e9 0x134c15e838c8053 0x2a400980290146 0xb242b040138672) (w 0x108c10c815d0482 0x9740d3800907fe 0x13e2014c1b905ee 0x274297406980be)) (q (w 0x1ae054833900d2 0x13ca04ec339095d 0xbdc04d86110682 0x1c035809d0052) (w 0xd04275406b8152 0x117c17b8611016e 0x1ae054809d00d6 0x184065804b019d))) (q (q (w 0x4e003801300d6 0x2612e81a70011 0x157c08f833709e5 0x12aa035c4df0906) (w 0x1ac19b807b80f6 0x16642b583ff0012 0x12ba04ec1b9000e 0x26e04d80a385ee)) (q (w 0x26c2538029095d 0x13da014c007013a 0xa4254409b866e 0xcdc237402980be) (w 0x156c04a847300bf 0xa60e18029044a 0x17a04ac0b70949 0x117a04ec1770b66)))) (q (q (q (w 0xa601480a9812a 0x66c15b82bd0b4d 0x140400e816b01d2 0xdc41ac852900ee) (w 0x26420283ff02f6 0x12c286821d0162 0x14ba065c0610246 0x91c257855b016a)) (q (w 0x1282065c06f0196 0x166419b81ad0666 0x11f402c8480819f 0x17402384a081a3) (w 0x2d4184404780aa 0x8c419082f30616 0x3440bb80470b4a 0x91c025806f019e))) (q (q (w 0x134402c84dc808f 0x3aa023c0cb008e 0x91c023833701e6 0x136a02cc0cb0096) (w 0xaf4112855b0a76 0x1bc0658059071a 0x2d612c85a480b3 0xd6430640cf8bda)) (q (w 0x87411884050642 0x372068c04b0b4a 0x5ec283814d04a6 0xbdc0688241065e) (w 0xa206ec04b0636 0x12f2003c00700b2 0xc3c15c8029866e 0x16625b84610442))))))) (q (q (q (q (q (q (w 0xea4074c42105b9 0x48c05d8347026e 0x155411b821281d7 0x4d42fc83af00a6) (w 0x2e405f40538246 0x66408880df017f 0x5ec0c0805302d6 0xe441ff865f0ad6)) (q (w 0x18c033809f076a 0x14e07580c90246 0x38416e842700e5 0x48c05d8667068e) (w 0x3404140738192 0x10401a84810442 0xc24179809c806b 0x20e181846b08e2))) (q (q (w 0x5ec07183b30cbd 0x204088819b003a 0x5dc041855f0166 0x1340278073006a) (w 0x19403380530082 0x3242ba805500c6 0x48c097824700b2 0x14e03380c4806b)) (q (w 0x16ca01ac0070069 0x12e42ef817705e6 0x197a02cc4bd08f2 0x16bc02c802d064a) (w 0xffc20083bb0012 0xcdc2cc856b080a 0xb600380350372 0xd605d81a70a91)))) (q (q (q (w 0x12ec2bc82a70051 0x1414018856a8053 0x17e407783a90626 0x29410a4059826a) (w 0x14142aa856b0426 0x2fa039c3a9075e 0xfec1f983bb001e 0xc41ab82f0801f)) (q (w 0x8540b78233062a 0xefc00785770426 0x2e41a78343074e 0x164039813701f2) (w 0xd4123806300ce 0x34c09b40318246 0x60c2028359026a 0x2c410e82390302))) (q (q (w 0x91c09180310b4a 0x73406080968063 0x14141f185550ad6 0x48c1d483ad075e) (w 0x80c0e740598c3e 0x73418980c103b6 0x141421b83e30ad6 0x187c09183f307ee)) (q (w 0x12142f3848280e7 0xcdc06182ce8107 0x1164189814b0652 0x83c01d8019076a) (w 0x86200cc4310c76 0x640db82010a4a 0x74039819b02f6 0x91c091800d0102))))) (q (q (q (q (w 0x154022804d0082 0x66033861f00ca 0x894236830d08d5 0xe9c04181770032) (w 0x19c30f804d0386 0xf940e6863c8033 0xe3c1ca85290a0a 0x68408880e50722)) (q (w 0x7402c813302d6 0x104091800d0102 0x760d380bb009a 0x89423682f90615) (w 0x19c00e80188077 0x70c01d805500ca 0x66c05f86348033 0x31c00683bb06b2))) (q (q (w 0x5ec0c08185080a 0x64058821d0aea 0xc402680450076 0x1c0e182470052) (w 0x118200cc02d0246 0x7625d84b70b3a 0x5dc09a862f0105 0x3b4007402982d6)) (q (w 0xd6409a81370172 0x392007c12307f6 0x2c00881a10222 0x15dc0838215001a) (w 0x27c1c88029001e 0x1674242400b8246 0x5ec28a400f8902 0x3c0bb819b0642)))) (q (q (q (w 0x8cc11b826f03ee 0x15dc109800d0462 0x141422a85550ad6 0x2ec09b83a9075e) (w 0x18c12381230016 0x15e2005c06700ca 0x46234846d0556 0x614006803f001d)) (q (w 0x1694058823902f6 0x2e12381230016 0x1292006c33709d5 0x15430080298442) (w 0x2cc0cd817b0162 0x104026800f02ee 0x91c00e80110016 0x48c003802d0032))) (q (q (w 0xae402f400b8946 0xbec184830b044a 0xbec26b400f88ca 0xc2a008c3090af2) (w 0x7617d80198052 0x12aa016c2a70951 0x440168031866e 0xb615184a88023)) (q (w 0x2c008403b894e 0xa9c15784f08023 0x7600e84a0807f 0x7427e800907fd) (w 0x5e404584d480ab 0x136202cc2f305f6 0x12aa031c4d5055e 0x16418484a7055e)))))) (q (q (q (q (q (w 0x91c02a833700cb 0x134008800b001e 0x2442cc806480ab 0x91c00e81b9066e) (w 0x154008800b001e 0x105c1cb80e88017 0x97405d8269083e 0x152c1f7400f8246)) (q (w 0x14b428c82bf0462 0x5dc23b4011834e 0x1562ed8022803b 0xfc01140658976) (w 0x7401680650022 0x8f410540238612 0x11dc016c5190636 0x28c02684af003a))) (q (q (w 0xcac17082d6807f 0x146411f81df045e 0x13618d852d089e 0xd2c007c2bf001d) (w 0xc3c15a84f50176 0x12fc27784db0442 0xbcc17b82fb0b82 0xbbc01a40658032)) (q (w 0x143c24a40358a9a 0x5a008c0110036 0x6341dd8011005e 0x84c19783fb02f6) (w 0x8fc11882a3045e 0xc6c2278519009a 0x69c05d80bc8023 0x6e01d8308802f)))) (q (q (q (w 0x5ac00d80170939 0xc24011808f0022 0xc24016804c8023 0x15dc10280848037) (w 0x129c2ef801f0956 0x6c0b58017003a 0x12bc008849d04f2 0x28c003803f00ca)) (q (w 0x2e251800b08be 0xb1a008c14308c5 0x7bc18782b50572 0xc8418f84c506d2) (w 0x133a00bc303027e 0xc3c15c801d8b26 0x5c0ba84c506d2 0x104008801905e6))) (q (q (w 0x132a008c00b0606 0x84c15c83f30596 0x13242628369061e 0x4f426384b10982) (w 0x8c417d82f90606 0xc3a00bc2f30642 0x3400fc221056a 0x3617980170b66)) (q (w 0x64006813d099d 0x108c2948352801b 0xae412e840f04fe 0x32400f830f098e) (w 0x132426284cf06d2 0x5d423d84b10982 0xbe417d800d02ee 0xc0c008845f0032))))) (q (q (q (q (w 0x164a006c00b000e 0x51426440118286 0x16bc1fa4017854e 0xffc200841907c6) (w 0x131c2c1856b04ba 0x8e0dc81c30962 0xc2400880170282 0x177c0a285928023)) (q (w 0x51426740118022 0xa9c26540118022 0x5e01183370992 0x133c00b85df0b25) (w 0xc24008802d82ea 0x131c2c1861a8023 0xcdc288402f8386 0x1324118802f04c2))) (q (q (w 0xc7c19084b1099e 0x4417c82f3027e 0xcdc2888270805f 0xabc2c9403b84c2) (w 0x1324011803b8076 0xbe40178175099e 0x5c26740118022 0x4f400e4017827a)) (q (w 0xb418480170bbe 0x186c26440178612 0x4f426385830962 0x16cc00e40238386) (w 0xc841188023027a 0x8e00b82f905e6 0x1304064803b00b5 0x5d425884cf0992)))) (q (q (q (w 0x5c17c82fb0046 0x1c00680110082 0xbdc00c400d8016 0x6c15180548023) (w 0x127a00bc52f05ee 0x2c006801702ea 0x184067400b8946 0x1602006c04b048e)) (q (w 0x28428640178156 0x3426c401980ba 0x12e200dc3370996 0x161410a80d904ca) (w 0xdc41ac852900ee 0x10141ff840305e2 0x34410e85750622 0x8e02580610246))) (q (q (w 0x12c12380b50a19 0xeac20c80f0805b 0xd6420d80f0805f 0x186402b83fb07ee) (w 0x17a4216802f07fe 0x2ec2a681ab035e 0xb419b804b04ba 0x960558024805b)) (q (w 0x12017c5e30611 0x116c13f81210412 0xbbc26280170572 0x15742ba821b06d6) (w 0xba002c0610192 0x189c200401780de 0x1842ba821d05de 0x1324260840f0192)))))))) (q (q (q (q (q (q (w 0x2c00b8030805f 0xeac05d8584802f 0xd2018c3b500e2 0x13a201ac0bb034e) (w 0xee01a84d301d6 0x135201fc0930c89 0x4bc00d802d0c06 0xbe400684b309ae)) (q (w 0x1c00b82fb0016 0x6e097801a805b 0xbec00d82b90059 0x162016c00b002e) (w 0x134c01d81b90b32 0x12cc00d82d9005a 0x1c025800d09ae 0x5c17d82f90016))) (q (q (w 0x18421280048037 0x91c26484c1005e 0x2c17d82f90b92 0x1c24e801b002e) (w 0x155421d8616800b 0x2ec2c283af06de 0x18401180dd09ea 0x106c1ed40178096)) (q (w 0x6e1fd83f706b2 0x84c11881790a31 0xd2c15f801b0aee 0x136c26a831b0176) (w 0x6612480188037 0x6c00c844d02a9 0x2c0258005002e 0xad41124019800e)))) (q (q (q (w 0x1bc00c830b0612 0x1e003849d0016 0x28c00385c9093d 0xc40a74005800a) (w 0x128a003c0610246 0x12c0034005800a 0x2e0d385f0800f 0x161200cc6050009)) (q (w 0x184003808701b6 0xbe425440078096 0x118411084b68037 0xa2c18780a90047) (w 0x1400d82910526 0x180c04d401b8032 0xbe414585c109e2 0x11ac301846e805b))) (q (q (w 0x13ac30184e6805f 0xa5c14c802f0442 0x12f2017c28b061e 0x8c25c82950c06) (w 0x47c03f40238516 0x894235805f058a 0xc618782f708e6 0x91c00a8599098d)) (q (w 0x13d403582950372 0xc3c11082f709ce 0xa5403d40158516 0x8c0188015012a) (w 0xa2c016830f005e 0x5600d8019000a 0x170400685c90991 0x6417d82f909ae))))) (q (q (q (q (w 0x34258401b802a 0xbdc25f84b30b92 0x32c26d402385f6 0xb617d82f7008e) (w 0x132c08f828b01cd 0x8c01685c9051a 0x5400d82910526 0x26a00dc0050032)) (q (w 0x3426481750b66 0xbec26b85c105e6 0x3617c84f105f2 0x1c26a860309b1) (w 0x29c32740078516 0x131c2678079048e 0x8e2e482f705e6 0x8c260808d09a9))) (q (q (w 0xbec1798297000e 0x2642854007801a 0x5ac0bd827b0336 0x21c09a814d029e) (w 0x12c030812300e2 0x136414a802c8047 0x8c25984d50c06 0x1c145800d05f6)) (q (w 0x1400c80150036 0x362e484c6800f 0x180c2e482f70039 0x1c002828b001a) (w 0x12b425180190036 0xa7430184a6800b 0xb72003c28b093a 0x2ec1db83930b5e)))) (q (q (q (w 0x112c1ed400d8246 0xeac29484190426 0x35400384aa802b 0x1272003c0010542) (w 0x12ac000828b0066 0x600280070676 0x128a002c29f0069 0x1e19c80018002)) (q (w 0x12ba00cc5790959 0xaa4276401b85aa 0x96a00cc019054e 0x18ec0ed82070486) (w 0x1d427f85e907e2 0x102c0d781ab004a 0x542a6836d07fe 0x2b405d829304ba))) (q (q (w 0x11cc27a84f90096 0x3c18f40158002 0xa4c110830705e6 0x13d427c801509b6) (w 0xb64199852f09de 0x5615c84a4801f 0x14ba007c019001e 0x1314267801d8572)) (q (w 0xcca007c007001e 0xa4c0154023802a 0xd2c1d682bf0836 0x13e2012c0bb0276) (w 0x5c1ae402b8a5e 0xb62978472802f 0xeb408b839301bd 0x13c0298133019a)))))) (q (q (q (q (q (w 0x9409180c9001a 0xc1c2a982f309b6 0xa414980bb0002 0x8842a9400d82d6) (w 0xb400684e709ea 0x1c00a802b002e 0x3600780190046 0x133a007c01d0989)) (q (w 0x12b4006800f000e 0x3624e84ad06a2 0x10e2002c005094d 0x6e420e83e10aaa) (w 0x13e420885730012 0xfe2004c1c309ea 0xa12007c29f0176 0x181c00440158036))) (q (q (w 0xafc253829f001e 0xa7c004400f800a 0x54007852d09ea 0xbbc0994015800a) (w 0xfec31d83590112 0x1954010863d069e 0x2ec0d383fd07c2 0x129c022804f053e)) (q (w 0x14b200bc00502d6 0xa2c1538009001e 0x1c0028017002a 0x12741a8800d093e) (w 0x2bc0004005895a 0xd040004005800a 0x3600f84728013 0x17b2007c3410979)))) (q (q (q (w 0x17542dd4015815a 0x660d3859a802f 0x12aa00dc52f095d 0x194a004c0090bba) (w 0xbec00084ef0c1e 0xc03e8036803b 0x5540c7814700a2 0xe17d812f0ab6)) (q (w 0x161c1f980d90bc9 0x13d420885a30bde 0x7e14c81b90386 0x7400f85df0ca1) (w 0xbec00184f9097e 0xe00480050002 0x10840df81af002d 0x142c036803d06aa))) (q (q (w 0x2b4121836d06d6 0x18414980150bee 0xd0428f40178002 0x13d400b84730442) (w 0x4b200bc4ef0002 0x2b42c680d70462 0x4030804309f6 0x13bc00b800d002e)) (q (w 0x9c030803e801b 0x1241a98486802f 0x13ec14c8205010a 0x7c00b847306a2) (w 0x13e425f84db001a 0x10bc1aa8590801b 0x542fb824106d6 0x12a406480610002))))) (q (q (q (w 0x1274250845f05ee 0x140048003001a 0x24001800d0022 0xd040314011800a) (w 0x135c29785450032 0x168a00ac31b0002 0x170c057401787d2 0x32400b8001094e)) (q (w 0x5600680150952 0x91412182030731 0x244042800b01f6 0x168c12e85ef0072) (w 0x12e42e1800e8017 0x12cc297828b0016 0x3400880150976 0x1400080090006))) (q (q (w 0xa2c0094003800e 0x4001801b0013 0xa440094003800e 0x2e27a800100d2) (w 0x502001c0030959 0x14006c0030082 0x117c025849e800b 0xe00280b70006)) (q (w 0x4004852f09dd 0xd4414a84fa801f 0x4034800b0026 0x24297400b801e) (w 0xc00280010016 0xe256800d000e 0x1833f0001 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok790526 : (runProg 5 (evenMask 217) (s790526,get4 s790526 0) p790526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h42 h43 h48 h58 h59 h62 h64 h81 h92 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s790526 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u48 Z2016 48),Z3721,(R u1 Z5 1)⟩,⟨(R Z612 u92 92),(R Z2618 u59 59),Z3949,(R Z612 u92 92)⟩,⟨(R u21 Z1131 21),(R u121 Z3040 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1566,Z3491,Z1566,Z1566⟩⟩,⟨⟨Z151,Z2269,Z3784,Z151⟩,⟨(R u48 Z784 48),Z2665,(R u81 Z3986 81),(R u48 Z784 48)⟩,⟨Z1228,(R (R u126 (R Z3207 u122 122) 126) u128 128),Z1228,Z1228⟩,⟨(R (R Z1658 u92 92) u128 128),Z3524,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩,⟨⟨Z459,Z2382,Z3858,Z459⟩,⟨(R Z908 u17 17),(R (R Z2777 u53 53) u62 62),Z4034,(R Z908 u17 17)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u64 (R u48 Z3284 48) 64),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R Z1788 u33 33),Z3601,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨(R u43 Z522 43),Z2541,Z3922,(R u43 Z522 43)⟩,⟨(R Z1013 u28 28),Z2886,Z4072,(R Z1013 u28 28)⟩,⟨(R u21 Z1461 21),Z3384,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1906 37),Z3653,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2056,Z3756,(R u1 Z38 1)⟩,⟨(R Z640 u5 5),(R Z2645 u83 83),(R u81 Z3962 81),(R Z640 u5 5)⟩,⟨(R u21 Z1141 21),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1585,Z3500,Z1585,Z1585⟩⟩,⟨⟨Z163,(R u37 Z2278 37),Z3810,Z163⟩,⟨(R u48 Z792 48),Z2679,(R u81 Z4004 81),(R u48 Z792 48)⟩,⟨(R u57 Z1248 57),(R Z3237 u59 59),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z1727 42),Z3563,(R u42 Z1727 42),(R u42 Z1727 42)⟩⟩,⟨⟨(R u42 Z474 42),(R u48 (R u43 Z2389 43) 48),Z3864,(R u42 Z474 42)⟩,⟨Z945,Z2806,Z4043,Z945⟩,⟨Z1358,Z3321,Z1358,Z1358⟩,⟨(R Z1839 u44 44),Z3608,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z533,(R Z2563 u58 58),Z3928,Z533⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R Z2911 u128 128),Z4107,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1470,Z3424,Z1470,Z1470⟩,⟨(R u37 Z1912 37),Z3663,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3767,(R u1 Z45 1)⟩,⟨Z695,Z2650,Z3966,Z695⟩,⟨Z1182,Z3105,Z1182,Z1182⟩,⟨Z1606,Z3509,Z1606,Z1606⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2329,Z3825,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z809,Z2685,Z4017,Z809⟩,⟨Z1296,(R Z3261 u128 128),Z1296,Z1296⟩,⟨(R Z1735 u33 33),Z3570,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z480,(R u64 (R u48 Z2438 48) 64),Z3872,Z480⟩,⟨(R Z957 u17 17),(R Z2830 u53 53),Z4050,(R Z957 u17 17)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3328,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨Z1855,Z3632,Z1855,Z1855⟩⟩,⟨⟨Z566,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3937,Z566⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4141,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1526 u62 62),Z3439,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u37 Z1959 37),Z3696,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3776,(R u1 Z103 1)⟩,⟨Z777,Z2657,Z3977,Z777⟩,⟨Z1194,(R (R Z3129 u53 53) u62 62),Z1194,Z1194⟩,⟨(R (R Z1654 u92 92) u128 128),Z3517,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R u48 (R u42 Z2342 42) 48),Z3835,(R u1 Z408 1)⟩,⟨Z897,Z2690,Z4026,Z897⟩,⟨(R Z1313 u58 58),(R u64 (R u48 Z3274 48) 64),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u43 Z1773 43),Z3578,(R u43 Z1773 43),(R u43 Z1773 43)⟩⟩,⟨⟨Z515,(R u64 (R u48 Z2451 48) 64),Z3882,Z515⟩,⟨Z992,Z2859,Z4061,Z992⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z3339,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1879 37),Z3644,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2594,Z3943,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1081 21),(R u121 Z3027 121),Z4153,(R u21 Z1081 21)⟩,⟨(R u126 Z1545 126),Z3458,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u37 Z1971 37),Z3713,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u48 Z2022 48),Z3722,(R u1 Z9 1)⟩,⟨(R Z614 u92 92),(R Z2619 u59 59),Z3953,(R Z614 u92 92)⟩,⟨(R u21 Z1132 21),Z3052,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1571,Z3495,Z1571,Z1571⟩⟩,⟨⟨Z155,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3786,Z155⟩,⟨(R u48 Z786 48),Z2675,(R u81 Z3988 81),(R u48 Z786 48)⟩,⟨(R u57 Z1239 57),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1712,Z3525,Z1712,Z1712⟩⟩,⟨⟨(R u42 Z463 42),(R u48 (R u43 Z2383 43) 48),Z3859,(R u42 Z463 42)⟩,⟨Z941,(R (R Z2778 u53 53) u62 62),Z4035,Z941⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3317,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1818,Z3602,Z1818,Z1818⟩⟩,⟨⟨(R u43 Z528 43),Z2547,Z3923,(R u43 Z528 43)⟩,⟨(R Z1014 u28 28),Z2892,Z4075,(R Z1014 u28 28)⟩,⟨(R u21 Z1462 21),Z3399,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u37 Z1907 37),Z3656,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),Z3759,(R u1 Z39 1)⟩,⟨(R Z642 u5 5),Z2647,Z3963,(R Z642 u5 5)⟩,⟨(R u21 Z1143 21),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1586,Z3501,Z1586,Z1586⟩⟩,⟨⟨Z164,(R u37 Z2284 37),Z3813,Z164⟩,⟨(R u48 Z795 48),Z2681,(R u81 Z4010 81),(R u48 Z795 48)⟩,⟨(R u57 Z1251 57),(R Z3258 u128 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z1729 42),Z3564,(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨(R u42 Z475 42),(R u43 Z2394 43),Z3866,(R u42 Z475 42)⟩,⟨Z946,Z2811,Z4046,Z946⟩,⟨(R (R Z1363 u28 28) u59 59),Z3322,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z1842 u44 44),Z3612,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z544,(R Z2565 u58 58),Z3932,Z544⟩,⟨(R u21 Z1044 21),(R u57 Z2923 57),Z4110,(R u21 Z1044 21)⟩,⟨Z1500,Z3432,Z1500,Z1500⟩,⟨(R u37 Z1913 37),Z3665,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3773,(R u1 Z90 1)⟩,⟨Z734,Z2651,Z3969,Z734⟩,⟨Z1188,(R u57 Z3117 57),Z1188,Z1188⟩,⟨Z1609,Z3512,Z1609,Z1609⟩⟩,⟨⟨Z353,(R u48 (R u42 Z2330 42) 48),Z3829,Z353⟩,⟨Z815,Z2686,Z4018,Z815⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z3262 u128 128),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z3572,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩⟩,⟨⟨Z497,(R u48 Z2439 48),Z3875,Z497⟩,⟨(R Z962 u17 17),(R Z2832 u53 53),Z4053,(R Z962 u17 17)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z3331,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨Z1865,Z3635,Z1865,Z1865⟩⟩,⟨⟨Z567,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3939,Z567⟩,⟨(R u21 Z1077 21),(R u121 Z2935 121),Z4144,(R u21 Z1077 21)⟩,⟨Z1538,Z3441,Z1538,Z1538⟩,⟨(R u37 Z1960 37),Z3707,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3780,(R u1 Z104 1)⟩,⟨Z779,Z2659,Z3980,Z779⟩,⟨Z1195,(R u126 (R u121 Z3132 121) 126),Z1195,Z1195⟩,⟨(R (R Z1655 u92 92) u128 128),Z3519,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R u42 Z2347 42),Z3840,(R u1 Z414 1)⟩,⟨Z898,Z2691,Z4027,Z898⟩,⟨(R (R Z1314 u28 28) u58 58),(R u64 (R u48 Z3281 48) 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u43 Z1774 43),Z3579,(R u43 Z1774 43),(R u43 Z1774 43)⟩⟩,⟨⟨(R u43 Z516 43),(R u48 (R Z2457 u44 44) 48),Z3901,(R u43 Z516 43)⟩,⟨Z993,Z2862,Z4064,Z993⟩,⟨(R u21 Z1449 21),Z3341,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3645,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2604,Z3944,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1083 21),(R u121 Z3029 121),Z4164,(R u21 Z1083 21)⟩,⟨Z1553,Z3467,Z1553,Z1553⟩,⟨(R u37 Z1972 37),Z3715,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u48 Z2028 48),Z3724,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z618,(R (R Z2642 u83 83) u113 113),Z3954,Z618⟩,⟨(R u21 Z1133 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1572,Z3496,Z1572,Z1572⟩⟩,⟨⟨Z158,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3789,Z158⟩,⟨Z788,Z2676,(R u81 Z3994 81),Z788⟩,⟨(R u57 Z1242 57),(R u64 Z3220 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z1723 42),Z3545,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩,⟨⟨(R u42 Z469 42),(R u48 (R u43 Z2387 43) 48),Z3862,(R u42 Z469 42)⟩,⟨Z943,(R u126 Z2790 126),Z4038,Z943⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z3318,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z1819,Z3603,Z1819,Z1819⟩⟩,⟨⟨(R u43 Z531 43),Z2551,Z3924,(R u43 Z531 43)⟩,⟨(R Z1015 u28 28),(R Z2906 u128 128),Z4078,(R Z1015 u28 28)⟩,⟨(R u21 Z1464 21),Z3408,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨(R u37 Z1910 37),Z3658,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u42 Z2135 42),Z3762,(R u1 Z43 1)⟩,⟨(R Z643 u5 5),Z2648,Z3964,(R Z643 u5 5)⟩,⟨(R u21 Z1144 21),(R (R Z3102 u92 92) u122 122),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1589,Z3505,Z1589,Z1589⟩⟩,⟨⟨Z261,(R Z2299 u41 41),Z3817,Z261⟩,⟨(R u48 Z796 48),Z2682,(R u81 Z4012 81),(R u48 Z796 48)⟩,⟨(R Z1256 u17 17),(R Z3259 u128 128),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u42 Z1730 42),Z3568,(R u42 Z1730 42),(R u42 Z1730 42)⟩⟩,⟨⟨(R u42 Z478 42),(R u43 Z2395 43),Z3868,(R u42 Z478 42)⟩,⟨Z954,Z2813,Z4047,Z954⟩,⟨(R (R Z1364 u28 28) u59 59),Z3325,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R Z1843 u44 44),Z3613,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u107 107),(R Z2567 u58 58),Z3933,(R (R (R Z560 u67 67) u73 73) u107 107)⟩,⟨(R u21 Z1046 21),(R u57 Z2925 57),Z4111,(R u21 Z1046 21)⟩,⟨Z1511,Z3433,Z1511,Z1511⟩,⟨(R u101 Z1937 101),Z3668,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3774,(R u1 Z92 1)⟩,⟨Z748,Z2653,Z3973,Z748⟩,⟨Z1189,(R u57 Z3118 57),Z1189,Z1189⟩,⟨(R u64 Z1626 64),Z3514,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨Z370,(R u42 Z2336 42),Z3830,Z370⟩,⟨Z894,Z2687,Z4019,Z894⟩,⟨(R (R Z1311 u28 28) u58 58),(R u64 (R u48 Z3270 48) 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1765,Z3574,Z1765,Z1765⟩⟩,⟨⟨Z512,(R u64 (R u48 Z2443 48) 64),Z3880,Z512⟩,⟨Z989,Z2837,Z4057,Z989⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z3335,(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨Z1868,Z3639,Z1868,Z1868⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3940,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1078 21),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z4147,(R u21 Z1078 21)⟩,⟨(R u126 Z1539 126),Z3445,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u37 Z1969 37),Z3708,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3782,Z141⟩,⟨(R u48 Z781 48),Z2662,(R u81 Z3982 81),(R u48 Z781 48)⟩,⟨Z1206,(R (R u126 (R Z3205 u122 122) 126) u128 128),Z1206,Z1206⟩,⟨(R Z1656 u128 128),Z3521,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R u1 Z417 1),(R u126 Z2365 126),Z3841,(R u1 Z417 1)⟩,⟨Z899,Z2693,Z4030,Z899⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R u64 Z3282 64),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u43 Z1782 43),Z3589,(R u43 Z1782 43),(R u43 Z1782 43)⟩⟩,⟨⟨(R u43 Z519 43),(R u57 Z2490 57),Z3918,(R u43 Z519 43)⟩,⟨Z995,Z2863,Z4067,Z995⟩,⟨(R u21 Z1452 21),Z3351,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u101 Z1889 101),Z3651,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z595,(R Z2615 u59 59),Z3945,Z595⟩,⟨(R u21 Z1085 21),(R u121 Z3036 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1554,Z3488,Z1554,Z1554⟩,⟨(R u101 Z1999 101),Z3716,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2034,Z3733,(R u1 Z37 1)⟩,⟨Z622,(R (R Z2644 u83 83) u113 113),Z3960,Z622⟩,⟨(R u21 Z1140 21),(R (R Z3099 u122 122) u128 128),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1577,Z3498,Z1577,Z1577⟩⟩,⟨⟨Z161,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3792,Z161⟩,⟨(R u48 Z790 48),Z2678,(R u81 Z4002 81),(R u48 Z790 48)⟩,⟨(R u57 Z1245 57),Z3231,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z1726 42),Z3560,(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩,⟨⟨(R u42 Z472 42),(R u48 (R u43 Z2388 43) 48),Z3863,(R u42 Z472 42)⟩,⟨Z944,(R (R Z2802 u86 86) u117 117),Z4042,Z944⟩,⟨Z1341,Z3319,Z1341,Z1341⟩,⟨Z1822,Z3604,Z1822,Z1822⟩⟩,⟨⟨(R u43 Z532 43),(R Z2562 u58 58),Z3925,(R u43 Z532 43)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R Z2910 u128 128),Z4106,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨(R u21 Z1467 21),Z3412,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z1911 37),Z3661,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3763,(R u1 Z44 1)⟩,⟨Z671,Z2649,Z3965,Z671⟩,⟨(R u21 Z1145 21),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨Z1598,Z3508,Z1598,Z1598⟩⟩,⟨⟨(R Z326 u5 5),(R u101 Z2304 101),Z3823,(R Z326 u5 5)⟩,⟨Z806,Z2684,(R u81 Z4016 81),Z806⟩,⟨Z1288,(R Z3260 u128 128),Z1288,Z1288⟩,⟨(R u42 Z1732 42),Z3569,(R u42 Z1732 42),(R u42 Z1732 42)⟩⟩,⟨⟨(R u42 Z479 42),(R u43 Z2399 43),Z3871,(R u42 Z479 42)⟩,⟨Z956,(R Z2829 u53 53),Z4049,Z956⟩,⟨(R (R Z1365 u28 28) u59 59),Z3327,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R Z1844 u44 44),Z3620,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z565,(R (R Z2588 u113 113) u122 122),Z3936,Z565⟩,⟨(R u21 Z1050 21),(R u57 Z2927 57),Z4113,(R u21 Z1050 21)⟩,⟨(R Z1524 u62 62),Z3437,(R Z1524 u62 62),(R Z1524 u62 62)⟩,⟨(R u101 Z1939 101),Z3670,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u43 Z2188 43),Z3775,(R u1 Z102 1)⟩,⟨Z771,Z2654,Z3974,Z771⟩,⟨Z1193,(R u57 Z3124 57),Z1193,Z1193⟩,⟨(R Z1653 u92 92),Z3515,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨Z377,(R u48 (R u42 Z2340 42) 48),Z3833,Z377⟩,⟨Z896,Z2688,Z4022,Z896⟩,⟨(R (R Z1312 u28 28) u58 58),(R u64 (R u48 Z3272 48) 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u43 Z1770 43),Z3577,(R u43 Z1770 43),(R u43 Z1770 43)⟩⟩,⟨⟨Z513,(R u64 (R u48 Z2445 48) 64),Z3881,Z513⟩,⟨Z990,(R (R Z2855 u87 87) u117 117),Z4058,Z990⟩,⟨(R (R Z1390 u89 89) u92 92),Z3337,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u37 Z1873 37),Z3641,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z2593 u82 82) u122 122),(R u81 Z3942 81),(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1080 21),(R u121 Z3026 121),Z4150,(R u21 Z1080 21)⟩,⟨(R u126 Z1542 126),Z3449,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u37 Z1970 37),Z3712,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨Z149,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3783,Z149⟩,⟨Z782,Z2663,(R u81 Z3984 81),Z782⟩,⟨Z1226,(R (R u126 (R Z3206 u122 122) 126) u128 128),Z1226,Z1226⟩,⟨(R (R Z1657 u92 92) u128 128),Z3522,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨(R Z429 u41 41),(R (R Z2377 u106 106) u112 112),Z3854,(R Z429 u41 41)⟩,⟨(R Z906 u17 17),Z2753,Z4033,(R Z906 u17 17)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u64 (R u48 Z3283 48) 64),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u43 Z1785 43),Z3598,(R u43 Z1785 43),(R u43 Z1785 43)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u81 Z3921 81),(R u43 Z521 43)⟩,⟨(R Z1011 u28 28),Z2882,Z4071,(R Z1011 u28 28)⟩,⟨(R u21 Z1456 21),Z3359,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1895 101),Z3652,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z604,(R Z2616 u59 59),Z3946,Z604⟩,⟨(R u21 Z1130 21),(R u121 Z3038 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1558,Z3489,Z1558,Z1558⟩,⟨Z2011,Z3718,Z2011,Z2011⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p790526 ok790526)
