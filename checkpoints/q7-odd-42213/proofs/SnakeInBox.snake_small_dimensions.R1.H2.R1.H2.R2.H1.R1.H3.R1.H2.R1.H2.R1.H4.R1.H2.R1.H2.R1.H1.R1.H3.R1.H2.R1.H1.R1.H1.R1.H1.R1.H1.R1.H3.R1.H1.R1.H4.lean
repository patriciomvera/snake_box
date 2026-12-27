import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3539303) (lf 286727) (lf 286727)) (lf 4094009381) (lf 6241755205) (lf 69826438094895)) (node (node (lf 1171471) (lf 12215058486) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 8855446076609906966728) (lf 16980353213)) (node (node (lf 990879889489084556) (lf 1335403) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956091) (lf 1843297) (lf 3326211)) (node (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (lf 125907840344261) (lf 62129454227529) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 6376005711) (lf 111225898279995991999184976)) (node (node (lf 82209907356971112272592904) (lf 11275567144) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 170427993702438) (lf 136354006106264) (lf 140754603065534)) (node (node (lf 7010483411371519295630) (lf 126455112319016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115691405471) (lf 141302345375905) (lf 3195163)) (node (node (lf 127005875364007) (lf 15772467302) (lf 127005875364007) (lf 127005875364007)) (lf 127007486189767) (lf 136904835915977) (lf 3539273))) (node (node (node (lf 13355901063) (lf 3309947) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 92369580261406) (lf 100615985488019) (lf 100615985488019)) (lf 106115288604825) (lf 139103053766813) (lf 141304359002361)) (node (node (lf 123705863954589) (lf 136351656640566) (lf 123705863954589) (lf 123705863954589)) (lf 9371810785588751483038) (lf 13134550210374361710628) (lf 3375401)) (node (node (lf 97318121824393) (lf 16913465464) (lf 97318121824393) (lf 97318121824393)) (lf 12101532526851584983048) (lf 9150634525732254580904) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 100065222246416) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 101553901283135817486237712) (lf 206716776947816)) (node (node (lf 155037179559963) (lf 12214255651) (lf 155037179559963) (lf 155037179559963)) (lf 1548349) (lf 6376087583) (lf 141303956250849)) (node (node (lf 417827) (lf 15302418532) (lf 417827) (lf 417827)) (lf 106115557171377) (lf 1071984270166769830) (lf 3473717)) (node (lf 876591) (lf 647245) (lf 132507057823949) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 6241755149) (lf 140203907735783)) (node (node (lf 9961593105864873598982) (lf 15033630816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8855234388183685070992) (lf 22817767492) (lf 70927023824991)) (node (node (lf 1302559) (lf 16643981347) (lf 1302559) (lf 1302559)) (lf 35738356146207) (lf 53332689952801) (lf 3514795)) (node (node (lf 56627600613383) (lf 131956428636256) (lf 56627600613383) (lf 56627600613383)) (lf 1026932878649893058) (lf 57731139051561) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 7449731143) (lf 111225898279994892218925104)) (node (node (lf 6493974569610265067656) (lf 13423050824) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 6241869851) (lf 2105473)) (node (node (lf 8191210140077751713934) (lf 136350717116456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200686117047) (lf 9445746397716005126304) (lf 3522847)) (node (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1035937878814244998) (lf 132506789388489) (lf 3260747))) (node (node (node (lf 40133315338247) (lf 3383707) (lf 40133315338247) (lf 40133315338247)) (lf 1450033) (lf 53331750412361) (lf 1007715)) (node (node (lf 101715631349911) (lf 109961766567966) (lf 101715631349911) (lf 101715631349911)) (lf 1116998273120780456) (lf 139103053652125) (lf 141304358969585)) (node (node (lf 123708011454623) (lf 109964048269376) (lf 123708011454623) (lf 123708011454623)) (lf 35738356162593) (lf 1892455) (lf 3506473)) (node (lf 128105521160357) (lf 119311039013063) (lf 893035) (lf 3490135))) (node (node (node (lf 110511187435657) (lf 125353990062096) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 114912858284177) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 1597475) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 105785658228184424664121374) (lf 9482770506747171700928)) (node (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (lf 9445602264933595545776) (lf 1908841) (lf 3408183)) (node (lf 1433773) (lf 1695949) (lf 132507057627309) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 14832738501) (lf 140203907735727)) (node (node (lf 96217938911367) (lf 1925272) (lf 96217938911367) (lf 96217938911367)) (lf 3959873587) (lf 2801734) (lf 14093889002893577404510)) (node (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 69823216705591) (lf 12987084341976450695200) (lf 3178761)) (node (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 66527500509225) (lf 3211591))) (node (node (node (lf 9666409167489381498887) (lf 3473785) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 7449468943) (lf 100949364644900102929432590) (lf 141303419363537)) (node (node (lf 7674638256168252833928) (lf 1278059) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352037526) (lf 14967070875) (lf 70927023743073)) (node (node (lf 53330676293663) (lf 13087719478) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 13060772241828668530722) (lf 3326241)) (node (node (lf 26940786663433) (lf 16644923512) (lf 26940786663433) (lf 26940786663433)) (lf 57729259987013) (lf 128108474212521) (lf 3457359))) (node (node (node (lf 1188989885118226438) (lf 3506559) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 35737416622097) (lf 53331750395977) (lf 2072825)) (node (node (lf 119309428007063) (lf 10604077086) (lf 119309428007063) (lf 119309428007063)) (lf 4094124083) (lf 6510338139) (lf 141304358904001)) (node (node (lf 123705863938193) (lf 12885778496) (lf 123705863938193) (lf 123705863938193)) (lf 11806492703664705601584) (lf 13208364209916567371846) (lf 3244331)) (node (lf 6789194545579406164104) (lf 128107132035209) (lf 1941739) (lf 3342685))) (node (node (node (lf 147339658756109) (lf 136349106503696) (lf 147339658756109) (lf 147339658756109)) (lf 132503030849681) (lf 132505178579145) (lf 8255135803)) (node (node (lf 102815008776339) (lf 15033172003) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472877) (lf 123710025097375) (lf 9482761497348356702400)) (node (node (lf 10773348923201055662114) (lf 125357748158536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9445602263833815416992) (lf 57731273498665) (lf 3359035)) (node (lf 1532079) (lf 1794255) (lf 9298226494919463764140) (lf 3457381)))) (node (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 1187857) (lf 17046896766) (lf 1187857) (lf 1187857)) (lf 169328817618980) (lf 136904298930329) (lf 14093884496544365527102)) (node (node (lf 122606218076311) (lf 13087604776) (lf 122606218076311) (lf 122606218076311)) (lf 69823216672799) (lf 141302345490641) (lf 3178765)) (node (node (lf 100616656707719) (lf 136354743648356) (lf 100616656707719) (lf 100616656707719)) (lf 56629748359175) (lf 128108608659625) (lf 3408201))) (node (node (node (lf 13355786375) (lf 3195259) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 14027448463) (lf 141303419314353)) (node (node (lf 100615582834835) (lf 2064540) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184567) (lf 6510321741) (lf 70926621089857)) (node (node (lf 1297089473536073758) (lf 126456051843126) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 140200551833775) (lf 57731139018789) (lf 3211559)) (node (node (lf 10920940892388331929608) (lf 17047576702) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 57729796874309) (lf 136904835670185) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 10470162448) (lf 92919001325703) (lf 92919001325703)) (lf 62125695672361) (lf 53331750363153) (lf 206716776947816)) (node (node (lf 972878684850667656) (lf 16912728094) (lf 972878684850667656) (lf 972878684850667656)) (lf 12819341499) (lf 8523620447) (lf 141304224751809)) (node (node (lf 123708011454617) (lf 16913006656) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421873) (lf 128108608413863) (lf 3457327)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 62129722662957) (lf 3375457))) (node (node (node (lf 95118293049477) (lf 10604445726) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766673) (lf 132506252353737) (lf 141304224653533)) (node (node (lf 981886983952621714) (lf 15435874339) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429847708) (lf 1008928926708908190) (lf 3227907)) (node (node (lf 774711505958748292) (lf 131954818023496) (lf 774711505958748292) (lf 774711505958748292)) (lf 5167980613) (lf 66527500755017) (lf 3162431)) (node (lf 1417261) (lf 1679437) (lf 69826572574799) (lf 3408231))))) (node (node (node (node (node (lf 17314365446) (lf 3342697) (lf 17314365446) (lf 17314365446)) (lf 3020201997) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 17043571204103) (lf 12886147136) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607889) (lf 8265082710607389065360) (lf 1153060608667254972)) (node (node (lf 990895282853224602) (lf 1925283) (lf 990895282853224602) (lf 990895282853224602)) (lf 35738356211759) (lf 53332690051153) (lf 3350935)) (node (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342661) (lf 62129454227497) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 7449747535) (lf 111225898279995991999184944)) (node (node (lf 82209907429028706310520840) (lf 12215091254) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 170428463505446) (lf 1794139) (lf 140754602934462)) (node (node (lf 8191075032088930599054) (lf 11275165736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200686117051) (lf 9445746397716005191888) (lf 3277083)) (node (node (lf 127005875298439) (lf 131956831289446) (lf 127005875298439) (lf 127005875298439)) (lf 127007083520135) (lf 136904835915945) (lf 3162443))) (node (node (node (lf 13356032135) (lf 3342715) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 16040714383) (lf 9445818464107209818288)) (node (node (lf 100615985488007) (lf 100066161770526) (lf 100615985488007) (lf 100615985488007)) (lf 136902151184553) (lf 139103322218701) (lf 141304359002353)) (node (node (lf 88521357598865) (lf 16912924726) (lf 88521357598865) (lf 88521357598865)) (lf 1581121) (lf 13134568224772871192612) (lf 3408169)) (node (node (lf 128104984289447) (lf 139654620758136) (lf 128104984289447) (lf 128104984289447)) (lf 12101532530700077023240) (lf 9150666052579047833768) (lf 3408215))) (node (node (node (lf 110511187370117) (lf 105562780467216) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446929) (lf 101553901350691461298487312) (lf 206716776947816)) (node (node (lf 155037179789339) (lf 12215148598) (lf 155037179789339) (lf 155037179789339)) (lf 4362575931) (lf 8523604047) (lf 141303956250817)) (node (node (lf 811043) (lf 15436636262) (lf 811043) (lf 811043)) (lf 141300197728433) (lf 127558852591782) (lf 3506485)) (node (lf 483363) (lf 745549) (lf 132507057823917) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 14027432133) (lf 132507192058063)) (node (node (lf 87420906365063) (lf 15302066276) (lf 87420906365063) (lf 87420906365063)) (lf 8855301943827497320592) (lf 22952001606) (lf 70927023595583)) (node (node (lf 10551960982613844549658) (lf 16644333688) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 69823350956079) (lf 70925010313297) (lf 3547567)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 918844288368394372) (lf 66528037642313) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 5302181903) (lf 132507192107241)) (node (node (lf 7674566190327676371080) (lf 15033663584) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 855785096552431766) (lf 8255168603) (lf 70927023808625)) (node (node (lf 1318945) (lf 16912810024) (lf 1318945) (lf 1318945)) (lf 106115691307167) (lf 9445746397715736690848) (lf 3178785)) (node (node (lf 1384489) (lf 16107044971) (lf 1384489) (lf 1384489)) (lf 1035941177349128326) (lf 132506789388457) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 3408255) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 62127843434569) (lf 1007667)) (node (node (lf 119307817394327) (lf 123155906297886) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424628641944) (lf 1135030266232520908) (lf 141304358969569)) (node (node (lf 88521223381137) (lf 123158187999296) (lf 88521223381137) (lf 88521223381137)) (lf 35738221944865) (lf 57731273252903) (lf 3522857)) (node (lf 128105521225897) (lf 128107668906183) (lf 909419) (lf 3539287))) (node (node (node (lf 110512261177481) (lf 126453501706256) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 132506252353743) (lf 1153058409375531192)) (node (node (lf 102814874558611) (lf 1597603) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 140202833862875) (lf 9482770506747171569856)) (node (node (lf 3020234789) (lf 2064579) (lf 3020234789) (lf 3020234789)) (lf 9445602264933595545760) (lf 62129454243941) (lf 3473719)) (node (lf 1417379) (lf 1679555) (lf 139104127590605) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 15906480325) (lf 140203773452495)) (node (node (lf 113810124955783) (lf 16107372656) (lf 113810124955783) (lf 113810124955783)) (lf 499763) (lf 22952001606) (lf 14093889002893577404478)) (node (node (lf 122606352326807) (lf 17046986878) (lf 122606352326807) (lf 122606352326807)) (lf 69823216705567) (lf 12987084341976450596896) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 15301697636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5302198343) (lf 108807456308923179341512744) (lf 3293511))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (lf 91277957943850287122137102) (lf 14027448519) (lf 132507057856721)) (node (node (lf 10403111059) (lf 1925276) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 122060556427418) (lf 70927023743041)) (node (node (lf 53330676293649) (lf 109963377180726) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866551) (lf 1876069) (lf 3178789)) (node (node (lf 10920688686960707141640) (lf 2064491) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 40136939708425) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 1188989886728839174) (lf 3539327) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 62126769446959) (lf 62127843418185) (lf 2040037)) (node (node (lf 828750302635278472) (lf 15771877406) (lf 828750302635278472) (lf 828750302635278472)) (lf 8254890043) (lf 69825498701915) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 15772155968) (lf 123708011454621) (lf 123708011454621)) (lf 11806492703664705601568) (lf 13208364209916567371814) (lf 3260715)) (node (lf 8560118009301034123428) (lf 128107668906121) (lf 1958123) (lf 3211615))) (node (node (node (lf 86321394720901) (lf 16912613392) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 114912724066449) (lf 13946306040904549089338)) (node (node (lf 120409073901723) (lf 15033720928) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472861) (lf 140202833862815) (lf 3162371)) (node (node (lf 95119098552453) (lf 126457259802696) (lf 95119098552453) (lf 95119098552453)) (lf 1614019) (lf 66528037642343) (lf 3178813)) (node (lf 1925295) (lf 1925327) (lf 1957999) (lf 3506533)))) (node (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 18143082831881) (lf 10604478494) (lf 18143082831881) (lf 18143082831881)) (lf 1499191) (lf 136903761928345) (lf 141304358887615)) (node (node (lf 105014032031887) (lf 109962437656616) (lf 105014032031887) (lf 105014032031887)) (lf 96111964126363120197550110) (lf 141302345474265) (lf 3211535)) (node (node (lf 127005875314855) (lf 16913301604) (lf 127005875314855) (lf 127005875314855)) (lf 6912860231) (lf 136905372803303) (lf 3424585))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 14966972615) (lf 141303419117745)) (node (node (lf 87421443301511) (lf 17046929534) (lf 87421443301511) (lf 87421443301511)) (lf 101717107875993) (lf 1567305453124927564) (lf 70926620958785)) (node (node (lf 88521357631641) (lf 12214689846) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 59930162274341) (lf 3227943)) (node (node (lf 10920940892388331913224) (lf 136355548954736) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 57729796874249) (lf 9150666052579048063176) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 86871082516496) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446957) (lf 62127843385361) (lf 206716776947816)) (node (node (lf 7969822190145161576584) (lf 139648580960286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107355) (lf 6510338079) (lf 141304224686305)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 131407143297191) (lf 3178801)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 13429734148749316948012) (lf 3408225))) (node (node (node (lf 112710479093893) (lf 1245219) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607917) (lf 123709085524113) (lf 141304224522429)) (node (node (lf 103914386186381) (lf 15436374118) (lf 103914386186381) (lf 103914386186381)) (lf 1564735) (lf 1144037465621479582) (lf 3252619)) (node (node (lf 1026915284316102818) (lf 136352864600136) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 6778593349) (lf 66527500754985) (lf 3326271)) (node (lf 3288703013) (lf 5436448837) (lf 69826572574767) (lf 3424615))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 5167947789) (lf 110621361578709332567638062)) (node (node (lf 25840603766799) (lf 1597592) (lf 25840603766799) (lf 25840603766799)) (lf 7084346957107568115856) (lf 8855378520966094717072) (lf 2089087)) (node (node (lf 990895282651873420) (lf 16107044899) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738356211743) (lf 70925010329693) (lf 3416479)) (node (node (lf 30239321546759) (lf 15033262176) (lf 30239321546759) (lf 30239321546759)) (lf 125907571875973) (lf 66527500738633) (lf 3506497))) (node (node (node (lf 882795696314450053) (lf 3539315) (lf 882795696314450053) (lf 882795696314450053)) (lf 4228259887) (lf 5436465167) (lf 111225344864161882050265136)) (node (node (lf 82209907429036952849072140) (lf 12886179904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1396149973036711974) (lf 6376104027) (lf 1153061708313116862)) (node (node (lf 8191210140627843104918) (lf 15771959336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 8302034753247350751392) (lf 3326235)) (node (node (lf 6715398561535624495238) (lf 136354877866086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007486173319) (lf 128108608430249) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 8781650092566125265038) (lf 9445818464106941382832)) (node (node (lf 819742003734659206) (lf 105563719991326) (lf 819742003734659206) (lf 819742003734659206)) (lf 136902151184537) (lf 123709890863261) (lf 141304359002337)) (node (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 35738356260897) (lf 13134568226422339960868) (lf 3424553)) (node (node (lf 101716168335497) (lf 17047715966) (lf 101716168335497) (lf 101716168335497)) (lf 12101532530700077006856) (lf 9150666052578913616040) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 13087408144) (lf 110512261111941) (lf 110512261111941)) (lf 91882494649641645491191824) (lf 123709085573321) (lf 17249018073)) (node (node (lf 87421711769747) (lf 12885426211) (lf 87421711769747) (lf 87421711769747)) (lf 4362575917) (lf 6375989279) (lf 141303956119745)) (node (node (lf 1351843) (lf 1925315) (lf 1351843) (lf 1351843)) (lf 141300197695665) (lf 1071984270166769830) (lf 3522869)) (node (lf 876603) (lf 745551) (lf 139104396091597) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 14832771277) (lf 132507192058031)) (node (node (lf 96217938927759) (lf 15436284006) (lf 96217938927759) (lf 96217938927759)) (lf 450611) (lf 22952001606) (lf 69827243532351)) (node (node (lf 86441664369572614550798350) (lf 2064419) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 69823350956063) (lf 12987084341976450695248) (lf 3383707)) (node (node (lf 56628540137479) (lf 16913268832) (lf 56628540137479) (lf 56628540137479)) (lf 1026930679425286276) (lf 66528037642281) (lf 3227973))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (lf 4228243471) (lf 7449862223) (lf 132507192107217)) (node (node (lf 7674638256168252850316) (lf 15302099044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465954168998) (lf 12765696389844770185242) (lf 70927023808609)) (node (node (lf 35736342749201) (lf 139649252048936) (lf 35736342749201) (lf 35736342749201)) (lf 140200686117039) (lf 9445746396616225063072) (lf 3211553)) (node (node (lf 26940786663461) (lf 16108052592) (lf 26940786663461) (lf 26940786663461)) (lf 1646665) (lf 136904835899593) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (lf 26941189333009) (lf 62128917192783) (lf 811059)) (node (node (lf 101715094462601) (lf 125354929586206) (lf 101715094462601) (lf 101715094462601)) (lf 1531963) (lf 1135028616763637916) (lf 141304358969537)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 70922862567473) (lf 56631493189671) (lf 3162411)) (node (lf 128104984289417) (lf 119311039013061) (lf 876643) (lf 3391835))) (node (node (node (lf 110512261243017) (lf 15771762704) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783057) (lf 123709085573265) (lf 8523833435)) (node (node (lf 120407060603027) (lf 13422362659) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021021) (lf 123710025195679) (lf 9482770506746634698944)) (node (node (lf 6778331173) (lf 17047249022) (lf 6778331173) (lf 6778331173)) (lf 9445602264933595480224) (lf 66527500755045) (lf 3506487)) (node (lf 1532077) (lf 1794253) (lf 8855504637150434525356) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 13758931085) (lf 140203773452463)) (node (node (lf 113811198828687) (lf 16644243576) (lf 113811198828687) (lf 113811198828687)) (lf 417829) (lf 136904298930377) (lf 14093889002893577273406)) (node (node (lf 87421577519247) (lf 100066832859176) (lf 87421577519247) (lf 87421577519247)) (lf 34638307647519) (lf 12987084341976316379168) (lf 3227913)) (node (node (lf 100617059377319) (lf 15772450916) (lf 100617059377319) (lf 100617059377319)) (lf 6912811079) (lf 132506789404901) (lf 3342663))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 14966989007) (lf 132507057856689)) (node (node (lf 10335994003) (lf 16107405424) (lf 10335994003) (lf 10335994003)) (lf 106115288719529) (lf 1810525) (lf 70927023611969)) (node (node (lf 1297071879269629968) (lf 123157516910646) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 140200551866527) (lf 59930162520133) (lf 3227941)) (node (node (lf 10920940892388331929636) (lf 2064619) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 57729796874311) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 84122371432583) (lf 3342721) (lf 84122371432583) (lf 84122371432583)) (lf 35737416605737) (lf 62128917192781) (lf 2072805)) (node (node (lf 972865490711134344) (lf 131951999451166) (lf 972865490711134344) (lf 972865490711134344)) (lf 8254906427) (lf 53332690034719) (lf 141304224751857)) (node (node (lf 106113677861009) (lf 131954281152576) (lf 106113677861009) (lf 106113677861009)) (lf 11806492703664705503264) (lf 13208337187768711561254) (lf 3309867)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 1941613) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 132506252353741) (lf 17249050845)) (node (node (lf 981871590655615122) (lf 15301640227) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905906333) (lf 140202699612319) (lf 3187075)) (node (node (lf 125905692598437) (lf 13422649416) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 62129454243913) (lf 3244349)) (node (lf 1925307) (lf 1925339) (lf 69826572574823) (lf 3539301)))) (node (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 1695823) (lf 62129856946257)) (node (node (lf 26939175854089) (lf 1277987) (lf 26939175854089) (lf 26939175854089)) (lf 1396149973036711974) (lf 136354476007624) (lf 141304358756543)) (node (node (lf 122606218076303) (lf 123156577386536) (lf 122606218076303) (lf 122606218076303)) (lf 96114251522628260181950494) (lf 141302345474257) (lf 3244303)) (node (node (lf 127004935774343) (lf 139653278580836) (lf 127004935774343) (lf 127004935774343)) (lf 6912794631) (lf 132506789404873) (lf 3457353))) (node (node (node (lf 13355835527) (lf 3244411) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 16040714439) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 10603487262) (lf 100615985504407) (lf 100615985504407)) (lf 136901614297257) (lf 139103322218715) (lf 70926084087873)) (node (node (lf 88521357631633) (lf 15772074038) (lf 88521357631633) (lf 88521357631633)) (lf 140200551768223) (lf 13134568226422340206660) (lf 3309863)) (node (node (lf 97318121824421) (lf 16913399920) (lf 97318121824421) (lf 97318121824421)) (lf 12101532530700077023300) (lf 9150666052579048063144) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 9663963152) (lf 84122371432581) (lf 84122371432581)) (lf 35737416572945) (lf 62128917192721) (lf 25233981561)) (node (node (lf 972878685320454280) (lf 11274616867) (lf 972878685320454280) (lf 972878685320454280)) (lf 12819325083) (lf 69825498701855) (lf 141304224686273)) (node (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (lf 106115691323553) (lf 130857454854342) (lf 3375413)) (node (lf 385069) (lf 8560262142083443769480) (lf 13429720636300764741676) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 1335448) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 132505178546321) (lf 16980484317)) (node (node (lf 121506572230797) (lf 876579) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244535) (lf 1144037465621381278) (lf 3260675)) (node (node (lf 1026915284114751620) (lf 16913072200) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6778626117) (lf 57731273269289) (lf 3350935)) (node (lf 4094042157) (lf 6241787981) (lf 69826438291535) (lf 3457383))))) (node (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 4094009357) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 9961593097067841052678) (lf 13423018056) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 8855301943827497320616) (lf 761925) (lf 70927023825007)) (node (node (lf 990895282853224588) (lf 16107462768) (lf 990895282853224588) (lf 990895282853224588)) (lf 69823350956087) (lf 53332690051105) (lf 3449251)) (node (node (lf 56628540153895) (lf 15772418144) (lf 56628540153895) (lf 56628540153895)) (lf 125907840311429) (lf 66527500738601) (lf 3522881))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 6375989319) (lf 111225898279995991730552880)) (node (node (lf 114908697059465) (lf 1597596) (lf 114908697059465) (lf 114908697059465)) (lf 105015777091751) (lf 8255152219) (lf 140203706269886)) (node (node (lf 8191210140627843072142) (lf 131952670539816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372703) (lf 9445746397716005191840) (lf 3359007)) (node (node (lf 8486285992611741450374) (lf 16913317990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 927851487757353094) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 88520954929289) (lf 13087522846) (lf 88520954929289) (lf 88520954929289)) (lf 136901614182553) (lf 139103322218653) (lf 141304359002305)) (node (node (lf 123705863954585) (lf 13087801408) (lf 123705863954585) (lf 123705863954585)) (lf 70922862583869) (lf 1062977070777794724) (lf 3457321)) (node (lf 128104447402121) (lf 119310502125765) (lf 1925227) (lf 3473751))) (node (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 132505178595529) (lf 17249018041)) (node (node (lf 102815008792731) (lf 12886237248) (lf 102815008792731) (lf 102815008792731)) (lf 1423172670715281452) (lf 8523603999) (lf 141303419248833)) (node (node (lf 1368227) (lf 16107724912) (lf 1368227) (lf 1368227)) (lf 7121298999747529801888) (lf 130857387475110) (lf 3359031)) (node (lf 10994736881380318609442) (lf 1486246157188972620) (lf 139104396091565) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 15906513101) (lf 140203907735759)) (node (node (lf 113810124972175) (lf 1245291) (lf 113810124972175) (lf 113810124972175)) (lf 483379) (lf 2801758) (lf 69826438225983)) (node (node (lf 10551960982613844549646) (lf 2064547) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 34638576148511) (lf 12986944728738600452128) (lf 3457287)) (node (node (lf 88858040197222780681601030) (lf 139653010145376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1026932878448541828) (lf 62129453998121) (lf 3342661))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 6375989263) (lf 132507192107185)) (node (node (lf 7674638256168252850312) (lf 15436316774) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 104465954168982) (lf 14967087323) (lf 70927023808577)) (node (node (lf 53328528793617) (lf 105565330604086) (lf 53328528793617) (lf 53328528793617)) (lf 140200686117023) (lf 6913040483) (lf 3244321)) (node (node (lf 22542605918217) (lf 16643981419) (lf 22542605918217) (lf 22542605918217)) (lf 44535120453701) (lf 136904835899561) (lf 3359055))) (node (node (node (lf 1188972292932182022) (lf 3473791) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 62125695688745) (lf 53331750412305) (lf 203417839222834)) (node (node (lf 119307280507017) (lf 126454441230366) (lf 119307280507017) (lf 119307280507017)) (lf 4228358203) (lf 1826911) (lf 141304358904033)) (node (node (lf 123705863938201) (lf 126456722931776) (lf 123705863938201) (lf 123705863938201)) (lf 11806208975238779502624) (lf 61029808136231) (lf 3195179)) (node (lf 128105521160329) (lf 128107668971721) (lf 1007723) (lf 3178845))) (node (node (node (lf 7379454313395251101828) (lf 131951059927056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 123709085556937) (lf 8523833403)) (node (node (lf 120409073885339) (lf 13423108168) (lf 120409073885339) (lf 120409073885339)) (lf 106115557073053) (lf 140202833862863) (lf 9482770504547611443392)) (node (node (lf 6778363941) (lf 123158724870216) (lf 6778363941) (lf 6778363941)) (lf 9445602264933327044768) (lf 57731273498697) (lf 3522871)) (node (lf 1925293) (lf 1925325) (lf 9298240007368015970476) (lf 3391845)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 927837190414786694) (lf 2064536) (lf 927837190414786694) (lf 927837190414786694)) (lf 499749) (lf 123709622395033) (lf 14093889002892771967038)) (node (node (lf 105014032031895) (lf 105564391079976) (lf 105014032031895) (lf 105014032031895)) (lf 69823216672815) (lf 141302345490649) (lf 3326217)) (node (node (lf 127005338443943) (lf 131956697071716) (lf 127005338443943) (lf 127005338443943)) (lf 4899528711) (lf 136904835916005) (lf 3375433))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 16040730831) (lf 132507057660081)) (node (node (lf 87421443301523) (lf 16644276344) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719513) (lf 6510321755) (lf 70926621089889)) (node (node (lf 1297089471455674384) (lf 125356540198966) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 105015642808479) (lf 55531981545509) (lf 3309861)) (node (node (lf 10920940888539839889416) (lf 17046683755) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 44535120453641) (lf 132506789159081) (lf 3375445))) (node (node (node (lf 110510650499207) (lf 10201726992) (lf 110510650499207) (lf 110510650499207)) (lf 26941055115281) (lf 62128917192777) (lf 2039929)) (node (node (lf 972878685320454294) (lf 136350046027806) (lf 972878685320454294) (lf 972878685320454294)) (lf 94905178124558541550665754) (lf 6510338127) (lf 141304224751841)) (node (node (lf 123705863905425) (lf 136352327729216) (lf 123705863905425) (lf 123705863905425)) (lf 11806492703664571285536) (lf 13208364209916567142438) (lf 3326251)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 62129722662989) (lf 3342687))) (node (node (node (lf 112710479126669) (lf 1278104) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833321) (lf 123709085556881) (lf 17249050813)) (node (node (lf 981886983818403986) (lf 15302156388) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135012671898730668) (lf 140202699514015) (lf 3195139)) (node (node (lf 125905424130181) (lf 15772221512) (lf 125905424130181) (lf 125905424130181)) (lf 1613893) (lf 62129454243881) (lf 3277117)) (node (lf 1053944579064430754) (lf 1053962173398220994) (lf 62129856897071) (lf 3359079)))) (node (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 5436465223) (lf 62129856946225)) (node (node (lf 44533509398543) (lf 1335452) (lf 44533509398543) (lf 44533509398543)) (lf 170428463505458) (lf 136354476007576) (lf 140754603065566)) (node (node (lf 122608365592727) (lf 125355600674856) (lf 122608365592727) (lf 122608365592727)) (lf 106115691405495) (lf 141302345441489) (lf 3522833)) (node (node (lf 100617059360903) (lf 15435915366) (lf 100617059360903) (lf 100617059360903)) (lf 12027736546106405347334) (lf 132506789404841) (lf 3490121))) (node (node (node (lf 11208417415) (lf 3277179) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 13893165199) (lf 9445818464107210014896)) (node (node (lf 100615582834823) (lf 10940039198) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 123709890977949) (lf 14167680482237615964224)) (node (node (lf 106113677910173) (lf 131953610063926) (lf 106113677910173) (lf 106113677910173)) (lf 7084410014100092207262) (lf 13134568226422340206628) (lf 3326247)) (node (node (lf 101716705222823) (lf 139654083887216) (lf 101716705222823) (lf 101716705222823)) (lf 12101424440460528091144) (lf 8855486620552901755048) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 10939924496) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 101553310987325458780586000) (lf 25233924200)) (node (node (lf 155035032076315) (lf 11275624488) (lf 155035032076315) (lf 155035032076315)) (lf 104466222637210) (lf 8523604059) (lf 141304224555201)) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (lf 141300197744817) (lf 130857454854310) (lf 3391797)) (node (lf 385059) (lf 8560262142083443753096) (lf 139104396091621) (lf 3473761))) (node (node (node (lf 918828891648401540) (lf 11275534376) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607913) (lf 132506252353681) (lf 16980484285)) (node (node (lf 846764701413228684) (lf 1925155) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356244511) (lf 1144036915530023070) (lf 3293443)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 1459221259950293061) (lf 66528037642341) (lf 3375425)) (node (lf 7315267629) (lf 7315529805) (lf 69826438291503) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ca4e3c3cf0901 0xe5424546738b9e 0xe6c26b848a9393 0x273641787dc9397) (w 0xc8e191832d03ed 0x5a4e7c5a507b1 0x1fba4e8c05b00c6 0x275640a89d3908a)) (q (w 0x1f024ebc41500fd 0x276e3cb89d99092 0xaca4eec8490ecd 0x7dc19c86a10482) (w 0x277e34182ed05ea 0x79c18b81810539 0x1bec399875102e2 0xc37986f90dea))) (q (q (w 0x7140e0836693c3 0x2796123809693c7 0x279e35985f50d25 0x40408382db01f1) (w 0x1a54325829e81f3 0x1c1c384884d0eda 0xfda383c7c50f92 0xa7a384c4f109da)) (q (w 0x212442349e9851a 0x27b6383848e93d7 0xa9c0d449ef89ce 0xb1c48b49f1847a) (w 0x1b5c4a549f392ae 0x1b944ac49f58db2 0x23624fac9f5131a 0x27de4c689590292)))) (q (q (q (w 0x7da4fcc14701b5 0x1542190c3210656 0x12644b7432b8a5e 0x125c4bd49fb8936) (w 0x22224fdc9fb1316 0x27ec44a8887092a 0x1f0442487b693f7 0x27fe422878093fb)) (q (w 0x2562500c2c513e5 0x256a366c6cd0d82 0x1b6636689c50db2 0x27cc50082c11251) (w 0x5640a288ca93e7 0x280e42487d89403 0x20843274a05908e 0x1aec28948218e1a))) (q (q (w 0x28263578694940f 0x255a505c5730c4d 0x1b644e089c30d8e 0x1ff440d87c6941b) (w 0x284630486a0941f 0x19aa509c33b0555 0xcec1574a158b72 0x286642287b8942f)) (q (w 0x16c44a64a1b8fb6 0x24ba50ec9171292 0x245250fc9170576 0x287e50f82b70582) (w 0x220443f82b51105 0x280c3e04a21943e 0x122a511c50f1407 0x66c2b14a259406))))) (q (q (q (q (w 0x1f863f187e0944f 0x22524ffc9ff0ebd 0x27cc43f88830586 0x252424b894a93e7) (w 0x25fc24b898e9453 0x28b618386949457 0x1dfa022c19d0089 0x15b44c04a2f9092)) (q (w 0x1c8641d87209463 0x482519c14d1135 0x16cc33541218276 0x28de13981f6946b) (w 0x28e645282c11141 0x28ee46282c11181 0xa72091c13b0245 0x11e42964a3d8ece))) (q (q (w 0x22a424b88aa947f 0x290e42488129483 0x1eaa522c5df0d05 0x79c1f387550faa) (w 0x10ae215848a948f 0x29260a2832f06dd 0x1d5e0f387030ead 0x292e3af88451055)) (q (w 0x228a526c64d0a81 0xf72527c8a10576 0x7da528c3db0816 0x21143af4a538416) (w 0x242c4b4801694ab 0x248c15d893a92d3 0xaec163894094af 0x13242f2868294b3)))) (q (q (q (w 0x1fc440d87ba94b7 0x297e50d851494bb 0x2986449857f1115 0x211a531c33303ed) (w 0x1f8c3de4a2f945e 0x53c0a6894a8f7b 0x53c09d88ca94cb 0x5940b381d694cf)) (q (w 0x29ae2ea868294d3 0x1e0c536c82f1059 0xd54538c65b14df 0x29d642487f694e7) (w 0x18fa53bc66d0d29 0x9dc0ec4a798bbe 0x1d563aa81e694f7 0x29f60a384f30a55))) (q (q (w 0x18f2521ca43108d 0x82c14544138826 0x2a060cd82b094ff 0x10ec257841107ed) (w 0x29fa541c52b0a5a 0xaac0ec81d70672 0x3b42594a7f8336 0x2a1613b81da81db)) (q (w 0x2a1e2f382770c8d 0x2a2638687c1091d 0x2a362898a8b8fb2 0x231e45f88c7002d) (w 0x16dc0ed82170c7d 0x2fc05c8016842f 0x2a4626c8a8c951f 0x2a4e2db827f03b1)))))) (q (q (q (q (q (w 0x2a3e4b68a8f1289 0x2a560a682f306e1 0x37254bc06901a9 0x2a6e0958a99808e) (w 0x2a7611e823506cd 0x35c05c89d101b9 0x1e0a54fc14d13a3 0x1f12550c745105e)) (q (w 0x2a8e42687c5905e 0xc341aa4aa58916 0x2aa6417879a954f 0x209c37c4aab8fba) (w 0x122a556c0030ea2 0xa62557c70d0f82 0x209c3d34ab1851a 0x2ad626c848a9567))) (q (q (w 0x145255bc651112d 0x21143cc4ab98266 0xa3414e4abb8f72 0xbb417a81f6957b) (w 0x2b060b68540957f 0x1222380c7030e01 0x1432381c7050f72 0x1f8c3e447058fc2)) (q (w 0x6d2562c76d1587 0x2b262c18ac782da 0x1502565c3071579 0xdaa566c16d0b12) (w 0x28942884acf863e 0x25341bd8948944b 0x10cc2f483f695a3 0x2b4e1ba86450c7e)))) (q (q (q (w 0x2b5632282110c79 0x17c256bca030a21 0xa8256cc63d15aa 0xa342468adb958a) (w 0x2b7e3f1879e95bb 0x6e41e18ae18e92 0x2b8e12f858f08ae 0xdc41b782ef0641)) (q (w 0x11742894ae5827e 0x2ba61bd848895cf 0xa575c13f06d5 0x28f237dc6fb0df2) (w 0x8d41b4470d8e1a 0x120c31e4a3d847a 0x191420785f095db 0x39c092440f8c7e))) (q (q (w 0x2bbe3ab88108be3 0x2bc649b837b1265 0x1d2a4e6c9cd0e89 0x1c2c3b7474b8e16) (w 0x2bce0cb81f68edf 0x2bd622b858f0785 0x79a3b2c70b0ec9 0x1d440f34aad955a)) (q (w 0x2bde3d383e68ea3 0x1f7c40cc81b1031 0xdec2c083bc8fbf 0x1b0436489bc95f3) (w 0x271436a89be95f7 0x3a425946d595f6 0x97c5644afd89ea 0x2c0656f83bc95ff))))) (q (q (q (q (w 0x1e1c314870b103d 0x1e7640d879c8e17 0x41a516c64b1459 0x12040584b0380e6) (w 0x2c1632586948903 0xa583c4b90911 0x266a379c6f50de6 0x1d1a37ac65302da)) (q (w 0x2b6c2484b099036 0x2c3619486a09617 0xa8a587c0e907ed 0x2b5c55a4b11860a) (w 0xe4455a4ad789b2 0x180c1808aee9627 0x2bbe3488695045e 0xaba58ac33b0d4d))) (q (q (w 0x16240db4b178cce 0x3940814b1982da 0x123450185129637 0x2c7e19a86a6963b) (w 0x2c86497819b122d 0x115c2ea863d1379 0x1e5c3f683bd0a8a 0x162455a87c11092)) (q (w 0x266c4e286f506f6 0x194c34f897d1256 0x2c62591c6650ca2 0x1f743a485131536) (w 0x1e6c3cf882f0fc6 0x1e7e2c4837b077a 0xef455a84570da9 0x1b6254dc7990f86)))) (q (q (q (w 0x12c3cf8ae309b2 0x1be42ed800308ae 0x82441b8827100a 0xf9c14c87a30f4e) (w 0x151425b84b90c9a 0x1ee43f78489159a 0x162454d88450ebe 0x24ac4cd86f506f6)) (q (w 0x194c48689b312fa 0x199635486650ca2 0xd0237cc05d0155 0x1992075c0e501d6) (w 0x10c1ba83a7083a 0xafc0bf83910336 0x10cc5914665956e 0x199433583a70876))) (q (q (w 0x156402183750722 0x2adc15f819b0ab6 0xd5409888d88ccb 0x20bc17d833b0f06) (w 0x2bfc37687450d4e 0x1aa4280834304be 0x52c4e847458c36 0x2b2413088b910e6)) (q (w 0x2ad43e088490e82 0x59c0bf87450db2 0x2a9a36cc49b057e 0x4ec43988d904ba) (w 0x22e44e8812b0296 0x25643e088490efe 0x26f436a86e3156a 0x126c15f81670db2))))))) (q (q (q (q (q (q (w 0x2a7c45c46d98d52 0x126c15f837512b2 0x1d7e09d88b88e8b 0x1e0e280868509fa) (w 0x1d1c40d87c70919 0x1d1e26786d515fe 0x1b643a3878313a1 0x194c495899b0e8a)) (q (w 0xe8424d866b0ca2 0xdd41c8816702fe 0x2adc15f819b0ab6 0x1d02332c6650ab2) (w 0x1d163b386d99092 0x27ba3a3c067015d 0x3a408147678632 0xe440bf8b0a8f07))) (q (q (w 0x19944a1828d0f3f 0x280c28646658ca2 0x1ee602380d28f4f 0xbda37cc0730df1) (w 0x1b406e42db85b6 0x1fbe24d82c705ef 0x12424e8c25d06ad 0x2a6e1528a03958a)) (q (w 0x1d1a54fc0bd142d 0x19444e247478502 0xe9c24a898c954f 0x194456e8942956f) (w 0x1a7c267839102fe 0xa9c3504add8ab6 0x2ada153c55b15ba 0x19ac328869f0876)))) (q (q (q (w 0x15640218375054e 0xa9e55386650ab6 0x49c092843f161d 0x27122acc3750e12) (w 0xa9c332898f0dae 0x1b5e2ea86228ab7 0x1fba384c8490fd9 0x1b2c4c64aa78276)) (q (w 0x1994153855b0d82 0x139c1868694854f 0x2ade05e82ae8ab7 0x192434c4add857e) (w 0x2340574ae38aa2 0x2c8e2fa8690961f 0x189a423c709108d 0x20bc4264b259486))) (q (q (w 0x2ca603a8106964f 0xa22595c61503ed 0xdbc1b5823b041a 0x2aee55d83c4965b) (w 0x1f02597c4e71385 0xbbc0fb4b318db2 0x10c1584b3385d2 0x10f430c4b358082)) (q (w 0x17f42ff8a46966f 0x2cee25a85229673 0x205a59ec9db0781 0x1fec311882f905e) (w 0x2d064098626967f 0x36a59fcb3f0aa5 0x27f42484b43806e 0x2d1e4ea8622968b))))) (q (q (q (q (w 0x19343f187ff0aa9 0xc9459947c98f92 0x2b3a3f1c36f06e2 0x9ec13781f71666) (w 0x1f2454d4b498fc6 0x11bc29647c98922 0x16cc4d64b4b8986 0x297429e4b4d92ee)) (q (w 0x1fee59387fa94bb 0xdac1b8827b0641 0x1ff640d87fc964f 0x1fda5a7c46b0a55) (w 0x18c06e46d98db2 0x2d461c885668fef 0x23625a9c17f0be6 0x1fc25aac9c509ce))) (q (q (w 0x166c33547f19036 0x20bc3cd4b578dc2 0x2d6611a836e8f37 0xc7c192827b03ed) (w 0x158a5adc36b06e2 0x27644144b5d8722 0x19645b0c48f16bf 0x2d9618f81f696c7)) (q (w 0x123a5b3c0e705bd 0xca41564aa39546 0x2dae2f9855c96d3 0x25ca5b6c0e70205) (w 0x155a5b7c5910af6 0xfc0d24b718db2 0x1f025b9c23d0552 0x12442a087098e12)))) (q (q (q (w 0x1f06297839506f6 0x158a529c23714a5 0x139c5b14b758072 0x2de622d83c496ef) (w 0xdbc5bdc23b0d41 0x1c040014b7d8646 0x2dfe02683c48e03 0x2dde05e8b7711a5)) (q (w 0x2e062c68587132d 0x2e0e05e8b5516c5 0x298a5c2c08b015d 0x9041564a638672) (w 0x1a5a5c3c3390d42 0x1e6c1e14b89945e 0x1e6e22d85f50c4e 0x20b25c5c52f0aa5))) (q (q (w 0x14062482d905e 0xbec15540c5800e 0x1e1a5c6c17f105f 0x8fc09347878f12) (w 0xaba11fc3370556 0x14bc2aa4b8f94c6 0x26f25c9c3951723 0xf725cac87304c2)) (q (w 0xdba5cbc4790b3a 0x1a5a5ccc1490642 0x133c2934b9b8ff6 0xbc417581f6973b) (w 0x2dae1c88b6a973f 0xbe60f481f105f1 0x1ca25bdcb7b173d 0x125451a47298f12)))))) (q (q (q (q (q (w 0x2e5e1d18b96946b 0x2e8632e8a6f06a9 0x1e325d1c6af061a 0x2ace1bf83e71566) (w 0x2e9635786b9137d 0x1a8a5d3c6b91379 0x27125d4c1f7066a 0xdec4cd4bab8d56)) (q (w 0x110c4f24bad92fa 0x275e01089d693cb 0xeaa5b9c16716e5 0x174c30b43ab86ea) (w 0xe9e1ba83a68c2f 0xe3a1c4c3730711 0xdcc1c5438f86e6 0xe361b9838c8717))) (q (q (w 0x6a20d2c1670349 0x59c0d341a982ce 0xea61ba83a8834f 0x17b230cc5d30c31) (w 0x17442f745ed8ba2 0x5e60b281788bdf 0x5ea0bec16502f9 0x59c4f8417b82ca)) (q (w 0x1bd632886f493e3 0x2cda529c16514a5 0x1b8451a4b378ba6 0x17762e485dc946b) (w 0x63a2edc5c90bb5 0x57c0c9418f82be 0x6460af81908327 0x181a302c5cb0c09)))) (q (q (q (w 0x172c30146078b96 0x14c62e685308c07 0x2a3a0b8c15d02e1 0x52c37c4a8f9226) (w 0x2e4e2b78b928df3 0x2a0a10bc277042d 0x7bc5694a8386e6 0x15660a0855895a7)) (q (w 0x2dea215c4e30855 0x172c59c4b7b86c6 0x1e6e2ba879a9673 0xa4f0c15d13c1) (w 0x1bdc00146ff8dfe 0xe37e80028def 0x79a018c70f0061 0x1d3c0f346fd8e9a))) (q (q (w 0x79e3a981e68e1f 0xb5a119c7590465 0x1e8c1f342d78ee2 0x1d3e3d283e68e9b) (w 0xf9a3a9c7a907cd 0x1eb41f347598f56 0x1dc63d7843087cf 0x12b2218c7b10861)) (q (w 0x1f9c29844ad8f9a 0x1e963f585308f47 0x193a298c7e90a61 0x209432747a99046) (w 0x1eae41f86728c9f 0x19ca3d6c8430ce5 0x210433947af9072 0x19ce41e86728f63))))) (q (q (q (q (w 0xb5a393c8490e4d 0x21243b842d79092 0x12b642284ac8ee3 0xc23d4c8450f51) (w 0x206c11940319036 0x10c640d84308467 0x1de238fc7890e3d 0x20dc37e4779906e)) (q (w 0x1d3641b874c8dfb 0x1c3a37bc83b0ded 0x20ec3a7470f9076 0x1e2641d87ae8e9f) (w 0x1cd238ac8270e29 0x209c39d4735904e 0x1e36413878c8e77 0xa3d1c8270f45))) (q (q (w 0x203c0f34003901e 0x1d4e407875283cf 0x1bfa3c9c7d50f25 0x1f543ac46ff8faa) (w 0x1dee3be877a8eb3 0x1cfa392c77d0e49 0x1df438b473f8efa 0x1cc63be87308e2f)) (q (w 0x5a3bec965002d 0x23a400b437386e6 0xdd61ba80168f5f 0x5a1f5c3eb002d) (w 0x258400b47cd9232 0x1f9e4ae80168fab 0x5a3f4c947002d 0x25b400b47eb92d6)))) (q (q (q (w 0x206e4b38016901f 0x5a411c931002d 0x221400b482592c6 0x20de4af8016904f) (w 0x5a41cc865002d 0x541fb4017914e 0x20ee47583f6802b 0xfda005c00b07ed)) (q (w 0x240c41d40118022 0x1df6481877c87ef 0x1e923d7c15b0f5d 0x58c29847a582c6) (w 0x1e8e0b187a28a63 0x1f523e6c8df0f99 0x23bc3f347d591ee 0x1fa647387e88fcf))) (q (q (w 0x203a3f5c90f0fd5 0x241c40d480f9226 0x208e47188229037 0x209a412c8fb1049) (w 0x23cc41b482790fa 0x20e642f8838906f 0x2a4200bc89f002d 0xd645bd483b8d5a)) (q (w 0x1f062b787c0907b 0x151241fca7106ad 0x293414c484182da 0xc34539484382da) (w 0x16c5cb48458d5e 0x16442c389709093 0x29544e9884290bf 0x4400a89689087)))))))) (q (q (q (q (q (q (q (w 0xf7a432c9b10016 0x22162d48479070a 0xdce05f80b906e5 0x229e05f80b912d1) (w 0x1bd44be804d0375 0xc1414f48e98ca2 0x24663b7829e91d7 0x24c627584ef0021)) (q (w 0x251e32d8a6f06a5 0x257623c85b707b9 0x257e2cf86090c7d 0x1a7c3518245067d) (w 0x26741bd897e92c3 0x259614688ea92c7 0x259e35c826314e5 0x2fc1b9837507b5))) (q (q (w 0x15fc4df43738172 0x15fc49f496b933a 0x16144ce496d926e 0x16144644a4d92fe) (w 0x162c4b84a71919a 0x16144994b7b8afe 0x1abc4e24b97926e 0x266c2bf89bc975f)) (q (w 0x15b42bf89a29763 0x266c2c2897c9767 0xab41998a52976b 0x66c2cf81d903ae) (w 0x294e537865c8667 0x116c32c882d0c51 0x66c2af482d8b16 0xdba5dbc60914df)))) (q (q (q (w 0x2e7c41e8bb9865a 0x9b413c8b64907b 0xdba5b2c37106d6 0x20f41b54bbb864a) (w 0x2ef622b83c4907b 0x2ab60c181891559 0x7da5dfc5f30c45 0x154a5e0c27904da)) (q (w 0x2f0e29785f5030e 0xf9a53bc4d314ed 0x2e2a5e2c44d08aa 0x13542884bc7830e) (w 0x17cc267869e89ab 0x17242e586229793 0x57c0ae81b49797 0x2f3e25b83e6979b))) (q (q (w 0x242c4d88bc110e1 0x1d6440385dc9783 0x29dc5028510900f 0xaba269c4b709a6) (w 0x14d43d44a05864e 0x16342c1899897a3 0x2f5625b848897a7 0x230a5ebc4b514d5)) (q (w 0x236a5ecc945065e 0x2f665ec83270652 0x189a26ac4b709a9 0x137434b4bdb8be6) (w 0x543f44bdd8632 0xa725efc00b0022 0x6141504be18c96 0x2c008880e97c7))))) (q (q (q (q (w 0x17c0584be59372 0x1b1c3514be780e6 0x2fae02b8b8497d3 0x2fb629785f50aa1) (w 0x17c00584690161 0x115428a405f80e6 0xc4e189869488ab 0x5740b1853f11e9)) (q (w 0x2f9c5f5896888d3 0x894113869297d7 0x894113869697df 0x1d3440285da97e3) (w 0x2f845f74bf38b92 0x1eca5f0c2250446 0x2fbe23087b38e9a 0x176a5fac3110539))) (q (q (w 0xa445fa4bf783fe 0x2fe619d86a297eb 0x14fa5fdc6090d3d 0x88c5c54bfd8b9a) (w 0x1fc44184bff844e 0x3006297865f0a7e 0x1512601c6090c89 0x1a4a602c401080e)) (q (w 0x172c348431b8636 0x19bc5044c078b9e 0x1b1c4aa4a098602 0x1b744df4c098d86) (w 0x2712604cc0912b6 0x30244de89590da2 0x302e203853c9813 0x30362ce847d0c81)))) (q (q (q (w 0x1f525fec5c917f9 0x1f5600580150022 0x1a8c35386090de1 0x304635d883e981f) (w 0x1c0a5efc95317bd 0x1aec4ac4c1387f6 0x305e1848354982b 0x1a7a60cc66f0d25)) (q (w 0x1ff44184c1b8c1e 0x307e0bf82b2983b 0x1b44610c32f0d45 0x92c12a87549847) (w 0x18340d0855e984b 0x144c55583c4984f 0x2fae09e8bea9557 0x2a861aa8aa10371))) (q (q (w 0x1a52614ca630d45 0x30ae52383010cde 0x21925c4cb8906a9 0xa7a616c4c90982) (w 0x28b64ee89eb145a 0x1b4413d83230d41 0x30c61fc8864985f 0x15c45e384290aa9)) (q (w 0x2192619c1870a5e 0x208a61ac46708e2 0x1b245fd4c378022 0x20063b788009873) (w 0x2f92386c70d0e81 0x7da5f2c9b9002a 0x26e2137c27b04de 0x206a61dc5d30d3e)))))) (q (q (q (q (q (w 0x206e4d680150022 0x30f63bf89dd053d 0x30fe528838f07b5 0x692516c3071459) (w 0x31062b1855d0482 0x310e1ee801d07a9 0x41a622c38f07a9 0x1af44de4c478992)) (q (w 0xa8a625c9591893 0xe3c1eb4c4d9002 0x314619e86a0989f 0x94460b4c538c22) (w 0xc0c0c5829c84a3 0x108c20f85508317 0x22c03987e8982f 0x2b262ac0af0162))) (q (q (w 0x1902056c0af0032 0x2eda62bc59f0c12 0xa9c2af4bb78b3e 0xe9a62cc6850aba) (w 0x20ca62dc0410876 0x29b432c4c5d8fc2 0x317e232852a94db 0x10ec1d54c6189e2)) (q (w 0x20b6131882c98c7 0x20f2632c2110511 0x3194341483d8652 0x2e7c1378bba98cb) (w 0x1a5a633cb5b05d6 0x20643134c6990a2 0x30be3048c2e98d7 0x2dd23cdc3950f35)))) (q (q (q (w 0xdc06c4b75806e 0x2a2c2884c6d8562 0x31c622c8b1c98df 0x31ce48f857f124d) (w 0x1a8241ec6c71079 0x1b746334c758d8e 0x31de54487b698cf 0x2cca63cc9d91391)) (q (w 0x1a5a5bec2ef16fa 0x15e44904c7b8bea 0x12d46374c7d9236 0x35c01a80dc98ff) (w 0x320622383d8806b 0x1e2e379878b06fd 0x10a42fd866f148d 0x27ac24586970d2a))) (q (q (w 0xcbc1b54c8393b2 0x1ee63dc83c4990b 0x157a643c37b0e05 0x31a2332c55d0cca) (w 0x31a64e485f51586 0x322609884db0a25 0x2ba2645c33d0d45 0x323e4e48c8d93fa)) (q (w 0x69a648c1a116d1 0x165c3324c93807e 0xe4c2158770992b 0x15423b8c9d90bf2) (w 0x32662468c97941e 0xdac352823b1665 0x326e572813f065e 0x191a64ec9d90921))))) (q (q (q (q (w 0x98c3134c9f88f2 0x14bc2b5853e9943 0x44c08c81009947 0x46623c852a8227) (w 0x32960af81610539 0x12445afcb5f0cb9 0x19744ee8828994f 0xa3435d8ca9853e)) (q (w 0x32b603080dc9957 0x49a657c5f31929 0x20a432f4cb1848e 0x11fc2944cb393b2) (w 0x157265bc6db196b 0x32ee3098cb98742 0x149265ecb5f1569 0x1ec07c4cbf888e))) (q (q (w 0x53c0a380f49983 0x330e232852481eb 0x1a0a662c439024d 0x1b1c6104cc785e6) (w 0x332613f8a949843 0x20a2665ccb30921 0x310c6224ccd993a 0x246648c87ca988b)) (q (w 0x333e083801901a9 0x34a668c143152d 0x35a669c14300ce 0xd5266ac2c5029a) (w 0x1b943354cd784ba 0xd52372c499058a 0x53c2934cd98262 0x33764ed849099b7)))) (q (q (q (w 0xe8c3298b75187d 0x76266fc0050b42 0x32a2670c0590582 0xc841b34ca98c96) (w 0x3396317836c99c7 0x339e1d1819d0ac5 0x33a636f81590a4d 0x14a2675c28d0f51)) (q (w 0x294c1ab4ced88f2 0x2216031888494a7 0x14922f7c21d0bdd 0x20ac32f4cef89e2) (w 0xc1c1a84cf19432 0x10d421b86a499e7 0xa34183829e99eb 0x33e612f862699ef))) (q (q (w 0x136418386b50e0d 0x33ee26c89c88e0f 0x352233c4670c89 0xaec1584cfd80b6) (w 0x11e42924cff8336 0x340e23c83de9a03 0x75a682cb5f0915 0x16c06d4d078336)) (q (w 0x2fc6364d09817e 0x342e3678bfa98db 0x133c686c4470a51 0x344615b8c669a1f) (w 0x1962689c2950f51 0x7406c4c1d983a 0x157c21e83a69a2b 0x36a68cc5631a2f))))))) (q (q (q (q (q (q (w 0x347624b8d1b80da 0x64a60dc4ef1835 0x133c2944d1f8e76 0x5e610a81789a43) (w 0x1a82691c33b0565 0x22c0224d2594c6 0x349e11d8618808b 0x28da694c39b1569)) (q (w 0x9ac31f4a3784ce 0x34ae3418abf0c1a 0x34b60cb826b03b1 0x2e4c1ca81af0781) (w 0x101c25283e69a5f 0x159630485649a63 0xb9a573c6b115cd 0x8bc16781e70eee))) (q (q (w 0x4cc098885a8eef 0xbcc36e86829a67 0x4400a88269a6b 0x4269bc8910016) (w 0x268a69cc46508de 0x7da4d1c5790b16 0x2c40d4d3b85b2 0x1aec288481b935a)) (q (w 0x116409785129a7b 0x2d7e5af848e9a7f 0x34c06b80690939 0x350e2cc8a269a83) (w 0x1bfc39a8be302e1 0x1eb239ac7550ea2 0x276424787010956 0x197c41588290f52)))) (q (q (q (w 0x152e653854b0a9a 0x351612384430c2d 0xca43698b7d06d5 0xbc2484b7d856e) (w 0x20a43b789d90542 0x107c1cf4d47906a 0x1db4561848e9a93 0x4326a6c9e91a97)) (q (w 0x2e8c18680e3013e 0x52c3d8872310ba 0xff444e87590ea6 0x322469e84d5083e) (w 0x1ea44ec87e10916 0x20ac41488330e52 0x58c0b0865d106a 0x27e26d88fd03c6))) (q (q (w 0x1552086c4e716bd 0x58c0af88fd872a 0x5741bd85409747 0x196441589d302c6) (w 0x353e17d8ba09a7b 0x1ebe05f80b90f5d 0x23b2086c6af0219 0x133c5b14d518b0a)) (q (w 0x354e35086a70d52 0xaba6aac4db1179 0x97c5e64d5785f6 0x57c1504d598b1a) (w 0x2b6c2474d5b82c2 0x35760a2836a95b7 0x974408871700a1 0xe6c0db8bcd0c0a))))) (q (q (q (q (w 0x15ec5d185530aaa 0x58c0ae800102be 0x29d441a874b03be 0x1aec32e41df9052) (w 0x357e17d8ca48e2f 0x103a5cdcb9b0aa5 0x338a207c6d10c12 0x1640694ce3828a)) (q (w 0x136c6384d61817e 0x1be445e885d025e 0x10cc54087af017a 0xe441d483a7087e) (w 0x2e8a1d4cd61075a 0x289a3d7c579183a 0x183c2334ba39a2e 0x30763048c5888cf))) (q (q (w 0x23d262cc4990cd5 0x2382638c5870caa 0xadc1b68d5f9abe 0x239444e8a95029a) (w 0xa6412482e1069a 0x20d43a58765179a 0x24340ae8c710cbe 0x1aa443d816113ba)) (q (w 0x23841a38abc869b 0x57c16082bb11ca 0x358e0a6836a979b 0x1aa417d834711ca) (w 0x2b3c51b434785c2 0x23fc0ad8a95029a 0x131c5358468959f 0x239435d88f10caa)))) (q (q (q (w 0xd1c65288e1159e 0xa64170889d179a 0x20d4415876513a6 0x24340ae81610cbe) (w 0x332448243478d52 0xb0435486b7113a 0x2b3c6af836a88d3 0x28fa535c2c105e6)) (q (w 0x23b44828a3f892e 0x564535889c959f 0x2434354846911e2 0x23d42ef8d2a94d7) (w 0x23b42bc858511f2 0x22740a784c7147e 0x1ae435d890511e2 0xd1c2b48a6b11ca))) (q (q (w 0x56c354834d11ba 0x21ec4ee890d11fe 0xd362c28d3c868f 0x23b2535c14f1139) (w 0x195451f88f5069a 0x22725e6c6db14d6 0x8742f64ca5898e 0x41c32a85ed8832)) (q (w 0xa641708d3d8d06 0x58432e88350eca 0x125c17b4d5f82ba 0x350c2cc8d169acb) (w 0xd3447c88f50336 0x35846b288ed0f5e 0x1d2c6ac88dd0576 0x1974565883511c2)))))) (q (q (q (q (q (w 0x1b7c36288e51222 0x2f34482889d1abe 0x24340af8a6b194a 0x24461a3887b13ba) (w 0xea447c8d4311e9 0x123a1a6c7af069a 0x34c1d4c0bd1aaa 0xd34476806d0f5f)) (q (w 0x34c036849c869b 0xa8447048f981ae 0x5840af834d14d7 0x6da1a6c8f11212) (w 0x5740af804718e2 0x1d2c6ad88e10f5e 0xd3446e865d106a 0xd364788909121a))) (q (q (w 0x1e240ef8791073d 0x123c26c842709a2 0x35640f180010922 0x12741d688350e96) (w 0x2424478887b01aa 0x23b4034885c8003 0x6dc0d9859104ba 0x23941d48001008e)) (q (w 0x58c410815f056e 0x57432e88350e96 0x2444478889d069a 0x2764484887b068e) (w 0x2374535816113ba 0x60b089dd02be 0x29aa0b1c4b908a9 0x57c1a680010576)))) (q (q (q (w 0x21ec0b089d913ba 0x2424488889d068e 0x239404f88bc8003 0x4095814d0276) (w 0xd1c48888f1113a 0x2372000c90910f6 0x2b3a04fc46918e2 0x28da0afc58d0b22)) (q (w 0xb0454a836b05ba 0x3294081815f11ba 0x56c0a6809f11e2 0x354204fc6a911fe) (w 0x32940a788f5147e 0x1aec48288f10caa 0x23920adc6a90d72 0xb8444e815b013e))) (q (q (w 0x197414c865f10f6 0x584000875d1052 0x1944484890d02ba 0xb046ae4001921a) (w 0x51c2798526813f 0x57603680d482b7 0x123a0afc4350a59 0x166c60e416189b2)) (q (w 0x78e1c883da83bf 0x3621a3c2e117ad 0x179c341434d808e 0x10d61798a5a8753) (w 0x198a22ac2b71691 0x17ba234c2991496 0x1b0c50844198832 0x10d636e84348bdf))))) (q (q (q (q (w 0x2e42331c4971091 0x15b45c547898ada 0x1ebe24b88848f23 0x34c2424c59f1a59) (w 0xaec6b0485d8b92 0x22162bb8bc290f7 0x300244ec56b17d9 0x4b412848bd8ada)) (q (w 0x201e2e4880684a3 0x31a246ec14d16f9 0x4f462a48e18d62 0x1dc6271877091cb) (w 0x13f2476c59f1a55 0x2f1a27dc4fb07e2 0xff460944fd8ae2 0x238626c88e091e3))) (q (q (w 0x2a423b8c44b0ee1 0x161c4c848f58d6a 0x15b443548ff8af6 0x2f3c244486b90d2) (w 0x1144224804b0e02 0x241600083bd0782 0x242625b84b907cd 0x31f2486c52f1581)) (q (w 0x19b4689491196de 0xef41ff820517e6 0x2b7c29e8541113a 0x20a441989d314ea) (w 0x8162b6852f1056 0xe542a88bc90915 0x41a525c7f90f86 0xa822f6c6830bda)))) (q (q (q (w 0x61c535c28d0ede 0x8bc38681b49583 0x13f40c3857117fe 0x1d044ee82a08e1b) (w 0x2dbe0c3828d159f 0x14fc201861f17ed 0x6d456087f50a82 0x15c437e880516de)) (q (w 0xa34386852f030e 0x427e85cb02da 0x193e338864e8e1b 0x1c34327840317e5) (w 0x150429f861f03fe 0x13f46198ac10fea 0x14bc0c38571036a 0x187e3d2882089fb))) (q (q (w 0xdec327cabb0911 0x1e2e000878a9577 0x32d2560c6c50d3d 0x131c4524b6f8d9e) (w 0x1fc4697854096fb 0x1edc3dd8a750f3a 0x24225c8c52f15d2 0x2f0e0008ae90e02)) (q (w 0x149c29484790941 0xb3c168829c978f 0x15461ca855085a3 0x2eac4de4bc98a5e) (w 0x1f564ca87d49757 0x17b25e6c3970921 0x331a5e7c2f3098e 0x6640eb4bd78d8e))))))))) (q (q (q (q (q (q (q (q (w 0x161c4964bed80b2 0x196462e851497ef 0x1d3c3e984e897ff 0x304e1ca84909803) (w 0x49c094813b01ed 0x17d4355862281ef 0x307611586068253 0x236a619ccb3091d)) (q (w 0x25e262ac4db09b2 0x2dee5bd89970b0a 0x1a9a62ec6150ac1 0x14bc4c14c698c2a) (w 0x31f635b89bc98e3 0x2cae2b385d31655 0x4400580151071 0x57c293483990da))) (q (q (w 0x11d4262852882bf 0xc9c15a82aa994b 0x88c11586269967 0xa3461e8350996b) (w 0x86469d4c3d860e 0x48c08081030486 0x29b440b4123824a 0x90e59286968433)) (q (w 0x14fc20185d9148d 0x313a536c0010a82 0x1a4202bc00500ae 0x1a4a592c66d09be) (w 0x1e541cf4c4f9952 0x161458088329953 0x1b145fc4b018cba 0x144c1fe85109a2f)))) (q (q (q (w 0x2bbe0008aee9a57 0x2ab259cc0011671 0x43794aad8002 0xe00080028de7) (w 0x1c0237bc0010ded 0x437d47018002 0x1bfe00086fe8df7 0x1d5a3aac0010ea9)) (q (w 0x43a847578002 0x1bf600086fc8ea3 0x79a387c0010e1d 0x461541e78002) (w 0x291e0008a469857 0x320a612c0011849 0x42a54c838002 0x1dde00087768a97))) (q (q (w 0x762000c0010e69 0x1f6239ac0590332 0x1cf40c84d2d98f2 0xaec4a14d2f8dfe) (w 0x1b44994d31912e 0x38c0854d3b8576 0x34ac21183e70e4a 0x1dfc39385cb0a26)) (q (w 0x1a5c09887850fc2 0x137434a866f14ee 0x4c41a9830d0d6a 0x1d52393c30d0d6a) (w 0x1bec4064d518dfe 0x2ad421483970c06 0x16642af480d9392 0xe5444e4d558336))))) (q (q (q (q (w 0x25f422c88729ab3 0x357638083e69ab7 0x1c9c429878706a5 0x1c9e09886b5061a) (w 0x243429f84030bb5 0x2e6a6afc16d0a5e 0x2e6e29785f50ad6 0x1cda6b0c6f30e21)) (q (w 0x266a39bc1710dfe 0x138c34b4d678ca6 0x35ae22b82429ad3 0x36a6b6c4570c4d) (w 0x32b4453896900b2 0x2c00888369adf 0x18f26b8c987002a 0x34da6b9c5e508e2))) (q (q (w 0xef26bac4c90982 0x2aca6bbc4490726 0x1aec3304d7988ae 0x76400d81d29af7) (w 0x87410d81068037 0x2bce0b38af2843b 0x1cdc14c4d7d8ac2 0x274c14b85448e6f)) (q (w 0xdec2c286591056 0x138c1c9848a9aff 0xe5c38087a49b03 0x5bc2344d83872a) (w 0x134457b44698b0a 0x89c3014d8589ae 0x361e15e82ae844f 0x25626c4ca630d4d)))) (q (q (q (w 0xde46ae4d8b8d72 0x363e32889b49b1b 0x1a0c6c8c4c71165 0xd641af89b50ba2) (w 0x36560cd85669b27 0x365e4d6827f1249 0x3fa6ccc57f0b0e 0x1df403480b300fe)) (q (w 0x1fdc01a80dd01ae 0xfbc0f788911166 0x12d434189b48167 0x367605989769b37) (w 0x17442e984790c79 0x368632a89b49b3f 0x5fc2af4da3932a 0x19543ea85c51592))) (q (q (w 0x198441a874b136a 0x174c12489ad0d6e 0x24941fa83f307de 0x6ea6d2cd8f1362) (w 0xdec0b683c515c2 0x13431e85950faa 0xa0c41c848308b2 0x174c12489251b4a)) (q (w 0xfcc6b8835f0ba2 0x36964bb83f507de 0x35b402484291785 0x2b7c40c83c515f2) (w 0x20ac41988311432 0x368c1bd84590b8e 0x20e44d686b70cb2 0x9246d2827d04fe)))))) (q (q (q (q (q (w 0xfd41f783f31ae2 0x36964bb8d8f1362 0x369e2c8858b1b2d 0x363c4d889771b4a) (w 0x366e2e88d9a9b4b 0xd6c6c980b31b49 0xe9a059c35906ba 0xf1c2a34d938072)) (q (w 0x174c2af855d037a 0xf242ae4da98ba2 0x24942c689ad0c7a 0x26546d389771b52) (w 0x17442e985691b32 0x5b42a389949b33 0x5fc1e381b502d2 0x17442e9855f0aba))) (q (q (w 0xf1e32f88350e96 0x159c5b980d31121 0x24941e383cb07a6 0x2a6a1e3c9b10ba6) (w 0x66c1c8893d051a 0x16942af855d02fe 0xbec12483c70ba6 0x2cc6cc835d06b6)) (q (w 0x2ce1af8d8f1362 0x26d43418d911b49 0x2cc1af83590ba2 0xf1e2ca855e8167) (w 0x15721e5c16d0375 0xf4e2e9855f0086 0x174c0d18b350acd 0x30ec19784f89537)))) (q (q (q (w 0x2cd61fa83f31372 0xd25b9c16d1b45 0x367201ac35d06b6 0x197c4158a1915d2) (w 0x1a0c32a84b50faa 0x17441fa83f307de 0x26b44d08573136a 0xd7c1ae835b04fe)) (q (w 0xac26c8c0b306b2 0x2a640dc4d998172 0x61c55e876b1612 0x15ec6cc893d1533) (w 0x1df46c88925034e 0xbec0f98249006a 0x2cc4d0835d06b6 0x2af43a281b8806b))) (q (q (w 0x11c0e68925030e 0xbec06e85690492 0x19ac05989a106ba 0xd7c1ad80351362) (w 0x2e405f877c9b23 0xdc0e681a69b33 0x24f46cc80db0562 0xd44d8866b1b22)) (q (w 0xd7c1ae835b03e6 0x30cc4d840358166 0x36762b48d919b1e 0x19ac4d8857b1865) (w 0x363c4d84d9d9b3a 0x367465689249b4b 0xc9c4dc88d309ce 0x2cc4d0835f0652))))) (q (q (q (q (w 0x36761ad835d006a 0xd41ad835d1959 0x15a45b981b4806b 0x2c240c3824916e7) (w 0x36a6146829f0ed6 0x19ac4d8857b1531 0x24f401a89251b52 0xd6c17d82491b3a)) (q (w 0x2cc4d0835f06ba 0xd760c38abc806b 0x25dc6b888e11669 0xfcc1f7849b0932) (w 0x332a470c2fb07ea 0x23844d88a99872a 0x29dc1ce8d5c9997 0x1f541be8b35156a))) (q (q (w 0x27ac32a84891396 0x20a44da8a1913b2 0xbec2e386591056 0xfbc1f98d711b36) (w 0x1ab459a4d9d87ea 0xfcc1f78d711b3a 0x2a644bb4b3587ea 0x2bb254ccb35092e)) (q (w 0xfcc1f785d30506 0xd7c54c4aed8ba2 0xd405989a106b2 0x238457689ac9533) (w 0x26841af849b0932 0x365a576c0350166 0x2a646cbc5730af6 0x2cc4d08aed1362)))) (q (q (q (w 0x2bb624b8b349533 0x195c5768da10b81 0x2aea2e0c5691342 0x1343ea8d9b08b2) (w 0x12645a685a71ae2 0x20e449285c11362 0xfbc4d6828304fe 0xd641af83f507e6)) (q (w 0x2a642b480350166 0x2bb466589768b83 0x15a42e088e11362 0xd641af80351532) (w 0xfd469b80b31342 0x26d201ac3ef07e6 0x1ecc22f40b38dba 0x2c9426c84e307fe))) (q (q (w 0x17d4094848f0c4e 0x1b1c4da41298b8e 0xffe382881c86b3 0xd642e980350d41) (w 0x17060c381b888bf 0xa6418882090e19 0x277452a828d06ba 0x274c29f874114ea)) (q (w 0x15c4297816d0e86 0xab464982ae8e0b 0x152401a81f30e1b 0x238638281b48f67) (w 0x5b43d9893d030e 0x24946d185710492 0x197a3d9c45f1372 0x2a662b88b091062))))))) (q (q (q (q (q (q (w 0x61c49e82b71a6d 0x9240b68a99036a 0x15c41fa83f307de 0x1ecc6c789b1124a) (w 0xb0469b47b39b46 0x1ecc1f783f507e6 0x2bb663a89b49533 0x125c1b586810a59)) (q (w 0x116c4c3897702b2 0x282a59ac44708ba 0x92459a8a0b8432 0xfcc13e8839006a) (w 0x17d454c83ef07ea 0x26b43558d97136a 0x117c4dc87b304fe 0x11745054a999122))) (q (q (w 0x1aac54c86df1ae2 0x9f441c82491b2e 0x17d41f783f507e6 0x9fc4d6845f1372) (w 0x26c222fc9b50f66 0x117e4da845f0ca2 0x15823d9c3950779 0x2a22505c17f0722)) (q (w 0xe442ae4a9989b2 0x324e2ae89a0966b 0xfbc1f983f51a6d 0x365e18880009997) (w 0x1232654c7011951 0xe446534d9d8722 0x35c26d5c55d1b53 0x261a6d6c6e50cca)))) (q (q (q (w 0x1aac35689ad1b3e 0x15a46d389b912ee 0x1974354865f0d42 0x36be6d280350ba6) (w 0x25dc3ea804d0795 0xfbc2b4859d0b2a 0xf0a6d8c3f507e6 0x369c02681b91416)) (q (w 0x18f46cf844712ee 0x9fc41c89251b62 0x1ab44d689870506 0x26e46c789b10d56) (w 0x174c12486a90d42 0x17441fa83f307de 0x1d2c22f89a1006a 0x36bc4198adf106a))) (q (q (w 0x36b44d88dab1417 0xfd422f89a11996 0x369e2e983ef07e6 0xeb4028cd6100a1) (w 0x14cc0b685c50376 0x368c30d89250ad2 0x249441a874b030a 0x5ac18b8d969ac3)) (q (w 0x365e0da8ac9053a 0x1d2c3b785c71ac2 0xa344928569106a 0x92430d82890132) (w 0x20e26b0c1f303de 0x26b4141c2831b62 0x1a8449e89b91ac2 0x9241b282b7058a))))) (q (q (q (q (w 0xfd41f983ef0ba6 0x332c22f89a1006a 0x369c6d788350e96 0x9241414365924a) (w 0x26841fa83f307de 0x171c6cb428388be 0x15a441a874b0ede 0xe9c2b34d61851a)) (q (w 0xfcc2e983ad1b2f 0x117c06980bb1342 0x27a418c88d3008e 0x2494141828902aa) (w 0x7cc0f7874b1b4e 0x36bc41a876f1996 0x61404c805106ca 0x7cc0f782891ac2))) (q (q (w 0x20d43a58283135a 0x24941248daf1b4e 0x123c34687a88513 0xa7c18887510f46) (w 0x6ec0b6816b0b8e 0x26b46b081810ad2 0x9246d3874b0506 0x1dbc41489d9051a)) (q (w 0x117c6d7882b106a 0x26e2141c9250512 0xd42e9828315da 0xa2635389b88507) (w 0x234c24684cf09ce 0xaac2b380bd0722 0x174c1b28283127a 0x332c22f89a1006a)))) (q (q (q (w 0xa0e6d7882913b2 0x1d2c0bf8b731249 0xa0c1248daf106a 0x1ddc14f42839b4e) (w 0xd9614683430532 0x1ce43a784df091d 0x14ec1e280490322 0x17ec2fc8a6b06ca)) (q (w 0x116c3b2876f0b8e 0x276441a85d90bae 0x6ac4198adf1052 0x26d463a89b90c4e) (w 0x16944bb845b0c52 0x9242b4827d1072 0x282c6d788311032 0x16643ea827f135a))) (q (q (w 0xfbc1fa8da70506 0xd422f89a107e6 0x2fc1d340498ba6 0x12449e82ab0ace) (w 0xa0c2d281cb0386 0xd41f985d31b4e 0xd6665845f1342 0x1262ae84cf1b39)) (q (w 0x34020803d01ed 0xf601f8b42801b 0x7bc2ce85a5050d 0x18f2141c03503e6) (w 0x19944c386e108fe 0x26d21b2c5d10ba6 0x11fc31e845f8db6 0xa1c2e885d3091b)))))) (q (q (q (q (q (w 0xd40f981ef050a 0xe4435d8cbc8eef 0x26c43bb89871372 0x7bc142828706ca) (w 0xd960f9803512a6 0x1dde1aa813111a5 0x234a3d1c3f3074d 0x133c26d86a70676)) (q (w 0x1b0c4da48398ba6 0x29ae23e863d1417 0x174c1e983650f46 0x7bc14282870ba2) (w 0x15721b2c03503e6 0x12421b2c3650ba6 0x5fc56347a38722 0x1d2c4ec87a30ace))) (q (q (w 0x174c32f88351052 0x26542b489250492 0xd942cd89b10b2a 0x7cc01a81ef050e) (w 0x2bb63578cf286cb 0x2d0e19f84f3130d 0x26c25b9c4d91371 0x32f62b485a30cc2)) (q (w 0x13644dc8d4f0d4d 0x19944d886bb0492 0x332e01a89530ba6 0x33ce41a876f0545) (w 0x5fc49e8d4f8cba 0x1a9c2af82fb0676 0x234c5b98d618ba6 0x26c435d8ccb0262)))) (q (q (q (w 0xd44a985d30cca 0x2b7c419865896e7 0x26e45958391077a 0x1aec1bd845709b2) (w 0x25dc4d88995135a 0x168c2cc859f0386 0x7bc5b985690506 0xd44a981f51206)) (q (w 0x2c025b9c98706ca 0x7bc595839106f6 0x1aec0e181f51206 0x16644ca803512a6) (w 0x26b422b85a31362 0xa0c4bb83650b3e 0x1d5c4844b01930e 0x18a42fc85fb0bb2))) (q (q (w 0x2064504850d1ada 0x20cc41889eb0fc2 0x2c044dc86591052 0x26544d686bb08ae) (w 0x16642cf89771362 0x171c2b482830b46 0xd9401a89530492 0x29ba504cb73130e)) (q (w 0x2abc4144a6f8ba6 0x15841c88d04955f 0x19944d886bb16e6 0x254c4c385d31412) (w 0x2c1414e4b01806a 0x20d4414876f13d6 0x5fc6d3c65d1997 0x2dcc4dc83071602))))) (q (q (q (q (w 0xd94537893d0d76 0x174c50486651362 0x2c0601a8953130e 0x157c17d817f1a9d) (w 0x29bc49e8b010d4e 0x282433289b10d76 0xd44a985d3130e 0x2b044da4a0986ca)) (q (w 0x26e2504ca090ba6 0x254c0bf8a091596 0x157c41a876f006a 0xc1c1444a098ba6) (w 0x1972144c5d305f6 0xe446664a099412 0x32f40e185d30ace 0x30ea504c3651412))) (q (q (w 0x254c50486a90d5e 0xe9a504cda5006a 0x159c14181cb1536 0x282449e819b14de) (w 0x28261b283f30ba6 0x26b435c8aaf0cb1 0x15a42d1859f1362 0x133c1b2803512a6)) (q (w 0x10c2af8a090722 0x133c5164a9b8ba6 0x1ae465e88291412 0xd44a9859f135a) (w 0x2abe1b285a31362 0x2a6e1f98a9b074d 0x26e2580c5d31b29 0x7bc2b08b2b155e)))) (q (q (q (w 0x24f40fa89030ba6 0x369a481c3651602 0x1572557c3070d5e 0xd942e989030386) (w 0x133c5578da49207 0x3412557ca6f127a 0xa9c4d88391099e 0xa0c504817f155e)) (q (w 0x254c1b289031536 0x2d0c3504b2b806a 0x26c459586a90d76 0x5fc55789b9054e) (w 0x254c0fa81f30ba6 0xa0c5378a09006a 0x157c1b289031536 0x174c4818a9b0506))) (q (q (w 0x125c05e89f88507 0x1544094436580da 0x15cc2fa89e70c92 0x9244368281135a) (w 0xa0c4d0803512a6 0x240e4f58a7513b2 0x27e615d80bd0555 0x92464e83950251)) (q (w 0x26842b989eb13b2 0x1b144da41298506 0x1ea425587aa9413 0x171c0f3852f091e) (w 0xd4414c82fd02de 0x2684146818b0492 0x79e01a89530506 0x111c31d86291359)))))))) (q (q (q (q (q (q (q (w 0x111c55c463b8492 0x174c140863d10da 0x2a6e01a89530ba2 0x24f446989f91121) (w 0xd44a98307061a 0x28243504aaf85f6 0x174c17d8aaf1372 0xa2c04c89029573)) (q (w 0x1a0c36286db1372 0xb8445989b5098e 0x7cc0f78ab906a2 0x1e1c41482490ba2) (w 0x19744188819106a 0x354a55cc03512a6 0xa0c4d0856d0ba6 0xcec4f4893c9657))) (q (q (w 0x234c48189b91656 0x9241aa81310266 0x20a441a876f0f0e 0x254c32e88311032) (w 0x2ae655c8987006a 0x26e435384cf16bd 0x174c55c82fb155e 0x14fa557cda1132a)) (q (w 0x2b02100c2010412 0x20a44ec848b099e 0x15e41ca865f0ba6 0x261c4d68d9f12ee) (w 0x1aec35c89b9136a 0x254c55786a90d5e 0x369414189a1006a 0x27fe4ff8350955f)))) (q (q (q (w 0x15c40c3816d11c1 0x2cae03483dc91c3 0x261a5a1c28f1559 0xa142e885d3091a) (w 0x2abc0f981ef050e 0x1c04484448d806a 0x2ad46948489073a 0x20ac50c85c706ee)) (q (w 0x15ec330882913b2 0x2abc14189a1124a 0x12346c789b10d5e 0x127a5b9c03512a6) (w 0x11f41ec83d500d2 0x7cc0f78287050a 0x12346c78aaf0a02 0x27645898b73006a))) (q (q (w 0x24942bd86611052 0x1abc14189a1155e 0xd44a98d8f1362 0xdec4864b13891a) (w 0x20a44ec8cfa96e7 0x123458989770cc2 0x363c4d8857b0d5e 0xa0c4d0803512a6)) (q (w 0x1dda246caaf124a 0x254c12482fb0676 0x2f427c4777806a 0x1a82589c3f507e6) (w 0x20d43c387771416 0xa1c2e986bb0cc2 0xd44a981f303de 0x268455789250af6))))) (q (q (q (q (w 0x327624689b90506 0x11fc65ec6cf0c79 0x23f2666c5d10ba6 0x268417d829d0c9a) (w 0x272247ec93d0506 0x23f43538cfb899e 0x61c3b789d914ea 0x198449e88351052)) (q (w 0x24942bd85d3193a 0x261c35d82831342 0xa1c24689b9199a 0x7cc0f78aaf050a) (w 0x124264ec03512a6 0x2640288ccd873a 0x25da682c2831342 0x17442e98c9d14d6))) (q (q (w 0xa14143848d1372 0x7cc0f78035155e 0xcec27c448d9b4a 0x24f40c388fc94d7) (w 0x1e1c14189a10eee 0x20a453a88350ede 0xd44a986bb0cc2 0x174c67d86a491fb)) (q (w 0x20a44ec88fd155f 0x363c4d886bb0cc2 0xa0c4d0803512a6 0x170247ec48d0ad2) (w 0x1a843bb893d1a0a 0x20a43c3874b13b2 0x26c435d865b106a 0xa1c30d88fd169a)))) (q (q (q (w 0x174c0f781ab050a 0xd44a9824903e6 0x12342b482831342 0x1a7c08f8cd28b83) (w 0x16dc14581cb0ba6 0x7d43bb833f03de 0x20d43c3889103e6 0x249424685690cb6)) (q (w 0xd44a986bb0b82 0x268208fc5d30d42 0x20a44ec8283155e 0xd44a986bb0cc2) (w 0xa046d085ba8eef 0xbec1aa813310da 0x198441a87870eee 0x195c35d811f12ee))) (q (q (w 0xa0c01a89530492 0x12342e089250ad2 0x1b044da411f9b4a 0x170453989b08b83) (w 0x1aa42b489530492 0x170601a848d023e 0x34a360c0b719a5 0x19ec37847778176)) (q (w 0x454334810101fe 0x1df437c807319a6 0x3744e386c10eee 0x4c444888d31166) (w 0x254c1f983ef0256 0x45466948fd8a02 0xb8437c807301fe 0x26c43bb8c110efa)))))) (q (q (q (q (q (w 0x3743608669138e 0x254c12483f307de 0x72c47e85010ad2 0xa2c0a58287039a) (w 0xd4246811f0c72 0x1a9a37cc1ef03e6 0xc1449e82ab1626 0x254c2e986f911a6)) (q (w 0x23f42e082fb0a02 0xa2c14381cd0396 0x47c31c81ef03e6 0x22cc4488035091a) (w 0x47c5048986823f 0x736267848e823f 0x20a44ec85d30d3e 0x47c24685690cbe))) (q (q (w 0x2be430e8bc88b83 0x274c3ce87fd0a7a 0xdec24587c30f8e 0x25dc4d6852f072a) (w 0x16bc2dc85b5132a 0x14f614189a10ad2 0xe54245870916e5 0x186c2d38b4d132a)) (q (w 0x133c29e8925050e 0x47c2e089b10d3e 0xd40f985d303de 0x12342b482831342) (w 0x14f655681b4823f 0xdf453b8d290e99 0x357c4868987100a 0x1a0c4928995098e)))) (q (q (q (w 0x26d445981cb0caa 0x2f417082e50562 0x7cc17d834106a2 0x9242e885c703ea) (w 0x20ac4e988350f0e 0x196c41489eb13b2 0x1abc14189a10ad2 0xd44a98d8f1362)) (q (w 0x18e430d811f1372 0xd421a0c891091a 0x15a45bb45a7861a 0x363c4d886af091a) (w 0x47c4dc803512a6 0x17041a082b28b83 0x26409443419122 0x20641a089ad0516))) (q (q (w 0x7bc32d88291062 0x1abc246856903e6 0xd44a98d8f1362 0x20a2094c11f1372) (w 0x26414386611206 0x8640f781f30516 0x254c357848d0ad2 0x26e46c789b1006a)) (q (w 0x4a449e8307023e 0xd44a9811f1372 0x16ac55c89948433 0x363c4d886af091a) (w 0x26e4094893d060e 0x86401a8953023e 0x61c1838cf28433 0x24f410c89250cb6))))) (q (q (q (q (w 0x268424685690252 0x363c4d886af0506 0x47c4dc803512a6 0xdc0e081a6823f) (w 0xa1402b81a6806f 0x14cc3c4839112ba 0x268401a83ef03de 0xa0c08f803702fe)) (q (w 0x368a02bc47903e6 0xe544bb41298ada 0xf7210cc4970383 0xa2c143847b0386) (w 0xdc01a81ef00ae 0x26843c4839103e6 0x70408f817f0506 0x20a453a87890432))) (q (q (w 0x5fc6d1856d0cbe 0x224414189a1023e 0xa5c2a04057930e 0x196441589d30a5e) (w 0x26846d089950ada 0x254c02b86bb0506 0x366c54d41c1806a 0x924314863b135a)) (q (w 0x20c440c88330fc2 0x36844ca856d0cb2 0x15c35d82831342 0xa16223803512a6) (w 0x171c5f985f7148d 0x12dc268850c8683 0xf6422382850682 0xb8c0e0837706fa)))) (q (q (q (w 0x7cc01b82e10402 0x1f8441589d30a5e 0xe445c584291066 0x19644148a750f12) (w 0x254c02b86bb0ada 0xa0c4d08995006a 0x7066d0811f02fe 0x1a9c49e8b13055d)) (q (w 0x26b42fa89b903ce 0xbec43688910502 0x70452983510266 0x20ac28082490ba6) (w 0x20d43b2876f0f0e 0x20a453a8b8b13b2 0x254c02b86bb0cb2 0x26840bf856d006a))) (q (q (w 0x6fc6d089950506 0xe645e141bf823e 0x28642e381bf12ee 0x1e245c584291056) (w 0x15b432c882914ea 0xd44a980570d76 0xa0c4d08da1132a 0x24940e1811f02fe)) (q (w 0x47c0bf8249158e 0x15b432c88350e96 0xa0c4d08da1132a 0xd44a980570d76) (w 0x1b645c540359b4a 0x1c1c2474057958e 0x14320dfc4d9023f 0x70e22b81c189b2))))))) (q (q (q (q (q (q (w 0x79e2ec85d7148d 0x8061ca8aa51645 0xd42141c16d0531 0x174c5864285945e) (w 0xe6617d89e88683 0x2012246c17f0f21 0xe743c445c18dfa 0x138c1f345f78312)) (q (w 0x18e654c88288c3b 0x18ee2eb88f10c51 0x1bea37cc47b0a49 0xe9a37ec751030a) (w 0x1c543a840418082 0xd0636383408e0f 0x174c3508a6b1875 0x1c264dc83f507e6))) (q (q (w 0x2b0238ac2b506dd 0x20e44dc47898ba6 0x94c523479189b2 0xbc380480585c6) (w 0x23c61fe86289073 0x1d5247ec6d30d49 0x1c52185c30b0602 0xe544d04715864e)) (q (w 0x9740268db10786 0x11e423f897710da 0x1b6c31f8643088e 0x240e01a85d10ba6) (w 0x2dcc0bf855f1341 0x19544ca85c51592 0x363c2e9849712ee 0x274c41a874b1122)))) (q (q (q (w 0x271e4d689251056 0x5b40dd804701aa 0x26b412f8655132a 0x224415d89251206) (w 0x20cc56f88350e96 0x261c4a986af0cb6 0x28264da8d8f1362 0x186c0d5825f138d)) (q (w 0x5fc41789e6938f 0x8642a885570c92 0x224424b89770bea 0x2c044e389248433) (w 0x125c1d382191342 0x27ac53a889107e6 0x26c4357865b1052 0x254c44880d71b1e))) (q (q (w 0x2e4c2a78204905f 0x14bc6c0837b0aa2 0x167c4ca89771342 0x190c49285ab08f2) (w 0x174c36d89030c7e 0x20d43a580350ba2 0x2b7c4148a7513b2 0x26c4357865b1066)) (q (w 0x2822102c9b51b1e 0x26c4357889116ee 0x742481c9531b1e 0xf4c2cc805902fa) (w 0x271c4d089250346 0x224401a81ef0432 0x196c41489eb14ea 0x146c789b10d5e))))) (q (q (q (q (w 0x1e6c2b389a08433 0x164436892504ba 0x25dc023803900aa 0x86468480db007a) (w 0x1abc44885d3105e 0x2ddc6c789b112a6 0x26c435788911206 0x8144d689b51b1e)) (q (w 0x211201cc98712a6 0x55c469886d04c6 0x26c4448812b028e 0x33dc49e42199b1e) (w 0x8144d682190072 0x1abc32d88350ede 0x363c4d8898712a6 0x6ec0b5830a8073))) (q (q (w 0x81612e804d06a2 0x86636f84c7198d 0xe44da85d11166 0x133c6194039930e) (w 0x26d46c789b10f12 0xe601c89b9130e 0x363c4d8857f1b45 0x117c31f45998072)) (q (w 0x17442e98599135a 0xe42b48987006a 0x281c099886c8073 0x363c4d8844708fa) (w 0x2f46a0445f8072 0x196e22f86408b33 0x17d459186490aa5 0x174c2db865a8aa7)))) (q (q (q (w 0x28b232dc0350ba2 0x13646c789b10d5a 0xc9c55b47898072 0xe426c8d90905f) (w 0x2c4c69148459372 0xe428085d30d4e 0x265457f817f1122 0x1d2c49289038caa)) (q (w 0x363c4d88d7b106a 0xfd42e986a709f2 0xbec01c850107e6 0x254c30d86f1108a) (w 0x140442286850e12 0x26b2378cd8f0072 0x1c2437889879416 0xe442285010d0a))) (q (q (w 0x1bc415d8a168de3 0xbec35384f91626 0x22441fa83f30ba6 0x1bc601c8501108a) (w 0x4c41aa825f130d 0x1d2c481498791a6 0x26b419d8661106a 0x1c2435489250d86)) (q (w 0xe428088450d0a 0x26d44a98d8f1362 0x198441a8787130e 0x1aa46c789b1124a) (w 0x140442286850e12 0x240e37889530072 0x240c4c3c2bb153d 0x291a481c8451122)))))) (q (q (q (q (w 0x7f412982e309aa 0x2e841a98d2b089a 0x240c46981311912 0x1e442e386c3135a) (w 0x211434287090d52 0x20d43c386f10a02 0xe46bd88330fc2 0x26d44a98d8f1362)) (q (w 0x1bc603080d28b8f 0x21142e383411369 0x17442e98c0c8683 0x136c24745c7806a) (w 0x240e26d8a888e13 0x1d424dac45d00a1 0x6b455e49c785fa 0x133c14441ad86a2))) (q (q (w 0xd0449e8d9112a6 0x197c41a876f053e 0x26c41a0893d051a 0xd6435249e79b1e) (w 0x364426789e70732 0x24f432f88350ede 0x26c42e988450682 0x61437f43419b1e)) (q (w 0x21160998cd686b3 0x133c3c882891279 0x2e8441987e108be 0x21b4099825d0e2e) (w 0x26844bb86410b8e 0x16342bd8591135a 0xd42e885d3124a 0x26c435d83410ad2)))) (q (q (q (w 0x144a144c0391b1e 0x21b43f081330f22 0x1974223847d1066 0x15e44d689770c82) (w 0x174c53789a10ae6 0xd042b480350ba2 0xe46c789b10d76 0x15cc4d0445f8512)) (q (w 0x196c1c889ad0aba 0x363c4d885d30916 0x5f22e3c3410ad2 0x35844f881d51b42) (w 0x7bc3be80e5024a 0x26e41a08569006a 0x4ec06982890f12 0x20a44ec870911a6))) (q (w 0x363c4d886bb0cba 0x224422f893d0072 0x26842b989ac83df 0xd45f38d6108fa) (w 0x26c435d83410ad2 0x224409d80391b1e 0xcb7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287809450645631892445676572082213),(1,3284998),(5,1053962173398220933),(6,549711271242537766876087525511),(8,1053962173398220935),(10,1053962173398220947),(11,85771705958532),(13,8560118009301034123397),(24,15680047735518695325703),(26,1925297),(27,1035925232752582793),(28,1925216),(30,7969822193993922060423),(32,113263121064087),(34,571988146213632262875227684999),(36,1540361930015563999),(40,39583492415494),(43,33249297426095924069081126),(47,4746623650774252489188737853563013),(79,77378373754336013704224921),(86,7674638256168252850309),(89,141303419330753),(98,100066162565253),(117,76773873955536453938405523),(118,999920078253432979),(122,8302016706409154158738),(123,4503234731298638596562915014361230),(124,66498963579883554308505740),(134,69827109068831),(137,8228238736214193266828),(140,77380144799411771631280288),(143,572010485298765879),(144,57429843203460139597349006),(145,38884422116383384638206448489983058070),(148,129200737296487),(173,77380661308244735986753689),(174,7969898756287098986646),(175,9445746396616225054880),(176,22952271969),(177,12987084350772744921120),(184,1315106069726691365),(188,92370050850948),(189,125355869667493),(190,125355869642884),(197,11437445232199360462895),(199,10846928735012546469894),(200,10847144907794660253702),(201,10847144912193109417990),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(214,6491138634680916055087439637979173),(223,69825498456119),(224,12987084358469326438480),(225,106390195064589518612693065),(230,2801887),(239,140204444623079),(241,8560262138234817019975),(243,279807396018245097444260397102),(247,581898919640070594986473717825),(256,38690312250164139675861065),(258,4505186140716876982763413271785551506102886417),(267,633898146676301985933656662152),(268,1139540463197888669),(270,1067474069577007261),(275,13503521126143398363185),(281,128452426897000134244352014),(287,67102172214685994126139542),(289,2596462900193605457090606491222064),(296,11806492703663698731025),(311,8892384591956164354210),(321,1387164214594256937),(322,14130782456952109105200),(324,15771959361),(339,1121523314164293758),(360,1396149423549374502),(363,124826092160020613624643610),(365,1135012671898615963),(379,7969898764534040232089),(380,138551150108828),(389,14905541226988472623148),(393,115457138711704185023717407),(397,520004296064489325491672697546132056031262),(400,8633945526239057166495),(401,9408893426020367302818),(405,13208364209916567396422),(409,631422266450292380783674204296),(416,1925224),(419,1153060600143388733),(422,972878684850667529),(428,222654795948071),(430,1396172513494884393),(434,68009493773203470409785497),(441,4706053878899433496267874852995204),(442,896305396087570564),(452,125358017413317),(453,112163609419908),(454,125357748953220),(455,125358017388676),(460,20805312567),(467,113263121064070),(468,9445872508950931800237),(469,126457663250566),(483,1085498367584018598),(485,10920940921525859852296),(489,129208187412615),(499,1837526928123871308),(501,923326993851793540),(507,119860593524899),(511,13614273640482575450192),(519,42374254129622143326086140134291800236),(521,77380144857964063808397509),(524,138554573168781),(533,188025011822607),(536,128452427041132916653998094),(538,1139543210634780829),(554,5192893616363044896739059303686297),(559,15772082241),(563,77380661380308926490812592),(564,38690090794637669867864109),(576,39881383643391652943156546327947608200),(582,13208620924441646129253),(598,15385134048311526514714),(617,4722938493354742628384),(618,12987084341976248877087),(637,139653010940062),(638,886454532439467932373158797348),(664,222108194734179),(670,6003855717405094546601377324671012),(677,316950735684951179681702666246),(680,13208364209916567371849),(681,7748766872353378643851472991404070),(684,579423947990079194407487381654),(685,14093889002893577035807),(690,9408924972660920205478),(716,614085966120673101412274741393),(723,96718788507646094452588575),(736,1643872141999194156),(739,106398090757490209400275009),(749,1639371844329504812),(750,1639370194458083372),(758,633901773527669423098173849757),(759,1148557009375518910),(760,67102393593621030745907350),(763,13208413748962577948679),(769,13503521126143398363182),(770,13503584177088541343790),(771,13503584176538181550126),(779,1080995317645164718),(780,1144046262788145326),(782,15053115179580162523212),(783,15238848140609112014898),(796,25301082209),(797,1032553218662287141958863921200),(807,3837337142482669436936),(813,5172596347852439382723964248825921),(817,8892371098750474723463),(818,1121527164670107745),(825,1783494729926393914),(864,6789163014883583877265),(870,141304358969408),(874,141303955308656),(875,111229919737759704493654064),(876,2941225),(882,1121523865665151129),(888,6789163015433339715717),(889,3186694),(890,16710443045),(891,3219462),(892,68010268698602296885641361),(893,3252230),(894,32038674289823494663643175),(895,3317766),(896,3350534),(897,27985150020),(898,10957937993567776989225),(899,1193512179262144556),(900,22952026143),(901,97021019899522999416127536),(902,8486358059002946240680),(903,1769972931565568044),(906,77378373722804219242872991),(907,206716306989121),(911,3547409),(912,3219739),(914,3350811),(915,572010483352567839),(916,3547423),(920,3350817),(922,70124486763723117422649479),(923,93090977729384656748740614),(925,3252519),(927,3350823),(930,2548009),(931,72845455238512379174199438),(933,3547433),(934,1751958535203831884),(935,1769972933713313868),(936,1783483730447679532),(937,1806001730732277836),(938,1819512527466643500),(939,1842030525603495980),(940,1824016129241759820),(943,138549270929561),(946,3547445),(947,70377267453983),(951,3547447),(952,1860056472676327497),(955,6789122482486937452679),(956,3187007),(957,3350847),(961,8117553784115428581533),(963,3547457),(964,1860115847243636791),(965,450401749011308550),(966,3252549),(968,129204897980511),(969,3318087),(973,316951037621258186405846327304),(974,3481929),(975,109412614594610),(977,2801863),(978,224307217989731),(979,12655042948649678766160),(980,229256362475570),(981,1801509128435875898),(982,1837537925454839866),(983,8892362091551219982469),(984,1819523526945357882),(985,12101532543344930529348),(988,6653085960294883082864707490095172),(990,3514709),(992,56631627423780),(994,3449175),(996,3837386676580274069542),(998,756685010740740136),(1002,1026940575633997924),(1007,3023201),(1008,3514721),(1009,5192876272810673208979631618916509),(1011,900800198816596040),(1012,864771401797632064),(1013,138548264091780),(1015,1121506819476553881),(1016,3481957),(1019,7969898764533436194949),(1021,3137895),(1022,3481959),(1024,2941239),(1026,2292174755704676234238283032698924),(1027,4021840617514677665836),(1030,846789374398543497909498355758),(1031,1143994578694602878),(1036,3481969),(1037,1080983771162443888),(1040,227057339220018),(1041,819735405523927094),(1042,1035908187637710950),(1043,83572682702980),(1046,38690090848700107722334225),(1047,869295895434485913),(1051,1008886589873487968),(1052,27448107047),(1053,572023679639748640),(1054,631425893227580087885358186656),(1055,38690090808144070703448096),(1056,13134568226422339960873),(1057,15385052987364913676329),(1058,96718788372538105765634065),(1059,3137893),(1060,8892371076208741654664),(1070,1837528577726980174),(1071,1026930674324283433),(1074,1117012568181407864),(1077,8486529173794392449040),(1085,824251651280019591),(1090,108203546837467422882455593),(1102,13208440776058035019846),(1107,9150409303414520447096),(1118,544994935452770340),(1123,711649014467035166),(1134,631420150497895524518841262233),(1136,4685936921012873855017),(1138,4219216619733235869011128433573952),(1140,89469698030808369585266705),(1141,1396151622304153631),(1142,42540427911505465998566319173846450333),(1144,911162558709718157058307104816),(1146,572010484359241760),(1148,74961665786207281618296982),(1150,9408911458013143376062),(1151,1035953266741813289),(1153,27716755487),(1154,6896831385947710733046704706715689),(1156,1837526928593756238),(1158,13134550211474074665001),(1160,1035937876733272169),(1164,188570405363762),(1176,9408893443614701092999),(1187,38690090808144070837764128),(1198,72846082639502610793832584),(1199,77380661380311127124476073),(1200,77380661294718541928775838),(1201,1144039663100477509),(1202,170428664832031),(1203,36574175475913290428973073),(1204,1116972980930379896),(1205,9372026978707803414633),(1206,8855464076159304409142),(1219,1148518521636118681),(1233,1080990362527146057),(1242,4169401054357266440198),(1251,119687567144360528807575596),(1252,188023401332809),(1253,188023401357391),(1254,2892073),(1255,69823140833611887920095368),(1256,96718788228420167501348881),(1257,3416421),(1258,3023205),(1259,108313439240333),(1260,3383639),(1261,2810185),(1262,3383607),(1263,42540468506035234244706733728592011414),(1264,51510160965158667451227386915315818502),(1265,58337681405923517195878537),(1266,131401304367238),(1268,20804255799),(1269,3383679),(1270,576530577600528439),(1271,576530575452987423),(1272,1035932930072174726),(1273,101712879157288),(1274,141303955062848),(1275,1134995623226376222),(1276,7010586999661312336025),(1277,119305065463880),(1278,2810197),(1279,11400664334043095466032),(1280,869283249036984350),(1281,2547782),(1282,869295895434485910),(1286,141295700869184),(1287,2941271),(1288,1153061708514517182),(1289,9408668240539762811030),(1290,9445854480807251869865),(1291,1148519072331456662),(1292,3416405),(1293,2892117),(1294,8597047484457519939624),(1295,833250047998476328),(1296,101709120978984),(1297,12654903335411828523040),(1298,4722803383716721246240),(1299,1044962120432017577),(1300,8006751703237483102272),(1301,9371923354684687646792),(1302,15237587135461690187831),(1304,8412724170455587283040),(1305,869283249372995614),(1306,1121528813467541688),(1307,8633945523490613698722),(1308,833251703238688808),(1309,6826006960130593456158),(1310,9445602263833815408807),(1311,77380144799410671112683673),(1312,977366891314806856),(1313,3137905),(1314,9445872508951536042172),(1315,32039854985043497118449708),(1316,77380661164109754017243289),(1317,125737731121362259957006409),(1318,9371972920119112179817),(1319,833251703238606888),(1320,8560262140434176327816),(1322,3416373),(1323,833250050884157480),(1324,833258850064728118),(1325,9445872508949925167261),(1326,12581165904211053658180),(1327,12581255972354706243616),(1328,1080989265096024169),(1329,9408893424920318804130),(1330,725165861937872960),(1331,725165861937872926),(1332,1044936279962443912),(1334,484580867991049773952791543767837090103332),(1335,1058473471284535465),(1336,8412616104406569263134),(1338,3383655),(1339,14093889002891899527230),(1340,77380587593335931865440432),(1341,72846340749789059542728840),(1342,77380661308242536426627225),(1343,347127895805321794589395165407953789517960),(1344,1040432681274646678),(1345,633896030576569881606447734944),(1346,72846340749789059542712456),(1347,77380587593332631719485609),(1348,3383390),(1349,2891870),(1350,576514084926259232),(1351,9371635123209427206198),(1352,576530577802002464),(1353,72845197092194933510815880),(1354,77380587377133459179020441),(1355,7969898751338826875025),(1358,7121289990348647751840),(1359,1148519072331456665),(1360,2596405940442917354560615908376584),(1361,3137630),(1363,9187383865151862317209),(1364,3449161),(1365,2596405950115504647231148992495624),(1366,3911173646276834435111),(1368,169328817659940),(1369,32040223973969267557728325),(1370,188025011970118),(1373,3837377681476855341064),(1374,170428463505446),(1375,9335106447525364908189),(1376,1148557009174143198),(1377,3514711),(1378,2810167),(1379,10920940921525859852326),(1380,10920981453922506186790),(1381,1396185707835744294),(1382,13134536697924534435881),(1383,163281168121894),(1384,1026930679088717888),(1385,633898146676441616215547707565),(1386,9445818464106941382829),(1387,4722938493354809802784),(1388,5192920853161189796119410466488524),(1389,51680737902630),(1390,1121500773102117017),(1391,3514697),(1392,2695465),(1393,7748766872050519959116362566647870),(1394,633896029395834128106291191965),(1395,106390158108042180115562513),(1396,186923755470921),(1397,77378373754336014710857885),(1398,96718751587136349269319728),(1399,519972726879294641713184756069170202288172),(1400,1026930678417629238),(1401,8634116660276118233255),(1402,99136086609449551411879944),(1403,1783483732595425356),(1404,12101573074642065236038),(1405,141304358969456),(1406,1148538865956675741),(1407,10920981453923647037478),(1409,8117414157133615865989),(1410,14093889002891697963059),(1411,186923486912580),(1412,3481897),(1413,38486598369318),(1415,62870636662092569238446216),(1416,1396151622304055327),(1418,1148548761762848927),(1419,1157562006184059030),(1420,10920927395333345165320),(1421,8117414157133750182035),(1422,4722803383715915939872),(1423,1148548761762881695),(1424,8523260544995784310824),(1426,1720445434923434075),(1427,5192893616363044919269152202686623),(1428,8117414164280642871441),(1429,70125667467947571359719569),(1430,5192891141994123632034088530215056),(1431,1144050652847792159),(1432,2810153),(1433,8633945525139679756445),(1434,130857454854215),(1435,1144046262788087982),(1436,38387490413869084560539692),(1437,9445746397715736690781),(1438,12654934849062871531528),(1439,2596428236965737314760591606677542),(1440,124524082295756912652320816),(1441,3911173642428543737895),(1442,2793542),(1443,107901352276055761768742960),(1444,5192893616363044901254203937390749),(1445,77380587521266241387438240),(1447,77380144799411771631329440),(1448,130857387212871),(1449,127001042673703),(1450,139654889455711),(1451,9187564043226247266488),(1452,77378373754333815083688096),(1453,5192893616363044919269153611989152),(1454,127558852329543),(1455,8590925918),(1456,3088478),(1457,70376865202270),(1458,5192876272810820787439669213397137),(1459,855787295844065437),(1460,1148524020201087142),(1461,127558851878983),(1462,8117414171977224282269),(1463,77077913344508114605703313),(1464,10957861432924001845286),(1465,13134550211474074705961),(1466,127558852092039),(1468,99136086640974748669059080),(1469,1080989268317249641),(1470,1139534415615492160),(1471,99135754491495030840434705),(1472,1080989263015518249),(1473,628949709035806366029163995240),(1474,62870636594538024132477063),(1475,1153061704688918703),(1476,316951037510537185169835950112),(1477,13208364209916567396390),(1478,828762946816958503),(1479,77077654905422054251839638),(1480,31435871794173687508795433),(1481,1612345298226061350),(1482,1135039057156775977),(1483,8412616117600708796470),(1484,5192876282482411811793592086970527),(1485,316951037621258201802096492582),(1486,9445746396616224669791),(1487,9335106449725394895010),(1488,4722911454162846089248),(1489,70126220834231088076603526),(1490,1144046255405473857),(1491,1135039056150732865),(1492,633902377769191254640641196191),(1493,1144052859924390009),(1494,138553767559237),(1495,1144052852475240513),(1496,1135039062794510441),(1497,1080990362527146085),(1498,1135032463845695593),(1499,1148550411634270377),(1500,77380661164109754017374368),(1501,77378373727311667630825632),(1502,99136086640987943144554504),(1503,111229993524735999197642800),(1504,9150454357554480742416),(1505,102762605831904000188424198),(1506,15053052129185513554001),(1507,633900262407274883261901570200),(1508,13208364209916567396425),(1509,13577380161132121882672),(1510,22951829511),(1511,633901773527669425847288463517),(1512,15385134056558467522610),(1513,1117018059497611305),(1514,186923487027268),(1515,9408979018054733668509),(1516,869299739899117598),(1517,111229993524735998929010736),(1518,115457138711697588155244575),(1519,981897982156210240),(1520,115463853331053361089617967),(1521,1396146124410396679),(1522,1144034165945630846),(1523,62871559003799854209179781),(1524,1148557008100139198),(1525,5030552625516973389041000359534712),(1526,70124486763719268796407943),(1527,277330608654923736974124187664),(1528,14093889002891697856559),(1529,4132561614353581309996),(1530,1396185707433091110),(1531,9371702663459204046949),(1532,1153061707239055519),(1533,1153061708514517214),(1534,1603340298196131876),(1535,38690090808161665037238304),(1536,311992929976338370547801489438),(1537,77380661380308928101482672),(1538,13134550210374026240036),(1539,1720445434923409502),(1540,141295700803648),(1541,107598235323386772811522116),(1543,631425591512805177070622081214),(1544,36573843402994766131363872),(1545,22952075337),(1546,1135012667871666273),(1547,13208337187768711651407),(1548,14093889002892771704891),(1549,1153061708514468047),(1550,13503584176538181550119),(1551,104465886789671),(1552,1148557008100139167),(1553,1148550411030372511),(1554,14905446628855839596585),(1555,1085495069048758447),(1556,77380661348778229930229922),(1557,519972726879255022191171031727895904370732),(1558,9335169515514481582200),(1559,77077913385045457242562722),(1560,1117012568180719693),(1561,8121024606),(1562,9150670547930928717944),(1563,579421832443704358700487573558),(1564,1148554810352263390),(1566,4722938475760476151856),(1567,70126110225834137407783044),(1568,8560329690579020873862),(1569,8560262142083443769477),(1570,70126110225837986101665990),(1571,9334975842585475784844),(1572,1135039056150536257),(1573,1135039060378656865),(1574,197366498385958),(1575,115457138711703636341669943),(1576,1153061708312731807),(1577,1153061708514058399),(1578,139648580722783),(1579,77077913394052657503928489),(1580,9445854489604955504793),(1581,122608969900183),(1582,9408884439712303276198),(1583,77379554490087314904653984),(1584,77379554463060768935116959),(1585,126458804101254),(1586,5192923328738372621993826374189200),(1587,626470506292979722898237571232),(1588,1148544913472209071),(1589,128453091209504457470115888),(1590,972878686863958151),(1591,576514084926357536),(1592,1035951066376331360),(1593,8855464068462723014696),(1594,1148557009173881022),(1595,2793566),(1596,227056064118857),(1597,115457138711699237825658942),(1598,1135039056150732897),(1599,995365892903387168),(1600,8560194582591139020881),(1601,68623991745296475396497139308222201900),(1602,77380661164111953577377951),(1603,229254953140297),(1604,12987084341975510949919),(1605,1153061707238989983),(1606,188573022912585),(1607,463926293265350729),(1608,9408879915221015519407),(1609,1071985919501320294),(1610,1121527164602982497),(1611,12654961887705280823366),(1612,4058752127208774156358),(1613,5192928278685214843591122669002909),(1615,77380144848956865694474416),(1616,911162558709727164256689332241),(1617,13134590746619634556964),(1618,77380144799411770892746909),(1619,8590925894),(1620,459410047777693702),(1621,544988885588361271),(1622,7969822195093433688197),(1623,1121523316177100897),(1624,72241508932122967436157078),(1625,7121267464103569645718),(1626,111225898279992691584786471),(1627,76473450434700800018350225),(1628,1071984270166843593),(1629,1148545463832142025),(1630,77077913403062607148753104),(1631,8302034753247350358097),(1632,544759511306622051278887469189),(1633,68010268698602297288630432),(1634,67103094659984316997820566),(1636,633901773564405265466150592665),(1637,113945981437170503245029414),(1638,22952075271),(1639,544758906216522944908151144581),(1640,7969898750789071061137),(1642,9187451432340278157462),(1643,96718788228421267012976657),(1644,96718788372538105765691423),(1645,77379554490089514531528857),(1646,2695238),(1647,1121523315305422983),(1648,70124818773587398310961287),(1649,4746561748935957752424567479197849),(1650,633898146713357608616604434592),(1651,1044962120633229447),(1652,76472860125378542650794137),(1653,229256362475575),(1654,77380144799411771899715744),(1655,68010194893607205894095007),(1656,22885113960),(1658,1153061706366836926),(1659,170432825663543),(1660,911162558709727164256689332265),(1662,7969898751338826875015),(1663,1040432130579177622),(1664,72846082666534655126741152),(1665,72846340934460285912645768),(1667,70126220762173494038659208),(1668,65289410679070554162667655),(1669,1148550411634614494),(1670,9445746397716004733009),(1671,9445746396612466040913),(1672,626470506292979722347072454809),(1673,229256362475557),(1674,7969880750134456926341),(1675,9408979012007553851551),(1676,1044962120566096006),(1677,65289410679062857581273238),(1678,68009493773195773224362134),(1679,14647174191377277050886),(1680,9445746396615687798879),(1681,1148518521434792086),(1682,77380661366799225509478562),(1683,1144046262788145329),(1686,194070715285577),(1687,459392453443903494),(1688,138550881624118),(1689,711647912471830561),(1690,9335137998564367016093),(1691,119860593524888),(1692,8634089656273023344775),(1693,6826056499731393740854),(1694,77380587588822433680064669),(1695,106390194929471082820001809),(1696,74961665786202333346185361),(1697,1040457421293019305),(1698,131957436235919),(1699,207261633232903),(1700,12027736547755672788998),(1701,2547806),(1702,6308741175),(1704,477413449425846278),(1706,1071983720276615337),(1707,101167351906367),(1708,13208440776058035019849),(1709,1135017066924613713),(1710,477431043759636486),(1713,77378373754336014710841497),(1714,8301940157860812161177),(1715,16913473636),(1716,14093889002892771844158),(1717,21270224078386015904499766872292966448),(1718,911162558709727164257830248496),(1719,5030572427419925521217902697660536),(1720,1008926177124515936),(1721,77380587593335931865243849),(1722,1139532215585317016),(1723,12101532540046328537156),(1724,2292174758727691822608848949706821),(1726,589330189420618157237992784041),(1727,4722911477804963536957),(1728,188025011822665),(1729,54982225764423),(1730,1783483733065326668),(1731,1121500773102198934),(1732,77077802704576066511798434),(1733,1135012667871666289),(1734,3911115110478741282822),(1735,2040043),(1737,113263121064073),(1739,8781690623862789947526),(1740,1058446528014901380),(1742,22952861790),(1748,13355712633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c07b82fb1955 0x7cc0f780070cb6 0x234c1fa83f303ea 0x1e244dc89d90e12) (w 0xe435d865d1052 0x363c4d8845f127a 0x133c144889100da 0x20cc3f089d90b8e)) (q (w 0xe435d865d1052 0x3de1448d8f1362 0x25dc1d385791925 0x15a41f985d301ee) (w 0x3de6c789b10682 0x7be1a0856907a5 0x3dc0f781291341 0x22cc6c789b10682))) (q (q (w 0x26b4059863e81ef 0xd42e885d30b1a 0x363c4d883410ad2 0x4a60a688f88167) (w 0xb0401c8d8f0a02 0x254c44880b3124a 0x26b207bc8b301ee 0x25dc241858b0c82)) (q (w 0x254a0f7c06700da 0x2ce49282890166 0xa8417e854b1341 0xa34655855d1a8e) (w 0x123c3c884d9127a 0x20a41c8876f13b2 0x174c32e8ca7106a 0x26c435d83410ad2)))) (q (q (q (w 0x26520fac0391b1e 0x36644d081770ada 0x22446c789b114de 0x2c2a144c3410ad2) (w 0x24f40d4828d166a 0x76c0bf803f0512 0xd40f985d303b2 0xb0407b83410ad2)) (q (w 0x2cc44881f512a6 0xfbc2e980b303de 0x26c401a85d107e6 0xe428088911b1e) (w 0x12ea01ac3410ad2 0x189a01cc74d0f9e 0x345a059c42d0842 0xf9425d40f789e6))) (q (q (w 0x7ce3c5848883df 0xf9c1bf84a50911 0xe7465341f58f1e 0xdf460584888513) (w 0x10fc04583aa8683 0x122a1e9c3d9015e 0x89c60c43ef9a92 0x1d44357830b09c6)) (q (w 0xfd61be848887e7 0x1c04484843f87ce 0x6ec111819288bf 0x109c24845c7836e) (w 0x174e01781b68ba3 0x1b7c2638bc70bd9 0x3084460465b82a6 0x1df632a89368e9b))))) (q (q (q (q (w 0xa8a3c4cd850975 0x1abc1838c4f0a9e 0x1bdc65487d309d2 0x19544ac42a3884e) (w 0xbcc32d4791929a 0x1f4e1be8b068cb7 0x56a436c655123d 0x28a44ad88c50d8a)) (q (w 0x22462758d3682b7 0x2f2a459c3931ab9 0x291a469c6b904be 0x31ea492c39b0306) (w 0x7da49ec553171a 0xac418f832502ce 0x20824a9c035055e 0x216a4bbc5cf0b9a))) (q (q (w 0x1d424cac14702ae 0x1954445424d849a 0xc4e33783129343 0x10a44d6c66d07cd) (w 0x2532214c6970d2a 0x1d5c21449b18caa 0x210c10482e69373 0x20824f3c9d30a8a)) (q (w 0xde44598d830cda 0x16a41ea4a0786f6 0xdaa1eac49708f2 0xd1c4214a09864e) (w 0x265a1a3c4891082 0xd449b88f71a22 0x28be0ac86551417 0x2960dd80a500a1)))) (q (q (q (w 0xa64529c1fd040e 0xc443a8808902d6 0xfec654835d062e 0x1e3c503837f07c2) (w 0x25dc37d871d0e02 0x19544c04a07851a 0x29be357895894d7 0x1572539c65515e1)) (q (w 0x233254cc5950c12 0x24dc4c0899d01ee 0x53c51f4a9b8caa 0x228c179892e954b) (w 0xca44738a62955f 0x93c3a84ab7806a 0x95c126424f84b2 0x260426388ac849b))) (q (q (w 0x22a212cc65504af 0x14f255cc96f098e 0x252a29ec2e505c6 0x23744a64af196fa) (w 0x260444588f7115a 0x6da580c035126e 0x1d44126822300a2 0xc243a84b0d8df6)) (q (w 0xf840f74b1385fe 0x2ab458681b483df 0x2d3613080509647 0x2dde55e81af0789) (w 0x2df60da81810ea1 0x7ca5c6c1870541 0x1eb20f9c3e103de 0x30362538c0b85a6)))))) (q (q (q (q (q (w 0x252c441815b12b1 0xb2c572887882b7 0xb2e01a887d10ee 0x22944ac84c702b5) (w 0x17b444d415b9296 0x17b445d4c1991b2 0xdb460c832f138a 0x2364263889a9833)) (q (w 0x271426388ba9843 0x232a61dcc21065e 0x306461d898f065e 0x9241658a0106da) (w 0xb4c41085350c4a 0x1afc0ad82e70c36 0x56e29982e10d52 0xb941718c2516f9))) (q (q (w 0x2af2165c28d0532 0xb545bb46bf835e 0x129c25d87ad07fa 0x6e2253c7d1090e) (w 0x40c08abd044a 0xecc1bc83e70ce2 0xa340b584a70912 0xecc0dd42258726)) (q (w 0x3034173848903fa 0xa34112829905a6 0xa344bb8d831042 0x1f440f942258eea) (w 0x8b404441f38e02 0x7f41688b0c845b 0xa7416a882085a3 0xece32a899c853b)))) (q (q (q (w 0x282c44544a7938a 0x1dd632a8671929a 0x25144df814d08a9 0xd444c89131176) (w 0x1b14361898888ab 0x23343618bf89417 0x2c3632a8937132e 0x18443168abf0d05)) (q (w 0x95c0a78ac10a52 0x222c47b8997115a 0x95e01a8a0b1302 0x2dde4c284c71161) (w 0xde4459c3971165 0x95e32a825696fb 0x2fe44994c19899e 0x136c5864c3b9192))) (q (q (w 0x124260cc4cf1832 0x125c08c4c4f96fa 0x324e2708c4e8233 0x14a4439844716fd) (w 0x324c24484b516de 0x4644be8bf911b2 0x26cc26786cf029e 0x1746ad4b6f9172)) (q (w 0x11c01983c30fd6 0xeb45be849d01aa 0x1faa019c98d1366 0x21cc047808b0016) (w 0xfe41fd85150266 0x2b7c24380331566 0xd44c689b30fc2 0x24161cb89048067))))) (q (q (q (q (w 0xf644d386310ab9 0x12442d48391073a 0x24144be838500c6 0x242438080270fd6) (w 0x3a407280330912 0x4ec092812717f2 0x1aec46c80bd0676 0x263426d84d709a2)) (q (w 0x250c4de88b916de 0x30644d988971336 0x20ac50c84cf0cae 0x20cc56f882913b2) (w 0xce2538c330cbe 0x232a253c4c71549 0x226a482c93517f2 0x4642538aa5828e))) (q (q (w 0x174a482cc3b120a 0x1c042e9c4910056 0x306627284e107ce 0x24144408bf910f1) (w 0x133c1bd837d1832 0x28641a34c3b82da 0x2fe446a434793a6 0xdf461d8c19127e)) (q (w 0x2ff42678a0b068e 0x233a60cc9d302da 0x24e261dc6c317f6 0x17dc61d8bf917f6) (w 0xd1c1be8d850df6 0x20a453a84cf0d86 0x20ac4e9816d17fa 0x41a64ec4db0cbe)))) (q (q (q (w 0x7dc40d84c900fa 0x351430a8443157e 0x49c35380e901ce 0x2f419d813b024a) (w 0x241c49f88b511aa 0x306426d8c9d1126 0x20d43a5882b099e 0xd432f882913b2)) (q (w 0x303e60789a69833 0xdf46c286fb0bee 0x20a453a84cf0cae 0x197c41589d317fa) (w 0xb945f945f7931a 0x12244208843180a 0x134446c833b0bee 0x2dbc4c684db09ae))) (q (q (w 0x306444b8943137a 0x20cc56f882913b2 0x28644e9816d0686 0x17de619865f1056) (w 0x1b6c1a384a712c5 0x174c22f43478a66 0xd1c4c784d709a2 0x22644e289bf1176)) (q (w 0xcc0b68bfd0bee 0x286441a874b1866 0x20a44ec882b13a6 0x81423140338cbe) (w 0x12c2e983c3052e 0x2acc38087b516fa 0x8161f387590e9e 0xd441a9825d026d))))))) (q (q (q (q (q (q (w 0x4de0b582970616 0x1b6c08c865512e1 0xd1c0a78aa4868f 0x504676434794d6) (w 0x21e444386db098e 0xd1e1a3888910ee 0x19544c9435386f2 0xd4e1a9820488c7)) (q (w 0x265465b865510d1 0x17dc5bf83468bef 0x20cc56f8c33099e 0x20ac50c8489096a) (w 0x2f1a1a3ca6b0cbe 0x21dc43c86db0282 0xe41fe83471112 0x118c1a98489096a))) (q (q (w 0x27643a584cf0cae 0x139c4198adf1052 0x136426f84e30d5e 0x20ac50c80331866) (w 0xd1e32f88350f0e 0xd4e4bc84971985 0x8141fc83791036 0x262445a814f1356)) (q (w 0x83c19b82868bef 0x23c05780ab024e 0x2dfc023886f08da 0xff440d8353078a) (w 0x17dc244803907f2 0x131c0a7812301d2 0x24fc45a88d5017a 0x26ac44989071312)))) (q (q (q (w 0x27643a584cf068e 0xd0c4198adf1052 0x137c27186af09ce 0x28640198c3309b2) (w 0x197c41a87871056 0x3ac05a420f806a 0x156402d83370fd6 0x125c1ea87af01aa)) (q (w 0x8141fc837912fa 0x26cc342834306ee 0x51c45c89bd1336 0xfca05ac035131a) (w 0x5fc0da824b04aa 0x20442ca8563026e 0x1bec37f89a70e56 0xe441ca86f30e02))) (q (q (w 0x13641e283bd0096 0x26f44d986af09ce 0x25f424b8d0081d7 0x12d401c83fd01d6) (w 0x2e0c0a380b50912 0x266c4a189bd131a 0x83c5aa89b3112e 0x20d43a58787099e)) (q (w 0x27ac4ec882b1432 0x197c4198adf1052 0x138c26f84d90d0a 0x2d601986af1866) (w 0x3ae1f38c0507e9 0x5b45fe85d30e02 0xcc26f84e3016a 0x286441a874b1866))))) (q (q (q (q (w 0x20a44ec882b13a6 0x19544cb40338cbe 0x250c5fc88d8816b 0x250c5b7898c840b) (w 0x237445a420f912e 0x241c4c48955127e 0x92e01a8893137e 0x83a143c45512b5)) (q (w 0xa1c267824b04ae 0x133c586420f9812 0xa1c10784db040a 0x8164ec84cf1812) (w 0x83e36d86dd1295 0x233444d82f31489 0x51c3ba424b918a 0x22ac2ef8d34868f))) (q (q (w 0x26821a9c9811296 0x9641258353068e 0x28bc4aa424b841e 0x92e12588931312) (w 0xc9c5a481670555 0x22e437380bd056e 0x26f44c689f711b2 0x92c4ac88971286)) (q (w 0xd410284d909ce 0x92e26d88d8840b 0x2dbc4c6825997f2 0x306444b8943137a) (w 0x27642678c09050e 0x20cc56f8033040a 0x20ac50c8c331052 0x138c07542878cbe)))) (q (q (q (w 0x174c380828709be 0xcc102816d17fa 0x286441a874b1866 0x20a44ec882b13a6) (w 0xce32f883315be 0xfec075c4030c51 0x13840598c931566 0xe420388f0840b)) (q (w 0x13841028489050f 0x7c0bc42058166 0xd1e1d7849082f3 0xa1e05984a5050d) (w 0x149424b834712f9 0x1a9c2f98cf9088e 0x225c46c89430676 0x11c60f81b8868f))) (q (q (w 0x1a8c1a3851b01aa 0x236419d80bd029e 0x225c4a188b9131a 0xa1c2448a9b138a) (w 0x97c4ec84cf040a 0x2f1407583e6868f 0x18a4201880681d7 0x5ac14b883f0a12)) (q (w 0x1d2c07587010ba6 0x2cc469882913b2 0x20c440c86b904be 0xd4e268865f106a) (w 0x1c0460882970ba5 0xd4c24489090a0e 0x234c41489d90e96 0x206435c825f0166)))))) (q (q (q (q (q (w 0x20d44158a191062 0xb941a843538cbe 0x18a43478403100e 0xebe12f80b319f2) (w 0x1cc438081370ba5 0xebc1fd83e70eb2 0xa1c1a3848909be 0x234c0598353040a)) (q (w 0x1e1c619825f0d72 0x20ac50c88350e96 0x20c440c882913b2 0x2fa21a3c0330cbe) (w 0x24dc4a683538652 0x1b7c4c743af8caa 0x1156263852687e7 0xadc46e81670559))) (q (q (w 0x250c4c688b90652 0xd44e28959112e 0x1656580899c8ab3 0x17de36386c51295) (w 0xfce2fb83f312b5 0x16562ac86550b29 0x5fc0dcc0470371 0xd9c15580d30492)) (q (w 0xadc0a280bd05e6 0x251462a88bb17b2 0x133c1d7889912b6 0x5fc5ca81b8875f) (w 0x2f45098d4101a6 0x22e446c82b7029a 0x27144ac88971286 0x165428084db075e)))) (q (q (q (w 0x20d43a58c330cae 0xd1c019861b0cbe 0x172c3bc831a8373 0x1f3c2e781e503c2) (w 0x34320f0c4bb0072 0x223c4c286211402 0x2aca0f2c5c90b96 0x138c26f89d9189e)) (q (w 0x25245148cc28637 0xc6c1fc837917be 0x23140a38951099e 0xebe26c894b09ce) (w 0x1114056805506e9 0x17cc236808f11ca 0x9845ef862110c6 0xfe420383fd0492))) (q (q (w 0xebc24481e1050e 0x2f409180e901ca 0x23144528af1028e 0x24bc44188e712a2) (w 0x13644f584cf1296 0xd427184df09ce 0x2ddc36f81e480ab 0xc9c44d40ad930a)) (q (w 0x79615b8a9506de 0x1b7c465859910cd 0x79650082b703ca 0x24cc263849719d1) (w 0x9840f289351146 0xfec20186290492 0x1364267831b06f2 0x1cc61b431b89ce))))) (q (q (q (q (w 0x41c23680e901ca 0x218436f85290206 0x24d44618aaf1146 0xfe4124826103ca) (w 0x122425a81e1050e 0x2b44d08a010636 0x2864267865700aa 0x206441489eb1056)) (q (w 0x13641a3865f1062 0x30cc27184df09ce 0xd401981b90d56 0x2e0c15b8a0480ab) (w 0x256444b894316aa 0x6e434286ab00aa 0x1560198c33068e 0x20842ec828f1645))) (q (q (w 0xf9c29788bd0956 0xdf424884271952 0x274c3808bfd06f6 0x27640b685d31056) (w 0x197c41a874b1052 0x30142528788815b 0x1bec3e880ad0912 0x5b45fe85d30e02)) (q (w 0x1d2c619803300aa 0x20ac4e98a19106a 0xce32f882913b2 0x7cc17e86bf0785) (w 0x13a43d684270842 0x4da02ac4ab0fae 0x1e9441080550d5e 0x1e1c47582cb171a)))) (q (q (q (w 0x20ac50c874b0ede 0x20a44bb883315be 0x1cac37d86ff0e02 0x1d941468d470de6) (w 0x32a202ac65f106a 0x124415080ad830e 0xa342728c93026f 0x208416a87ac8373)) (q (w 0x29d455e85570f4a 0x302c41041e1851a 0x61c0d787a50532 0x10b40f983c303c2) (w 0xa3427484270842 0x1a941d941af8fae 0x23f44c641e187e6 0x17cc0f089c512b2))) (q (q (w 0x61c1ae855705f6 0x7d44108d830a62 0x6bc1f283e30956 0x1bfc3808a75099e) (w 0x276414689770372 0xc4433782d6835f 0xa340b5829713c2 0xd74347855683c3)) (q (w 0x22452941e5830e 0x208416982e703ba 0x78414c81e50f4a 0x3841f3837907f6) (w 0x6bc50384df09c6 0x29d44ec81b90272 0x1cac380828d12ee 0xc39186f30ee6)))))))) (q (q (q (q (q (q (q (w 0x2b2070c6f70e36 0x276424882a1044a 0x2b637d8701051a 0xa7c0c3868d0c3d) (w 0x12240f780ad0542 0x1d2c3b7805501c2 0x2b7c4158a190e3e 0x1c043e888291066)) (q (w 0x351c41a87651866 0x156019865f051a 0x4da056c2610269 0x3614484848906f2) (w 0x1c0437d805509ae 0x20ac50c876f1866 0x20a44bb883513b2 0xcc32f828d1a8e))) (q (q (w 0x294c0ad862080ab 0x1bcc39581390ee6 0x5b41688ac681c3 0xdec4ec813682b7) (w 0x3841324137851a 0x6c441080a10a6a 0x1c417380a505a6 0x1084217842d14a6)) (q (w 0x4e40ad8181026e 0x27641bd837d0372 0x5b414689770536 0x1cac38c870110aa) (w 0x1c637987730eb6 0x29660284a50975 0xdf403884df0c39 0xa344bb80a50912)))) (q (q (q (w 0x1c638087d102da 0x135c6c2890907e9 0x1bfc37d82cb00e2 0x1540b682990e02) (w 0xcc14689771a8e 0x1dbc4148c330cae 0x20d438f87650e96 0x206441589d31432)) (q (w 0xf1a019c65f1062 0xca435140558c12 0x1c042e883e680e3 0xe5c02583c081c3) (w 0x4e615b8b68826f 0x56e4448bc71125 0x24fa0d7c0bf0fd5 0x2b020dcc9350db6))) (q (q (w 0x2df465441dd8c2a 0x1824309881a83c3 0xd419141f39582 0x7de01a81f683eb) (w 0x2a0a112c03513bd 0xd41904261806a 0xb2e01a8ae484cb 0x2cca168c035157d)) (q (w 0xd456c42d5806a 0xb9e01a87e285af 0x298a18dc035164d 0xd45ad4321806a) (w 0xd1e01a8b988647 0x2ea21d7c035173d 0xd45c743c7806a 0xcce01a8332885f))))) (q (q (q (q (w 0x2d92005c0350015 0xd40084445806a 0x5601a80148023 0x17a25dc0351261) (w 0xd4137405f806a 0x155e01a8c2e84df 0x20f22cac03518cd 0xd45a44599806a)) (q (w 0x187601a8c288bef 0x349230fc0351935 0xd451b468f806a 0x1c6601a88ec8d7f) (w 0x48a395c0351a71 0xd46714123806a 0x103e01a840e8e63 0x35f23a7c0351b11))) (q (q (w 0xd4579475b806a 0x6c45fa824c806b 0xa720d8c6fb00a2 0x2f4069424d8522) (w 0xa4644c894518aa 0x244c483805511f5 0x1faa14ec16711ee 0x1de606b8775816e)) (q (w 0x2804444814910f1 0x5340ac88aa8f13 0x1f8e369861e8f9f 0x1d5240dc25f0c51) (w 0x4e4411483d8606 0x2c00a88228273 0x21be00a87ea90ab 0x11bc232872b0016)))) (q (q (q (w 0x115624b8454917b 0x2c00a80111049 0x12f426181f3104b 0x51c36d811883e7) (w 0x234e46d897f137e 0x21fc019c1ab0065 0x66c2cf856491bb 0x2396019892a8acb)) (q (w 0x22d2476c28d1a8d 0x23c646a89070c3e 0x23c413f8a4911b1 0x250a478c4cf1812) (w 0x1b406980bd11da 0x23644be8701028a 0x2ba4244837d07ce 0x1adc32c882b1432))) (q (q (w 0x135c44b88e511e2 0xb0449548f189a2 0x225c01988f111fb 0x1b4c30f88a091e3) (w 0x187e46f88c1123a 0x2ba44c68d6512f9 0x24c632f882b1432 0x1e2426780330c3e)) (q (w 0x23f230fc89711e2 0x256444b861f0066 0x23c647687008c3f 0x1faa30fc61f1389) (w 0x304a47ec009001e 0x33c4574496393fa 0x56449849958fce 0x187c26d88e5131a)))))) (q (q (q (q (q (w 0x225c47282c1112e 0x1b42db8d028c3f 0x1b43d1895c9263 0x187c4ac47a3892e) (w 0x2ffc0b18d788c3f 0x26fe32c88330fc2 0xdac1b8827303e9 0x247408c891a93bf)) (q (w 0x308c46084db1926 0x22840a684cf0da2 0x92e524824a93c3 0xb041b38b670d7d) (w 0x92a4fec32f029a 0x1640d4424b8582 0x16ac0ed81d312be 0x7d445681750bc6))) (q (q (w 0x9fc36882c105aa 0x74a502c32d0652 0x5940b388f70b56 0x1f3c1b8836f140a) (w 0x26f4368827f0496 0x187c44b88e50582 0x23644fe88b88497 0x281605e842e93fb)) (q (w 0x1c0439b81fb01d5 0xcc14688ed0532 0x20c440c88350eca 0x250a503c6b70cb2) (w 0x22e41778a07140a 0xb044fe82e111b2 0x19644158a190912 0x4c47e49fd8d6e)))) (q (q (q (w 0x135c26889fd11fb 0x187c44b88e509b6 0x1f8c45c424b8496 0xb04267898d11b2) (w 0x276462784888c3f 0x25f441588291432 0x13844c68d650cbe 0x92c3e782c10c3e)) (q (w 0x92e47e889711ca 0x16ac0ba85e30a8d 0x92e12589c48c3f 0x2400781670271) (w 0x1840ed41398026 0xf8c27447e38716 0x92c4ac43e187c2 0x230c5578aea8497))) (q (q (w 0x10fa472c8a317b2 0x23b441587011432 0x1c4440843f8cbe 0x92c26b84d10d8e) (w 0x196c43b48fd899e 0x14cc26786571112 0xd9a32dc24b11fa 0x27f613288fd8d7e)) (q (w 0x92a32dc65b1131 0x1d3232dc65b1342 0x1d3626d84cf0066 0x2392514c2eb0d7d) (w 0x196c3a682c1087e 0x133c12586c700e2 0x10fe26884d709b6 0x1d3600580150f99))))) (q (q (q (q (w 0x14ac25e84650e56 0x246c24b8ce91696 0x5644158a1915d2 0x2396019891d0cbe) (w 0x7d4517c6bf06dd 0x277c17882eb146f 0x35944ca4a498d8e 0x4c004800f11e6)) (q (w 0x239416087cf1492 0x92c363865b087e 0x100c310443f899e 0x36145e286b711cb) (w 0x278437d8701124e 0x20642f9848911da 0x20c43528a1913b2 0x197c197882b1052))) (q (q (w 0x1c401989151182 0x134426d84cf0d8e 0x1ade0a28a3280e3 0x231c179832f013d) (w 0x4c004800f002e 0xb0436386b71492 0x92c32d84db00e2 0x5e019886c801f)) (q (w 0x2924038c65511ed 0x3c00b82c10f9e 0x3e32d824b087e 0x361414888ed0df5) (w 0x12244bf837d00da 0x5e4158a1915d2 0x2f6414889e313f1 0x31540a282c1128a)))) (q (q (q (w 0x1cc40ba81da8523 0x8b4051432f8582 0x92413e829f10ea 0x1b42d8832f07f6) (w 0xde4202805312fe 0x1bdc1f387110e36 0xa3447687010de6 0x28644ce84890522)) (q (w 0x20ac00b876f0e3e 0x22ec179865f106a 0xcc49682c11226 0x51426884d709b6) (w 0xb7435f401798aa 0x131c54a836b0206 0xb0448988bb05e6 0x8b64c7815907e6))) (q (q (w 0xdc41b5831f0d7d 0xebc35f8bba8523 0x8b2197c29105d6 0x196c007892d002e) (w 0x220c007c24b0066 0xf1e62983c6802f 0x1fa40bf817703ad 0x34c05b80bb0542)) (q (w 0x253450e894900da 0x12241f3837d06f2 0x23b43b78a190e02 0x197c14688351056) (w 0x229409d8a9f125e 0x10164ad8033122e 0x231221fc52f0a7d 0xdf44d84405880a))))))) (q (q (q (q (q (q (w 0x2864244870107ce 0x288432f882b11da 0x136c26b84d1080a 0x5c007824b0066) (w 0x2b0431685ec880b 0x196e29486830caa 0x322c4b08ab70d45 0x196c17682f505a2)) (q (w 0x133c4528af114ca 0x5c4ad894b11ce 0x3c202824b07e6 0x5e144888c801f) (w 0x152a125ca9f11b1 0x32ac15081e105fa 0x250c476828d0922 0x27643b784d109ae))) (q (q (w 0x20d450c84891052 0x3c35d86591056 0x784125889683c3 0xd2c50342ed89b6) (w 0x23c4418881901d6 0xf4a075c6bb0cb2 0x27121a5c6450c12 0x24ac44b82bb05da)) (q (w 0x12420f0c03303c2 0x30041f38b111072 0x2c008886e85db 0x57624b815c880b) (w 0xa6439b81fb06a1 0x27642e882ec8a97 0x1f5c14688eb07c2 0x1cc62a681908e37)))) (q (q (q (w 0x1f3e14f82a10606 0x1fa617182e50ea9 0x12ac3d487cf0921 0x1bfc39e871b0f9f) (w 0x250c47888ed051a 0x20d43b781e10066 0x197c415882913b2 0x15944d3471b801e)) (q (w 0x25722b2c391072a 0x25f241cc49700da 0x2a7c6b288d91926 0x225c69888b9029e) (w 0x20a450c89d90912 0x27144c6865f1056 0x78438d829b1256 0x177c2a341e18066))) (q (q (w 0x138417645ab8b56 0x51c6b242ed89ca 0x21be44d88a90e37 0x1502498c4971261) (w 0x33c424449618a5e 0x27866a28126932b 0x23c41f3837d1341 0x220424484d709a2)) (q (w 0x278e32f882b1432 0xb44232846f07ed 0x149c2f685290942 0x131c362814115fa) (w 0x2f1c56086a3048a 0xdf417688790282 0x1b1426786570a66 0x26844448877098e))))) (q (q (q (q (w 0x20a44ec88350ede 0x22644f188810912 0x3c32f882b1432 0x78c24842ed83c2) (w 0xcf463449e381a2 0x4c0048822940f 0x7dc03c8822943b 0x41c08180e701ca)) (q (w 0x19d434f4823943a 0x132426088550c26 0x281c50e82d11046 0x38401382891272) (w 0x20a44ec84cf06fa 0x228c09d86bb09a2 0x1df426d88c30cbe 0x197c4158a190912))) (q (q (w 0x135c47883e68efb 0x16dc1a54a1d89a2 0x265c23e82810d86 0x4cc075806d10d2) (w 0x233428a89710276 0xdf41fd8379123e 0x20cc3f08033143a 0x20ac50c848906ee)) (q (w 0x134426b84db0cbe 0x784176877d0d76 0xdf450e40eb801e 0x197c4158a190912) (w 0xbb43be80eb115a 0x782075c00f03c2 0x29ca075c0eb0caa 0x53c2638527092e)))) (q (q (q (w 0x133c49a86c51146 0x197c4158a190912 0xd2e07581e105da 0x246c362814f08a9) (w 0x2fec4c14455923a 0x17443e78c008a2b 0x9343a8477d91d6 0x94c12d85350322)) (q (w 0x10b405986210656 0x2ce53a84270842 0x94c55e822b0c45 0xb8c17287510606) (w 0x1ea429a85370532 0xa340598c010956 0xcc3be40b38d72 0x1f5c1f0882913b2))) (q (q (w 0x23b437f873d11e2 0xd2c14688eb1056 0x3c32f88350ede 0x278c6b240eb81d6) (w 0x93603685b102ba 0xd2e5338aa51155 0x78450e837d0765 0x20ac50c89450912)) (q (w 0x234a210c0eb0cbe 0x1bec2678ae90166 0x286424486ff0e7a 0x10841f083b3131e) (w 0x23b414687d711d6 0xbb4075894511e2 0x20c43b787651032 0x197c41a882b1052)))))) (q (q (q (q (q (w 0x2ce0f0800f0066 0x4f45ff845d10ad 0x1f469b40eb8256 0x40c07380e903ee) (w 0x184c1688d75020e 0x2392176c87d140e 0x1941eb80e1088e 0x209c1c8839d110e)) (q (w 0x30c06084911826 0xbb44468d45024e 0x1a9c44985f301d6 0x21e45fc833b0d86) (w 0x195c46e8877093e 0x134426d8501099e 0x20c440c882913b2 0x20ac50c848906ee))) (q (q (w 0x30ec46a40eb8cb2 0xa6c1be8b0c8767 0x1b0c4c3892687af 0x33341d943e197f2) (w 0xcc1eb80e107c2 0x276426884db099e 0x20ac50c84891052 0xf5e35d80eb0cb2)) (q (w 0xf8609d814310b1 0xf8444d814b10b5 0xf860958bff08ba 0xb440058073188d) (w 0x350415d88df0f9a 0x1086221824713ca 0x9c00883f901c1 0x2f407280e90842)))) (q (q (q (w 0x293c54f44218886 0x49409386a70842 0xa6c26780bd0676 0xab2210c4d10a02) (w 0x29a4105842d8642 0x66c2d28d0703b2 0xa2446488cf00da 0x37224fc2bb15d2)) (q (w 0xeb4699849d00ce 0x1e3424f837f137e 0x140432b8d8501c2 0x20a44ec84d109ae) (w 0x19644158a190912 0x230415d86bb07c2 0x76224fc03309b6 0x9246a086a70552))) (q (q (w 0x34cc03685b10be6 0x233446486210c52 0xfec1bc840302c6 0x230415d849f06fa) (w 0x3ac1eb83e10842 0x27643f088190912 0x20a441988311432 0x136c35d86591056)) (q (w 0x133c01986570a02 0xc8416883a881d7 0x222444984c710fa 0x282c351833910ee) (w 0x5444b388568753 0x21f4168865b0256 0x1b1435182fb0672 0xea443b8889098e))))) (q (q (q (q (w 0x22d43d188a88753 0x7621ebc14f1142 0x9dc4c18981091a 0x182403686550b6e) (w 0x26244b782bb0642 0x324c1eb891d11e6 0x1a7c2f986a30696 0x35c21f0c4cf1416)) (q (w 0x179c52d86830982 0x22ac190860f05a2 0xce450588f31312 0x24145748b0c891b) (w 0x359224fca0b11aa 0x12ae49389790576 0xcac29ac39d01c1 0x4644b9825706fa))) (q (q (w 0x138464984ab0c12 0x12241f0848d093e 0x20a450c89d914ea 0x1a8c2f9865f1056) (w 0xcc5058bf90d3e 0x2cc07583a90536 0xf86267800f03c2 0x123615d8a9f1195)) (q (w 0x20fc1be82e5148d 0x98c12882ff040a 0x4ac0a5886712ce 0x20ac50c88350f0e) (w 0x20c440c882913b2 0x139445586b90cb2 0x9245ed42ff89c2 0x273c00d8561088e)))) (q (q (q (w 0x76a24fc19b0b4a 0x8142d881770492 0xe74070837d1302 0x20dc1c8849f1306) (w 0x21ec06980b90922 0x324c4b7806d05fe 0x247415d848d09c2 0x27644158a190066)) (q (w 0x196441888191052 0x231a102c3770d72 0xb4417fc0130012 0x226c610887b0cb6) (w 0xce407b834b1182 0x2162255c6c50d46 0x4ac0a7815712ce 0x115622a88a089c3))) (q (q (w 0x2600980090fcd 0x2ae4454865b05a2 0x115415d887b1aca 0xce42558c9309c2) (w 0x81436286a305f6 0x20a450c89d90912 0xf8435c86591056 0x133c01980eb0752)) (q (w 0x3e05981e1001e 0x3ae05e813b11f1 0x81615d850118aa 0x48c03080e5101d) (w 0x324c46d80bd01a6 0x131c43d8d6512fe 0x22ec102898f029e 0x20a450c89d90912))))))))) (q (q (q (q (q (q (q (q (w 0x226415d865f1056 0x2cc007892d1226 0x133c019865703c2 0x1cac03187cc801f) (w 0x2ce24b852501aa 0x786008800b0f99 0xea614085b703b1 0x277c17482ef146d)) (q (w 0x9a405442e98da6 0x404083811505a2 0xb4432d40a980e6 0xad417441158d8a) (w 0x115650c8a4a87c3 0x1b1435183390229 0x9ac13b81f689c3 0x196e2db81d50a6f))) (q (q (w 0x224c369c5f31941 0x1b0c42b88830d4e 0x2fe419d813d027e 0x140c2678879112e) (w 0x23c444088311032 0x136c32c84d71212 0x5a395c00f0a0a 0x225c19d86a705da)) (q (w 0x2204267870110f2 0x196426b890911e2 0x1cac007850509b6 0x208a00bc88910ee) (w 0x24e2176c8e305a2 0x4ec1768a070512 0x9c46189431146 0x1adc09d88c48e57)))) (q (q (q (w 0x4e609c85988d6f 0x92c09c8a9f1189 0xeca35bca1f0d6e 0x8bc18e43b38512) (w 0x259c6088627059e 0x236442d83b304c6 0x20c440c813b0296 0x34c412542cf8cb2)) (q (w 0x7e4402424b9256 0xbec1908ba1128e 0x233a18ec19b055a 0xaec17f831d199a) (w 0x92c21088c10766 0xcc32b86b7059e 0x27643bd85070a06 0x1c0439580271052))) (q (q (w 0x135c48484b911e2 0x136c28284a50cb2 0x133c00784b5002e 0x293c54f889a859f) (w 0xcc380872b059e 0x242447884b5099e 0x196426d801709ae 0x24d2167c00f0a0a)) (q (w 0x29942cc42ff891a 0x28218ec8f31296 0x1c7c04184910056 0x20e41489d9106a) (w 0x282c3028b8b0a29 0xa1a050c98904ae 0x63c05083b384c6 0x1c0437b88110e72))))) (q (q (q (q (w 0x52c43382510106 0xc741fe84090256 0x1e1c49a82bb1156 0x20644148a75106a) (w 0x139401c86591062 0xcc48e898d05fe 0x5c16784a5099e 0x2fec6384083801e)) (q (w 0x262412b8a0b0682 0x41a050c9d31432 0x219c3a7807505ea 0xa1c31082630be6) (w 0x20c440c80830142 0x23cc25a86591056 0x139401c83fd080e 0x3c25284cf05fe))) (q (q (w 0x247415d88ab063a 0xb3c4c689350066 0x2844154083802e 0xc74041865f0d72) (w 0x3c25288ab0072 0xbfc27289350576 0xb3c019891d131a 0x1f5a041c4cf002e)) (q (w 0x28625284e90e02 0x2840f788f10fa1 0xb04524425191da 0x944475894b14ca) (w 0xa344c688f31156 0x20c32f88350ede 0xcc00b82cf123a 0x54c1f04017801e)))) (q (q (q (w 0x21f443b88811106 0x215c4b388928107 0x1a0c09581510bce 0xce419082d1022a) (w 0x225c36286a305f6 0x21f443b88810106 0x5c00784b5099e 0xba4497408391ba)) (q (w 0x299447189151146 0x54650f85011146 0xb3e0ac814f1149 0xd4c45288e709c1) (w 0xcc0a882cf0ab2 0x140400784b5099e 0x22ba0a8c083002e 0x22d41eb8bb71792))) (q (q (w 0x17cc17d896704ae 0x22e43628ac10d46 0x55c45188a110b2 0x133c019812b029e) (w 0x20a453a89d90a02 0x29cc4a142578cbe 0x4540ee8938859f 0x24cc16783bd072a)) (q (w 0x149c2948497088e 0x133c47189430d8a 0x197c4198adf096a 0x5c041815104ae) (w 0x125c37c42cf801e 0x1404255824a85d3 0x237c270892a8497 0x25f400484e085ff)))))) (q (q (q (q (q (w 0x2e9c1d989bc8013 0x2edc242431d8aca 0x1384294843711f6 0x26418e86c51582) (w 0x1bdc1ca8713009e 0x245e683bd078a 0xbfc15d887b1aca 0xe41fc83fd0802)) (q (w 0xcc167824b09ca 0x140425284b5099e 0x20cc56f882913b2 0x95c32f88311032) (w 0x3c00b808302a2 0x74413a84848013 0x5a4457819b17f6 0xf146028bc9008e))) (q (q (w 0x19541fc8401115a 0x290422384e50072 0x17cc21b8321092e 0x1a8c29385291136) (w 0x22e436280f71582 0x228c450889f149e 0x29d456f82570012 0x20ac414883313a6)) (q (w 0x133c01981510cbe 0x140400784a5096a 0x28a004c083002e 0x2082041c20303f6) (w 0x1eb439c80998e62 0xc5418788f10dee 0x9444f482a10922 0x140400784a50066)))) (q (q (q (w 0x1dbc14688ed002e 0x197c41489d9106a 0xcc40fb40098012 0x2a3c06d4017866e) (w 0x28ac4bf8cad00da 0x92e514871482a3 0x23f212bc0091131 0x22ec09282f301ce)) (q (w 0x31545ec8145017a 0xaec48984cf09b6 0x56419742cf928a 0x256c167898f07e6) (w 0xb3e4a282bb1226 0x251432b82051175 0x24019892d04ae 0x263c0a788ba85ff))) (q (q (w 0xc3e004825705fe 0x74418ac249069d 0x5a414b8b13025a 0x1c44602816f009e) (w 0x350c37d86f3133a 0x2f341e289a90336 0x5441fe84011826 0xbfc15d84a50072)) (q (w 0x20ac4e988350f0e 0x184187883315be 0x251405e88db151e 0x20a44ec84910722) (w 0x271412b82cf0cbe 0x3c0048033125a 0xff420087b8859f 0x251415d803902a2))))) (q (q (q (q (w 0x2b7c17f84a5059e 0x24b412b865f1066 0xc3c00780090066 0x197c41489d90ba2) (w 0x2424478865882a3 0x54400784d70a0a 0x23ac116895a859f 0x20d43b78251051a)) (q (w 0x54412b82cf0cbe 0x3c004892d138a 0x1432004cc330066 0xb44081400f88ba) (w 0x10ec21e869e82a3 0x110427c422d8756 0x48a128c6a30d42 0x234090425781d2))) (q (q (w 0x40c09182d10d3a 0x9a416842cf8276 0x11cc03b80b1020e 0x76c109868285ff) (w 0x1b0c2db82770bce 0xc760728122861f 0xcbe27a84f71ae1 0xce64648ae91199)) (q (w 0xf5e23c85b70c89 0xa620d7c1af1285 0x1d521f0c2e502de 0x4521f9c73705c6) (w 0x87411241dd83ba 0x2af2200c6c5098e 0x10263038c1d0606 0x167c30482770c7d)))) (q (q (q (w 0x77626381dc8843 0x6443aa82fd1579 0x1236008874c890b 0x12ae6988d1d12f9) (w 0x7da272c01110a9 0x234055431f863e 0xb445b681f689d3 0xab2281c22109f3)) (q (w 0x39c4fe45158336 0x15661b382730206 0x262125c24b0521 0xa7c150868d062e) (w 0x1b7c0a4824a8133 0x159602c87768497 0x99218ec0b70639 0x27e04f837104e6))) (q (q (w 0xbc417586bf068d 0xc7a139c6df013e 0x125c67e431f864a 0x51c263831c864b) (w 0x181639f81908ba3 0x1a7649a8d651265 0x4e3f380130639 0x1ade41489d91799)) (q (w 0x12aa37cc01713f1 0xd02255c98d028e 0x1c564e98a190a5e 0x2f9c058821502f9) (w 0xa1c46a421583aa 0x75c0e8859f0492 0x350c4668c0502d2 0x34c05e88cf0336))))))) (q (q (q (q (q (q (w 0x304c1e28391008e 0x3841a583fd0922 0x274c4ec8adf1032 0x20a441988310d6e) (w 0x139c26c86591056 0x74615d800909be 0x2354395ca010b29 0x1cc646c88bf118a)) (q (w 0x253c4d388fb0495 0x2f435782bb19fe 0x263439589888e6f 0xef2395c94b11e6) (w 0x14a41ca844719ba 0x1cc439581470e6e 0x74435486af0d56 0x139c26c84cf0576))) (q (q (w 0x224a0e8c4b50012 0x1b7c36d88830766 0x149c44b83c5009e 0x1bdc0a083fd0e26) (w 0x21dc444887901c2 0x1adc4ec8adf1032 0x196441488331062 0x139c26c84cf0066)) (q (w 0x128425a800909be 0x56a395c3ad0cae 0x21dc44488790282 0x1cde35486ab02b7) (w 0x136426786570e56 0x1cae25a800909ce 0x65e0cb819d05d9 0x167c38c862d0ac1)))) (q (q (q (w 0x238c0dc893f0a52 0x9cc49741b9926a 0xa1c13182ed943e 0x24e402781970372) (w 0x250c1e287130722 0x228c37b84911826 0x2b7c40c80e107fa 0x20cc41886b713b2)) (q (w 0x133c01986591052 0x51c47184b509be 0x74446184d9126a 0x65e00484e70e56) (w 0x287c49782731285 0x24d40a381970d5e 0x1cac0e888e31186 0x2427384d90066))) (q (q (w 0x1840094197932a 0x21bc46480bd01a6 0xd2c43d82bb1aca 0x139c26c84cf0027) (w 0x6e60048197096a 0x2f40e8c34b01a5 0x25bc465806d0e57 0x2427384d90372)) (q (w 0x6e64ca82bb032e 0x89e349822706a1 0x56e44986db02b5 0x22340cd85a50abd) (w 0x56c31085f30bea 0x225c01c840707fa 0x19644188819110e 0x139c26c84cf0cae))))) (q (q (q (q (w 0x12d400484e309be 0x225c12588828e9b 0x195c39b874c8e9f 0x2427384d9099e) (w 0x265425a81b9032e 0x2426c81b91112 0x1a741d98a1e8373 0x24fc32c88311032)) (q (w 0x149c43084790d52 0x133c25a82e90a4a 0xba649a8933092e 0x1aa43558119127d) (w 0x122450c882b0cb2 0x24d4267814705d2 0x6e446188811266 0x139c26c8033032e))) (q (q (w 0x11ac29441978012 0x20b449341b98db6 0x287c35781e10372 0xf14023804f01a6) (w 0xfe41fe87131256 0x1c0407086f710ba 0x3a4059891b0d6e 0x12d4450831d0246)) (q (w 0x28644ec8adf0912 0x51c41588291066 0x2474460865f017a 0x65c46f88dd122a) (w 0x139c26c84cf0066 0x65e00484e309be 0x2552174c6e70bed 0x92a1d9c9070496)))) (q (q (q (w 0x92e5688bad11ee 0x233a35bc61f03ed 0x124460983911a86 0x1d3624381968e6f) (w 0x196441489d9189d 0x5942d5890e8eef 0x1dec00b82ae8ef7 0x1dee05e82bb0c3e)) (q (w 0x92c3bd83b31755 0xdec3bb86af0d56 0x2f468e83770d0a 0x137c0cb81470576) (w 0x2ae4009424b8012 0x2f468e824b0956 0x139c26c84cf028e 0x2352009c2bb0012))) (q (q (w 0x20a42d586590d56 0x1cdc46389d902ee 0x2352125c0b9017e 0x111c22d85290db6) (w 0x11c03383c310b6 0x74456f8b7d1842 0x74646c86591066 0xece35786ab0e61)) (q (w 0xce4464824b03a1 0x20ac1a58a191aca 0x4c46c83b30cb2 0x139c26c84cf0e9a) (w 0x65c1bb800909be 0xd2c47c40138576 0xaec00988cb017a 0x2427384d90cae)))))) (q (q (q (q (q (w 0x1b9c13f82ca8027 0x51c47182ec83a3 0x51c627869c8497 0x137c62742ed926a) (w 0x196441489d9032e 0xcc4a1824b0d5e 0x139c46184d9126a 0x24e219cc0130012)) (q (w 0x16941be84910a6a 0x9340ae89e3126e 0xbb419c89331a76 0x1abc32c882913b2) (w 0x24d40a389430496 0x136401980131186 0xddc00484df09ce 0x21f43a74013832e))) (q (q (w 0xe44032849e8497 0x2a040608491104e 0x313c4438289111a 0xddc26f80e1004e) (w 0x206441489d9032e 0x131c0ad86591062 0x92c357889710ee 0x139c009888910f2)) (q (w 0x195c267800909b2 0x17d46aa888c849b 0x100c44586210be6 0x934176c37d07f6) (w 0x21dc40c84c702b6 0x92c35786591062 0x22240cb84cf0cae 0x24273887909b2)))) (q (q (q (w 0x1b4a125c013112e 0xf642b08857088e 0x209c1c880650152 0x66c43e80c10922) (w 0xcdc65840c18b4a 0x304513855f166e 0xa24446819b0b4a 0x3840138c4f110e)) (q (w 0x65c1bb84df0d0a 0x20c440c882913b2 0x186c43c81410cbe 0x225c43b84c702b6) (w 0x92c51086af1112 0x136427380130066 0xbb432b84cf0012 0x206443b84c702b6))) (q (q (w 0x288432f86af1062 0x195c44488970496 0x139c26c84cf0066 0x220400981970012) (w 0xb4408340138026 0x2cc627891a8183 0x131c2e8812301d2 0x20a44ec892b1142)) (q (w 0x230432f8147017a 0x237c46e8915123a 0x139c26f81970026 0x2401984cf09b2) (w 0x2ce59e848a8027 0x2ca009c0131865 0x24c44aa40b3872a 0x1b7466440e19292))))) (q (q (q (q (w 0x25244be89791152 0x63c39d8af682b7 0x65e0a7815c831f 0x1ea43d28d7f08d1) (w 0x1a34188870f10ba 0xa7c39c873f0452 0xa341ca80990542 0x23b4019849109c6)) (q (w 0x276441a876f1056 0x24009865f1052 0x1ea42a6839e8497 0xa7c39e868d0f26) (w 0x124427180990542 0x20d43b7824b0133 0x2414688ed1056 0x197c41489d90066))) (q (q (w 0x28a125cc330026 0xa620fec20703fa 0x1d4409a81fd0106 0x10ac18b83110a26) (w 0x12e44848429083e 0x20e397848b051a 0x137c2718d8d0131 0x20a44ec828d0066)) (q (w 0x122400488350ede 0x20ac50c824b11da 0x26661980130cbe 0x1dbc146868b053d) (w 0x264009865f106a 0x1452004cc330012 0x1544349899f05f6 0x19644148a7513d6)))) (q (q (q (w 0x25d42e685cb0b9e 0x53c2708d65136e 0x22c4480898516ee 0x136c4c388d08027) (w 0x223c4588013040a 0xcc49189b30cae 0x173c3d4828d1276 0x2432c882b0b9a)) (q (w 0x223a009cb63099e 0xcc009809994ae 0x196441587a9051a 0x4e00485cd0b9e) (w 0x7f6263814f09c1 0x1aec4db89851366 0xb52102c9010d5e 0xa44173820784ce))) (q (q (w 0x8144a8824b829a 0x20a2102c6a91202 0x936146865f12ee 0x133c44782051161) (w 0x24ec00980331246 0x10ba009c009049a 0x4c61942058802 0xcc004824d0132)) (q (w 0x304c5078b928013 0xce2d18d188027 0x35a04cc4951429 0xa260a7824d8932) (w 0x92176c37707b1 0x1f7c31343398832 0x2e432887ea873f 0x115457443b3817e)))))))) (q (q (q (q (q (w 0x100e36580988803 0x2b0c3fe88510aa5 0x126c68d44198f8e 0x2dc05d8968883f) (w 0x10ae306855e8853 0x76a1e0c0470781 0x31ba135c5b704d6 0x219222ac4db0262)) (q (w 0x13c40dc446989e2 0x2ba422b8a5e893f 0x14d627a88648957 0x2ba22a6c26310e1) (w 0x1814484455192c6 0x31ec2fc85fb054a 0x25a22d5c697160a 0x17362b280d300c2))) (q (q (w 0xe3c21d83ed09fd 0x24c441c84790a46 0x130c1c745cf8db6 0x19aa2e7c9310b9e) (w 0x1de2302c5b50dc2 0x1faa32cc1470aca 0x2ba232fc06100b2 0x286c0e1468b9436)) (q (w 0x5fc0eb468d95d2 0x1aae5078bc88d3b 0xa7a369c02f1951 0x6343e447318ed2) (w 0x5a40eb4737873a 0xcc002817c8e77 0x5a434e473f8416 0x762009c7c10026)))) (q (q (q (w 0x5234ec1d70e7e 0x122239fc4bf098a 0x1924536474d94ba 0x1dc43cb8d768e9f) (w 0x1de607488648eef 0x1dee5e683971679 0x2b0c3fe885115c5 0x138c2fe848b0f8e)) (q (w 0x14bc200477d8736 0x181624c86048803 0x12223c6c27f1375 0x2fec4d24793968a) (w 0x151a3dcc4cf0f47 0x123a3e4c5e10702 0x1edc4ec85510f72 0x13dc29a455195d2))) (q (q (w 0x1ee619a85368a6b 0x266c5d683c10025 0x304c3e3879d072a 0x126c50a43c192fa) (w 0x1f0468987c28f9b 0x15023e7c52f1826 0xa564e987a9052a 0x27023ebc0bd1501)) (q (w 0xecc14447df8012 0x126445c814f195a 0x51c6568658900b 0xc1c4f7865991b2) (w 0x12644e288051286 0x1dd605d8774901f 0xf6c1ef84330755 0x20862f9856087b7))))) (q (q (q (q (w 0x208e271839b1931 0x1b2c354880f112d 0xb1c44b480f8fbe 0x203e3ef880f104f) (w 0x20b60ec83a11a4d 0x20c6485831d0b99 0x71e06981c70561 0x16c40bb83850a8d)) (q (w 0x146c28b831c906f 0x50448580d70b9a 0xce441b431d912a 0xca19cc177070a) (w 0x5c6c340338336 0x65e0cb88b68a2f 0x5fc0cd8b931349 0xa8421386d28a37))) (q (q (w 0xa34213c491091e 0x1b4e0a587ee8b9b 0x1a5c2118231148d 0x12e425b88f5021e) (w 0x1ca442882e505c6 0x1c9c22a8131061a 0x123c46c87cb1586 0xf02211c4d9017a)) (q (w 0x107c4be4837875a 0x1c9c46c813b106e 0x1aac4e44837858e 0x126c03680d88d57) (w 0x2ce4355883f92fa 0x22e441b82e505c6 0xb1c4cd84b9096e 0x323c41f483789b2)))) (q (q (q (w 0x108c54089a7106e 0x1bb44e285b509b2 0x203c4c683430d52 0x108e3ef82c71336) (w 0x11744be86d310e5 0x27643ec851308ae 0x136c098848f1172 0x2be2369c0bd11b2)) (q (w 0x20de22b839519ba 0x1b4c54089a7107e 0x2634354842315f6 0x1f7c163899b101e) (w 0x26340df89c48847 0x1b4e2118943101e 0xe5c3bd80291615 0x35dc4ed848e8ef7))) (q (w 0x1c0437d89091b0a 0xdec3bd88558972 0x1c1c0274857851a 0xa7c1f082fd0606) (w 0x1efc099876f0eca 0x215c57484ab0c9e 0x6ac1bd84570ef6 0x707851a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287809450645631892445676572082213),(1,3284998),(4,991336),(5,119860593524869),(6,549711271242537766876087525511),(7,106390195001530327535157265),(8,119860593524871),(9,70124486700650727977295945),(10,119860593524883),(11,860288145685758111),(13,8560118009301034123397),(24,15680047735518695325703),(25,9187518990184724373638),(26,1040433780048076967),(27,1035925232752582793),(28,3911142140323983638604),(30,7969822193993922060423),(32,113263121064087),(34,571988146213632262875227684999),(36,1540361930015563999),(40,39583492415494),(42,1148550411634647206),(43,33249297426095924069081126),(47,539803519761609985081052635269),(56,16979877988),(65,167861353046977336661663371577936098386068136569789119299661840392),(76,9445854485755054194857),(79,5192774760216294470220711923540121),(80,38084705520616068362780678),(82,881518488354874912143261278244),(84,344402312522002174164200278620030905680005),(86,87046828264671275875835934),(89,3837386689775151906824),(90,139104327958628),(96,76472675441733133845897356),(98,100066162565253),(112,557132262127893157295816245312),(117,614085966120673106360077099161),(118,999920078253432979),(122,8302016706409154158738),(123,1148557008301383839),(124,66498963579883554308505740),(134,69827109068831),(137,8228238736214193266828),(138,5172640914601323059104852559003805),(140,77380144799411770624311449),(143,572010485298765879),(144,57429843203460139597349006),(145,4503239674595355770091976782979222),(148,614085966452719003286342148246),(155,12101532526851450544135),(156,631425891714906540893229228086),(168,76472675441733133845897370),(173,60453080143743041032224832),(174,8301940149613870915734),(175,9445746396616225054880),(176,22952271969),(177,12987084350772744921120),(184,1315106069726691365),(188,11275640973),(189,125355869667493),(190,125355869642884),(197,11437445232199360462895),(199,2150158270771006064192034567413766),(200,10847144907794660253702),(201,10847144912193109417990),(203,74961702756256622232911992),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(214,6491138634680916055087439637979173),(215,9297848146915528572982),(216,6287861445941187116672679873159174),(220,76473450434700800018735264),(223,69825498456119),(224,12987084358469326438480),(225,106390195064589518612693065),(227,70426718218622925821649046),(230,2801887),(232,596755108134178583095383679133),(238,631425893117043759520488358045),(239,140204444623079),(240,8043708269822064345128),(241,8560262138234817019975),(242,7261870199318887106998354420621353),(243,279807396018245097444260397102),(247,191321466445903),(249,631425892895669319290288210022),(250,1148524020670759074),(251,102266259734690),(254,631425892895669298396614860953),(256,38690312250164139675861065),(258,5172640914599920939915467216363670),(259,7121294490099581730973),(263,1157564208629153856),(266,315819923719749666850701375475543732002952),(267,633898146676301985933656662152),(268,1139540463197888669),(270,1067474069577007261),(274,5192928284428129117191315299475606),(275,4259940559476237568243381248982583388135735356),(278,1153061707776057478),(281,128452426897000134244352014),(287,67102172214685994126139542),(289,2596462900193605457090606491222064),(293,633883637574137177382560440473),(294,9187491959789323493526),(295,14610330271413866733609),(296,9445881506804203503774),(299,4503239691822622491081436701073558),(300,77380661429843023222284383),(304,77379554463061318557016224),(306,869299742987010207),(309,72845197051657589062140040),(311,1085473625552068770),(313,5132006761079010997804750182015129),(321,1387164214594256937),(322,14130782456952109105200),(323,7464243680949937355647007440216112),(324,9187491959789122166934),(328,633883637721715641268915421344),(330,15385134053809688690756),(334,734156016010969188),(337,4259864303160851766532630864434352475890499590),(339,1121523314164293758),(357,77378373727307818400473245),(359,349852647469084756942318556027249721786513),(360,1139514621251829917),(362,869298643609600157),(363,633901471333153050184327495884),(365,1135012671898615963),(371,633883637574137181230851162269),(372,596755108134178590791965081757),(374,8560226109437932273733),(379,7969898764534040232089),(380,138551150108828),(383,42041298004426938713246882526248706184),(389,14905541226988472623148),(391,5172640919436952465024179795992712),(393,14093889002891697938463),(394,11806713380046446755872),(397,633898145016036472503902929055),(398,5213193354406831363908568475680888),(399,869299743725289634),(400,1148522920622260386),(401,633898145016036472505312231584),(402,8301940144665598804103),(405,13208364209916567396422),(407,9408848406517640323168),(409,77077913371508819166044296),(412,76171182104311845520212101),(416,13135613061535890161741),(419,633893309312739995191319216287),(421,88520954478622),(422,972878684850667529),(425,1148557008100139191),(428,222654795948071),(430,1396172513494884393),(434,68009493773203470409785497),(441,4706053878899433496267874852995204),(442,896305396087570564),(452,125358017413317),(453,112163609419908),(454,125357748953220),(455,125358017388676),(460,20805312567),(463,106692426456441132325404720),(467,113263121064070),(468,72845197051654290325774472),(469,126457663250566),(471,1139516821281816738),(473,1121496922798088324),(480,623991905909985425744733208679),(483,77380661380303426583543967),(485,10920940921525859852296),(489,38552277347015212295478140490153599112),(490,72846230253987597116801177),(491,77380144857960215047700649),(493,70126184012810432111771782),(496,1387164214929801261),(499,1837526928123871308),(501,923326993851793540),(503,103375185313605697539735558),(505,67132261031769690168425751160866275334),(506,186923755470925),(507,119860593524899),(511,13614273640482575450192),(512,77380660763244851926630473),(513,9408960997607635091625),(514,138553096519884),(516,906265805156997957200971833399),(519,5172638443557316751253578446143660),(521,77380144857964063808397509),(524,849265557261980495376026419238),(527,75263048690883548272599190),(528,77380661380311127124451497),(529,5213203258833803118170290172788801),(531,12618969118381743464498),(532,9150301217023463555192),(533,1085495069048692902),(534,9408668240540165521570),(535,9408668240540165488790),(536,128452427041132916653998094),(538,1139543210634780829),(543,13134568226422474448932),(546,633883637721715641268445642897),(554,576514084791918623),(559,102762605831904000993771526),(561,16979419236),(563,77380661380308926490812592),(564,74961702855362755492569208),(576,39881383643391652943156546327947608200),(578,549947818492364120038814718017991208140806),(582,981897982156013608),(591,76473450434699699634307231),(595,77380587593328782958895257),(597,38689795646745686802243616),(598,15385134048311526514714),(605,1148541615004549255),(617,4722938493354742628384),(618,12987084341976248877087),(624,5172640914601323059109800361328797),(626,981897982156128310),(628,62870599701049876713406600),(636,626464157218722869561577955485),(637,139653010940062),(638,886454532439467932373158797348),(641,626464157144890856170887290927),(650,1040435979876753577),(651,75262384554053699334561942),(653,886440028281417914968601043017),(664,222108194734179),(666,9408956492908697215096),(667,1085469776657326242),(670,6003855717405094578133721810280484),(677,53175367130497435231546560015996616710),(678,9150233644884560453681),(680,633902378285785627405849428041),(681,7748766872353378643851472991404070),(683,9408924972108614082722),(684,36557684859612732508375924543407251613),(685,14093889002893577035807),(690,6789163015433742393479),(714,76473450290564718738555040),(716,77078355922229802355146912),(723,96718788507646094452588575),(725,34896808381026755068828250071050455466252880379910),(736,1643872141999194156),(739,6004321182859828938078344638955526),(742,1540401503708708919),(743,345768926515665459991283141704777471303812),(744,626465670146839781278420770963),(745,12618906069084391374855),(749,1639371844329504812),(750,1639370194458083372),(758,633901773527669423098173849757),(759,1148557009375518910),(760,67102393593621030745907350),(763,633898145016018457555637633181),(769,13503521126143398363182),(770,9187564039924960534681),(771,13503584176538181550126),(779,1080995317645164718),(780,1144046262788145326),(782,9445881505702342918306),(783,1085493417432424617),(796,25301082209),(797,1032553218662287141958863921200),(807,3837337142482669436936),(812,76170628643433493229150238),(813,596747854320938922644857962632),(815,1135000025098764425),(817,8892371098750474723463),(818,1121527164670107745),(824,76472970526560426597548086),(825,1783494729926393914),(837,194070581051465),(838,38690312209625145557090377),(839,9445881514498435940514),(846,5050894465311373050873957045289096),(853,4058752127208975482953),(859,72846230123374959975014562),(863,869296994543542434),(864,6789163014883583877265),(870,141304358969408),(873,5213208217849175384345798677168193),(874,141303955308656),(875,111229919737759704493654064),(876,2941225),(882,1121523865665151129),(888,6789163015433339715717),(889,3186694),(890,16710443045),(891,3219462),(892,55314702688530248192221337),(893,3252230),(894,32038674289823494663643175),(895,3317766),(896,3350534),(897,27985150020),(898,10957937993567776989225),(899,28082537839192104479000603422083260471),(900,22952026143),(901,97021019899522999416127536),(902,8486358059002946240680),(903,1769972931565568044),(906,1878058226131181645),(907,206716306989121),(908,5192923329041194566386265514852509),(909,8301940157860812152985),(911,3547409),(912,3219739),(914,3350811),(915,572010483352567839),(916,3547423),(917,55617339926760382251401246),(920,228702579777586),(922,70124486763723117422649479),(923,468430990256562183),(925,8560118005452541853733),(927,1013431426018943123),(930,2548009),(931,72845455238512379174199438),(933,3547433),(934,3984965149814424305732),(935,484582529668026324990156553190806934372388),(936,1783483730447679532),(937,1806001730732277836),(938,1819512527466643500),(939,1842030525603495980),(940,1824016129241759820),(941,71939646596761015184359593),(943,138549270929561),(946,3547445),(947,70377267453983),(951,3547447),(952,1860056472676327497),(954,1134994527540666500),(955,38387564205352827518263364),(956,74961001793487122862399608),(957,3837251567491471523847),(958,572014334193557566),(961,8117553784115428581533),(963,3547457),(964,106113677393950),(965,450401749011308550),(966,9150454352606141546608),(968,12885721152),(969,6174588996),(973,316951037621258186405846327304),(974,3481929),(975,109412614594610),(977,77380661411839072690700390),(978,224307217989731),(979,12655042948649678766160),(980,229256362475570),(981,1801509128435875898),(982,1837537925454839866),(983,8892362091551219982469),(984,1819523526945357882),(985,12101532543344930529348),(988,77077913191360984840945823),(990,3514709),(992,56631627423780),(994,3449175),(996,8892375604549394178212),(998,9445854472559773687961),(999,67077122334793),(1001,186923755511885),(1002,1026940575633997924),(1003,8523224525001905660057),(1007,16913465448),(1008,3514721),(1009,4706024168036775800163521241841817),(1011,900800198816596040),(1012,1819512527936528430),(1013,138548264091780),(1015,1121506819476553881),(1016,3481957),(1019,7969898764533436194949),(1021,3137895),(1022,3481959),(1024,2941239),(1026,76171514127681428873617561),(1027,4021840617514677665836),(1030,846789374398543497909498355758),(1031,9482761484699207270465),(1036,3481969),(1037,911162558709718157057434591273),(1040,1044962120431878255),(1041,4685968447862754525263),(1042,1035947774888738918),(1043,138555176722601),(1046,345766766479617395628835933313389502447752),(1047,869295895434485913),(1048,337596998525039712991984757408127377391736),(1051,508963389520486473),(1052,8892344063958369771673),(1053,572023679639748640),(1054,122105418783589787358388268),(1055,76171513943025595800797256),(1056,13134568226422339960873),(1057,15385052987364913676329),(1058,96718788372538105765634065),(1059,3137893),(1060,8892371076208741654664),(1066,32040371579455300761583622),(1067,32040371597471899636539447),(1070,1837528577726980174),(1071,1026930674324283433),(1074,1117012568181407864),(1077,8486529173794392449040),(1078,139099496022056),(1085,824251651280019591),(1090,108203546837467422882455593),(1096,9408852910117402280088),(1102,13208440776058035019846),(1107,9150409303414520447096),(1113,477431043625394247),(1118,1135030815786934473),(1136,4685936921012873855017),(1140,89469698030808369585266705),(1141,1396151622304153631),(1142,25300492295),(1144,27450613815),(1146,572010484359241760),(1148,74961665786207281618296982),(1151,1035953266741813289),(1153,27716755487),(1156,1837526928593756238),(1158,13134550211474074665001),(1160,1035937876733272169),(1164,188570405363762),(1170,2150190460838805019490860472279079),(1176,8892344063958235553945),(1182,520010943340421845623075826759342448500830),(1193,869295895434592406),(1198,72846082639502610793832584),(1199,77380661380311127124476073),(1200,13134550211474074664996),(1201,22884966473),(1202,170428664832031),(1204,1116972980930379896),(1205,9372026978707803414633),(1206,8855464076159304409142),(1232,16979787876),(1233,1080990362527146057),(1238,15053115188926749458508),(1240,139101106634816),(1242,4169401054357266440198),(1244,519972726879255022190654491360937594175532),(1251,119687567144360528807575596),(1252,188023401332809),(1253,188023401357391),(1254,2892073),(1256,96718788228420167501348881),(1257,3416421),(1258,3023205),(1259,108313439240333),(1260,3383639),(1261,2810185),(1262,3383607),(1263,633902376256405123706484179104),(1264,594283460661206683532781674646),(1265,846821111985211681396432756872),(1267,8458547214263372785682950830497828),(1268,20804255799),(1269,3383679),(1270,576530577600528439),(1271,576530575452987423),(1272,1035932930072174726),(1273,101712879157288),(1274,141303955062848),(1275,1134995623226376222),(1277,119305065463880),(1279,11400664334043095466032),(1281,2547782),(1282,77075810226505035684241561),(1283,1148544913472086175),(1284,77378373745326616365760671),(1286,141295700869184),(1288,1153061708514517182),(1289,9408668240539762811030),(1291,1148519072331456662),(1292,3416405),(1296,101709120978984),(1297,12654903335411828523040),(1298,4722803383716721246240),(1299,1044962120432017577),(1302,15237587135461690187831),(1303,633883637795511625312764182688),(1304,8412724170455587283040),(1306,1121528813467541688),(1308,833251703238688808),(1309,6826006960130593456158),(1310,9445602263833815408807),(1311,77380144799410671112683673),(1313,3137905),(1314,9445872508951536042172),(1315,32039854985043497118449708),(1316,77078355922229801415622816),(1317,125737731121362259957006409),(1318,9371972920119112179817),(1320,8560262140434176327816),(1322,3416373),(1324,833258850064728118),(1325,9445872508949925167261),(1328,1080989265096024169),(1332,1044936279962443912),(1334,484580867991049773952791543767837090103332),(1335,1135012667871715449),(1336,8412616104406569263134),(1338,3383655),(1339,14093889002891899527230),(1340,77380587593335931865440432),(1341,72846340749789059542728840),(1342,77380661308242536426627225),(1343,347127895805321794589395165407953789517960),(1344,1040432681274646678),(1346,72846340749789059542712456),(1347,77380587593332631719485609),(1348,3383390),(1349,2891870),(1350,576514084926259232),(1352,576530577802002464),(1353,72845197092194933510815880),(1354,77380587377133459179020441),(1355,7969898751338826875025),(1356,1148550411634647238),(1358,7121289990348647751840),(1359,1148519072331456665),(1360,2596405940442917354560615908376584),(1361,3137630),(1363,9187383865151862317209),(1364,3449161),(1365,2596405950115504647231148992495624),(1366,3911173646276834435111),(1368,169328817659940),(1370,188025011970118),(1372,1139532215182164040),(1373,3837377681476855341064),(1374,170428463505446),(1377,3514711),(1378,2810167),(1379,10920940921525859852326),(1380,10920981453922506186790),(1381,1396185707835744294),(1382,13134536697924534435881),(1383,163281168121894),(1385,633898146676441616215547707565),(1386,9445818464106941382829),(1387,4722938493354809802784),(1389,51680737902630),(1390,1121500773102117017),(1391,3514697),(1392,2695465),(1395,106390158108042180115562513),(1396,186923755470921),(1398,96718751587136349269319728),(1399,519972726879294641713184756069170202288172),(1402,99136086609449551411879944),(1404,12101573074642065236038),(1405,141304358969456),(1407,10920981453923647037478),(1409,8117414157133615865989),(1410,14093889002891697963059),(1411,186923486912580),(1412,3481897),(1413,38486598369318),(1415,62870636662092569238446216),(1417,14610298723676822274079),(1418,1148548761762848927),(1419,1157562006184059030),(1420,10920927395333345165320),(1421,8117414157133750182035),(1422,4722803383715915939872),(1423,1148548761762881695),(1424,8523260544995784310824),(1425,49183586036982535042312353103846080518),(1426,1720445434923434075),(1428,8117414164280642871441),(1429,70125667467947571359719569),(1430,5192891141994123632034088530215056),(1431,1144050652847792159),(1432,2810153),(1434,130857454854215),(1436,38387490413869084560539692),(1437,9445746397715736690781),(1439,2596428236965737314760591606677542),(1440,124524082295756912652320816),(1441,3911173642428543737895),(1443,107901352276055761768742960),(1445,77380587521266241387438240),(1446,4169288446772315758598),(1447,77380144799411771631329440),(1448,130857387212871),(1449,127001042673703),(1450,139654889455711),(1451,9187564043226247266488),(1452,77378373754333815083688096),(1454,127558852329543),(1455,8590925918),(1456,3088478),(1459,855787295844065437),(1461,127558851878983),(1464,10957861432924001845286),(1465,13134550211474074705961),(1466,127558852092039),(1468,99136086640974748669059080),(1469,1080989268317249641),(1470,477431043424051269),(1471,99135754491495030840434705),(1472,1080989263015518249),(1474,62870636594538024132477063),(1475,1153061704688918703),(1476,316951037510537185169835950112),(1477,13208364209916567396390),(1480,31435871794173687508795433),(1482,1135039057156775977),(1483,8412616117600708796470),(1485,316951037621258201802096492582),(1486,9445746396616224669791),(1488,4722911454162846089248),(1489,70126220834231088076603526),(1490,1144046255405473857),(1491,1135039056150732865),(1494,138553767559237),(1495,1144052852475240513),(1496,1135039062794510441),(1497,1080990362527146085),(1498,1135032463845695593),(1499,1148550411634270377),(1500,77380661164109754017374368),(1502,99136086640987943144554504),(1503,111229993524735999197642800),(1504,9150454357554480742416),(1505,102762605831904000188424198),(1506,15053052129185513554001),(1508,13208364209916567396425),(1509,13577380161132121882672),(1510,22951829511),(1511,633901773527669425847288463517),(1512,15385134056558467522610),(1513,1117018059497611305),(1514,186923487027268),(1515,9408979018054733668509),(1518,115457138711697588155244575),(1520,115463853331053361089617967),(1521,1396146124410396679),(1522,1144034165945630846),(1523,62871559003799854209179781),(1525,5030552625516973389041000359534712),(1526,70124486763719268796407943),(1527,277330608654923736974124187664),(1528,14093889002891697856559),(1531,9371702663459204046949),(1532,1153061707239055519),(1533,1153061708514517214),(1534,1603340298196131876),(1537,77380661380308928101482672),(1538,13134550210374026240036),(1539,1720445434923409502),(1540,141295700803648),(1542,1837537925454864445),(1543,631425591512773650771705577574),(1545,22952075337),(1546,1135012667871666273),(1547,13208337187768711651407),(1549,1153061708514468047),(1554,14905446628855839596585),(1555,1085495069048758447),(1557,519972726879255022191171031727895904370732),(1558,9335169515514481582200),(1560,1117012568180719693),(1562,9150670547930928717944),(1564,1148554810352263390),(1566,4722938475760476151856),(1567,70126110225834137407783044),(1568,8560329690579020873862),(1569,8560262142083443769477),(1570,70126110225837986101665990),(1572,1135039056150536257),(1573,1135039060378656865),(1574,197366498385958),(1576,1153061708312731807),(1578,139648580722783),(1579,77077913394052657503928489),(1580,9445854489604955504793),(1581,122608969900183),(1582,9408884439712303276198),(1583,77379554490087314904653984),(1584,77379554463060768935116959),(1585,126458804101254),(1586,5192923328738372621993826374189200),(1589,128453091209504457470115888),(1590,972878686863958151),(1591,576514084926357536),(1593,8855464068462723014696),(1594,1148557009173881022),(1595,2793566),(1596,227056064118857),(1597,115457138711699237825658942),(1598,1135039056150732897),(1599,995365892903387168),(1600,8560194582591139020881),(1601,68623991745296475396497139308222201900),(1602,77380661164111953577377951),(1603,229254953140297),(1604,12987084341975510949919),(1606,188573022912585),(1607,463926293265350729),(1608,9408879915221015519407),(1610,1121527164602982497),(1611,12654961887705280823366),(1612,4058752127208774156358),(1615,77380144848956865694474416),(1617,13134590746619634556964),(1618,77380144799411770892746909),(1619,8590925894),(1620,459410047777693702),(1622,7969822195093433688197),(1623,1121523316177100897),(1625,7121267464103569645718),(1626,111225898279992691584786471),(1627,76473450434700800018350225),(1628,1071984270166843593),(1629,1148545463832142025),(1630,77077913403062607148753104),(1631,8302034753247350358097),(1632,544759511306622051278887469189),(1634,67103094659984316997820566),(1637,113945981437170503245029414),(1638,22952075271),(1639,544758906216522944908151144581),(1640,7969898750789071061137),(1642,9187451432340278157462),(1643,96718788228421267012976657),(1644,96718788372538105765691423),(1645,77379554490089514531528857),(1647,1121523315305422983),(1648,70124818773587398310961287),(1650,633898146713357608616604434592),(1651,1044962120633229447),(1653,229256362475575),(1655,68010194893607205894095007),(1658,1153061706366836926),(1659,170432825663543),(1660,911162558709727164256689332265),(1663,1040432130579177622),(1667,70126220762173494038659208),(1668,65289410679070554162667655),(1669,1148550411634614494),(1671,9445746396612466040913),(1674,7969880750134456926341),(1679,14647174191377277050886),(1680,9445746396615687798879),(1681,1148518521434792086),(1686,194070715285577),(1687,459392453443903494),(1688,138550881624118),(1690,9335137998564367016093),(1694,77380587588822433680064669),(1695,106390194929471082820001809),(1697,1040457421293019305),(1701,2547806),(1702,6308741175),(1704,477413449425846278),(1706,1071983720276615337),(1707,101167351906367),(1708,13208440776058035019849),(1709,1135017066924613713),(1710,477431043759636486),(1713,77378373754336014710841497),(1714,8301940157860812161177),(1715,16913473636),(1716,14093889002892771844158),(1717,21270224078386015904499766872292966448),(1718,911162558709727164257830248496),(1719,5030572427419925521217902697660536),(1721,77380587593335931865243849),(1723,12101532540046328537156),(1728,188025011822665),(1730,1783483733065326668),(1733,1135012667871666289),(1734,3911115110478741282822),(1737,113263121064073),(1739,8781690623862789947526),(1742,22952861790),(1748,13355712633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc1c8845d1639 0x4ac0a58c3f09b6 0x2a9c3f780c511b2 0x316036849b0b72) (w 0x22e44cd870712fa 0x215c4a148599286 0x269c02287ea90b7 0xef460986c10722)) (q (w 0x27643ce86f110e6 0x4ac09988d9008e 0x115432787b70f76 0x115c42d8ae90956) (w 0x2bec42c883f06f6 0x263435484230da6 0x1f7c163899b101e 0x276c1de4045912e))) (q (q (w 0x75c11a81a88847 0x194c02244ab83b6 0xc146a640458fbe 0x1222369c4db0d83) (w 0x45c08146f19212 0x17e452341178ab2 0xb540ca801a8ab3 0x27d44e0419586c6)) (q (w 0x35ba407c0450012 0x169445b849d029a 0x66c28088a70036 0x1e9c4e4483f856a) (w 0x1144ac47a788ae 0x12d4581887290b3 0x6544be81c31a7e 0x236465686690936)))) (q (q (q (w 0xa6c05c80bd035e 0x26f448782c30d52 0x6560a684d90dc6 0x2ef41de802b1785) (w 0x28645d6899b0eee 0xeb43e3879d0f86 0x26f4329866988ae 0x25f432980c490b7)) (q (w 0x1f6445c819510b6 0x26f4354848f13b2 0x225c3ef88590dc6 0x240228a0d09b2) (w 0x192464b40c5901e 0x65610083951392 0x1702100c5f509b2 0x7fc5f885dd0cde))) (q (q (w 0x12e46b686210d22 0x14cc64a81c30be6 0x19a440c87d910a2 0x13643e389d91586) (w 0x123c10089a708ae 0x53445c41ff89b2 0x7fc4be841f0b83 0x28344de8897018a)) (q (w 0x203c02286a90012 0x1f7c42c86e30586 0x1ff4428893c808b 0xab2062c7c71586) (w 0x984498435f86be 0x17c2130c4791072 0x11ac43245dd866a 0x242c091852901d2))))) (q (q (q (q (w 0x14322f8c14f194a 0xcdc15943ef87de 0x19a60a688b6866f 0x341a407c4eb10c9) (w 0xb1c302485982d2 0x216e2d1866a8c0b 0x23aa402c2c71009 0x1964430c491158a)) (q (w 0xe544028943051a 0x19ac4be85a3134e 0x225c16384990132 0x19663ef804512b2) (w 0x66c0198b750d39 0x2f22019c5a3057a 0x194c019469d8bea 0x201619d8adc8067))) (q (q (w 0xf023e6c2c70f99 0x269c433c2c70b6a 0x1f7c32987cd0066 0x20dc4de4869808a) (w 0xcc4cd89a710d2 0x25f432c898d0ca6 0x1143ef88970f9a 0x225c3e688668067)) (q (w 0x219e29980450fbe 0x219c383c7071379 0x25f44ac8659131a 0x1143ef88970f9a) (w 0x2722433c0331286 0x1004282850b0846 0xe5443386b5138a 0xdec4ac8659131a)))) (q (q (q (w 0x1f7c44b87cd12fa 0x6fc4a14401808a 0x19644c680330a0b 0x77c383450b92b2) (w 0x19644c6850b138a 0x225c3e6897d12b2 0xcc4a180450fbe 0x2712019c401134e)) (q (w 0xcc35a8c4903be 0x19644c68401134e 0x1f7c6b387df12b2 0x81e10382ca8067) (w 0xdc2165c2d513bd 0xb2a200c14d05aa 0x99c1b742cb829a 0x74a133c2cb065a))) (q (q (w 0x304a0b2c16502ce 0x266c34e87ff1586 0x26f42d185af134e 0xb2e4be86050dca) (w 0x22e21e0c5330781 0x269c332860d0802 0xb0c2da827f0782 0x1f34165898d121e)) (q (w 0x7fe35881fe8783 0x7fc4de83c11acd 0x1f344be82cb131a 0x1f7c0198045112e) (w 0x99e0a6826683ff 0x225c161890f1172 0x1f7c01981ff138a 0xe6c6ae4033808a)))))) (q (q (q (q (q (w 0xd0401c4045873a 0x1a5c324866d0bf2 0x274c4288ae90ab6 0x123c3e18ac31432) (w 0x2f446b84e7061a 0x262c45b814f038e 0x2f467f41c78012 0x25ec35481c683ff)) (q (w 0x1b7c4ab86c51386 0xcc4c586db1376 0xc7445b41c78012 0xc7600480bd0597) (w 0xe6e34e87fb18f5 0x21442a086490ab5 0x1f0c561816913a6 0xdec067848f1a0e))) (q (q (w 0x2a0405c8d6f09ce 0xf0600488b7029e 0x2692285c3911041 0x139c186839b0782) (w 0x26ec0e3831d11ae 0x1b7c36d89c312ae 0x1aa4019898b0d8a 0x2ca0e3c00912f6)) (q (w 0xc7626c837b069a 0x167c0cd8cb30ddd 0x24342831d134a 0x16ea1a6c0bd0a02) (w 0x270c3618a130336 0x244bd80bd069a 0xd36280849d0a66 0x2144615864b07c1)))) (q (q (q (w 0x17f44ab8765052a 0x1f2c3e18ac30bfe 0x1aac36e84b9096e 0x16ec2978c8f1392) (w 0x14cc3548033134a 0xa56004897b06f6 0x35bc1cdc0b91501 0x167c1e0c6ef029a)) (q (w 0x140424e8685052a 0xd3446b84db116e 0xa5600481c70066 0x35dc57c83971785) (w 0x1f6c3ee8a191552 0x1b0c4dd84571912 0x235c14a89c3141a 0xdec3548033069a))) (q (q (w 0xa560e3800912f6 0x2f418e87d71349 0x11c009431d8012 0x4e26c837b0166) (w 0x23d40a5845910e1 0x255c05c81311ade 0xf044bd86dd1502 0x235c45b8013134a)) (q (w 0x244bd8685063a 0x2692009c501093a 0xa2a18ec009106e 0x2c740b9839118ba) (w 0x4ac0a584db1a0e 0x35bc46b80610036 0x66c05c80bd114e 0x115c45b831d1502))))) (q (q (q (q (w 0x270c36386c31376 0x140424e82950026 0x22543548033038e 0x1532009c00912f6) (w 0x22dc0e3c2870152 0x1dac50c881915d2 0x33c4f6829f0ed2 0xa3448580330852)) (q (w 0x1d9c46b8147060e 0x131c65680091316 0x26ec16588b70852 0x1d9c46b81470db6) (w 0x270c35486df12ae 0x244c580330d8a 0x10a2143c009112a 0xa5647c828b995a))) (q (q (w 0xb2e2808009028a 0x235a1a6c6490d29 0x6fc4ab82cb0ece 0xb2e00488950d52) (w 0x22dc46b813b0529 0x12741658a0d0da6 0x4c4a082870a02 0x4e004897b112a)) (q (w 0xcc143c6551331 0x4e00480130597 0x29b21e0c0290785 0x17e42fd85a510b2) (w 0x1a5c4d286490cda 0x214463d855b0626 0x139c3e18ac313a6 0x235c273848f061a)))) (q (q (q (w 0x244dd806d06ca 0x27bc38d88d686cb 0x255c1b28941060e 0xcc00486df0db6) (w 0x8c461543658d52 0x21440878697084a 0xff43e58ac30e52 0x136447a8455091e)) (q (w 0xb94186813109a6 0xf0e46b82318e4e 0x262c45b86a901d6 0x2502212c3650012) (w 0x262c212854d837e 0x63a212c00906ca 0x208c592839d0452 0x1c5444e8c7b0aa6))) (q (q (w 0x1f0c0d5852f0bea 0x2b0c42887c70ffa 0xd7c41f418f891e 0x2e40c789a50336) (w 0x1b744dd84d90d52 0x8a614d80090066 0x8a4540818f1349 0x262c26c86a90536)) (q (w 0x255c36e89bb06ca 0x63e0048033084a 0x1174438827d17d5 0x45c25a850d088e) (w 0x45e0a6890b016e 0x5fc53685a50e75 0x17e42fd89a50c92 0x31ec34a8a77054a))))))) (q (q (q (q (q (q (w 0x235c18c8bdd0626 0x214445b82f3022e 0x2b0c3b789d30fb2 0x123c3e587c313b2) (w 0x136403680090066 0x4a445b4229851a 0x26ec0c789410452 0x262c21289570dba)) (q (w 0x1aa4019800906ca 0x122461a82ec831f 0xa1a114c4b50982 0x63e0048033031e) (w 0x2f9c13480730181 0x111c22e88710296 0x12d44ec87d91912 0x136c4858455091e))) (q (q (w 0x229c46b88b70183 0x1cdc38042ed817a 0xf9c3a987ab05fa 0x14bc14687150f52) (w 0x98c5f3887086cb 0x79c31144258492 0xa8424882fd0a9e 0x1f0c40a829f0316)) (q (w 0x135c26883650ed2 0x6346a84491851a 0x62c15083e105fa 0x1f2c3b78765053e) (w 0xf3c2128491091e 0xa34214813b0fee 0xcc1768941116e 0xf3e00485a5134a)))) (q (q (q (w 0x124626d8d4b11d5 0x18a424487b117a1 0x142428382e30eb2 0x28641aa83510c76) (w 0x2a4260805e8a0f 0x98c212887108e6 0x141a02fc90b0492 0x1dac4ee88190efe)) (q (w 0x291a054c28d053e 0x2a417e83030fa6 0xa3452a8a1907c2 0x1a9c0f38bbe8153) (w 0xa7c17d82fd0606 0x13440548769102a 0x244e184cf09ae 0x31fc0834425851a))) (q (q (w 0x7c14c82e1068a 0xa840bf81d702d2 0x1f2c3b78765053e 0x17c1e78425091e) (w 0x124446b84290276 0xbb44a088b7051a 0xa1c004803300da 0x270a1e7c0090066)) (q (w 0xf3c47c4507942e 0x153e004898b0a13 0x32243f2878719b1 0x21c422e82631aae) (w 0x235c45b854f0296 0x244c583cf0a0e 0x1b1436189bb079f 0xcc0048a0d1386))))) (q (q (q (q (w 0x1cc2283c6a9031e 0x26ea1b2c28d06ca 0x262c35486c30a12 0x63c50689c30d8a) (w 0x235a284c0090066 0x22dc284813b0922 0x28342838941051a 0x63c4e186c51316)) (q (w 0x339a0c7c0090066 0x63c00945078b62 0x71a009c009112a 0x206457488b7096a) (w 0x27b43b4876b1432 0xcc0668429053e 0x51c183828d1216 0x262c52c876711ae))) (q (q (w 0x1c2c1a8418f8012 0x21c404780ae838f 0x21940e3824904c6 0x48c14b851f01d2) (w 0x101c1fe8c0501aa 0x274c574803907f2 0x51c354890b1432 0x138c26f87311316)) (q (w 0x235c183828d099e 0x26ec0c78a590ece 0x27cc36289c30db6 0x1aa444a80130356) (w 0x244c58033098e 0x270c52c830713da 0x4c0d589f30d8a 0x262c01986a9112a)))) (q (q (q (w 0x20844d240af8012 0x13c43cd82431b26 0x1744131845b099e 0x19c0e2896910e2) (w 0x11c0e7806100b2 0x1b6c4dd890b015e 0x235c0d589f3060e 0x262c36289c30ece)) (q (w 0x1aa444a8a590066 0x22dc004897b0026 0xcc00482870012 0x225452c81bf015f) (w 0x240d5801313e6 0x63e42b8ae88247 0x109412989630909 0x2f3437b86ff0e72))) (q (q (w 0x1dbc3b289d907c2 0x6ac0c787bf0f6e 0x3234247418f851a 0xf020e2c18f10ae) (w 0xe5c3e38b0b0f3a 0x71414341c7979a 0x48c4e186c31376 0x1aa4019897b015e)) (q (w 0x4c52c81ab13e6 0x2a057c009112a 0x119423782e10f06 0x131c02f8525187a) (w 0x1b40cb88b70852 0xcc091c4cf028e 0x262c18389ef11ae 0x26ec18389ed0012)))))) (q (q (q (q (q (w 0x27ec36286db1386 0x27cc35480331316 0xeb40098a590356 0x65e0048895015e) (w 0xb440fb84b51651 0x269450c8a070912 0xcc14f83650ed2 0x244e1828d1216)) (q (w 0x3a40478c30838b 0xbf40928127148e 0x19e410f41cf85f6 0x1d414c810702d2) (w 0x291c16881f705c6 0x26941be8a55140e 0xa7c1b281c50ed2 0x4ec48585dd039e))) (q (q (w 0x22dc146849111ae 0x92426884d7099e 0x98c438825304b6 0x1aa444a8a59084a) (w 0x26ec0d5801313e6 0x65c26c89c30d86 0x10a20e2c0090066 0x2bc03681c500be)) (q (w 0xa3424888d70276 0x225452c8425116e 0xcc4e186c31376 0x240d5801313e6) (w 0x17e354819709b2 0x1da440a84090c41 0xdf43a687030a5e 0x24245e283e70bae)))) (q (q (q (w 0x95c43241c59022 0x2402f82ca839f 0x9d413481f680bf 0x94e0df89c2843f) (w 0x65c01989bb0d86 0x4c4f9889514b2 0x123a12bc0090356 0x17cc2af425b9232)) (q (w 0x9a65e281c50862 0xd2414c853b0c45 0x2f543038c6f068a 0x169413483e5096e) (w 0x634017802d134a 0x1d5c3a8880b0df6 0xa841f0817f0e1e 0x1dbc3b28a191032))) (q (q (w 0x123c3e587c30f8e 0xbf4342828d0012 0x186c377825b0606 0xa3416086a904ae) (w 0x29640cb8501015e 0x6ac00989f3112a 0xcc143805f0012 0x13644c540138012)) (q (w 0x17e4ab8a0d0dbe 0x20c2057c35f03b1 0x270c27388d7017a 0x133c48582bb09c2) (w 0xd920cbc14f098e 0x12940f780a1060a 0x7744d2896315d2 0x133c48580331386))))) (q (q (q (q (w 0x28600488b71316 0x13c11382631879 0x2941e28649052e 0x1dfc4298ae90682) (w 0x28644e987150f3a 0x1da43b589dd0ede 0x137c18383e7053e 0x204438880a109c6)) (q (w 0x71c38086f30fa2 0xdec0cb8941051a 0x149c29489fb088e 0x6ac45b84c7029e) (w 0x133c44a80130066 0x542113c0091316 0x344067884901d2 0x6e42f889a510ca))) (q (q (w 0x235c4dd87cf07f2 0x137c359868907ce 0x1f4405084e309ce 0x27ec14681c70e02) (w 0x14a42938941088e 0x22dc263814f032e 0x2254009890b0066 0x89c004898b099e)) (q (w 0x12f426188648143 0x292459788d6819f 0x255c4f9815904e6 0x54644a890b0356) (w 0x149c63084bd10c9 0x65e4bd89fb1696 0xcc4c580a102a1 0x15444dd40a18012)))) (q (q (q (w 0x2fe44a08857031e 0x136c46b84d91386 0x54600484cf0026 0x6360c6839d1615) (w 0x281c5fd82d10bd9 0x2424380818d134a 0x2504146890b096a 0xc0c6a8418f97f2)) (q (w 0xf842e68ccd05fa 0x1dbc3b289d9053e 0x63c24487bf0f6e 0x250445b828d0a66) (w 0x24009803317f2 0x154435e89ba831f 0x2fe44a0885702a2 0x136c46b84d91386))) (q (q (w 0x54626780130012 0x1a7c2f686131859 0x26945038bfb05a2 0xdf46c286fb031a) (w 0x14cc4858151031e 0x250445b828d09ae 0xcc26c89c317f2 0x133c00984db11ae)) (q (w 0x235c45b813b0012 0x29220a8c00909b6 0x6ac4ab89f3028a 0x270c0a888951216) (w 0x28426d84d911ae 0x28600488950066 0x54608482bb0e55 0x12a407182e3069d)))))))) (q (q (q (q (q (q (q (w 0x4b4087810b013a 0x25040a888d7061a 0x1c44391804f19ee 0xe5c02386f30006) (w 0x1e7457483bd078a 0x1e1c3b787291432 0x123c3e587c30f8e 0x111c05081ab1386)) (q (w 0x149c4fd837b0a52 0x22dc0a78033098e 0x24009898b112a 0x1bec0b789c68007) (w 0xa343bd87c104b6 0x7744a08221134a 0xdec00181fd022a 0x4c485852713f6))) (q (q (w 0x53c01984c70142 0x2444a898b116e 0x2a0405989a48007 0x25ec0a880bd008e) (w 0x262c45b814f1aca 0x365c4d2404f8012 0xd0401c8b39083a 0x192433683e10be6)) (q (w 0xc4c2ad8b050d2e 0xc34004897b15d2 0x6c3178560813b 0x167c38c88a718b6) (w 0x1f3a059c90b1502 0x14bc1ca8c990d0e 0x1acc4dd80b3134a 0x146c02788d7013a)))) (q (q (q (w 0x21ec6b2897b06f6 0x214467b894114b2 0x1d9450c89d30ffa 0x1f0c3e38ac30ede) (w 0x4c4e1848f0f96 0x22dc0a78033098e 0x229a027c0091316 0x81404ec0b91982)) (q (w 0x53c263890b0576 0x42c36089408217 0x13bc27588d710ca 0x22dc001804f09e6) (w 0x262c05088950066 0x27ec5a540038012 0x341a027c98b12f6 0x9fc2f6410b8b4a))) (q (q (w 0x22dc54a84c705e6 0xc4ab89f302b2 0x225400980330356 0xe004898b0a66) (w 0x45663084ed10c9 0x140447c80bd0785 0xf0a0a8c0090d6a 0x270c45b86b50276)) (q (w 0x250452c815102df 0x123c3e5876f19ee 0xcaa0a8c0091386 0x1a3c4d285f3008a) (w 0x63e485830f0666 0x9420e3c6bd05d9 0xc3c0c783210946 0x28643fe87150452))))) (q (q (q (q (w 0xcc24787c30f8e 0x16dc45b80131216 0x63e0048333134a 0x71c4dd8333045a) (w 0x35bc030849d03fb 0x21ec05c80bd114e 0xcc280801311f2 0x81600481510576)) (q (w 0xae1e2802b0779 0xdec574845910aa 0x89c0fe897a844f 0x1f0c3e38a190f3a) (w 0xcc2808013091e 0x21c409d81510576 0x31c00488b70296 0x2a1a0fec0bf040a))) (q (q (w 0xcc2db818f0792 0x1af41e7418f8026 0x1b406c818f1376 0x28643ce822712f6) (w 0x140424787c30f8e 0x4ec0a588710d0a 0x7f421788b7040a 0xaec004890b02a2)) (q (w 0xccc0e389ba831f 0x229c6b78061093a 0x7f615d85010172 0x14d416884c90bd9) (w 0x1a842f786a30c2a 0x242c37f818d134a 0x4ec1f08755051a 0xbf418188d70eca)))) (q (q (q (w 0x124445b87cb05f6 0x2504146848f04b6 0xcc0048151031e 0x2b9a0a8c5330026) (w 0x26ec46b818f825e 0x9f413f809f10e2 0x22dc0a68a9505e6 0x270c24789d90fb2)) (q (w 0x99c45b42059216 0x255c4f98205044f 0x242c01981ab02a2 0x28400488950026) (w 0x132417f40038006 0x2866b985348027 0x31420a8c2fd1079 0x184c34f42298c2a))) (q (q (w 0x1324260853510ca 0x8b611482d10bda 0x28ba12bca5b0a69 0x27c17882eb04ca) (w 0x51c0cb4263828a 0x4520cbc98b112a 0x25ec4fd8197009e 0x4564c58895028e)) (q (w 0x240198003050d 0x65e00b82b28007 0x133c26c8bf91385 0xda2134c4db11ae) (w 0xad413f85e7063e 0x9d615e8a8084e7 0xb439280e30221 0x17e415285ab1212)))))) (q (q (q (q (q (w 0x12dc5ee83190626 0xcc3288002805b 0x1f2c3b78cf68067 0x44624c852a81c7) (w 0x2f0a0cac5f50329 0x1f1c50c879d0056 0x112015c37b0f86 0x1f6c245816309aa)) (q (w 0x8020b1c4db0f86 0x2a8c5ee42018d62 0x9941b5427d89b2 0x13f440081b0854b) (w 0x5b44708705036e 0x122a0d8c187051a 0x27744ec8a7503ca 0xaf64e681ba83cb))) (q (q (w 0x121c34185d51081 0xe5c58542cb896a 0x1e7c2ae42ed830a 0x1dcc4f342ff8abe) (w 0x123c37983110f86 0x5b414682ed04b6 0x19b4022430586f6 0x32643e187150f52)) (q (w 0x1432022c52f091e 0xd1625a832b8d16 0x286448487db0385 0x2ad41cb8bc30e02) (w 0x1ac422b87770056 0x1104351434986f6 0x16b4335434f8d42 0x1ac4346435f8936)))) (q (q (q (w 0x1ffc561816086cb 0xc6412d4161910a 0x28f4386439789ce 0x52415243c1855a) (w 0xa961c783d88293 0x7da1e2c5e703e9 0xbc40be43c996ce 0x5fc1b481d30036)) (q (w 0xf3e12d8adb05f6 0x96c69a82fb19c9 0x270c43284d90982 0xbcc17f86090c16) (w 0x182c31e43d9886a 0x19f44328c3507cb 0x5341ec43fd8982 0xadc4a0828d116e))) (q (q (w 0x219421d8c4087b3 0x130c25e86630232 0xf644c58159147e 0x241ec4407856e) (w 0x123c3168d208813 0x127c3bc442585fe 0x2764212443191ae 0x8642ea88410fda)) (q (w 0x534204898b098e 0x101c4bd837b116e 0x225415b8941051a 0x102600480031252) (w 0x24a44bd84d90609 0x3532182c0090006 0x14a4212c2fb099e 0x86431a863306da))))) (q (q (q (q (w 0x2fea21ac2f3098e 0xc144e185ef084a 0x22dc0a684351316 0xadc4a084090b3a) (w 0xc163288009112a 0x10dc002805b0549 0x21941d0855d1882 0xadc2f684c10992)) (q (w 0xbcc00480030a66 0x184c17f42a5829a 0x17b426084c910ca 0xa944bd83491386) (w 0xa3445b82f3029a 0x26ec29982b71282 0x2f3c45b42a58012 0xa9417fc98b02b2))) (q (q (w 0xa962998009112a 0x1a7c17d84cf04b5 0x96e4e18613069e 0x276409a87d9001d) (w 0x1bdc2458a250e5a 0x61435884d91952 0x1ac456d8767001f 0x219420e84b509b2)) (q (w 0xa3445b84c10992 0x269412d80090ca2 0x22dc26084c910ca 0x96e0048651051a) (w 0x2444a82b71282 0xbcc0a685ed0ca2 0x26ec44a8533116e 0xbfc1d686510012)))) (q (q (q (w 0x269418282a50b8a 0xc49488950a66 0x2b6a152c6510012 0x219420e828d001e) (w 0x22dc25a84c10992 0x26d40dd400f8ca2 0x1d5412785d90c52 0x1d2c40c86ff0df6)) (q (w 0xc5c3e587c7030a 0x27b42478adb0622 0x262c17fc16d051a 0x194400480031252) (w 0x17c4dd898b0692 0x1aa436e86df141a 0x225415b8941054a 0x2414386510012))) (q (q (w 0x61456d42a58ca2 0x8440078682860b 0x235c18d82651376 0x2a54485839709b2) (w 0xbcc44a814d06d6 0x3e328828d116e 0x26ec108825b17ad 0x3c4e1855703ea)) (q (w 0xbcc0a68a9506d6 0x26944858895116e 0x282212dc6510012 0xfd46414311828a) (w 0x1f6c3ec84b51432 0x84426985130d06 0x1ac4097845d03f2 0x26ec43882fb063e))))))) (q (q (q (q (q (q (w 0x2a542ca844506d6 0x235c134890b029a 0xc5e45b83118622 0xc5c1fac2f3116d) (w 0xda42578c64862f 0x5542f783af04a2 0xd4c1948c91028a 0x250418b89c30272)) (q (w 0x2694485889504b6 0x194400480031252 0x25a209cc501054a 0x1d1414f425b8346) (w 0x92417d80470376 0x53454a836b01ba 0x2414688b705e6 0x5b428083ad093a))) (q (q (w 0x270c1a489ba86a7 0x250433485990b2a 0xc494890b06a6 0x2444a81390012) (w 0x22da09cc2a50ca2 0xdc418f82110432 0x240ac890b06d6 0x40c16e826e8433)) (q (w 0x2a54263836b0bda 0x262c0ac88b705e6 0x242c44a85330272 0x4e615286510012) (w 0xa1a1a4c28d072d 0x4e632880090272 0x1b744dd86a905fd 0x24a402f86df1316)))) (q (q (q (w 0x2409c8a0d0006 0x2432882870ca2 0x11342fd8a4685ff 0xc4c53b869706fa) (w 0x1f6442884890a1a 0x1f0c4ec8ac31432 0x17ec2fc874e86a7 0xe5e18986970d2a)) (q (w 0x9e4039817b0049 0x1224097837710e2 0x1f0c50c88b718de 0x63c438417b891e) (w 0x5ec25a810700e6 0x123c03189d90fb2 0x22dc1b382af114e 0x123a0bdc82f11ae))) (q (q (w 0x2a8c1cb427986a6 0x12e425b8c830fda 0xbec18f81f904f2 0x242c41788d702f6) (w 0x14cc4bd898b0d52 0x24001892902da 0x250433483f5050e 0x17c152889505fe)) (q (w 0x283436f86dd1376 0x5ee00486510272 0xdec3bb802b091d 0x2a2c0e1402b88ae) (w 0x17c015828684f3 0x28344c586dd1376 0x4e436f817b0012 0x101c4d2402b8ca2))))) (q (q (q (q (w 0x194444a82c112f6 0x5ee32a8bd28273 0x15a409c82a59376 0x4e632889f30056) (w 0x27cc09c86dd0549 0x24a209cc6510056 0x194444a800f040a 0x2502007c4d90d0a)) (q (w 0x194444a800f062e 0x3e32882870272 0x140447c8a8b022d 0x8161a488d6822f) (w 0x24a44a08669022e 0x22dc17984d90b06 0x66c057411792f6 0x160c494806d022e))) (q (q (w 0x1aa44bd89a50ad2 0x3c14386dd1376 0x194401588950272 0x2be1a48940801f) (w 0x16540574117856e 0x235c08b81591216 0x22544c586df022a 0xbdc0bd8928815f)) (q (w 0x235c08b80af1376 0x27ec36f8159022a 0x2254015800f1316 0x26ea007c65112f6) (w 0x15a44f98bd307b2 0x45e3288655112a 0x18242f783c50c7d 0x45c11341398aae)))) (q (q (q (w 0x26ec5e98929112a 0x19542b4890b0272 0x5644c541178ca2 0x24a408b89f31492) (w 0x195409c89bb17a6 0x15a40078a0d1386 0x269448588950056 0x1624143400f8ca2)) (q (w 0x24a20bdc9f3022f 0x2a5445b4117822e 0x5ec08b822784fe 0xa1a08bc651112a) (w 0x45c0bdc9bb0b02 0xa3401641178ca2 0xb44538940805b 0x2b0c3b7872910a2))) (q (q (w 0xa2c24788d70f96 0x22dc13c8cad0252 0x19a42c7892913e6 0x17c4dd898b093a) (w 0x45c35486dd0dbe 0xb61d68651112a 0x4e44cc85811375 0xb450689c30caa)) (q (w 0x242c0158569001e 0x2682007c651134a 0x18fa016c87f0b0e 0x99434b85e70be6) (w 0xbcc09f836d05f6 0x197441489eb10ee 0x45e43e84d90d5a 0x183413283af06d9)))))) (q (q (q (q (q (w 0x1e2423c83d7150e 0xd2443c81171112 0x9fc0d5887d1442 0x4fe1a488788253) (w 0xdbc178888104ca 0xa2e43e83710b2a 0x45e1a4811710f1 0xc7c41d8447150d)) (q (w 0x45c440819b055a 0x9fc145812b10fa 0x9cc1a48880822f 0x327c1eb860d075e) (w 0xa2c08b88890f12 0x45e43e827f0252 0x4a6449857f1341 0x2234443802d022e))) (q (q (w 0xb6015800f0ad2 0xb444c81390251 0xac2b4887d111a 0x1c043ca402d801e) (w 0x1ab45af411787de 0x179c64f412989b2 0x23344c0827384ca 0x28ec139891c8517)) (q (w 0x15a41b6828b0b0e 0x130c63087d484e7 0x26040798497147e 0x31840f0428b919a) (w 0x3cc24b8a3f0986 0x161c51d891d01e2 0xd6c13782df0516 0x3c632a834904e6)))) (q (q (q (w 0x130c25e8c6107ed 0x23cc45f8497147e 0x3c61a4878901e2 0x24dc27285df07c9) (w 0x28fc23c84c3097a 0x288449a858702b2 0x3c615b856901e2 0x3ce48d865510bd)) (q (w 0x3cc016812901e1 0x29e2078c02b001e 0x161c1d788ad0c1a 0xbcc2b488a1113e) (w 0x24742c3898081e7 0x3c41b080f283c3 0x2332078c02b001e 0x5640a486710692))) (q (q (w 0xd2448a42739302 0x5640a485951182 0x19541398587123a 0x7820a4c61b04f6) (w 0x9ce1b881590caa 0x1c646f858700e1 0xb4094814904e5 0xac007807101e2)) (q (w 0xbac13780f281e3 0x3c015807101e2 0x3ce5c08c7281e3 0x5263c483491269) (w 0x3c4079c65501e5 0x2a02078c00f0056 0x9ce0cd81d9018e 0x56413981290291))))) (q (q (q (q (w 0x526160827f06e2 0x6c31f85df02f9 0xebc01a860d03a6 0x5940a482f105d6) (w 0x25b20a4c2c104fe 0x195446641d38caa 0x29a413188d50afe 0x9ee160856900da)) (q (w 0xa4413d834903a5 0xb042b4806d14d2 0x32c0bb837283a7 0x24d44c08a811a0e) (w 0x1e244c483490afe 0x1b453481d302b2 0x24ca065c2c10ad2 0x56446482910692))) (q (q (w 0x32c477896f04c6 0x3c40a482c10252 0xac2b4800f005a 0x29a435f81d88197) (w 0x9ee32a8b7a83a7 0xbac01a81d300da 0xb040a480cb05e2 0x3c015856901e2)) (q (w 0x195447f40cb805a 0x22ba0a4c92101e3 0x233c1a489390496 0x23ec0a482c104c6) (w 0xb4007802b0196 0x5265fb899c8197 0x15a403886550272 0xa341e7407181e6)))) (q (q (q (w 0x263c4a2865509b6 0x98c0ac827311b6 0x9fc0b283710272 0x15fc456424b8582) (w 0x15fc4c0428b916a 0x99c14542919312 0x92c32a82c112d6 0x1b4534424b8ad2)) (q (w 0x18542af428b91de 0x764036897f054b 0xbac1d786bf006a 0xb04145824b05e2) (w 0x22ba038c56900e2 0x3c449082c104ce 0x32c03889a911f6 0xb6007802b005a))) (q (q (w 0x1c6137860d0c7d 0x32e43e82c102c9 0x29c413983491145 0xb041318a9506e2) (w 0x9fc06586551116 0x2932078c27b0ad2 0x9ec2b481390caa 0x120a078c0f1053a)) (q (w 0x5640aa840d086e 0x29141b886470c7e 0x264413f82c10bbe 0x15a407889a3111a) (w 0x16442c5858510da 0x33841d340f1875a 0x1d6c2ef84331116 0xebc30686450c7e))))))))) (q (q (q (q (q (q (q (q (w 0xbc401a827f0196 0x32e17988b505d6 0xd2406382ab1271 0x9144d481d306de) (w 0x233c31f86110482 0xb0413183af0bbe 0x223447d899104fe 0x3c417580cb1346)) (q (w 0x16442c5858510da 0xac2b4802d075a 0x18e432e402d801e 0x13643548b5e8197) (w 0x32c4c040f19312 0x195435480f10afe 0x25aa078c6df0dba 0x1b1c36e80f10caa))) (q (q (w 0x55601a81d281e3 0xac01680f1001d 0xae2c38462801f 0x24ec4c286ad04f9) (w 0xdc40cd89b702b2 0x172c13f8a930272 0xb0413188d100da 0x15fc231402d9202)) (q (w 0x248c01680f19356 0x15a44cf888f0056 0x25d432889af0012 0x1b74078402b801e) (w 0x19444d780090056 0x1b40aa402b801e 0x1b74038402d8582 0x16344c989ab0bbe)))) (q (q (q (w 0xebc01689230b0e 0x25d401582f105d6 0x15a44cf888f1202 0x194400789af0012) (w 0xac2c284628057 0x194400789af0012 0xa340c681b0801f 0x24a444a82b71282)) (q (w 0x2502015c9af0006 0x2a54188824911c2 0x2bc016c8b7135e 0x26bc0018929112a) (w 0xae32a89990056 0x1dac58487fd09f9 0xa84038c28d02da 0x2504057c28d030e))) (q (q (w 0x24a444a82b701e3 0x19544cc89af0006 0x3c419483c08273 0x266401589c30272) (w 0xc49485490caa 0x2bc143402b935e 0x2be4d780031252 0x24a401682191315)) (q (w 0x225409c89af0006 0xb614380af1282 0xd3c63a823b0c2d 0xb44e1832906d2) (w 0xac2a480af1282 0x15c4143402b8272 0x2be1138894805b 0x26ec09cc56b050d))))) (q (q (q (q (w 0xb449489f3015e 0xae328800f0056 0x25040c3828d15b5 0xc4948895056e) (w 0x584143402d935e 0x2be4d780031252 0xdc1c88c810c4d 0xd9c54e8ab50492)) (q (w 0x2f419382ab018a 0x2a2440985f50a92 0x2c941898924806f 0x2b0c3fe88511716) (w 0x14bc2478c990f8e 0xddc2ec803711ae 0x5b448683410a7e 0x15242de89990a5e))) (q (q (w 0x26bc00189290bea 0x2a243f687b70cd2 0x2bc4a086551376 0x1b7c4c5897b112a) (w 0x1aa436e89bb005a 0x29d44f58552805b 0x26ec09c802c806f 0xac36e8a0d00be)) (q (w 0x22b2015c00f0ca2 0xb0413f8a950caa 0xb64d0886d016a 0x15b401686dd0169) (w 0xac004857b0ae6 0x194445b402b801e 0x21da016c02b05e6 0x90431f405f9472)))) (q (q (q (w 0x1b41d785df03a6 0x227c0ad88ad0d7e 0xbcc17588a1116a 0xac179805f10ee) (w 0x15b42b9857b0ad2 0x17e007802d0012 0x15cc02f86dd1169 0xac179802d0012)) (q (w 0x2dcc143402b801e 0x25040f287ed005b 0x17e2be8395056e 0xc8c18d82051281) (w 0x139c6a640af9216 0x99418f88d71282 0x266205ac2fb1216 0x193c55d83770a8e))) (q (q (w 0x1a0c026845b096a 0x7b410582111782 0x2bc4dd85c3016a 0x17c334836b06e2) (w 0x15f40d583ad0a92 0x2dcc4e98a4a80bf 0x270c143857d0a5e 0x15d43c6405f80be)) (q (w 0x24a44f9800306e2 0xac007866900be 0xfd43288895135e 0x15d4100405f8ca2) (w 0x28344dd898b015f 0x194402f86dd0dbe 0x2202fc02b001e 0x3c015805f0af2)))))) (q (q (q (q (q (w 0xacc0d083c8801f 0x17e25882de8057 0x5400580110fcd 0x265c2b98990816b) (w 0x5562c389b0818b 0x45c38980530105 0x27ac3f086f70df6 0x23c43b2871f13b2)) (q (w 0x20d4414883311da 0x252c26c86ad0cba 0x5544a888a5094e 0xd2444189490012) (w 0x15b4328800f12ae 0x2432a894d0107 0x45e007865112ae 0x56e4aa857f1361))) (q (q (w 0x19444ab8009022e 0x12d40824117801e 0x1ab409788a518de 0x38427382dd1296) (w 0x7c01188c5055a 0x14dc431817d0df2 0x341c0ec83a904ee 0x14cc2b6894f0336)) (q (w 0x1b4004856911ce 0x245c4d889551292 0x45c510892f1106 0x19444ab800902aa) (w 0x20b46aa40e1801e 0x25344a7819b1a86 0x38430d857f0ae6 0x1b408b892f1442)))) (q (q (q (w 0x55448b85691106 0x1a1432889570012 0x26c2070c00f1292 0x2407081058b0a) (w 0x386007865112ae 0x242bf808312a9 0x20e007865112ae 0x76429b82d90559)) (q (w 0x20c4978a211642 0x15a4473888300da 0x25240708155122e 0x15b44a7857f12aa) (w 0x3c32889570012 0xcca041c00f1362 0xbec6a6892f1442 0x256c5fd85ef099e))) (q (q (w 0x245c441806d0106 0x24082894902aa 0x20e007865112ae 0x20c4a7856d0f21) (w 0x3c32889570012 0x3862f384208107 0xd60fb80350549 0x255c004808302b5)) (q (w 0x109a041c651001e 0x20a43b7810593b2 0x4a41074117906a 0x242bf89551812) (w 0x3c041865112ae 0x1a3a007c00f1362 0x5c01540838bce 0x166c2ce897a82ab))))) (q (q (q (q (w 0x179c106863e82b7 0x1a3c6a6894082c3 0x17bc26782fb02c2 0x5864858bfb0c12) (w 0xe9a0b2c271161d 0x127c2b081970186 0x30e16881410342 0x41c074807d10c9)) (q (w 0x65e616807d8206 0x12bc0d280830d05 0x157c1d18865047a 0x58465d855d1ae6) (w 0x1b0c5fd86090bde 0x3bc25940839216 0x6c63058cb882c3 0x58416f833109f5))) (q (q (w 0x1a0c2f381f701de 0x22dc52d83fd10ca 0x6c4328890b0a02 0x129c44a41e5984e) (w 0x262c100c8b70ca2 0x19444bd81e5040b 0x6fc08a41e582b6 0x7944a0834911ae)) (q (w 0x45632889c3001e 0x183421582350c7d 0x45433f88b705a2 0x456328890b02b6) (w 0x2f409d807d02a9 0x6c44d783c31216 0x270c4c58895116e 0x19dc4c5854d0d52)))) (q (q (q (w 0x270c08a86db0cea 0x56c328897b0106 0x2a243f64083801e 0x1c41ae411589b2) (w 0x1844347415b860e 0x10fa0f2c2d105ea 0xe742aa420f8ae2 0x86629a8bf88423)) (q (w 0x1d2c3fe82111645 0x2ab424787cb0f8e 0x3c4d782e505c6 0x846297857102da) (w 0x183c17d83150c85 0x1a0c260886504a2 0x83c28785d5088e 0x1e1c4e987d90596))) (q (q (w 0x123c3e587c313b2 0x86446b81310422 0x5b400788b714b6 0x266404189a50ae2) (w 0x194436182690a02 0x8440f288b68423 0x84636186511216 0x262c4bd86c30401)) (q (w 0x19444e182111386 0x3f400b81208403 0x1a404780ab00ea 0x2194637813310e2) (w 0x4ec34184c1186a 0x83c46b85d5017a 0x225408a82310596 0x136435a88b714b6))))))) (q (q (q (q (q (q (w 0x25ec48589af001e 0x25ec102857102da 0xc0439080de802f 0x19b42568a770f6a) (w 0x143460b8bef08c2 0x4cc3fe87d910a2 0x1f0c3e389d91586 0xdf4243848f18de)) (q (w 0x136408a8231121a 0x3c35486db1316 0x14bc2b889af0c36 0x111c034816481bf) (w 0x1f64099850d10e2 0x123c24389d918de 0x2254168890d0276 0x1c9c45b811511ae))) (q (q (w 0x242c00784d90d6a 0x814170857112f6 0x25ec10080df002e 0x20c32889a51332) (w 0x19444cc89a501e2 0x142a00bc6550106 0x1944494408382fe 0x5fc58c4017802e)) (q (w 0xbd430680c281bf 0x4dc5e140c385a2 0x162456f87bd1aee 0x2d441de40f186f6) (w 0x176c563845102fe 0x1c0437f8809184a 0x27643ce860b0ba6 0x13043db87bb10ca)))) (q (q (q (w 0x296c165868315d2 0x26943a488b70c36 0x16242a285d516e6 0xa6417182e107c2) (w 0xdec3f98acd0c9a 0x5b44d780f10ec6 0x276c6bb40fd801e 0x1a445778601101a)) (q (w 0x1aa436189c309b2 0x193432483e101fa 0x1d8c3f98acd16e6 0x26bc30d80f110a2) (w 0x3c6007837b0b12 0x1f0c2b084e71b39 0x68430689c311ae 0xb440f280c31086))) (q (q (w 0x131c36d890b05c2 0x6e421d855c8187 0x7dc07788650c16 0x1a0c08185e7184e) (w 0x1b6c48580c314b6 0xe4c30140c3898e 0x19bc26786990916 0x9546128cb70616)) (q (w 0x64c0268ac710e2 0x1bfc408873d0b8e 0x1f0c42581370e02 0x8844e187430f32) (w 0xb8416881e51086 0x162448589af0c36 0x131c36d837b02da 0x22dc078898b029e))))) (q (q (q (q (w 0x3be14d800f112a 0x2b1c0fb82cd1849 0x1bfc2b3817f0342 0x276424585d30722) (w 0x1fd43f684cf0e96 0x18cc31588410a52 0x3bc34185d50bce 0x242c4d783ad0186)) (q (w 0x1b6c1bd816d0b12 0x3c44c5814f098e 0x15240078895116e 0x180c18386988187) (w 0x19244e180a503de 0x2ba411487d11022 0x1ef446b8701159a 0x1d8c47581370fe2))) (q (q (w 0x1da43cc884b0ec2 0xb4442182990442 0x5b42c4890b05c2 0x152400788b706f6) (w 0x23ac21840a5851a 0x175442087f50ede 0x29452d86830206 0x186c0618941051a)) (q (w 0x131c36d837b0b12 0x22dc078898b029e 0xef2052c00f112a 0x276456f848b1a1e) (w 0xe545b987ed0fe6 0x131c0a780a5134a 0x22dc078898b0db6 0xa1c2c4837b112a)))) (q (q (q (w 0x5e00b86511252 0x2bfc0dd802900a1 0x2b5c3e581330e96 0x97c26c816d0916) (w 0x2cc424740a58b06 0x32a40178ac90187 0xbe26c825f014a 0x3be56486d90aa9)) (q (w 0x1c043a589d90ba5 0x17e41ff862681e3 0x160c12f802f089a 0x328a017c4d90d66) (w 0x211c5fe40fd968e 0x2f406d4115980e 0x1d1455e40db857e 0x486181818115fe))) (q (q (w 0x1fa414c8a890eb9 0xa340b683050dfe 0x1d0c57f41658242 0x71438081850152) (w 0x97c0b284d709a2 0x1f1a054c583001e 0x2f1424785f918d6 0x12dc26c87011212)) (q (w 0x1d0c3e185d28327 0x1d2c3e285d28373 0x15620e2c853109a 0x19240e286910bf6) (w 0x210c2a082e505c6 0x12dc0c981b913a6 0x45412f84870972 0x64e26c858302da)))))) (q (q (q (q (q (w 0x1764022828f0ea9 0x15c07e86ff0306 0xbc05285f5073a 0x5b426c81150326) (w 0xd42017c58304be 0x1fa41be88430f02 0x11638086ff07ce 0x61467b874515fd)) (q (w 0x97c1838121008a 0x106424540458b06 0x15e2bb8189073a 0x6cc043809b06a9) (w 0x277458482330efe 0x17ec0c08acb0ed6 0x1bfc37d87e90e3a 0xb42043c30704be))) (q (q (w 0x272204dc5ed0452 0x121c21140a5958a 0x115c3d383951392 0x4560d0833681fb) (w 0x157c2ae81a3074d 0x64c1b241838c32 0x6ce26c82788327 0x3572022c4df0089)) (q (w 0x12e425b81371aee 0x12c57a41ef890e 0x135c2688d8d16fa 0x1f840f784890a1a) (w 0x205c40e8a191552 0x80622b858f102a 0x1e843cb816b01e1 0x7bc2fc880707ce)))) (q (q (q (w 0x33e431484b9096e 0x97c2c782010366 0x3c6007819308ae 0x3c46038a431795) (w 0x3c12f858f09b2 0x175c5a38c0481e3 0x122c1db8cf88327 0x1d2c3e288190376)) (q (w 0x2c94429884d109e 0x97c2c781930072 0x30144ea881a8327 0x6ce2c785d708a6) (w 0x112c3b885f91681 0x14d43098b1483df 0x81626084c910ca 0x1a4239807709d1))) (q (q (w 0x347c589421190e2 0x278458a42198612 0x149a113c33b017a 0x1e412d4233901e) (w 0x41c072802b1a46 0xcec102890b0206 0xb440d08d228057 0x242c09d80bd0056)) (q (w 0xb940148218846b 0xd5c1aa8aff0376 0x5b412f87870e96 0x1f2c24740298b06) (w 0x8d446b84db0052 0x1af445b8895135e 0x25044dd8549001e 0x14d423980aa8433))))) (q (q (q (q (w 0xb3c503808d01f6 0x814015809b05a2 0x21c446b8069017a 0x86409581330262) (w 0x26bc29980a91282 0x22dc44a89c31216 0xa1c4dd800f0d7a 0x2363288929002e)) (q (w 0x7dc1f5819f1a45 0x65c07380e500f6 0x30b44858103020e 0x1f8424385108137) (w 0xd5c3c087851086 0x3ec099821081f7 0x14d404d82e105a2 0x2f411384cf09ee))) (q (q (w 0x225412f890b0276 0x26942bb86bd116e 0x2734288409b9376 0x2434556848715fe) (w 0x3ec4e982e505c6 0x235c26d813102c6 0x26bc05489410136 0x3c35e89c304be)) (q (w 0x26e4dd89a50aee 0xa1a07dc2970a79 0x24a400b808d0136 0x203a046c65112f6) (w 0x131c293815f009e 0x262c4fd86c5029e 0x270c44a88b7011a 0x18ec4dc408d8ca2)))) (q (q (q (w 0x214c3c085fb0916 0xd545c487cb103e 0x160c359825f0052 0xb8c172830d09ce) (w 0x2a5c58188a68053 0xb84014812d10e2 0x235c4a08549135e 0xbc1434029829e)) (q (w 0x26ec04686b31252 0xbe328800f002e 0x3941928ccf12d1 0x40c4a08029017a) (w 0x112014c14f05c2 0x26bc014816509c6 0xa1c45b88950d66 0x3c00b89bb1252))) (q (q (w 0x131c4fd808d12f6 0x194445b802f1316 0x11c06181ba8053 0xa62022c0bd01aa) (w 0x1e044f58a55160a 0x235c18683510efe 0x73a022c895008a 0x235c2378465017a)) (q (w 0x26e26784e70a4a 0x22540a7890b008a 0x30f44a04045916e 0x5b42c1804482c7) (w 0x58c14386b304be 0x25ec494825f0052 0x5c4dd808d0d66 0x262c26389fb001e)))))))) (q (q (q (w 0xa632888b7005e 0x207c2678cbf19f1 0x2ab43a0874b006e 0x97c17282e301f6) (w 0x67e2fa85770d66 0x1bfc185828518f5 0x26c359825f00ae 0x67c0b1804502d6)) (q (w 0x53c01489a50aee 0xbc4c589fb098e 0x2343598895116e 0x97c48589af12f6) (w 0x24a400780171376 0x4ec01540298ca2 0x4c410c402b817a 0x53c2f6402f801e))) (q (q (w 0x262c36284c7008b 0x14cc01588d7005e 0xae14d88b7112a 0x772017c2e1050e) (w 0x5944c584cf029e 0x242c4d7800f0152 0xa1c4e188b7112a 0x250400b89bb1252)) (w 0x578ca2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287809450645631892445676572082213),(1,136350784110696),(4,991336),(5,119860593524869),(6,549711271242537766876087525511),(7,2072640),(8,119860593524871),(9,5131957245894737787974504175247496),(10,119860593524883),(11,139104395526264),(13,8560118009301034123397),(20,139099496185928),(21,42374274429364720879394142198585663529),(22,881489781679406930720216129577),(23,5172640921553310654220164741439529),(24,15680047735518695325703),(25,11342266472),(26,77077581330116591167545506),(27,1022577162761933733861903810598),(28,3911142140323983638604),(30,7969822193993922060423),(32,113263121064087),(34,5192923328738667936555832379154585),(36,1540361930015563999),(39,633901773822713712496184393800),(40,39583492415494),(42,1148550411634647206),(43,76473081306134848862142584),(47,1004423126179086523),(56,1400676115739500585),(62,5030582337589516297595698359279736),(65,1044962114592628775),(67,1427420574925851286815942569419841732557914118),(76,9445854485755054194857),(78,337596666177527945268603540727616052060280),(79,5192774760216294470220711923540121),(80,348491518001470351609864899653397734744184),(82,170980971102281),(86,87046828264671275875835934),(87,572019281996030025),(89,1569464773578726419682741688521066508154012014863155667064),(90,981897982156275784),(96,23112760206314626321927955445600303031637728829471),(97,2433118),(98,8855473108647326589028),(101,70377267994721),(103,9335169517714511872120),(109,75263602088697212062343304),(111,10921224648304061915144),(112,77380661434357071431966889),(113,188574767521847),(117,614085966120673106360077099161),(118,999920078253432979),(119,2292169807874376655774058602111014),(120,76469281029127446538559529),(121,1139542658395349097),(122,8302016706409154158738),(123,1148557008301383839),(124,66498963579883554308505740),(125,732892543628551584244839088169),(126,38689795660259784554954825),(130,15238406776848499793970),(133,69822882502625414171885704),(134,69827109068831),(136,77380439947316950446899353),(137,8228238736214193266828),(138,1040432130981879958),(139,1697913139443982386),(140,77380144799411770624311449),(143,572010485298765879),(144,4169419059958542360617),(145,1551071083542956782449958788227491989538486038256614383671),(148,8523817057),(155,12101532526851450544135),(156,9335169459982902829159),(159,86871620182071),(164,9371972902526926135401),(168,14905446628856175190060),(170,571985124415650613759323644054),(173,4685936921013545001001),(174,8301940149613870915734),(175,9445746396616225054880),(176,999920078253678749),(177,614073270333279587974796247088),(183,628948499298329995112862195777),(184,1315106069726691365),(188,11275640973),(189,9335169525954070257737),(190,125355869642884),(193,628946084066479752377512943790),(197,11437445232199360462895),(198,56628540227591),(199,106390158108042180115554321),(200,10847144907794660253702),(201,95792573233506213262055056598950842392479521982193700),(202,38690312209626795227201609),(203,5132063710249974631010828966666360),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(214,6491138634680916055087439637979173),(215,9297848146915528572982),(216,1085495069048955081),(217,2596428234245100696691779848970276),(220,1873554622342529031),(223,69825498456119),(224,12987084358469326438480),(225,106390195064589518612693065),(226,1724935834639302663),(227,344406965469076524888120587647988477468737),(230,2801887),(232,596755108134178583095383679133),(233,70124818818631641123307656),(238,631425893117043759520488358045),(239,140204444623079),(240,8412724196295184293984),(241,8560262138234817019975),(242,633902378470253106081599602845),(243,279807396018245097444260397102),(247,38690312209626793616416816),(249,631425892895669319290288210022),(250,1148524020670759074),(251,102266259734690),(254,2843689419778731999358802008726473772117008449),(255,1040432130579226777),(256,111528129734897449531154473),(259,633883637758609121719283343517),(263,13134568225872583925796),(266,315819923719749666850701375475543732002952),(267,633898146676301985933656662152),(270,1067474069577007261),(271,837766848812695697),(274,5192928284428129117191315299475606),(276,1153061707842969759),(278,2854842515468045117910017411356853385236291704),(280,4722938498302947631135),(281,42540468493652508789322154934195716216),(287,67102172214685994126139542),(289,2596462900193605457090606491222064),(294,9187491959789323493526),(295,14610330271413866733609),(296,9445881506804203503774),(297,9372062948129247862839),(299,42540468506038861280433508195509706872),(300,77380661429843023222284383),(304,633898146196754203357199204505),(309,72845197051657589062140040),(314,1121523313090568342),(321,1387164214594256937),(324,9187491959789122166934),(325,8560118005452340666440),(328,8855464099249048592480),(330,5030592244131997537707482303111288),(337,4259864303160851766532630864434352475890499590),(339,1121523314164293758),(350,13023869716791220797448),(360,1139514621251829917),(362,869298643609600157),(363,633901471333153050184327495884),(365,1135012671898615963),(371,633883637574137181230851162269),(372,596755108134178590791965081757),(374,328793012723589127),(380,138551150108828),(386,423368604898369543),(389,14905541226988472623148),(391,5172640919436952465024179795992712),(398,74961886827344854501826633),(399,869299743725289634),(400,1148522920622260386),(405,38689352906871869996138569),(407,9408848406517640323168),(409,77077913371508819166044296),(412,76171182104311845520212101),(418,66797874355108026534985801),(419,633893309312739995191319216287),(420,8523276319),(421,88520954478622),(422,14093889002892033769534),(423,140754602811582),(428,222654795948071),(431,9445854487954077450393),(442,896305396087570564),(452,125358017413317),(453,112163609419908),(454,125357748953220),(455,125358017388676),(460,20805312567),(461,8523224525001905610899),(463,106692426456441132325404720),(467,113263121064070),(469,126457663250566),(473,1121496922798088324),(483,77380661380303426583543967),(485,10920940921525859852296),(489,38552277347015212295478140490153599112),(490,72846230253987597116801177),(493,70126184012810432111771782),(496,1387164214929801261),(499,1837526928123871308),(505,67132261031769690168425751160866275334),(512,633883637574105654933947916441),(513,9408960997607635091625),(514,138553096519884),(519,5172638443557316751253578446143660),(521,77380144857964063808397509),(527,75263048690883548272599190),(531,12618969118381743464498),(532,9150301217023463555192),(534,9408668240540165521570),(535,9408668240540165488790),(546,633883637721715641268445642897),(554,576514084791918623),(559,102762605831904000993771526),(563,77380661380308926490812592),(564,74961702855362755492569208),(576,39881383643391652943156546327947608200),(582,981897982156013608),(584,436884901674237983),(591,76473450434699699634307231),(595,77380587593328782958895257),(597,574473698252265855907775185030),(605,1148541615004549255),(617,4722938493354742628384),(626,981897982156128310),(636,626464157218722869561577955485),(641,626464157144890856170887290927),(642,1135007170179113025),(643,1040457421494231175),(650,1040435979876753577),(651,75262384554053699334561942),(664,222108194734179),(666,9408956492908697215096),(667,1085469776657326242),(677,53175367130497435231546560015996616710),(685,14093889002893577035807),(690,6789163015433742393479),(723,96718788507646094452588575),(736,138551418429593),(743,345768926515665459991283141704777471303812),(749,1639371844329504812),(759,1148557009375518910),(760,348490354683528173579786881487005587521656),(763,633898145016018457555637633181),(769,13503521126143398363182),(779,1080995317645164718),(780,1144046262788145326),(782,9445881505702342918306),(783,1085493417432424617),(813,596747854320938922644857962632),(815,1135000025098764425),(817,8892371098750474723463),(818,1121527164670107745),(825,1783494729926393914),(839,9445881514498435940514),(859,72846230123374959975014562),(864,51681409032223),(870,141304358969408),(873,53330676473887),(874,141303955308656),(875,111229919737759704493654064),(882,1121523865665151129),(888,15054074446300926558276),(889,3186694),(890,16710443045),(891,3219462),(892,55314702688530248192221337),(893,3252230),(894,32038674289823494663643175),(895,3317766),(896,3350534),(898,10957937993567776989225),(900,22952026143),(907,206716306989121),(908,5192923329041194566386265514852509),(911,3547409),(915,572010483352567839),(916,3547423),(922,70124486763723117422649479),(927,1013431426018943123),(931,72845455238512379174199438),(933,3547433),(936,1783483730447679532),(940,1824016129241759820),(941,71939646596761015184359593),(943,138549270929561),(946,3547445),(947,70377267453983),(951,3547447),(954,1134994527540666500),(955,38387564205352827518263364),(958,572014334193557566),(963,3547457),(965,450401749011308550),(969,6174588996),(974,3481929),(977,77380661411839072690700390),(978,224307217989731),(979,38689795655752886191358025),(982,1837537925454839866),(983,8892362091551219982469),(985,12101532543344930529348),(988,77077913191360984840945823),(990,3514709),(992,56631627423780),(994,3449175),(996,8892375604549394178212),(998,1153058407294771353),(1002,1026940575633997924),(1007,16913465448),(1009,4706024168036775800163521241841817),(1012,1819512527936528430),(1013,138548264091780),(1015,1121506819476553881),(1019,7969898764533436194949),(1022,3481959),(1026,1148554806459359385),(1036,3481969),(1037,911162558709718157057434591273),(1042,1035947774888738918),(1043,138555176722601),(1052,8892344063958369771673),(1056,13134568226422339960873),(1057,15385052987364913676329),(1058,96718788372538105765634065),(1069,9445854489054595711145),(1070,1837528577726980174),(1071,1026930674324283433),(1072,315287711735234591),(1074,1117012568181407864),(1077,8486529173794392449040),(1090,108203546837467422882455593),(1096,9408852910117402280088),(1107,9150409303414520447096),(1113,477431043625394247),(1118,1135030815786934473),(1140,89469698030808369585266705),(1142,25300492295),(1144,27450613815),(1146,572010484359241760),(1148,74961665786207281618296982),(1151,1035953266741813289),(1153,27716755487),(1156,1837526928593756238),(1160,1035937876733272169),(1176,8892344063958235553945),(1193,869295895434592406),(1198,72846082639502610793832584),(1199,77380661380311127124476073),(1200,13134550211474074664996),(1202,170428664832031),(1204,1116972980930379896),(1205,9372026978707803414633),(1206,8855464076159304409142),(1238,15053115188926749458508),(1252,188023401332809),(1253,188023401357391),(1256,96718788228420167501348881),(1257,3416421),(1259,108313439240333),(1260,3383639),(1262,3383607),(1265,846821111985211681396432756872),(1268,20804255799),(1269,3383679),(1270,576530577600528439),(1272,1035932930072174726),(1274,141303955062848),(1275,1134995623226376222),(1277,119305065463880),(1279,11400664334043095466032),(1281,2547782),(1282,77075810226505035684241561),(1283,1148544913472086175),(1286,141295700869184),(1288,1153061708514517182),(1291,1148519072331456662),(1292,3416405),(1297,12654903335411828523040),(1299,1044962120432017577),(1302,15237587135461690187831),(1304,8412724170455587283040),(1306,1121528813467541688),(1310,9445602263833815408807),(1318,9371972920119112179817),(1320,8560262140434176327816),(1322,3416373),(1324,833258850064728118),(1325,9445872508949925167261),(1328,1080989265096024169),(1335,1135012667871715449),(1336,8412616104406569263134),(1341,72846340749789059542728840),(1342,77380661308242536426627225),(1343,347127895805321794589395165407953789517960),(1344,1040432681274646678),(1346,72846340749789059542712456),(1347,77380587593332631719485609),(1348,3383390),(1350,576514084926259232),(1352,576530577802002464),(1353,72845197092194933510815880),(1356,1148550411634647238),(1359,1148519072331456665),(1360,2596405940442917354560615908376584),(1365,2596405950115504647231148992495624),(1366,3911173646276834435111),(1368,169328817659940),(1370,188025011970118),(1372,1139532215182164040),(1373,3837377681476855341064),(1374,170428463505446),(1377,3514711),(1379,10920940921525859852326),(1380,10920981453922506186790),(1381,1396185707835744294),(1383,163281168121894),(1385,633898146676441616215547707565),(1386,9445818464106941382829),(1389,51680737902630),(1390,1121500773102117017),(1391,3514697),(1392,2695465),(1396,186923755470921),(1398,96718751587136349269319728),(1407,10920981453923647037478),(1409,8117414157133615865989),(1411,186923486912580),(1412,3481897),(1413,38486598369318),(1418,1148548761762848927),(1419,1157562006184059030),(1421,8117414157133750182035),(1423,1148548761762881695),(1426,1720445434923434075),(1429,70125667467947571359719569),(1430,5192891141994123632034088530215056),(1434,130857454854215),(1437,9445746397715736690781),(1439,2596428236965737314760591606677542),(1441,3911173642428543737895),(1446,4169288446772315758598),(1447,77380144799411771631329440),(1449,127001042673703),(1450,139654889455711),(1451,9187564043226247266488),(1452,77378373754333815083688096),(1454,127558852329543),(1455,8590925918),(1456,3088478),(1461,127558851878983),(1464,10957861432924001845286),(1465,13134550211474074705961),(1468,99136086640974748669059080),(1469,1080989268317249641),(1471,99135754491495030840434705),(1474,62870636594538024132477063),(1475,1153061704688918703),(1476,316951037510537185169835950112),(1477,13208364209916567396390),(1480,31435871794173687508795433),(1482,1135039057156775977),(1483,8412616117600708796470),(1485,316951037621258201802096492582),(1486,9445746396616224669791),(1488,4722911454162846089248),(1489,70126220834231088076603526),(1490,1144046255405473857),(1491,1135039056150732865),(1494,138553767559237),(1495,1144052852475240513),(1496,1135039062794510441),(1497,1080990362527146085),(1498,1135032463845695593),(1499,1148550411634270377),(1500,77380661164109754017374368),(1505,102762605831904000188424198),(1506,15053052129185513554001),(1510,22951829511),(1520,115463853331053361089617967),(1521,1396146124410396679),(1522,1144034165945630846),(1523,62871559003799854209179781),(1526,70124486763719268796407943),(1527,277330608654923736974124187664),(1532,1153061707239055519),(1533,1153061708514517214),(1537,77380661380308928101482672),(1538,13134550210374026240036),(1542,1837537925454864445),(1543,631425591512773650771705577574),(1546,1135012667871666273),(1549,1153061708514468047),(1558,9335169515514481582200),(1564,1148554810352263390),(1566,4722938475760476151856),(1568,8560329690579020873862),(1569,8560262142083443769477),(1570,70126110225837986101665990),(1573,1135039060378656865),(1574,197366498385958),(1578,139648580722783),(1579,77077913394052657503928489),(1580,9445854489604955504793),(1581,122608969900183),(1582,9408884439712303276198),(1583,77379554490087314904653984),(1584,77379554463060768935116959),(1585,126458804101254),(1590,972878686863958151),(1591,576514084926357536),(1595,2793566),(1596,227056064118857),(1598,1135039056150732897),(1602,77380661164111953577377951),(1603,229254953140297),(1610,1121527164602982497),(1619,8590925894),(1622,7969822195093433688197),(1623,1121523316177100897),(1626,111225898279992691584786471),(1629,1148545463832142025),(1630,77077913403062607148753104),(1634,67103094659984316997820566),(1637,113945981437170503245029414),(1640,7969898750789071061137),(1642,9187451432340278157462),(1643,96718788228421267012976657),(1645,77379554490089514531528857),(1647,1121523315305422983),(1648,70124818773587398310961287),(1653,229256362475575),(1655,68010194893607205894095007),(1658,1153061706366836926),(1659,170432825663543),(1660,911162558709727164256689332265),(1668,65289410679070554162667655),(1669,1148550411634614494),(1674,7969880750134456926341),(1686,194070715285577),(1687,459392453443903494),(1688,138550881624118),(1694,77380587588822433680064669),(1697,1040457421293019305),(1702,6308741175),(1706,1071983720276615337),(1708,13208440776058035019849),(1709,1135017066924613713),(1713,77378373754336014710841497),(1714,8301940157860812161177),(1715,16913473636),(1716,14093889002892771844158),(1717,21270224078386015904499766872292966448),(1718,911162558709727164257830248496),(1721,77380587593335931865243849),(1723,12101532540046328537156),(1728,188025011822665),(1730,1783483733065326668),(1733,1135012667871666289),(1748,13355712633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262c263814f1a79 0x2364dd86a90d7a 0x234494802f00ad 0x225445b82e11386) (w 0xbe00780170ca2 0x3ec3a189d30059 0x97c4d7802f134a 0x26ec49480290b1e)) (q (w 0xb6328800f002e 0x25a40d183a50ac5 0x4540aa818300f2 0xbe48580bd01ca) (w 0x1fa42ad81c50dfd 0x64c01c85fb0cda 0x139c63b8ae90366 0x17144cc802f11ae))) (q (q (w 0x1a1414b83ad135e 0x41c12f858f03de 0xb8444a814f0206 0x1acc078898b098e) (w 0x22dc00789291376 0xbb404340398caa 0x97c2c781ef0692 0x2ab45b840878d66)) (q (w 0x26941ca85f501f6 0xb404389410072 0xa4c14b82e505c6 0x163c007825f135e) (w 0x5c4dd89290052 0x316c159402d8ca2 0x18540d08c5d0d4e 0xac17a82d10642)))) (q (q (q (w 0x24a448585c51332 0xae1d68655116e 0x19ec21480190225 0x8a450380d701ba) (w 0x127436988d70276 0x242c16883ad1316 0x270c01580568073 0x15e32880170052)) (q (w 0x13cc26786c111ad 0x1af44c5814f03ba 0x242c015894100ae 0xa400780171376) (w 0x19444e188b7112a 0x12d436280448057 0xdec18e8b911316 0x22544dd858f1332))) (q (q (w 0x2c5446b4045934a 0x35b426784db0be6 0x163c4d780fd0402 0x11632a804480af) (w 0x27440c86d70449 0x13ac4e488650f8e 0x1a8c1a785f3099e 0x11417a83210d1e)) (q (w 0x1b14263814f01ee 0x97c48580571316 0x22544dd858f001e 0x2662022c9a5116e) (w 0x274c1128b730bd6 0x272443287c3013a 0x1a8c1a784cf09d6 0x131c0a780f70642))))) (q (q (q (q (w 0x1af4046898b05ea 0x242c00780450d52 0x22dc44a89bb0b1e 0x61c5854045934a) (w 0xe540228941051a 0x5c4e1802b134a 0xae32880291252 0x210c46b87810b4d)) (q (w 0x17144cc837b005e 0x24a42c783ad04be 0x41c4dd86b30d0a 0xbe0a784c70206) (w 0xd44022ca890efd 0x1acc12f84e7061a 0xbe32a802e80af 0x235c44a80bd0229))) (q (q (w 0xbc168800f00ae 0x1acc078898b1216 0x24a44dd8895116e 0x97c0168163001e) (w 0xa400b89bb0d66 0x1944007802b1252 0x15e2d487c8805f 0x306a043c2bb17d9)) (q (w 0xaec39a408d8d8a 0x27636d84a68137 0x6c2054c2c7083d 0x16245b940f18b3a) (w 0x3f635881c281ef 0xba2089c2bb1409 0x19419c411582a6 0x54e24b826080cb)))) (q (q (q (w 0x7920aac4dd031d 0x4c447a41638d86 0x27e0a2809e82cb 0x35aa0c1c5c903cd) (w 0x15d40ca418f8d62 0x4e03580128327 0x173a066c0cd13c5 0xb0404f4195892e)) (q (w 0x67e24d866a813f 0x63a0d0c14718c1 0x31620d8c4d9195e 0x13b423441b3858e) (w 0x119c3dc86a48387 0x10f402041c58c1e 0x1066aa8d431502 0x85c187860f1859))) (q (q (w 0x17c12841cf8d86 0x73c190861d03ee 0x1b0c4858163170e 0x26942b7899880bf) (w 0x3a409241638caa 0x79e0af823283cb 0x79c06784ef18bd 0x262c362897b009e)) (q (w 0x79e5b58696809f 0x3d4291868105bd 0xaa40fb83f10876 0x42c0eb826b0756) (w 0x8c00380051a2a 0x11e44988195150e 0x3d603685b712ba 0x42e0c38c4d1109)))))) (q (q (q (q (q (w 0x48457f83590fd1 0x210c3fc8d58832b 0x16241bd89bb134a 0xb40158017005e) (w 0x5e32889290052 0x274c4f5834d0a81 0x2662014c7430e82 0x2d3a00bc651002e)) (q (w 0xae26180cf0386 0x14b429384750385 0x5a015c1470056 0xe3c1e940178caa) (w 0x4f4035801317ce 0x284352401388fa 0xb63618611067a 0x14d40e28197078d))) (q (q (w 0x1b0c01682d114b6 0x4ec129802d9216 0x22dc146849111ae 0x3c4d780030ad2) (w 0x194444a801714b2 0x8b2017c65112f6 0x39c01a406b9216 0x19dc65d810300fa)) (q (w 0x242c32a806b0cea 0x26bc00b80030ad2 0xa3424888d70276 0x194444a88b7001e) (w 0x1ac09c89a480d7 0x29644d7800300d7 0x26ec44a898b002e 0x296401782530ca2)))) (q (q (q (w 0x25ec4c58017001e 0x17a017c651112a 0x1b40e7890b0226 0x235c09d802c80bf) (w 0x17c4a0828d0922 0x5c0018569001e 0x225445b898b135e 0x33dc4a0402d8ca2)) (q (w 0x235c3e580eb0ede 0x1ad426c8231091e 0x5c007802d1386 0x22dc4bd898b135e) (w 0xb60178651112a 0x15ac0a58a7f1349 0x19540e3899911f2 0xc2b4800f0686))) (q (q (w 0x1b445b898b135e 0x19444dd8017112a 0x17c035894080bf 0x262c4d780170006) (w 0x235a02fc6511376 0x250407588a70182 0x1f2c47c876f19ee 0x270c26c848f02de)) (q (w 0xb44dd86bd00be 0x3c45b8895005e 0x25ec4c589af002e 0xb4452d402d8ca2) (w 0x26945fd82290a6a 0x1b0c32a89990ade 0x1b4c46b81bf1386 0xc007890b14b2))))) (q (q (q (q (w 0xb44c589af002e 0xbe3288895116e 0x8c40b7829511ad 0x262c4d789c30d6a) (w 0x17e44a83ad093a 0x2a0419980c703f9 0x15bc4d288951316 0xbc02f86551332)) (q (w 0x26bc00b8003001e 0x235a035c651005a 0x2504369803904ae 0x15bc4d28bfb00d6) (w 0x17c36186551332 0x3c45b8895005e 0x262c4d780170006 0xb40bd802d0ca2))) (q (q (w 0x19444d780170006 0x235c09189ec805b 0x270c3598767060e 0x27ec04e804f1376) (w 0x53c280800f12f6 0x5c52c802d116e 0x1c62017c651112a 0x15bc0e189a50bca)) (q (w 0x195406889990be2 0x131c48586db0056 0xd2446b817b0057 0xb445b89af0006) (w 0x194444a801714b2 0x133c0ee4039805e 0x235c2b786c1134a 0x242c32a802b1332)))) (q (q (q (w 0x53c4d78003001e 0x5c52c802d116e 0xe44e1802f112a 0xc017817b0ca2) (w 0xae32889af002e 0x2cc00d86370a51 0x1c64540819b114e 0x1b6c263814f1216)) (q (w 0x35944bd856902c6 0x18343ad401b829e 0x1c642f384f903e2 0x26641d3856f134a) (w 0x242c32a849f0aca 0x35944bd84c70ad2 0x1e8a017c6db029e 0x21844e184cf072a))) (q (q (w 0xbc46b83490d82 0x1b6c00d8941051a 0x25ec4d78003001e 0x22dc0a7802b1aca) (w 0x194444a8017005a 0x6c0bd897a8037 0x22dc0a7802b1aca 0x26bc001802d112a)) (q (w 0x246a001c651002e 0x15b4490401790be 0x32a00dc8ff123e 0x164448f402b8d5e) (w 0x274456402d8b0a 0x5c01581e1005f 0xc0078009005a 0x332c04186968073))))))) (q (q (q (q (q (q (w 0x27ac4ec84d9156a 0x1194677404f9052 0x276459a848a80bf 0x3c2b487171052) (w 0x1b0c5fd84cf0c12 0x1ae00180090036 0x13ac3ea85870919 0x35cc03581e1011a)) (q (w 0x15a4361860917f6 0x2401680170036 0xc1c027401b8006 0x2401581e0809f) (w 0x222a035c003001e 0x21fc00180090b0e 0xe42c388a080fb 0xb400b807d013a))) (q (q (w 0x2400d814900d6 0x122a00bc6550006 0x6e18684e703ce 0xc004801701e5) (w 0x15a46d48a26802f 0x5c001802d8012 0x276462a848e8073 0x384190406b9052)) (q (w 0x263a03ec6c30bde 0x11f410a406b80d6 0x2e8409988750502 0x2af40bf8d2f0446) (w 0x1bfc09d806d02a2 0xa3445d83e11132 0x26dc526894511da 0x6ac0048569133a)))) (q (q (q (w 0x197441a87650ede 0x14dc56980348107 0x2fec19a855d09ea 0xd636185ef0c12) (w 0x157a041c083131d 0x20c304803502ce 0xc0048569001e 0xd601c8549002e)) (q (w 0xe6304804917f5 0x15a401a806b0d86 0x197441489d90012 0x27444c40358006) (w 0xc0048a4d1176 0xd436d80390093 0x15a432e882913b2 0x232a01ac0030012))) (q (q (w 0x24d46b986c1065e 0x2fec03e896f099e 0x26044c785850c12 0x1aa4004856911e6) (w 0x3c00b80350d76 0x3d40a940398006 0xe2035c2bb092e 0x353427240498092)) (q (w 0x18f203ec4eb099e 0x2edc03e84750bca 0x18245fd808d05f6 0x1aa401c80490bde) (w 0xc0048569006a 0x15b44d44035802e 0x7345fc4039933a 0x197441489d90d86))))) (q (q (q (q (w 0xa0400940498006 0x2e84099801390d6 0x54455e8d2f0446 0xa3445783e10dfe) (w 0x24e44b9898311da 0x16142b688fb133e 0x1dbc00b81ab0ad2 0x2432e88350eca)) (q (w 0x4a03ec003001e 0x7ec10183fb0146 0x22414c80530f16 0xfcc3f487110912) (w 0x1bfc37989090e3a 0x25c40c587010df6 0x15e44e588ed051a 0x23dc4c08937115a))) (q (q (w 0x12403e89911326 0x5c0d585690212 0x1c7c3b2876f0072 0x27644158a19106a) (w 0x2401a865d1052 0x233a009c003001e 0x242b689830e12 0x12615d842e8073)) (q (w 0xe44c087091199 0x197441489d90026 0x260a009c003006a 0x2400986bb1462) (w 0x4e01a8003001e 0x25cc457809d1119 0xc00485850ada 0x14e0a381528073)))) (q (q (q (w 0x15e44b8802f1115 0xd400980391322 0x29ea009c0030012 0x222403686f90576) (w 0x15a401588f312de 0xbe00485850336 0x26044ec8b5d1569 0x66c32e802f1052)) (q (w 0xbe35780090ad2 0xdf4244885d0a85 0x1a4c14b83e70c92 0x2bb459286971ad2) (w 0x1c046978be10456 0x24d41838acb11da 0x1e1c2a4802b130a 0x274c50c88350ede))) (q (q (w 0x197441489eb1056 0x13c49b40358d5e 0x15a432e80351302 0x6a01ac6af0012) (w 0x20a446589d913d6 0x1abc2b4865d0056 0x6ac01a802f0012 0xc0078013002e)) (q (w 0x5c357802c8037 0xb6001800f0026 0x34bc26381410a05 0x220456588ed10ee) (w 0x20d43b780170356 0xc00786af0cba 0x11e4543805310fa 0x5c00180090ad2)))))) (q (q (q (q (q (w 0x179c27c402f8db6 0x51c55c87190442 0x23b444388a91a5e 0xbc4778b971596) (w 0x14042a480170356 0x242c2801b0db6 0xb432e88350ede 0xc00780130d5e)) (q (w 0x5c0ff888a805f 0x33dc49b4035805e 0x197441a876f006a 0x3c00986af005e) (w 0x4fc440402f8006 0x12242678b3a806b 0x24c41c883770916 0x11e401a84971072))) (q (q (w 0x2e5c1a48a70806b 0x276401ac009006a 0x197441588291432 0x4c3578017005a) (w 0x6c36d8003001e 0xac4c1401b805e 0x4c004801b0ada 0x2602016c003001e)) (q (w 0x3c009802d0056 0x6c01c402d8006 0x14c445402f805a 0xbc4c8857912e2) (w 0xc004801b002e 0x2232017c02d0db6 0xd447d897300d6 0x5c00485850ada)))) (q (q (q (w 0x27644158a190d0a 0x3c357865d1052 0x233201ac6db0006 0xb40178035021a) (w 0xc00780130036 0x1b454240138caa 0xa34476854a8037 0x20d43b28787060e)) (q (w 0x25ca016c6af0cba 0x2642017c5850ada 0xbe01789710af2 0x15a447b85850515) (w 0xe65d980c4806b 0xc004801314c1 0x6840f98526809f 0x14e24b814709e6))) (q (q (w 0x78a035c19b0859 0xac1488ca7092e 0x8c0358ba512d6 0x76401a820b02fa) (w 0x15a40cd82bb03ae 0x245bd806d0072 0xa4408b87168047 0x2dec1d680390a92)) (q (w 0x13c011896d051a 0x4c004800f002e 0xeb408b402b8006 0x53c5ce86c0806b) (w 0x14c45a88d5098e 0x19743548ba50d72 0xa340158497006a 0x5c007802312da))))) (q (q (q (q (w 0x4c01c854916f6 0x195402780030012 0x3e1cf85128007 0x2e8a009c23703ed) (w 0xdd451340178336 0x5b40b580008047 0x3b400a4001851a 0xd615d839a8057)) (q (w 0xaba01cc2c10ac9 0x27fc141404f863e 0xb040368a9280a7 0x7a40f6833e80fb) (w 0x22618c810a8107 0x54a046c28103b1 0x2c943ac409d82b2 0x1a4411786028143))) (q (q (w 0x4d437d872e8147 0x25542bf894c8167 0x3162738a2c8183 0x144a035c2bb00d5) (w 0x97422c804d057a 0x2d4c6b640c78266 0x1e6440a8ac7077a 0x2842065c4570e86)) (q (w 0x1572067c3290da2 0x60437e40d18b42 0x263437089bc81c3 0x13c4662852481d7) (w 0x6d45a1829881db 0x157402181a481e7 0x8f45ac40f58abe 0x4362ba87b28217)))) (q (q (q (w 0x152089c5970ab9 0x452021ca990086 0x1bac3234115856e 0x60a08bc59f18ae) (w 0x19bc34b85fb0bf2 0x156c273830d0cda 0x4d624c8b568247 0xafc0a686e30bed)) (q (w 0x21c03080228273 0xd415d819b03ae 0x4f661c89c48047 0x243a09fc5b3033d) (w 0x1b2409f41418006 0xb14371813e8293 0x1574120861882a3 0x168462041538ac6))) (q (q (w 0x59e00187ea82c7 0xe84622416b8016 0x4cc4e8416f8b42 0x5f613682d482f7) (w 0x2c2a0cbc0031389 0x41a0e1c187072a 0x2d520e2c10105b6 0x22e20e3c6850212)) (q (w 0x198c07887eb0e7e 0x15ec4cd89a70f5e 0x51c29280090b0e 0x24ac26781c711b2) (w 0x71e5af8479092e 0x300a096c12d19ad 0x10dc0b741cd8d9e 0x346068815307d2)))))))) (q (q (q (q (q (q (q (w 0x1a820a9c7870259 0x9140fb41cf965a 0xc2c22680a083af 0x175c2ec8627109e) (w 0x2e2c59f88130ffa 0x136435a80371736 0x33e201bc52f0bea 0xb0c42d40a188ae)) (q (w 0x191410d81d683b3 0x10020ebc2d90c8e 0x2c20eec14d1772 0xe241c68415003a) (w 0xb9c0be844483c3 0x12542d0866a82fb 0x79e19686a083c7 0x7b654c8043074d))) (q (q (w 0x1a520f7c379160d 0x10541c540a38146 0x209c49540218042 0xb64106801283e3) (w 0x7ce2c886608027 0x23603382c70119 0x17c0fec4ed0809 0x7fe2738b8880bf)) (q (w 0x27046c58ba712a9 0x25f4050898c8403 0x106a050c9bd1256 0x5040fa417982f2) (w 0x80e0a58b0283eb 0xe20d0c4970341 0x1b9c04e4039828a 0x2362da808c813b)))) (q (q (q (w 0x5ba009c01303ad 0x160c065414587d2 0x1b424b83dc8197 0x25f42bc89a682df) (w 0x816001889683af 0x8364d3856d1335 0x8460ba87e30c3d 0x125c03682c101b9)) (q (w 0x16344de421582b2 0xc10a82199256 0xc10c42158012 0x15cc4d3421b8012) (w 0x8541024223937a 0x8964eb81c4842b 0x141c04186170d4d 0x7a401581670176))) (q (q (w 0x259447682a28057 0xae032802a8107 0xac060808312d9 0x11ec29382250dd2) (w 0x294425a84a508ca 0xe44267848902de 0x334653848f06ee 0x14046b2815d0576)) (q (w 0x1dbc1d680090ad2 0x27644158a19106a 0x80432e882913d6 0x125c32b8003042a) (w 0x22e2015c21b00da 0x22e2015c02b0006 0xc0158083829e 0x13ac202402b840a))))) (q (q (q (q (w 0x3065d78d0b1976 0x27441c8a6f1b51 0x225c0b7c02b0006 0x32ec44842018006) (w 0x342a10ac8991a16 0x23c432e421b89d6 0x256c4a280c1044b 0x59c1d080150436)) (q (w 0x20e43d786630046 0x15c1008215013a 0x6ac2c988030006 0x1524299802b0c36) (w 0x242b483ad0282 0xc0b789c48183 0x1520b3c003112e 0x3040b381cd037a))) (q (q (w 0x2401584790ad2 0x29bc6d48d428183 0x225c08a88b882cf 0x5e402b4115921e) (w 0xc08a40578bc2 0x456001802b14de 0xac08a81c7112d 0x46208ac0030182)) (q (w 0x149208cc6e702b2 0x122425a805f80be 0x225c50c84970696 0x11e4280865d1056) (w 0x5e600188d90056 0x225c0d081fd0231 0xe040bc86a914de 0xd2446c802b06ee)))) (q (q (q (w 0x15c02f41198006 0x22e43f583a10e7e 0x1ebc331834b07aa 0x11e42808897092e) (w 0x250c1a4811911b2 0x454060802b0006 0x2c1ba8a9880af 0x565f280150022)) (q (w 0x17844e286091979 0x15a400180f1002a 0x50401584790012 0x86c4e2405f80ae) (w 0xc02b802b00be 0x24ac2bd89a680af 0xc004820502de 0x12d43c9405f80ae))) (q (q (w 0x24c4291839106ee 0x30623c84971072 0x12ea078c3e90999 0x24c40608c630702) (w 0x271444b86cf1072 0x269c2bd892b00be 0x15c01580090006 0xc106800880af)) (q (w 0x36a441c405f80ae 0x30600188970056 0x4564cd85871255 0x15c00480030182) (w 0x46620982d68183 0x4643048baf12b5 0x15a408a809d1262 0x45208cc6a908f2)))))) (q (q (q (q (q (w 0x225c08c8a6f013a 0xac00480030182 0x1f52015c05f00ae 0x11d405a80150b0a) (w 0x182410d8ad508d6 0x7ac36786850ad2 0x76c4f886a2802b 0x2c00e84eb03aa)) (q (w 0x11ac23a838b000a 0x178c30f81750c8e 0x54488802f04ee 0x25f2005c6cf0ad2) (w 0xac00180090af2 0x2ed200ac003134e 0xc277801503da 0x1a7a00ac0090056))) (q (q (w 0x53c44b401d8d9e 0x5400e402f820e 0x20942bc80b4803b 0x22a42bc88ae80af) (w 0x58204ec00900bf 0x183c02b809d097e 0x18440fb80151a16 0xac0a0800b003a)) (q (w 0x53c04e400b8012 0x195c29485230942 0x342c00586cf08ea 0x17a00ec02b002a) (w 0x342c005801d098a 0x2e0158009002a 0x564be858b1379 0x7607480e502d5)))) (q (q (q (w 0x24001800b0029 0xc00a400b8056 0xad40b340578012 0x65c4a180030082) (w 0x11fc5c240418006 0x22e40e2807f0502 0x12d40a3803900b2 0xe2c244861f112e)) (q (w 0x19b41f383f906f2 0x360411287a519d6 0x20ac4148a1913b2 0x14cc00280570cba) (w 0x2364015897d1366 0x225a01cc3490006 0xe4537827f19c2 0x6742a480570006))) (q (q (w 0x2c02080090ad2 0x2c00189c50056 0x25f42c8892a8073 0xc01580390083) (w 0x240018bb50012 0x137c05140398056 0x2202cc81107ce 0x17e0158003176a)) (q (w 0x1ada02cc9ad00b1 0xbc081802101ce 0xb40c882e10442 0x1dbc29989591596) (w 0x1d9c46c8147106a 0x20ac50c8489096a 0xde437b87391172 0x2f342c8822500b2))))) (q (q (q (q (w 0x27ac01c80171286 0x20a44ec8d811366 0x186c2a489c50cba 0x17c487804112fa) (w 0x15a4015800b00ae 0x742010c0030012 0x15c45c80210582 0x27143b388d9121e)) (q (w 0x10400b89430016 0xc01c80090ad2 0x8600188970056 0xd1c00984750421) (w 0x225c04f82c106de 0x9fc1a488d913ee 0x843548baf14de 0x271402080171286))) (q (q (w 0x140401c805f121e 0x15c00485690006 0xac0eb802b0016 0x92009c0090006) (w 0x102c0e281070426 0x12fc66d4017881a 0xae18681fe8043 0xafc05e8a171389)) (q (w 0x242bd8c0e805b 0xcec01689c10016 0x792005c92b138a 0xbe27a802d8276) (w 0x78201cc9b30065 0x5c1c38097043e 0x5cc012800507d2 0x1f7a002c1f700f2)))) (q (q (q (w 0x39432f80d3058e 0x178c3204041824a 0x15a400a8bb50a6e 0x101422184390082) (w 0xb040168127000a 0x197c06982c71382 0x39c48781f701ca 0x14dc08b4005824a)) (q (w 0x132c1068bb1043a 0xe141c183cd0072 0x5cc012800502ba 0xb448781f700f2) (w 0x270416080d501ce 0x39432f80d3058e 0x2ec401c4005824a 0x7240bb864100af))) (q (q (w 0x7142088417004a 0x254202807b002e 0x140f482470472 0x2704160802d024e) (w 0x39432f80d3058e 0x45c1064005824a 0x196c2f4847102ea 0x5e4e0890f0a6e)) (q (w 0x127400b85630445 0x7dc00980410ad2 0x24c048803b0022 0x270400287eb001a) (w 0x34c06a82c70582 0x39c0168127121e 0x1609280e50cbe 0x269c382818715fd))))))) (q (q (q (q (q (q (w 0x16e42d0899b1256 0x15a401c400d8b5a 0x23645aa86c08023 0x197c1d980b71286) (w 0x256436580dd195a 0x126437281b3029e 0x4444b88b903e2 0x27d40ec40179256)) (q (w 0x3ac04c402592b2 0x14042b7856b12fa 0x266c4d981f10066 0x280a016c92b0ca6) (w 0x27140688cf70722 0x12542018a35004a 0x250c00886530a02 0x1604019402584ea))) (q (q (w 0x194c4cd89b301d6 0xec0d988968077 0x46008850112fa 0x269c00881f10049) (w 0x464958017005a 0x133c27986c111b1 0x962c483ca802f 0x271426780e3091d)) (q (w 0x30142ed4017802e 0x2c241f08841032a 0x29544e98843190e 0xa344d987690ed6) (w 0x33dc1bd816d0b12 0xbb46b387011012 0x149a016c011051a 0x12d444b84990106)))) (q (q (q (w 0x5c3b48a1915d2 0xee01689c50d96 0xa7c20282fb19e9 0x22e42938021098a) (w 0x259446c8a7d028e 0x1b2c00b8499051a 0x225c01d802d138a 0x131445c40179ace)) (q (w 0x22f4020c52d0077 0x250c4ac801712fa 0x126415f82c50192 0x5e27784eb080a) (w 0x13bc27580410809 0x2b8447440418932 0x2eb45ca887316fe 0x22f423a847712fa))) (q (q (w 0x15a40418041088e 0x101400b86530cd6 0x126400884ef09d6 0x8601088b8802f) (w 0x149c21b840d080a 0x20c24c869f0222 0x20c12680170083 0x1660ef89bc802f)) (q (w 0x1c414189a7032a 0x295458486531336 0xa344b287690ed6 0xafc162894312b2) (w 0x5e00889b3002e 0x5c46c84f30081 0x862768020802f 0xb144a1802d12b1))))) (q (q (q (q (w 0x2b845bc4041857e 0x1343298bad11d2 0x26f45ca88730b1e 0x25f4008847508ee) (w 0x13455d8d6680bf 0x11b40af8873096a 0x19ac02f8569080a 0x4445e897d0082)) (q (w 0x51c00b89c50932 0x8624c8021088e 0x101202fc0a7012d 0x44427684f10076) (w 0x12640a380210a5a 0x55c03480dc8043 0x126406e403b8932 0x2564359802a80f3))) (q (q (w 0x236403c812b02b2 0x27144de85f50042 0x2e540f189a7002e 0xae0088a350076) (w 0x13fa01dc089134d 0x44429684af01e2 0xecc14480830932 0x18c1e8803b1286)) (q (w 0x28d44cd89bd0056 0x2714008835f03c6 0x19ac01088d9002e 0xd244a1402b8932) (w 0x20c06b403b91b2 0x4d44d340798932 0x6ec4cd87c1172a 0x1d2c02e86530dea)))) (q (q (q (w 0x123c01d87cb0766 0x5c4e2801116aa 0x126433585690042 0x1e4023802b12fa) (w 0xac04180dc8057 0x337c0b1402b8932 0x194c4cd8071134e 0x124c1c889430356)) (q (w 0x1044be8b550932 0x444f4876d1586 0x236400b89c50632 0xac15f89430042) (w 0x25f402080d6802f 0x148436589c50932 0xafc06b4021802e 0x1dfc06289430057))) (q (q (w 0x8423d8873025a 0x27d435484990022 0x1b2c4e285210a02 0x1140964021802e) (w 0x116236804190e6 0x44c40d81231335 0x17cc40c8851074e 0x1f1c56180bf134e)) (q (w 0x123c01d81930486 0x42412f897d0b1e 0x1fdc1d9407989ce 0x1dfc0628943057e) (w 0x1e423d8873025a 0x12642738021008a 0x14044fa80eb0d52 0x271429084470022)))))) (q (q (q (q (q (w 0x40a010c0170d96 0x22e4232846f003a 0xb461e897d05c2 0x1aa405e80bb1286) (w 0x3ac12f86cb138a 0x1474008850113ea 0x35a00ec0170a42 0x5c29084990cce)) (q (w 0x7601088d9003a 0x49c076803d00bd 0xafc06d823f0556 0xc344a188d9017a) (w 0x27d424c82fb060e 0x147436589c50a02 0x7400b85210a32 0x37402e8040803b))) (q (q (w 0xecc46c8b55061a 0x1aa424c80bd057e 0x5c4fa86cb138a 0x8604180110a02) (w 0xf643983911655 0x23645aa812d0926 0x160c0c188408083 0x137c271899b0242)) (q (w 0xf7c2498377070a 0x1fac62180630722 0x3402080bb016e 0x7424c802d12fa) (w 0x97c61e82e3060e 0x274c354801101d6 0x1dfc3b68ac30ed2 0x844a18cf713ba)))) (q (q (q (w 0x5c4fa86cb138a 0x18c06a400d8a02 0x31458d88d88043 0x6ec3f587410e7e) (w 0x8406a804700b6 0x160c02982e11172 0x12644cd814502da 0x74008825f0d52)) (q (w 0xc1c041828d001a 0x1b2c4e2802d12fa 0x140400b80eb13ea 0x56c6b3401d8ca6) (w 0x27d4008801d134e 0x5c36589c50a02 0x250c041802a8023 0x3600684990022))) (q (q (w 0x225a008c74b0049 0x1e1c0d6400d801a 0x47400240178ede 0x151c02b401d8236) (w 0x104405881cb0502 0xd0c164840d082e 0x404069829b0cae 0x12010c8d90286)) (q (w 0x8420284af0732 0x4041708ab102d2 0x1dbc3b2801d01fe 0x34c164865d106a) (w 0x195c46c808f0286 0x200ec29b0686 0x2ac400b830305fa 0x20d4170876f0eca))))) (q (q (q (q (w 0x24ac07281f301fe 0x1a403387eb12fa 0x50c4d9801d00ba 0x635d88d90116) (w 0xbec1868add11b1 0x762678258802f 0x3600680131381 0x344c681291381)) (q (w 0xb041b74013938a 0x82c217402184fe 0x1fac0d780870136 0x2aa012c29b121e) (w 0x19c00081c5081a 0x4cc202887300ee 0xbc002835709ee 0x5c417d81f903f6))) (q (q (w 0x30544ac81ab0a96 0x1ccc46c813b051a 0x1c5a000c2970de6 0x344c689c116c2) (w 0x225c160800592b2 0x33ac0c585308057 0x1eb43a8848906fa 0x1bec37f890907ce)) (q (w 0x2ac438082e305ca 0xb650c828d1366 0x41bb80cd12f9 0x24241f3848903de) (w 0x242b489b30e02 0x240c4ec8a190f0e 0x134401688b91052 0x1dbc3b2802b09ae)))) (q (q (q (w 0x1c5c41588ed106a 0x34c444b82c112b2 0x26344e080130d0a 0x14e43784001801a) (w 0x134401680010e02 0x1d9450c802b09ae 0x20d441588ed0ede 0xb0469889590e2e)) (q (w 0x24006898d1366 0x4c34288971382 0x5a4476802c8003 0x134458f853703b6) (w 0x1a142b4890f099e 0x20d43b2876f1056 0x1c5c414890311b2 0x4c304800d131a))) (q (q (w 0x2ed40368001041a 0x27040048bb1112e 0x225c3af88f88057 0x20a448188d90002) (w 0x2564006898d0e2e 0x19400a402d9382 0x1840bb84ab1532 0xe4401687750176)) (q (w 0x1426b802b194e 0x1c5c414890311b2 0x225c00485690536 0x30544ac80010026) (w 0x16006898d1382 0x8c0eb801b0445 0x83200dc569121e 0x5cc0ba8025006a))))))))) (q (q (q (q (q (q (q (w 0x2d7a00dc5690036 0x2a7c011c8d909b6 0x263460a80051286 0x4c44b89c1001a) (w 0x5dc0ed40058002 0x83432f802504fe 0x12403580b90446 0x6e2b4890f0036)) (q (w 0x6a40ee82f91479 0x1f413f86d1007e 0x6c48781d70446 0x28442f181f48037) (w 0x9613f86d112be 0x5403287750045 0x344c6802518fa 0x4c00080050036))) (q (q (w 0x564e08009112e 0x18240368217081d 0x2ec45da827f0da2 0x242b4801b002a) (w 0x400988971382 0x170447c4015800a 0x340008005002a 0x79c0d24001912e)) (q (w 0x1630486d1019e 0x23645038b1501e9 0x276424584cf09b6 0x1460a865d1052) (w 0x2a6402180550722 0x4542bd89a70c12 0x4c000892b0432 0x26344e080090ad2)))) (q (q (q (w 0x163298001801a 0x144cd858300b1 0x359a004c92b0002 0x244d380138ae2) (w 0x24aa004c92b0002 0x266a009c0010026 0xf455a4015800a 0x21343c387c5108a)) (q (w 0x17cc00b869710a6 0xafc33586650c62 0x1ad426c80010936 0x225c00dc00d131a) (w 0x244e285691256 0x26f44be8013134e 0x24ac00a85830b12 0x160c4de40139286))) (q (q (w 0x5632981511336 0x359a011c5891acd 0x5444b40258b06 0x4c4ac802312fa) (w 0x225a009c92b0002 0x24ac2c4897d02a2 0x47c4ac40158002 0x244e284d9002a)) (q (w 0x359c009800d131a 0x401289bd0002 0x1ddc48440099256 0x2eb422b87010656) (w 0x1ac426c89b312fa 0x4e4cd800d131a 0x144c67c80ad0c4d 0x41200ac7d91026))))) (q (q (q (q (w 0x1bec397801513ba 0x136418286b10692 0x17e425b8bc5051a 0xc1438040159212) (w 0xe440684023851a 0x1a1430d89d9156a 0x117405940258b42 0xa640e08511032a)) (q (w 0x943a0875d0fb2 0xeb424d8023002a 0x144cd816d0026 0x269c00480011366) (w 0x136418286b10692 0xa34495800d131a 0x1bd40004013912e 0x82431240159256))) (q (q (w 0x6d41bf80e108ae 0x19cc127848907c6 0x33ac2f982d3181a 0x26cc4cd87a5192a) (w 0x8e3c78a19134e 0xb140a6839906d5 0x8c0ca8959141a 0xb8438088b90df6)) (q (w 0x1d2c3b288190532 0x1f2c3e187c70ede 0x2400086571366 0x24ac44b828d060a) (w 0x8e00a800d131a 0x256450682c51909 0x195c4d982e1032a 0x8c2474025938a)))) (q (q (q (w 0x242457484268047 0x27744ec8be30e02 0x943a187411432 0xa0c44b88b90276) (w 0x135c14680011366 0x344c684db11b2 0x24ac01180051336 0x1ef40dc845e804b)) (q (w 0x5b4012876314aa 0x135c26880051336 0x26344d980130046 0x4e004892b001a) (w 0x2b3c0db8b4d0369 0x63449581870012 0x24ac0e1828d0026 0x4e00a828d0026))) (q (q (w 0x24ac00080711acd 0xa3449581870542 0x133c26c813c802b 0x8e000800d131a) (w 0x256437182c51ac5 0xa6417d82e10fd2 0x1f2c3b78765053e 0x225c45c86ff091e)) (q (w 0x44d981850302 0x2b6c4d38023051a 0x544d38023051a 0x1bd44958013137a) (w 0xcaa009c92b0002 0x974550401588ae 0x35c43980470256 0x73a011ccd101b2)))))) (q (q (q (q (q (w 0x5f445c40258652 0xae448785c1004a 0x225c00989430002 0x9600089590d9a) (w 0x12d44be80151acd 0xbbc66a81070936 0xae44a988b900ea 0x136400989430002)) (q (w 0x26344de89c50d62 0x126c0374015801a 0x1e0038cd501a6 0xbbc4cd8345020d) (w 0x644be804f0ca6 0x243c06b80d30936 0x1ac426c80010572 0x1faa00cc00d131a))) (q (q (w 0x4bc5554007800e 0xc9c0d888d9175a 0x269c0d182ab05f6 0x24ac4be80af009a) (w 0x250c00082b90012 0x117435884d90026 0x3422015c00d131a 0x415c802b0936)) (q (w 0x1a015c0131286 0x250c00082b90032 0x2634439845d0026 0x2e5401588b9001a) (w 0x2714495801510e6 0xfb42404007937a 0x41c07c836307e2 0x126c4be80fd096a)))) (q (q (q (w 0x174039817d01ba 0x1f6445c815510e6 0x6bc24788d913b2 0x243c00380bd0172) (w 0x4c4a180010572 0x26344de89c509b2 0x9444b85c1001a 0x4e445c400792b2)) (q (w 0x4c4a18007121e 0x1e44b89590002 0x2f4158817f0045 0x5624d82bf1256) (w 0xac411e8c6d034d 0x6624d82bf162e 0x12e43e5815317dd 0x134c637848f02ca))) (q (q (w 0x1df400a88d90262 0x1b5400d89a7002e 0x225c15f813f0d52 0x24006898d1366) (w 0x1c30d80131286 0x42d983ad1256 0x23640058896802b 0x5426784db09b2)) (q (w 0x4c4a1800d131a 0x1f0200ac0070686 0x194c4d3899b0dea 0x25f449589c503be) (w 0x80a00dc001002a 0xb8445c8d5b096a 0x1ad4393816508aa 0x2e40d788d90036))))) (q (q (q (q (w 0x344c68897017a 0x5400380131286 0xac401480de8037 0x52c0698047002e) (w 0x5b406388731172 0xafc4be899b175a 0x5400d80050d6a 0x24ac00480131286)) (q (w 0x263426c80070002 0x31e43f6401b801a 0x269c4cd80f7003a 0x271436a81df0ca6) (w 0x24ac006898d0036 0x186c00080131286 0x5644b801512fa 0x4dc02580110f41))) (q (q (w 0xdec50c80ca8023 0x1fa411580a08037 0x1d2c421881d1592 0x35dc3d0879915be) (w 0x4437f801b1786 0x26cc1d6837b0b7e 0x26341a18c4b0012 0x544de825f001a)) (q (w 0x76495899b000e 0x6ec07d817b00a1 0x1e1c3a581b90047 0x5b44b087f513a6) (w 0x1e043a18022804b 0x3ca011c25f02da 0x1bec6c280c301f6 0x29544e9820f0bb2)))) (q (q (q (w 0x941be816d0046 0xe74077402384be 0x269c29780230312 0x266c00e897d0b42) (w 0x312c00480011366 0x97c006898d0686 0x24ac0038015137a 0x136c00588d8803b)) (q (w 0x250c006898d099e 0x2e00383430026 0x1f1c3ce84870219 0x2c014c9c90f4e) (w 0x269c4be8457112e 0x400e85970b5a 0xd0c00a8c4b137a 0xae006898d000e))) (q (q (w 0x16b44d380af12f9 0x2634015801d0b2e 0x544de8001001a 0x8c0c48036803b) (w 0x26cc05780051336 0x97c4c68c4b0012 0x1c1a1892b137a 0x67a002c00d002a)) (q (w 0x44be8897057e 0x1bb400e80131286 0x5400383430d0a 0x17cc0c7402b801a) (w 0xac44b8665002e 0x426c8005134e 0x263400989430012 0x544de825f001a))))))) (q (q (q (q (q (q (w 0x1600e80071256 0x20745648cb50fd1 0x1e6456f874b1086 0x2f0c37f8d770f42) (w 0x97c1bd801b0022 0x244d98d6708ae 0x1c49583431896 0x544de800d131a)) (q (w 0xa44d340118002 0xd0c625800b0022 0x263422b8005000e 0x225c00a89bd001a) (w 0x6bc03183da8023 0x641bb80270172 0x266c33580250046 0x26cc15f86530936))) (q (q (w 0x4c4a180090002 0x344c683431896 0x24ac00a89bd04be 0x444be801d000e) (w 0x3a00cc897134e 0xa9c0988c43088e 0xab446c80b9035e 0x17cc34d8805055e)) (q (w 0x126c005866b0cca 0x25f400c8897057e 0x7400289c50022 0x544de8c4b04be) (w 0x4c4a180070686 0x344c6892b0012 0x1e01c80058002 0x264be85811acd)))) (q (q (q (w 0x2832005c8970f9a 0x344c683431522 0x3e35480010cae 0x2600380090001) (w 0x37409d86d311b1 0x199434d85151286 0x194c4cd856b134e 0x2564004806d0936)) (q (w 0x263445c800f0dda 0x6ac0f88897001a 0x1c00585690c36 0x22e2005c001000a) (w 0x25f43f7800f8296 0x2c22e845710e6 0x1444b800d131a 0x1fbc44b400b8002))) (q (q (w 0x2dc05c803a8023 0x6ac0f8889701a6 0x2a32009c001000a 0x1aa400f80b1088e) (w 0x344c686d509b2 0x6ac0f8828103b6 0x26f42da889700ce 0x2b2a00ac001000a)) (q (w 0x6744a189a7014a 0x4c00a87eb0332 0x2340bf801112fa 0x256444b800500ce) (w 0x1b5426c89bd0dc6 0x344c680010016 0x340df898c8023 0x269c69685128027))))) (q (q (q (q (w 0x2a413a897d1ab6 0x14000800d131a 0x356c24d8cac802b 0x6bc05e88d902ca) (w 0x4c4a180150172 0x1b544ac84d90022 0x344c686a90dc6 0x140d581f1112e)) (q (w 0x4600589bd0002 0x1f6c55a83b50a1d 0x13643db8a1913b2 0xee45118ab48027) (w 0x136400984890762 0x11c24383be8027 0x100416c810b03a6 0x256413f802106e2))) (q (q (w 0x22e448785130d6a 0x27643ec87c70f3a 0x1c040bf8030802b 0x1d1c1f3808d0102) (w 0x111c22483bb1ab6 0x12dc2da89b3002a 0x136400380130972 0x7c4008813f12fa)) (q (w 0x26f400080050356 0x344c688970016 0x12dc4d988b30f8e 0x25f400380130972) (w 0x6ac0f88011027e 0x2c4de8001000a 0x123c006898d112e 0x4e006898d09b2)))) (q (q (q (w 0x266c4d3856f0065 0x271432981df002b 0x4409f897d0026 0x6ac0f888971366) (w 0x2c4de8001000a 0x77c00a897c8023 0x225c4d981490ca6 0x400281ab03e2)) (q (w 0x2362009c00b137a 0x4ec4ac8d5b02ca 0x263445c814d0296 0x2143f44015801a) (w 0x5c3ac8727021e 0x144c09d844f11b2 0x250c39487d91172 0x1f2c4ec84b70972))) (q (q (w 0x21cc2478c6f037e 0x5443548959001e 0x271426c80150f9a 0x2c4de80110026) (w 0x4006898d1366 0x1fba005c897000a 0x81c04f400f8256 0x3c00489bc8023)) (q (w 0x260008005112e 0x2634002819b0a09 0x2b2c4a14013801a 0x5d43b787750a2e) (w 0x27244cd87cb02ee 0x136400989a70ade 0x225c007897d121e 0x26cc00280330002)))))) (q (q (q (w 0x2634005813111b2 0x269a009c17f001a 0x194c0ef899b0ade 0xa040ed8013138a) (w 0x4cc4398067011a 0x3c4be89b30066 0x1444b81ab03e2 0x24006898d0002)) (q (w 0x234439400f8016 0x100446c810b025e 0x2564371827f0022 0x26344878009001e) (w 0x6ac0f88897001a 0x2c0958001000a 0x15a400340019172 0x30002))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h10 h11 h26 h28 h33 h42 h43 h44 h58 h59 h62 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u26 (R u10 Z469 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z475 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z478 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z479 10) 26) 42)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3792,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u37 Z1910 37),Z2826⟩,⟨⟨Z300,(R Z3924 u12 12),Z300,Z300⟩,Z1227,Z2058,(R u122 Z3203 122)⟩,⟨⟨(R Z719 u74 74),Z4007,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1557,Z2435,Z3327⟩,⟨⟨Z941,Z4133,Z941,Z941⟩,Z1750,Z2659,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u37 Z1960 37),Z2880⟩,⟨⟨Z375,(R Z3943 u14 14),Z375,Z375⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R (R Z2273 u106 106) u107 107),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1582,Z2481,Z3443⟩,⟨⟨Z980,Z4149,Z980,Z980⟩,Z1797,Z2681,Z3660⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3871,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z1998 101),Z2908⟩,⟨⟨Z550,Z3963,Z550,Z550⟩,Z1437,Z2365,Z3291⟩,⟨⟨Z807,Z4062,Z807,Z807⟩,Z1603,(R Z2565 u58 58),Z3508⟩,⟨⟨Z1021,(R Z4165 u62 62),Z1021,Z1021⟩,(R Z1842 u44 44),Z2697,Z3716⟩⟩,⟨⟨⟨Z181,Z3902,Z181,Z181⟩,Z1201,Z2034,(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u14 14),Z3985,(R (R (R Z640 u5 5) u9 9) u14 14),(R (R (R Z640 u5 5) u9 9) u14 14)⟩,Z1500,(R u43 Z2395 43),Z3307⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4088,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1643,(R Z2643 u113 113),Z3568⟩,⟨(R u21 Z1052 21),(R u37 Z1873 37),Z2791,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u37 Z1914 37),Z2837⟩,⟨⟨(R Z326 u5 5),(R Z3931 u12 12),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1231,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3214⟩,⟨⟨Z724,Z4011,Z724,Z724⟩,Z1561,Z2444,Z3337⟩,⟨⟨Z946,Z4137,Z946,Z946⟩,(R Z1759 u106 106),Z2663,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u37 Z1970 37),Z2885⟩,⟨⟨Z400,(R Z3949 u14 14),Z400,Z400⟩,Z1384,(R u37 Z2285 37),Z3264⟩,⟨⟨Z776,Z4031,Z776,Z776⟩,Z1586,Z2485,Z3467⟩,⟨⟨Z988,Z4153,Z988,Z988⟩,(R Z1815 u107 107),Z2685,Z3666⟩⟩,⟨⟨⟨Z148,Z3881,Z148,Z148⟩,Z1182,Z2016,(R u57 Z2923 57)⟩,⟨⟨Z597,Z3969,Z597,Z597⟩,(R Z1442 u90 90),Z2375,Z3295⟩,⟨⟨Z813,Z4067,Z813,Z813⟩,Z1614,Z2594,Z3514⟩,⟨Z1030,Z1849,(R u37 (R u21 Z2710 21) 37),Z3722⟩⟩,⟨⟨⟨Z185,Z3910,Z185,Z185⟩,Z1214,Z2044,Z3095⟩,⟨⟨Z648,Z3990,Z648,Z648⟩,Z1529,Z2406,Z3312⟩,⟨⟨Z883,Z4098,Z883,Z883⟩,Z1654,Z2647,Z3574⟩,⟨(R u85 Z1060 85),(R u101 Z1889 101),Z2795,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z2841⟩,⟨⟨Z343,(R Z3935 u12 12),Z343,Z343⟩,(R u57 Z1248 57),(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),(R Z3232 u59 59)⟩,⟨⟨(R Z750 u11 11),Z4015,(R Z750 u11 11),(R Z750 u11 11)⟩,Z1566,(R Z2458 u44 44),Z3351⟩,⟨⟨Z959,Z4141,Z959,Z959⟩,Z1765,Z2667,Z3644⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3862,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u21 Z1145 21),Z1983,Z2893⟩,⟨⟨Z405,(R Z3955 u14 14),Z405,Z405⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z2317 101),Z3272⟩,⟨⟨Z787,Z4052,Z787,Z787⟩,Z1591,(R Z2511 u33 33),Z3475⟩,⟨⟨Z995,Z4157,Z995,Z995⟩,Z1821,Z2689,Z3684⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z3885,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1190,Z2022,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z601,Z3975,Z601,Z601⟩,(R u21 Z1452 21),(R u43 Z2383 43),Z3299⟩,⟨⟨Z818,Z4073,Z818,Z818⟩,(R Z1628 u28 28),(R Z2615 u59 59),Z3521⟩,⟨Z1036,Z1863,(R u101 (R u85 Z2736 85) 101),Z3749⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),Z3915,(R (R (R Z272 u2 2) u5 5) u14 14),(R (R (R Z272 u2 2) u5 5) u14 14)⟩,Z1218,Z2049,(R u57 Z3124 57)⟩,⟨⟨Z656,Z3999,Z656,Z656⟩,Z1541,Z2417,Z3316⟩,⟨⟨(R Z906 u2 2),Z4106,(R Z906 u2 2),(R Z906 u2 2)⟩,Z1658,Z2651,Z3589⟩,⟨(R u85 Z1066 85),(R u101 Z1895 101),Z2804,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R u101 Z1941 101),Z2856⟩,⟨⟨Z353,(R Z3939 u12 12),Z353,Z353⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2268,(R Z3237 u59 59)⟩,⟨⟨Z763,Z4021,Z763,Z763⟩,Z1572,Z2469,Z3372⟩,⟨⟨Z970,Z4145,Z970,Z970⟩,Z1775,Z2677,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3867,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R u101 Z1988 101),Z2903⟩,⟨⟨Z541,(R (R Z3959 u14 14) u62 62),Z541,Z541⟩,Z1427,(R u42 Z2340 42),Z3282⟩,⟨⟨(R (R Z800 u12 12) u14 14),Z4058,(R (R Z800 u12 12) u14 14),(R (R Z800 u12 12) u14 14)⟩,Z1597,Z2557,Z3500⟩,⟨⟨(R Z1014 u28 28),Z4161,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1830,Z2693,Z3708⟩⟩,⟨⟨⟨Z175,(R Z3896 u14 14),Z175,Z175⟩,Z1195,Z2029,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z615 u74 74),(R Z3979 u62 62),(R Z615 u74 74),(R Z615 u74 74)⟩,(R u85 Z1475 85),(R u43 Z2388 43),Z3303⟩,⟨⟨Z822,(R Z4077 u62 62),Z822,Z822⟩,Z1634,Z2630,Z3540⟩,⟨Z1040,Z1867,Z2766,Z3758⟩⟩,⟨⟨⟨Z290,(R Z3919 u12 12),Z290,Z290⟩,Z1222,Z2054,Z3198⟩,⟨⟨(R Z670 u69 69),Z4003,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1551 u90 90),(R Z2430 u107 107),Z3321⟩,⟨⟨(R Z930 u90 90),Z4110,(R Z930 u90 90),(R Z930 u90 90)⟩,(R u42 Z1723 42),Z2655,Z3606⟩,⟨Z1076,Z1905,Z2814,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),Z3800,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33)⟩,(R u21 Z1082 21),(R u37 Z1911 37),Z2829⟩,⟨⟨Z305,(R Z3925 u12 12),Z305,Z305⟩,Z1228,Z2059,(R Z3208 u125 125)⟩,⟨⟨(R Z720 u74 74),Z4008,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1558,Z2437,Z3328⟩,⟨⟨Z943,Z4134,Z943,Z943⟩,Z1751,Z2660,Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2881⟩,⟨⟨Z376,(R Z3945 u14 14),Z376,Z376⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z772,Z4028,Z772,Z772⟩,Z1583,Z2482,Z3446⟩,⟨⟨Z982,Z4150,Z982,Z982⟩,Z1801,Z2682,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3872,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u101 Z2000 101),Z2909⟩,⟨⟨Z555,Z3965,Z555,Z555⟩,Z1438,Z2369,Z3292⟩,⟨⟨Z808,(R Z4063 u62 62),Z808,Z808⟩,Z1606,(R Z2566 u58 58),Z3509⟩,⟨⟨Z1022,Z4166,Z1022,Z1022⟩,(R Z1843 u44 44),Z2698,Z3718⟩⟩,⟨⟨⟨Z182,Z3903,Z182,Z182⟩,Z1202,Z2035,(R (R (R Z3078 u28 28) u44 44) u58 58)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u14 14),Z3986,(R (R (R Z643 u5 5) u9 9) u14 14),(R (R (R Z643 u5 5) u9 9) u14 14)⟩,(R u26 Z1501 26),(R u43 Z2399 43),Z3308⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4090,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1647,(R (R Z2644 u113 113) u123 123),Z3569⟩,⟨(R u21 Z1053 21),(R u37 Z1875 37),Z2792,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u101 Z1932 101),Z2838⟩,⟨⟨Z331,(R Z3932 u12 12),Z331,Z331⟩,Z1232,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3221⟩,⟨⟨(R Z747 u11 11),Z4012,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1562,Z2449,Z3339⟩,⟨⟨Z954,Z4138,Z954,Z954⟩,(R Z1760 u106 106),Z2664,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R u37 Z1971 37),Z2886⟩,⟨⟨Z401,(R Z3952 u14 14),Z401,Z401⟩,(R Z1388 u89 89),(R u37 Z2290 37),Z3269⟩,⟨⟨Z777,(R Z4032 u62 62),Z777,Z777⟩,Z1587,Z2486,Z3469⟩,⟨⟨Z989,Z4154,Z989,Z989⟩,(R Z1817 u107 107),Z2686,Z3668⟩⟩,⟨⟨⟨Z151,Z3882,Z151,Z151⟩,Z1187,Z2017,(R u57 Z2925 57)⟩,⟨⟨Z598,Z3972,Z598,Z598⟩,(R Z1444 u90 90),(R Z2376 u106 106),Z3296⟩,⟨⟨Z814,Z4070,Z814,Z814⟩,Z1620,Z2604,Z3515⟩,⟨Z1033,Z1852,(R u37 (R u21 Z2716 21) 37),Z3724⟩⟩,⟨⟨⟨Z186,Z3911,Z186,Z186⟩,Z1215,Z2045,(R Z3103 u123 123)⟩,⟨⟨Z650,Z3992,Z650,Z650⟩,Z1530,Z2411,Z3313⟩,⟨⟨(R u26 Z894 26),(R Z4100 u62 62),(R u26 Z894 26),(R u26 Z894 26)⟩,Z1655,Z2648,Z3577⟩,⟨(R u85 Z1061 85),(R u101 Z1890 101),Z2796,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u101 Z1937 101),Z2849⟩,⟨⟨Z344,(R Z3936 u12 12),Z344,Z344⟩,(R u26 (R u10 Z1294 10) 26),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),(R Z3233 u59 59)⟩,⟨⟨Z757,Z4016,Z757,Z757⟩,Z1569,(R Z2460 u44 44),Z3352⟩,⟨⟨Z962,Z4142,Z962,Z962⟩,(R u43 Z1770 43),Z2670,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1154,(R u101 Z1985 101),Z2897⟩,⟨⟨(R u65 Z443 65),(R Z3956 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3273⟩,⟨⟨Z797,Z4053,Z797,Z797⟩,Z1592,Z2541,Z3488⟩,⟨⟨(R Z1010 u28 28),(R Z4158 u62 62),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1822,Z2690,Z3689⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3886,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1191,Z2023,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z612 u74 74),Z3976,(R Z612 u74 74),(R Z612 u74 74)⟩,(R u21 Z1456 21),Z2385,Z3300⟩,⟨⟨Z819,Z4074,Z819,Z819⟩,(R Z1629 u28 28),(R Z2616 u59 59),Z3522⟩,⟨Z1037,Z1864,(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩,⟨⟨⟨Z284,(R Z3916 u62 62),Z284,Z284⟩,Z1219,Z2050,(R Z3129 u62 62)⟩,⟨⟨Z660,Z4000,Z660,Z660⟩,Z1542,Z2418,Z3317⟩,⟨⟨Z921,Z4107,Z921,Z921⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3598⟩,⟨(R u85 Z1068 85),(R u101 Z1896 101),Z2806,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),Z1957,Z2859⟩,⟨⟨Z358,(R Z3940 u14 14),Z358,Z358⟩,Z1341,Z2269,Z3246⟩,⟨⟨Z764,Z4022,Z764,Z764⟩,Z1574,Z2473,Z3384⟩,⟨⟨Z971,(R Z4146 u62 62),Z971,Z971⟩,(R u43 Z1782 43),Z2678,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1995 101),Z2905⟩,⟨⟨Z543,(R Z3960 u14 14),Z543,Z543⟩,Z1428,(R (R Z2353 u14 14) u62 62),Z3283⟩,⟨⟨Z804,Z4059,Z804,Z804⟩,Z1598,Z2560,Z3501⟩,⟨⟨(R Z1015 u28 28),Z4162,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1837,Z2694,Z3712⟩⟩,⟨⟨⟨Z176,Z3897,Z176,Z176⟩,Z1197,Z2030,(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z616,Z3980,Z616,Z616⟩,(R u85 Z1481 85),(R u43 Z2389 43),Z3304⟩,⟨⟨Z830,Z4078,Z830,Z830⟩,Z1637,Z2639,Z3545⟩,⟨Z1041,Z1868,(R Z2777 u62 62),Z3759⟩⟩,⟨⟨⟨Z291,(R Z3920 u12 12),Z291,Z291⟩,Z1223,Z2055,Z3200⟩,⟨⟨Z705,Z4004,Z705,Z705⟩,Z1553,(R Z2431 u107 107),Z3322⟩,⟨⟨(R Z931 u90 90),Z4111,(R Z931 u90 90),(R Z931 u90 90)⟩,(R u42 Z1726 42),Z2656,Z3612⟩,⟨(R u21 Z1077 21),(R u37 Z1906 37),Z2815,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u37 Z1912 37),Z2830⟩,⟨⟨Z308,(R Z3927 u12 12),Z308,Z308⟩,Z1229,Z2060,Z3211⟩,⟨⟨(R Z722 u74 74),Z4009,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1559,Z2438,Z3331⟩,⟨⟨Z944,Z4135,Z944,Z944⟩,Z1754,Z2661,Z3618⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3841,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1131 21),(R u37 Z1962 37),Z2882⟩,⟨⟨Z377,(R Z3946 u14 14),Z377,Z377⟩,(R (R Z1367 u11 11) u59 59),(R u37 Z2278 37),(R Z3261 u125 125)⟩,⟨⟨Z773,Z4029,Z773,Z773⟩,Z1584,Z2483,Z3449⟩,⟨⟨Z983,Z4151,Z983,Z983⟩,Z1810,Z2683,Z3663⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,(R u85 Z1170 85),Z2009,Z2910⟩,⟨⟨(R Z564 u107 107),Z3966,(R Z564 u107 107),(R Z564 u107 107)⟩,Z1439,Z2370,Z3293⟩,⟨⟨Z809,Z4064,Z809,Z809⟩,Z1609,(R Z2567 u58 58),Z3510⟩,⟨⟨Z1023,(R Z4167 u62 62),Z1023,Z1023⟩,(R Z1844 u44 44),Z2699,Z3719⟩⟩,⟨⟨⟨Z183,Z3905,Z183,Z183⟩,Z1206,Z2042,(R u122 Z3090 122)⟩,⟨⟨Z645,Z3987,Z645,Z645⟩,(R u26 Z1511 26),(R u43 Z2400 43),Z3309⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4094,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1650,(R Z2645 u123 123),Z3570⟩,⟨(R u21 Z1057 21),(R u37 Z1879 37),Z2793,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u101 Z1933 101),Z2839⟩,⟨⟨Z334,(R Z3933 u12 12),Z334,Z334⟩,(R u57 (R u26 Z1239 26) 57),(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3227⟩,⟨⟨Z748,(R Z4013 u62 62),Z748,Z748⟩,Z1563,(R Z2456 u44 44),Z3341⟩,⟨⟨Z956,(R Z4139 u62 62),Z956,Z956⟩,(R Z1762 u106 106),Z2665,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1143 21),(R u37 Z1972 37),Z2888⟩,⟨⟨Z403,(R Z3953 u14 14),Z403,Z403⟩,(R (R Z1389 u89 89) u123 123),(R Z2299 u41 41),Z3270⟩,⟨⟨Z785,Z4033,Z785,Z785⟩,Z1588,Z2487,Z3470⟩,⟨⟨Z990,Z4155,Z990,Z990⟩,Z1818,Z2687,Z3670⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,Z1188,Z2019,(R u57 Z2927 57)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,Z1447,(R Z2380 u106 106),Z3297⟩,⟨⟨Z815,Z4071,Z815,Z815⟩,Z1621,Z2610,Z3517⟩,⟨Z1034,Z1855,(R u37 (R u21 Z2719 21) 37),Z3735⟩⟩,⟨⟨⟨Z187,Z3913,Z187,Z187⟩,Z1216,Z2046,(R u57 Z3117 57)⟩,⟨⟨Z651,Z3993,Z651,Z651⟩,Z1536,Z2412,Z3314⟩,⟨⟨(R u26 Z898 26),Z4102,(R u26 Z898 26),(R u26 Z898 26)⟩,Z1656,Z2649,Z3578⟩,⟨(R u85 Z1062 85),(R u101 Z1891 101),Z2802,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u101 Z1938 101),Z2850⟩,⟨⟨Z346,(R Z3937 u12 12),Z346,Z346⟩,(R u26 (R u10 Z1296 10) 26),Z2266,(R Z3234 u59 59)⟩,⟨⟨Z761,Z4018,Z761,Z761⟩,Z1570,(R Z2461 u44 44),Z3353⟩,⟨⟨Z967,Z4143,Z967,Z967⟩,(R u43 Z1773 43),Z2674,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1986 101),Z2898⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z3957 u14 14),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,Z1425,Z2329,Z3274⟩,⟨⟨(R (R Z798 u12 12) u14 14),Z4056,(R (R Z798 u12 12) u14 14),(R (R Z798 u12 12) u14 14)⟩,Z1595,Z2547,Z3491⟩,⟨⟨(R Z1011 u28 28),(R Z4159 u62 62),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1824,Z2691,Z3690⟩⟩,⟨⟨⟨Z172,Z3892,Z172,Z172⟩,Z1193,Z2025,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z613 u74 74),Z3977,(R Z613 u74 74),(R Z613 u74 74)⟩,(R u21 Z1462 21),Z2386,Z3301⟩,⟨⟨Z820,Z4075,Z820,Z820⟩,(R Z1631 u28 28),(R Z2618 u59 59),Z3524⟩,⟨Z1038,Z1865,Z2753,Z3756⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,Z1220,Z2051,(R u122 Z3196 122)⟩,⟨⟨(R Z666 u69 69),Z4001,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1546,Z2424,Z3318⟩,⟨⟨Z922,Z4108,Z922,Z922⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3601⟩,⟨(R u85 Z1073 85),(R u101 Z1901 101),Z2811,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z1958,Z2862⟩,⟨⟨Z359,(R Z3941 u14 14),Z359,Z359⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2270 u106 106) u107 107),Z3247⟩,⟨⟨Z765,Z4025,Z765,Z765⟩,Z1579,Z2475,Z3385⟩,⟨⟨Z972,Z4147,Z972,Z972⟩,(R u43 Z1785 43),Z2679,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3869,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u101 Z1996 101),Z2906⟩,⟨⟨Z544,Z3961,Z544,Z544⟩,Z1429,Z2358,Z3284⟩,⟨⟨Z805,Z4060,Z805,Z805⟩,Z1599,(R Z2562 u58 58),Z3505⟩,⟨⟨Z1016,(R Z4163 u62 62),Z1016,Z1016⟩,(R Z1839 u44 44),Z2695,Z3713⟩⟩,⟨⟨⟨Z178,Z3898,Z178,Z178⟩,Z1199,Z2031,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z617 u74 74),Z3981,(R Z617 u74 74),(R Z617 u74 74)⟩,(R u85 Z1487 85),Z2392,Z3305⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4080,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1640,(R (R Z2641 u113 113) u123 123),Z3563⟩,⟨(R u21 Z1044 21),Z1869,(R Z2778 u62 62),Z3760⟩⟩,⟨⟨⟨Z293,(R Z3921 u12 12),Z293,Z293⟩,Z1225,Z2056,(R u122 Z3201 122)⟩,⟨⟨Z706,Z4005,Z706,Z706⟩,Z1554,(R Z2433 u107 107),Z3323⟩,⟨⟨(R Z934 u90 90),(R Z4112 u62 62),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u42 Z1729 42),Z2657,Z3613⟩,⟨(R u21 Z1078 21),(R u37 Z1907 37),Z2823,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1084 21),(R u37 Z1913 37),Z2832⟩,⟨⟨(R Z322 u5 5),(R Z3928 u12 12),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1230,(R u42 (R u10 Z2135 10) 42),Z3213⟩,⟨⟨(R Z723 u74 74),Z4010,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1560,Z2439,Z3333⟩,⟨⟨Z945,Z4136,Z945,Z945⟩,Z1757,Z2662,Z3619⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u21 Z1133 21),(R u37 Z1969 37),Z2884⟩,⟨⟨Z386,(R Z3948 u14 14),Z386,Z386⟩,Z1372,(R u37 Z2284 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1585,Z2484,Z3460⟩,⟨⟨Z985,(R Z4152 u62 62),Z985,Z985⟩,(R Z1813 u107 107),Z2684,Z3665⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,(R u85 Z1171 85),Z2011,Z2911⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,Z1440,Z2371,Z3294⟩,⟨⟨Z810,Z4066,Z810,Z810⟩,Z1610,(R Z2590 u113 113),Z3512⟩,⟨Z1025,Z1846,Z2700,Z3721⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,Z1213,Z2043,(R u122 Z3091 122)⟩,⟨⟨Z647,Z3988,Z647,Z647⟩,(R (R Z1524 u14 14) u62 62),(R u43 Z2401 43),Z3310⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4096,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1653,(R (R Z2646 u113 113) u123 123),Z3572⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2794,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R u101 Z1934 101),Z2840⟩,⟨⟨Z335,(R Z3934 u12 12),Z335,Z335⟩,(R u57 (R u26 Z1242 26) 57),(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3231⟩,⟨⟨(R Z749 u11 11),(R Z4014 u62 62),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1565,(R Z2457 u44 44),Z3345⟩,⟨⟨Z957,Z4140,Z957,Z957⟩,(R Z1763 u106 106),Z2666,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u37 Z1973 37),Z2889⟩,⟨⟨Z404,(R Z3954 u14 14),Z404,Z404⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2304 101),Z3271⟩,⟨⟨Z786,Z4050,Z786,Z786⟩,Z1589,(R u57 Z2490 57),Z3471⟩,⟨⟨Z992,Z4156,Z992,Z992⟩,Z1819,Z2688,Z3680⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z3884,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1189,Z2020,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z600,Z3974,Z600,Z600⟩,(R u21 Z1449 21),Z2382,Z3298⟩,⟨⟨Z816,Z4072,Z816,Z816⟩,(R Z1627 u28 28),Z2613,Z3519⟩,⟨Z1035,Z1861,(R u37 (R u21 Z2720 21) 37),Z3742⟩⟩,⟨⟨⟨Z190,Z3914,Z190,Z190⟩,Z1217,Z2048,(R u57 Z3118 57)⟩,⟨⟨Z654,Z3994,Z654,Z654⟩,Z1540,Z2416,Z3315⟩,⟨⟨(R u26 Z901 26),Z4105,(R u26 Z901 26),(R u26 Z901 26)⟩,Z1657,Z2650,Z3579⟩,⟨(R u85 Z1064 85),(R u101 Z1892 101),Z2803,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R u101 Z1939 101),Z2855⟩,⟨⟨(R Z349 u69 69),(R (R Z3938 u12 12) u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u26 (R u10 Z1305 10) 26),Z2267,(R Z3236 u59 59)⟩,⟨⟨Z762,Z4019,Z762,Z762⟩,Z1571,Z2467,Z3359⟩,⟨⟨Z969,Z4144,Z969,Z969⟩,(R u43 Z1774 43),Z2675,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2901⟩,⟨⟨Z539,(R Z3958 u14 14),Z539,Z539⟩,Z1426,(R u42 Z2330 42),Z3281⟩,⟨⟨(R (R Z799 u12 12) u14 14),Z4057,(R (R Z799 u12 12) u14 14),(R (R Z799 u12 12) u14 14)⟩,Z1596,Z2551,Z3495⟩,⟨⟨(R Z1013 u28 28),Z4160,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1825,Z2692,Z3707⟩⟩,⟨⟨⟨Z174,(R Z3895 u12 12),Z174,Z174⟩,Z1194,Z2028,Z3052⟩,⟨⟨(R Z614 u74 74),Z3978,(R Z614 u74 74),(R Z614 u74 74)⟩,Z1470,(R u43 Z2387 43),Z3302⟩,⟨⟨Z821,Z4076,Z821,Z821⟩,(R Z1632 u28 28),(R Z2619 u59 59),Z3525⟩,⟨Z1039,Z1866,Z2765,Z3757⟩⟩,⟨⟨⟨Z288,(R (R Z3918 u12 12) u14 14),Z288,Z288⟩,Z1221,Z2052,(R u122 Z3197 122)⟩,⟨⟨(R Z669 u69 69),Z4002,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1548 u90 90),Z2428,Z3319⟩,⟨⟨Z925,Z4109,Z925,Z925⟩,Z1712,Z2654,Z3602⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),Z2813,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u37 Z1959 37),Z2863⟩,⟨⟨Z363,(R Z3942 u14 14),Z363,Z363⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R Z2272 u106 106) u107 107),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z769,Z4026,Z769,Z769⟩,Z1580,Z2478,Z3399⟩,⟨⟨Z979,Z4148,Z979,Z979⟩,(R Z1788 u33 33),Z2680,Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3870,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z1997 101),Z2907⟩,⟨⟨Z546,Z3962,Z546,Z546⟩,Z1430,Z2359,(R Z3288 u62 62)⟩,⟨⟨Z806,Z4061,Z806,Z806⟩,Z1600,(R Z2563 u58 58),Z3506⟩,⟨⟨Z1020,Z4164,Z1020,Z1020⟩,(R Z1840 u44 44),Z2696,Z3715⟩⟩,⟨⟨⟨Z180,Z3899,Z180,Z180⟩,Z1200,Z2033,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u14 14),Z3982,(R (R (R Z639 u5 5) u9 9) u14 14),(R (R (R Z639 u5 5) u9 9) u14 14)⟩,(R (R Z1496 u89 89) u125 125),(R u43 Z2394 43),Z3306⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4086,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1641,(R (R Z2642 u113 113) u123 123),Z3564⟩,⟨(R u21 Z1049 21),Z1870,Z2790,Z3761⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3922 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1226,Z2057,(R u122 Z3202 122)⟩,⟨⟨(R Z718 u74 74),Z4006,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1556,(R Z2434 u107 107),Z3325⟩,⟨⟨Z936,Z4113,Z936,Z936⟩,(R (R Z1735 u2 2) u33 33),Z2658,Z3614⟩,⟨(R u21 Z1080 21),(R u37 Z1908 37),Z2824,Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
