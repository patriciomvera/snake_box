import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1562863 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (lf 53328528793617) (lf 1468220762757849094) (lf 122610245099679)) (node (node (lf 110511187435657) (lf 3375445) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 14966989007) (lf 68727060930605)) (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 132503030800529) (lf 12544308438262509764628) (lf 811091)) (node (node (lf 119307280507017) (lf 138552693194836) (lf 119307280507017) (lf 119307280507017)) (lf 1548349) (lf 16846151899) (lf 115457101795695841518534718))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (lf 1008894837821505688) (lf 12101424440460528091144) (lf 1585320401457348640)) (node (node (lf 9961593105863934074886) (lf 3244381) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 62127843418185) (lf 1135039063399170220)) (node (node (lf 99516339626117) (lf 116557896908816) (lf 99516339626117) (lf 99516339626117)) (lf 33538661834773) (lf 12618104422856248672326) (lf 974935)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 68725987057693) (lf 17249067249))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (lf 125905424130181) (lf 181425459019852) (lf 9445746396616225063072)) (node (node (lf 114908697059469) (lf 3391845) (lf 114908697059469) (lf 114908697059469)) (lf 15906218125) (lf 123709085556881) (lf 1974385)) (node (node (lf 5838659603) (lf 131951999451166) (lf 5838659603) (lf 5838659603)) (lf 846777897163571348) (lf 999917328870719638) (lf 17114816731)) (node (lf 85837127663781805736230924) (lf 139650796044462) (lf 139103322218653) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (lf 11745419399) (lf 15906480325) (lf 16040648871)) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (lf 16040452239) (lf 6107619411) (lf 141303419347121)) (node (node (lf 963857191810515078) (lf 1736788) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716906541208) (lf 14564368537) (lf 141304224653533)) (node (lf 105014166282395) (lf 112713432342661) (lf 69825498701903) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 118210990497927) (lf 140202699579551)) (node (node (lf 7379382255801213173892) (lf 3490133) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716705222821) (lf 16040714439) (lf 13429788193594314162220)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (lf 1080961228892078224) (lf 121510330785941) (lf 2056403)) (node (node (lf 119309428072601) (lf 139652339056726) (lf 119309428072601) (lf 119309428072601)) (lf 33538661785629) (lf 9224371956933029675162) (lf 141304358887647))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (lf 55528357437477) (lf 114912455614661) (lf 141302345490653)) (node (node (lf 96217938927759) (lf 3375457) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 53331750363153) (lf 69826572574767)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363716799950764785684) (lf 12618104422856248573974) (lf 17181638840)) (node (lf 102814874558611) (lf 1564735) (lf 105181121517887267174711324) (lf 141304224686305))) (node (node (node (lf 11208417415) (lf 3178813) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 14631420108) (lf 57731139018789)) (node (node (lf 7674566190327676371080) (lf 3539301) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228259887) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 84023517438318590189256710) (lf 116559507521576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228276247) (lf 119311441764505) (lf 2072701)) (node (lf 8117288054694580748428) (lf 46734412161093) (lf 139103053652125) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 8707854109071898083468) (lf 15973531814)) (node (node (lf 15944596496403) (lf 3539313) (lf 15944596496403) (lf 15944596496403)) (lf 62125695688745) (lf 14295916691) (lf 1153054011731607728)) (node (node (lf 18143619768329) (lf 1966192) (lf 18143619768329) (lf 18143619768329)) (lf 8254890043) (lf 8265118743802991411352) (lf 1153060609606910140)) (node (lf 122606218076303) (lf 125908377247941) (lf 69825364451359) (lf 3424537)))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (lf 88521357631633) (lf 14430036103) (lf 9371954918370892693662)) (node (node (lf 9887797121271134789636) (lf 3424599) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 828755251310133384) (lf 16040714383) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 990910679573217476) (lf 8389566565)) (node (node (lf 7969822186296669536392) (lf 131956697071716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658617006051033448476) (lf 53332555816989) (lf 1153061709118554334))) (node (node (node (lf 1006706695) (lf 3375413) (lf 1006706695) (lf 1006706695)) (lf 55528894341157) (lf 119311039013061) (lf 141302345474265)) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 123709085573321) (lf 17114734831)) (node (node (lf 1677910035) (lf 138548935098396) (lf 1677910035) (lf 1677910035)) (lf 101716973740197) (lf 119311441649815) (lf 8523849851)) (node (lf 981886983952621714) (lf 4228243487) (lf 139103053766869) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 3211583) (lf 22541666164743) (lf 22541666164743)) (lf 1026919682631049348) (lf 7315529805) (lf 107598678058756990325784612)) (node (node (lf 7674638256168252833928) (lf 3309933) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 8855378520966094717072) (lf 111225344864161882050265136)) (node (node (lf 118208171548823) (lf 131952670539816) (lf 118208171548823) (lf 118208171548823)) (lf 1396180759832051734) (lf 14564384969) (lf 14020088513050675216444)) (node (lf 8117414157133615890572) (lf 55530236715013) (lf 9298167940976408625308) (lf 3244301))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 110511187370119) (lf 110511187370119)) (lf 26940786647049) (lf 5436465167) (lf 57731139051561)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 981902380739747986) (lf 958547)) (node (node (lf 1261021641035644936) (lf 123158724870216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107355) (lf 6376087579) (lf 2089087)) (node (lf 8191210140627843104910) (lf 1026937276964864197) (lf 105785658228184424664121374) (lf 3162395)))) (node (node (node (node (lf 4630814725) (lf 3424553) (lf 4630814725) (lf 4630814725)) (lf 123705863954577) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 112710479126669) (lf 3359067) (lf 112710479126669) (lf 112710479126669)) (lf 483375) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 117108525703317) (lf 86871082516496) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 990910679573102740) (lf 7852564533)) (node (lf 17044376608787) (lf 139100906021021) (lf 68725987057749) (lf 1148555359906676926))) (node (node (node (lf 2617368583) (lf 3506485) (lf 2617368583) (lf 2617368583)) (lf 99517413531813) (lf 972888033719779464) (lf 141302345441441)) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 132505178595473) (lf 17114718415)) (node (node (lf 47830836387863) (lf 116558836432926) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 999917878962176198) (lf 8523833403)) (node (lf 33537319477269) (lf 11732696719070832476190) (lf 139103322218709) (lf 3260675))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 22541666164741) (lf 22541666164741)) (lf 1324083581899038726) (lf 14832771277) (lf 15839568036)) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1728595) (lf 141303419363565)) (node (node (lf 711652314142883974) (lf 109963242962996) (lf 711652314142883974) (lf 711652314142883974)) (lf 101716973658265) (lf 15101272277) (lf 141304224768237)) (node (lf 52231030431767) (lf 11953940561512800755716) (lf 53332690034719) (lf 3358995))) (node (node (node (lf 92919001325701) (lf 3293515) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929608) (lf 7449862223) (lf 68727060930661)) (node (node (lf 29138736029701) (lf 3375485) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849681) (lf 12544308438262509879364) (lf 974899)) (node (node (lf 119307280507029) (lf 117661971955796) (lf 119307280507029) (lf 119307280507029)) (lf 16845889723) (lf 14832853203) (lf 14093884496544902529086)) (node (lf 18144022470681) (lf 1630279) (lf 140202833862871) (lf 3490077))))) (node (node (node (node (node (lf 141838207991812) (lf 3244321) (lf 141838207991812) (lf 141838207991812)) (lf 18143888220177) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 110512261177481) (lf 3391829) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222823) (lf 16040730831) (lf 68726792429645)) (node (node (lf 46732801122309) (lf 3506557) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026328744) (lf 121510599237843) (lf 811059)) (node (node (lf 119309428007063) (lf 139652204838996) (lf 119309428007063) (lf 119309428007063)) (lf 33539064504349) (lf 14967070875) (lf 141304358985967))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (lf 1008894837687255184) (lf 12101532526851584983048) (lf 12986944728738600452128)) (node (node (lf 9961593105864873598982) (lf 3277149) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12483674284) (lf 62128917192781) (lf 1135037413527748780)) (node (node (lf 117108525670533) (lf 1245208) (lf 117108525670533) (lf 117108525670533)) (lf 33538661720085) (lf 12617996332616565440534) (lf 17248755897)) (node (lf 87421711769747) (lf 851282596235411612) (lf 68725718556749) (lf 17249067233))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (lf 99517413499013) (lf 1695949) (lf 23757357155)) (node (node (lf 97317584773263) (lf 3424613) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488437388) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 2080563207) (lf 139648580960286) (lf 2080563207) (lf 2080563207)) (lf 828761849185206420) (lf 123709622509781) (lf 17114816699)) (node (lf 121508719763613) (lf 139650796044446) (lf 139103053717709) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 40134926016521) (lf 40134926016521)) (lf 95668787273862) (lf 13758931085) (lf 1949894)) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715618958) (lf 5839151123) (lf 1153054011731837136)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 15101272265) (lf 141304224653501)) (node (lf 88521357582479) (lf 125908377215173) (lf 69825498701855) (lf 3277079)))) (node (node (node (node (lf 9798992004) (lf 3326245) (lf 9798992004) (lf 9798992004)) (lf 10625473221738958618640) (lf 13490512007) (lf 140202699514015)) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 101716168319113) (lf 13893165199) (lf 139104396091621)) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 117112149942421) (lf 2056371)) (node (node (lf 6789122479188201341064) (lf 125359358771296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570810925) (lf 1810525) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (lf 29139809902597) (lf 110514274869385) (lf 141302345490649)) (node (node (lf 113810124972175) (lf 3408225) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 62127843385361) (lf 69826438094895)) (node (node (lf 7822230218758660702340) (lf 1277980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363716796102272647188) (lf 103367511432038389123694614) (lf 1769656)) (node (lf 120407060603027) (lf 4228341791) (lf 123709890978005) (lf 17248952545))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (lf 1026919682631073957) (lf 1679437) (lf 59930162274341)) (node (node (lf 7674638247921714299016) (lf 3211625) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449485359) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 87421443301523) (lf 117659019165736) (lf 87421443301523) (lf 87421443301523)) (lf 4228177943) (lf 123709622509769) (lf 68726792364093)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 9298167940976811344076) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (lf 57727112241189) (lf 1695823) (lf 15973531814)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 14698602707) (lf 1153054011597390000)) (node (node (lf 18143619751945) (lf 2064508) (lf 18143619751945) (lf 18143619751945)) (lf 8254873627) (lf 1794139) (lf 1153060609606779068)) (node (lf 7010483411371519295630) (lf 117111747289221) (lf 69825364418639) (lf 3473689)))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (lf 123705863954589) (lf 963883583378350214) (lf 1843297)) (node (node (lf 86321394720901) (lf 3473751) (lf 86321394720901) (lf 86321394720901)) (lf 828759099802173576) (lf 8781650092566125265038) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 483379) (lf 990910679573217428) (lf 8389566549)) (node (node (lf 7969822190145161576584) (lf 138553766936676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11658900734477227884572) (lf 68725718605909) (lf 1153061709118554302))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (lf 55528894275589) (lf 119310502109321) (lf 141302345474257)) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (lf 11879686309) (lf 132505178595529) (lf 16175194319)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 101716973740181) (lf 122609976631495) (lf 8389615707)) (node (lf 1286173) (lf 8523341871) (lf 121510733455517) (lf 3195139))) (node (node (node (lf 40133852209159) (lf 3277119) (lf 40133852209159) (lf 40133852209159)) (lf 1368103) (lf 6241755205) (lf 107598678076773038304034852)) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 8855446076609906966672) (lf 13577312605488510795824)) (node (node (lf 118207768879239) (lf 138549740404776) (lf 118207768879239) (lf 118207768879239)) (lf 1396180759026647062) (lf 119311441666201) (lf 14020088513050138345532)) (node (lf 1302559) (lf 55531042086981) (lf 1826911) (lf 3244303))) (node (node (node (lf 110512261111943) (lf 3195211) (lf 110512261111943) (lf 110512261111943)) (lf 57727649128485) (lf 6375989319) (lf 62129453998121)) (node (node (lf 15944596496389) (lf 3449251) (lf 15944596496389) (lf 15944596496389)) (lf 11216124826914795126800) (lf 1744981) (lf 958515)) (node (node (lf 1261025489527685128) (lf 125357748158536) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845873339) (lf 8255135771) (lf 69827243532351)) (node (lf 8191210140627843072142) (lf 954875284611965060) (lf 123710025195735) (lf 3277083)))) (node (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (lf 88521223381137) (lf 57729259986953) (lf 53332555735073)) (node (node (lf 112710479093893) (lf 3440987) (lf 112710479093893) (lf 112710479093893)) (lf 163831125229612) (lf 62128917192783) (lf 130307497500845)) (node (node (lf 99516071190661) (lf 92368640737296) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 1761367) (lf 7852433461)) (node (lf 10404224882845128286226) (lf 103915996946589) (lf 53332555767837) (lf 17249067261))) (node (node (node (lf 2617434119) (lf 3522869) (lf 2617434119) (lf 2617434119)) (lf 125905692598437) (lf 972891882211819656) (lf 8302034753247350751392)) (node (node (lf 82209907429036952849072136) (lf 3309923) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11611185293) (lf 123709085556937) (lf 17114718383)) (node (node (lf 1677910023) (lf 117658348077086) (lf 1677910023) (lf 1677910023)) (lf 103916265447573) (lf 999917878962176150) (lf 17114833147)) (node (lf 51129505521685) (lf 140200551866527) (lf 123709890928797) (lf 3293443))) (node (node (node (lf 40133852209157) (lf 3178821) (lf 40133852209157) (lf 40133852209157)) (lf 96218610196615) (lf 15906513101) (lf 15369535652)) (node (node (lf 12013707411) (lf 3342703) (lf 12013707411) (lf 12013707411)) (lf 11745419407) (lf 5839167571) (lf 132507192107185)) (node (node (lf 963857191877664914) (lf 125356405981236) (lf 963857191877664914) (lf 963857191877664914)) (lf 12416622761) (lf 123709622493337) (lf 141304224768221)) (node (lf 86441664369572614550798358) (lf 11953940565911115702276) (lf 53332690001999) (lf 3391763))) (node (node (node (lf 110511187370117) (lf 3342667) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331913224) (lf 7449731087) (lf 62129722662989)) (node (node (lf 46730922074117) (lf 3391869) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 101715631349911) (lf 123159530176596) (lf 101715631349911) (lf 101715631349911)) (lf 12550824091) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 53328528793629) (lf 47834058006599) (lf 123710025162911) (lf 3359007))))) (node (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (lf 53328528777241) (lf 13893181639) (lf 140202699579599)) (node (node (lf 110512261243017) (lf 3424597) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 14027448463) (lf 68726792429613)) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961229026328720) (lf 119311307530389) (lf 679987)) (node (node (lf 101715631349909) (lf 123159664394326) (lf 101715631349909) (lf 101715631349909)) (lf 68723570860085) (lf 14698569883) (lf 141304358985951))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 12101532530700077023240) (lf 1585320401457250336)) (node (node (lf 87420906365063) (lf 3211615) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 53331750395921) (lf 1957999)) (node (node (lf 117110136348821) (lf 109961363914776) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 12618104422856248672278) (lf 2097368)) (node (lf 102815008792731) (lf 1135011022429913260) (lf 68725718556701) (lf 17249050865))) (node (node (node (lf 11208351879) (lf 3506487) (lf 11208351879) (lf 11208351879)) (lf 125906229502117) (lf 1794253) (lf 1876069)) (node (node (lf 114910844559503) (lf 3457381) (lf 114910844559503) (lf 114910844559503)) (lf 1433647) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 5838725143) (lf 1376296) (lf 5838725143) (lf 5838725143)) (lf 846776247694688404) (lf 119311441764553) (lf 16846119099)) (node (lf 121508719730829) (lf 139650795946142) (lf 121510330736797) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 15906611405) (lf 1949862)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 14430150867) (lf 1153054011731837104)) (node (node (lf 18143619768341) (lf 1835104) (lf 18143619768341) (lf 18143619768341)) (lf 4228358203) (lf 15101272217) (lf 141304224522429)) (node (lf 122606218076311) (lf 117111478853765) (lf 69825364451415) (lf 3375385)))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (lf 10625756950164884652048) (lf 14430101703) (lf 9371954918371161194702)) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 828759099802173604) (lf 16040845519) (lf 132507057823949)) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (lf 434227) (lf 119311307415701) (lf 1728691)) (node (node (lf 7969714099905612644488) (lf 131956428636256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 53332555817045) (lf 140204578824383))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894308389) (lf 119311039013063) (lf 141302345490593)) (node (node (lf 113811198713999) (lf 3440993) (lf 113811198713999) (lf 113811198713999)) (lf 4094009381) (lf 62128917192721) (lf 1648379043718479918)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 11363716799950764670996) (lf 119311441748167) (lf 17181638840)) (node (lf 120409073901723) (lf 8523341883) (lf 139103322218715) (lf 1157564759124345056))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (lf 1026915284316102788) (lf 5436448837) (lf 107598678076773038304280644)) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243495) (lf 8855446076609906966728) (lf 13577312605488510992464)) (node (node (lf 118207768879251) (lf 123156577386536) (lf 118207768879251) (lf 118207768879251)) (lf 1396149972701069334) (lf 15101272279) (lf 14020088513050675347548)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 9298167940976811344028) (lf 3178761))) (node (node (node (lf 110510650499207) (lf 3490121) (lf 110510650499207) (lf 110510650499207)) (lf 26940786663433) (lf 5436465223) (lf 62129454227529)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 14430134419) (lf 974965)) (node (node (lf 10330320810210796666888) (lf 2080894) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819341499) (lf 6376104027) (lf 1139548160517701820)) (node (lf 8191075032088930599054) (lf 125907840311429) (lf 69825364418591) (lf 3490073)))) (node (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (lf 88521357598865) (lf 1646665) (lf 53332690051153)) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (lf 828759099802157192) (lf 1712209) (lf 132507057627309)) (node (node (lf 86321931657349) (lf 83572547584016) (lf 86321931657349) (lf 86321931657349)) (lf 417811) (lf 972894631594852500) (lf 8389566517)) (node (node (lf 7969822190145161560200) (lf 139653278580836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 68725718605853) (lf 1153061709118423230))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (lf 10773132750418941878276) (lf 972891882211819716) (lf 141302345474209)) (node (node (lf 927837190414786694) (lf 3539297) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685025453) (lf 114912858284177) (lf 16175194287)) (node (node (lf 17044108140551) (lf 1294366) (lf 17044108140551) (lf 17044108140551)) (lf 103915996995749) (lf 118211661586583) (lf 8389615675)) (node (lf 33537051025429) (lf 8523341855) (lf 139103053766813) (lf 3227907))) (node (node (node (lf 40134925950983) (lf 3326271) (lf 40134925950983) (lf 40134925950983)) (lf 3154452519) (lf 7315497029) (lf 130307497435301)) (node (node (lf 82814444134824463330082835) (lf 3211631) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702671) (lf 8855446076609906933904) (lf 13577312605488242360368)) (node (node (lf 118208171532435) (lf 139649252048936) (lf 118208171532435) (lf 118208171532435)) (lf 1396180759831953430) (lf 14564384921) (lf 114852565098911132447113276)) (node (lf 52231030448159) (lf 55531042021381) (lf 53332690034775) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 3244363) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929636) (lf 7449731143) (lf 1621353596925313064)) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 51132995624981) (lf 1007735)) (node (node (lf 1261025489527668744) (lf 131954818023496) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819325107) (lf 104576584825608357357961242) (lf 69826438225983)) (node (lf 8191210140077751713934) (lf 1026932878649892996) (lf 123710025195679) (lf 3293467)))) (node (node (node (node (lf 10000343173) (lf 3506473) (lf 10000343173) (lf 10000343173)) (lf 123705863938201) (lf 44535120437257) (lf 1585320401457348688)) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 53331750412305) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 1179664) (lf 117108257235077) (lf 117108257235077)) (lf 102266662445202) (lf 65427317907527) (lf 8523800663)) (node (lf 10404369013426501156891) (lf 139100905971885) (lf 68725987057741) (lf 141304359002353))) (node (node (node (lf 4765048839) (lf 3359031) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 972891882211803272) (lf 9445746397716005126304)) (node (node (lf 82209907429036952849055752) (lf 3342691) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218149) (lf 132505178579145) (lf 16040714415)) (node (node (lf 47830433718279) (lf 123155906297886) (lf 47830433718279) (lf 47830433718279)) (lf 101716973625493) (lf 972895731106496662) (lf 16980599003)) (node (lf 51131384602653) (lf 140200551768223) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 40134925950981) (lf 3227973) (lf 40134925950981) (lf 40134925950981)) (lf 11745435815) (lf 14027432077) (lf 129757741613220)) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 6107603027) (lf 141303419363537)) (node (node (lf 963853893275631750) (lf 139650057355316) (lf 963853893275631750) (lf 963853893275631750)) (lf 12416622745) (lf 14564368585) (lf 141304224768189)) (node (lf 86441664369572614550765582) (lf 117111747322053) (lf 69825498701911) (lf 3522835))) (node (node (node (lf 110512261111941) (lf 3359055) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824421) (lf 100949364644900102929432590) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 12544308438262509879316) (lf 1007699)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 16845856923) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 18144022437905) (lf 47833655336967) (lf 123710025097375) (lf 3490079))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 14430052551) (lf 122609976598687)) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716168335497) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1080961229026295952) (lf 121510330785989) (lf 111830139851395718072385586)) (node (node (lf 101715094446217) (lf 131955757547606) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860061) (lf 16846119067) (lf 141304358985919))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 12101532530700077006856) (lf 1585320401323032608)) (node (node (lf 113809185431687) (lf 3318163) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 62128917192777) (lf 69826572574799)) (node (node (lf 117110136283269) (lf 86871887822876) (lf 117110136283269) (lf 117110136283269)) (lf 11363716799950764785700) (lf 12618104419007622332438) (lf 2097336)) (node (lf 120407194837147) (lf 1135011022429847708) (lf 105180088500219139439820828) (lf 17249050849))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 1794255) (lf 55531981545509)) (node (node (lf 6493974569610265067656) (lf 3506533) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719399) (lf 123709085524113) (lf 62129856913489)) (node (node (lf 5838659591) (lf 109962437656616) (lf 5838659591) (lf 5838659591)) (lf 846777897163456660) (lf 14564384981) (lf 1144052860663316666)) (node (lf 6936696433977169445004) (lf 1613893) (lf 139103053717661) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663461) (lf 15906480269) (lf 1622182)) (node (node (lf 1220629) (lf 3506545) (lf 1220629) (lf 1220629)) (lf 26941189333009) (lf 14698586323) (lf 1085498367919390896)) (node (node (lf 13745439023113) (lf 1867876) (lf 13745439023113) (lf 13745439023113)) (lf 4094124083) (lf 14564270233) (lf 1153060609606910172)) (node (lf 105014032031887) (lf 125907571875973) (lf 52232909938719) (lf 3408153)))) (node (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (lf 88521357631641) (lf 13893165191) (lf 9371954918371161129118)) (node (node (lf 7379454317793767399556) (lf 3408215) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 792726454291169416) (lf 14966972559) (lf 132507057823917)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 121510330671253) (lf 16778936498)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570745373) (lf 68725987057755) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3211569) (lf 1105927) (lf 1105927)) (lf 55528088969221) (lf 119310502125705) (lf 123709890961617)) (node (node (lf 96217938911367) (lf 3473761) (lf 96217938911367) (lf 96217938911367)) (lf 7315234853) (lf 101553901283135817486237712) (lf 1648386740299874350)) (node (node (lf 17044108140563) (lf 123155772080156) (lf 17044108140563) (lf 17044108140563)) (lf 103916265447603) (lf 122610110881991) (lf 2056315)) (node (lf 981886983818403986) (lf 69823216705567) (lf 123709890977949) (lf 3162371))) (node (node (node (lf 1122313) (lf 3326269) (lf 1122313) (lf 1122313)) (lf 1026919682362613892) (lf 6241787981) (lf 107598678076773038304280612)) (node (node (lf 7674638256168252850312) (lf 3244397) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 8265082710607389065360) (lf 13577312605488510992432)) (node (node (lf 87421443301511) (lf 125355600674856) (lf 87421443301511) (lf 87421443301511)) (lf 1396180759832051750) (lf 123709622509721) (lf 14020088513050675347516)) (node (lf 8117414155484147122316) (lf 46734143692805) (lf 9298167940976811278492) (lf 3227913))) (node (node (node (lf 92919001325703) (lf 3539273) (lf 92919001325703) (lf 92919001325703)) (lf 57727112241161) (lf 7449747535) (lf 62129454227497)) (node (node (lf 29139004465171) (lf 3506547) (lf 29139004465171) (lf 29139004465171)) (lf 62125695639569) (lf 14698569875) (lf 1007733)) (node (node (lf 1261025489527685140) (lf 116561655005256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12685107379) (lf 6376087635) (lf 1153060608667254972)) (node (lf 8191210140627843104918) (lf 125908377182341) (lf 69825364353055) (lf 3522841)))) (node (node (node (node (lf 2483200005) (lf 3408169) (lf 2483200005) (lf 2483200005)) (lf 123705863954585) (lf 57729259987013) (lf 53332690051105)) (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (lf 385069) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 85771570872336) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 990909030104334484) (lf 7852564565)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 53332555767885) (lf 1153061708313116862))) (node (node (node (lf 4764803079) (lf 3473717) (lf 4764803079) (lf 4764803079)) (lf 10773348923201055662084) (lf 936859236700815496) (lf 123709622460577)) (node (node (lf 927837191354310790) (lf 3195235) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906250925) (lf 123709085573265) (lf 132507191861423)) (node (node (lf 2080579607) (lf 109961766567966) (lf 2080579607) (lf 2080579607)) (lf 99517816152213) (lf 122609976533143) (lf 8523833435)) (node (lf 51131384569883) (lf 69823216607263) (lf 123709890928845) (lf 3252619))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 40133315338245) (lf 40133315338245)) (lf 2751782919) (lf 14027432133) (lf 15839568068)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 8855446076609772716176) (lf 13577312604388730732592)) (node (node (lf 118208171532423) (lf 1474612) (lf 118208171532423) (lf 118208171532423)) (lf 11437512784544167936022) (lf 123709622493385) (lf 14020088509751603462204)) (node (lf 52231030431771) (lf 11953868503918762827780) (lf 69825498701915) (lf 3522833))) (node (node (node (lf 110510650499205) (lf 3260747) (lf 110510650499205) (lf 110510650499205)) (lf 10920940888539839889416) (lf 5302181903) (lf 1941613)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 51132995510293) (lf 974931)) (node (node (lf 101715094462613) (lf 139651399532616) (lf 101715094462613) (lf 101715094462613)) (lf 12819325083) (lf 14967087323) (lf 14093884496544902529118)) (node (lf 1318945) (lf 1026937276964839556) (lf 123710025162959) (lf 3326235)))) (node (node (node (node (lf 11074084997) (lf 3522857) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 12101532530700077023300) (lf 12986944728738600452128)) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 53331750395977) (lf 1080994217999302828)) (node (node (lf 117110136316053) (lf 109960827043856) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 52232641372183) (lf 1040503)) (node (lf 10404369013426366930962) (lf 139100905971869) (lf 53332555702301) (lf 141304359002337))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 647245) (lf 9445746397715736690848)) (node (node (lf 88520417992845) (lf 3375461) (lf 88520417992845) (lf 88520417992845)) (lf 15906349229) (lf 114912724066449) (lf 1144046262788145326)) (node (node (lf 5838675991) (lf 125354929586206) (lf 5838675991) (lf 5838675991)) (lf 846777897163571364) (lf 999917878962077846) (lf 16980598971)) (node (lf 85837127663781805736280084) (lf 105015844126878) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 22541666230281) (lf 22541666230281)) (lf 11342766215) (lf 14832738501) (lf 129757741613220)) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 5704933395) (lf 141303419347153)) (node (node (lf 963857191877664902) (lf 1638472) (lf 963857191877664902) (lf 963857191877664902)) (lf 12416524441) (lf 119311307448473) (lf 139105067180253)) (node (lf 86441664369572064459407374) (lf 125907840344261) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 92919001391241) (lf 3293521) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335525) (lf 14027448519) (lf 68727060930637)) (node (node (lf 29139004465157) (lf 3441021) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 12544308434414017740820) (lf 1007667)) (node (node (lf 101715094462601) (lf 131955623329876) (lf 101715094462601) (lf 101715094462601)) (lf 9224227824150620029082) (lf 14967070931) (lf 14093884494345342271550)) (node (lf 53328528793625) (lf 1468216364308684806) (lf 140202699612375) (lf 3522847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266603580750015 0x266e3f488f31159 0x484121839b068d 0x48411e83468487) (w 0x267e398877a933b 0x14924d0c71f076a 0xaec0e349a389b6 0x1bf427c49a58572)) (q (w 0x23fc44389a78e9a 0x230c46287c30f8a 0x19e41e6866d0ca6 0x1bdc37e877a9353) (w 0x1c403d800a9357 0x26be47e88c0935b 0x148e29486f70a45 0x14a63f287cb111a))) (q (q (w 0x26ce2ef89b182e6 0x1c6c4dac0fd0651 0x181429c49b7861a 0x26ee484888c9373) (w 0x26fe29189bd90ca 0x1f944e0c9091079 0xc340b783511387 0x26824e3c0fd138b)) (q (w 0x23f447d49c98bc6 0x1d344e6c8ab1397 0x73a4e8c621139f 0xa4e9c46308be) (w 0xd3a4eac05100b2 0x8dc14d83b304aa 0x1ec43db8807104a 0x1c7c00187af0f6a)))) (q (q (q (w 0x276617080b493af 0x32a4edc13f02dd 0x29e224809f014e 0x7240e883710361) (w 0x277e4dd87e493bb 0x278603081730a4a 0x278e3bd86ff06a1 0x1f0c3e3890d108a)) (q (w 0x11224f2c891112a 0x14924f3c5fd0bea 0x2a4f4c6f90e0a 0x144428980290222) (w 0x1d9c384851293d7 0x27be186835093db 0x1cec3b349f1828a 0x27d626d84fc93e7))) (q (q (w 0x2a4fbc1510a75 0x241a4fcc10b0236 0x27f647c89fb9212 0x27fe0d1810f038d) (w 0x28060a5814f0015 0x136c39081450a4d 0x17b44f285249407 0x281638f84db028a)) (q (w 0x281e09383e50a29 0x1b343a689cb11bd 0x282e07a83289413 0x25120c2c1850e55) (w 0x1e6c4f94a0d86be 0x28461ad872a941f 0x25ac509c7a712c9 0x285e2ae8960942b))))) (q (q (q (q (w 0x24244404a1992be 0x25aa50ec88d1437 0x28864b68a1f8f36 0x22a2511c73b0ed5) (w 0x289e4838a259212 0x23ac3834a298c4a 0x19dc36848eb8f96 0x28ae3cd87248da3)) (q (w 0x1942516c8f31069 0x23f44414a2f8e02 0x2232519c8ab1463 0x101c3334a35944a) (w 0x28e645988b0946f 0x6862b9836b0341 0xdae3e088330655 0x248a2b9c4070a79))) (q (q (w 0x23cc4424a3b941a 0x28fe2fd853a947b 0x1484520c6fd0eed 0x291647a88489487) (w 0x1442523c8fd1155 0x1cec3b44a4987ba 0x1824204853e9497 0x288e3cf8a22949b)) (q (w 0x293e0c9820f1255 0xa8a528c20f03d5 0xf7428c4a538472 0xcb4379832494ab) (w 0xcb648488dc864b 0x1fe252bc68b0edd 0xe0c14d47f98f8e 0x22a43124a598712)))) (q (q (q (w 0x20a4453887894b7 0xd0252ec29b0882 0x44c0054a5f8632 0x11dc23d8a4294c3) (w 0x13ec378850088ef 0xa6c3df882a88f7 0x20ae272851289f7 0x1daa521c7030ca1)) (q (w 0x18244fb4a63873e 0x2996107818c93ef 0x1122533c5c70a25 0x29ae2d98a698b8a) (w 0x29b621c84570875 0x1dba537c8fd1065 0x20e2538c5c90d22 0xcac539c8891166))) (q (q (w 0x221a53bc4ff14eb 0x13fc53cc8c511ca 0x28cc3134a7b8ca2 0x29fe204853c94fb) (w 0x1402540c73b14c5 0x22cc4444a8394fa 0x2a1e38d8a76950b 0x1c9a544c79b0e4d)) (q (w 0x83c49e4a8b86b6 0x19dc3b74a8d843a 0x2a462fd853e951f 0x1622549c7370ef5) (w 0x16d42244a958e7a 0x2a6638284fe952f 0x241a414c8290535 0x2a6e3bc832d865a)))))) (q (q (q (q (q (w 0x298a54ec25f0525 0x117c2244a9f8b82 0x1622551c5771543 0x14920d5c4ef0356) (w 0x5340054aa59356 0x16840e04aa782a6 0x28b651688fe8383 0x16841c687510652)) (q (w 0x27aa554c71501ea 0x23cc47f4aab94d6 0x2abe5168750955b 0x1d42558c12714c1) (w 0x7c1a24ab38b42 0x170c22c83a7087a 0x112400583dd0a32 0x2ad638684e709d2))) (q (q (w 0xc6455bc57b0e1d 0xf941ee800b0892 0x2ac455a85150a26 0xf740918518956b) (w 0x13a4224800b0b8a 0x258a55ccaab09ce 0x295255dc95f080e 0x139c2248a558b8a)) (q (w 0x10f422c8518957b 0x13a422489ad07ba 0x1b9c3d649ad89ce 0x15ec3cc8abf8d46) (w 0x10a422485770b62 0x145428983dd07c6 0x43400549ad935a 0x26b64d68ac1823a)))) (q (q (q (w 0x188a561c0810319 0x15ec2e74ac5840e 0x14542898aab07d6 0x2a9c18e870f158f) (w 0x144a564c177029a 0x2b04551c5151546 0x16043c287469583 0xfac55f4acb8542)) (q (w 0x2b1c28a879907de 0x14dc0aa800b024e 0x2b0429d4acd89ca 0x1c243cc4acf89ca) (w 0x2a9a4fbc60913ee 0x2b1e2728177158e 0x144c18e875b0e1d 0x13945678177029a))) (q (q (w 0x1d442cc896095a3 0x454084800a95a7 0x2b5e47e881695ab 0x4540ca4ad99066) (w 0x2b7623086a095b7 0x7ac24385830c19 0x10144d64adf83e6 0x196a4d6c661009a)) (q (w 0x139c2244ae187c6 0x2b963a2870e95c7 0x2ad455581251579 0x2ad6131829d0542) (w 0xc9a55ec1230015 0x1c541c685a1155e 0x1cac1ad8ab4955f 0x1c141944ab58aba))))) (q (q (q (q (w 0x2ba606b800a95cf 0x2aaa575c2651475 0x2bb6026841309ca 0x107a577c3610e55) (w 0x2242578c865078e 0x2bd64868af391e6 0x22b457bc8f310d1 0x189457dc42515f3)) (q (w 0x2bfe39d879095fb 0x210648688f31081 0x2452580c77b069e 0x23c43da491580c6) (w 0x2c1600188251607 0x195c32d82bd0d41 0xadc15e8294960f 0x6a40e74b098d42))) (q (q (w 0x2c363a3870e9617 0x196c3b1850d068d 0xa8a587c23f0cb2 0x23cc40c4b11873a) (w 0x2c42589c8e11033 0x2c0c43a4b11872e 0x1872581c4410006 0x23ec3a849cf939e)) (q (w 0x27343a84b158f82 0x289441e4b178c4e 0x2c665298342944b 0x2c6e3e5883d06a5) (w 0x1d3a58ec3ef160d 0x23c443a4b1f91f6 0x2c8e37d864e9643 0x1c74592c5dd0a41)))) (q (q (q (w 0x220c47e8866964f 0xd3a595c41f1653 0x2cb643287cb107a 0x2cbe0d385b50b11) (w 0x195a598c3170545 0x1a5c32c4b338d2e 0x2cde39f870e966b 0x2c1518b398636)) (q (w 0x195c32c83ed0476 0xc341a74b3b8d2e 0xe641d082a2967b 0xe862e48a968733) (w 0x2c34e802908d1 0x69406c84490546 0xe640e881cd034e 0x1cf40d54a978742))) (q (q (w 0x26404984490016 0xb0a54bc3a1152e 0x364151800b004e 0x1db40e881cd0e7e) (w 0x133422d845d018a 0x2d405b8399152e 0xf0205bc3a105b6 0x3160f981ed06ee)) (q (w 0x1ef206cc9c110c9 0xc6407242c38f7e 0xadc3708adc8f7b 0x8fc32c82950cb6) (w 0x1d0438746e186b6 0x1a8414f87ad063a 0x2c1c27583f3000e 0x1eb23dfc6e10892))))))) (q (q (q (q (q (q (w 0x14b418d870f0e86 0x9fc120872b0016 0x1a6c23082a30cb6 0x1efe02686130f7e) (w 0xc5c3878373067d 0x2a5e14a82fd0546 0x13e459fc7010c99 0x2d063e088831182)) (q (w 0x18725a1c2b90545 0x27242f189111472 0x2d1e30987ac968b 0x22525a4c3c70cad) (w 0x2d364228b4b9166 0x5725a7c33106c1 0x43c52f4b5181ba 0x26745a9c00b14bf))) (q (q (w 0x2d5e116827496ab 0x16143874b598cde 0x2c09081d096b7 0x7ac22481a30132) (w 0x1cf43874b5d8c02 0x166c08084fc96bf 0x1a741514b618e36 0x1dac39e873f0892)) (q (w 0x1a761d083990ede 0x1c7c2f183b51601 0x291c4194b638e62 0xcaa523c3290c4e) (w 0x129c3124b65844a 0x27364e6862696cf 0x255a575caeb0e4d 0x257a5b4c72706b6)))) (q (q (q (w 0x18825b5c967079a 0x136c4b14b6d9466 0x2dc6297872496df 0x22143e188ff0e99) (w 0x1c842904b7389fa 0x1f2c446896316eb 0x3f438984fd1102 0x24725b7c59916de)) (q (w 0x7dc1048b77819e 0x1f2c454862116f3 0x136c3908521111a 0x2dd25bdc59912c6) (w 0xb4c5bd4b7589b6 0x2dbc5b4826305b6 0x14bc2b4842f085a 0x184c1fc85d30e4a))) (q (q (w 0x2da62798923009a 0xc3427e86f7069d 0x23e43e5883d01fa 0x2dbe47f87c3110a) (w 0x255a5bec4a70c4d 0x19644b34b6f96de 0x2dbc3a686770cf2 0x11225b7c5990e26)) (q (w 0x1ba4372847f0d2a 0x1a545b789688d2b 0xa8c1ad827f0506 0xea416c872704c6) (w 0x1e5c39787410e86 0x1341298b690f22 0x259a34ac9230cc2 0x1d3433b86790cae))))) (q (q (q (q (w 0x1ba415b86e296d3 0x2dfe5b8879696df 0x1c925b8cb710f21 0x2e0e4b08b818a8e) (w 0x25c0654b8592c6 0x1f940b98061123a 0x2aa441e892b0f96 0x1c8409f830d06aa)) (q (w 0xa1c5bc8a1912ae 0xa8c131835b0506 0x1cbc3a183a905b2 0x11fc24387910f2e) (w 0x13412984130916 0x1c9c3928b850a36 0x105450c872496f3 0x27c25bcc66116f2))) (q (q (w 0xdd438749f18e42 0x10b4374897e970b 0xa0c131497f8aba 0x1a545bc4b8785a6) (w 0x1d0c15146959246 0x2e2609f852296f3 0x109443287cb111a 0xfe425380650ce6)) (q (w 0x2e365a683529717 0x4fc1868b8f8a46 0x2e4e2ee8b8a9723 0x2e5638e85dd1721) (w 0x104c23f86e912d1 0x2e2c4a2497f92fe 0x98c169897f1432 0x24d24bfc5dd009a)))) (q (q (q (w 0x184c0fb81ff15be 0x26ce09c89b29717 0x2c7e33b87c1163d 0x1c944bfc97f12c5) (w 0x22cc4364b978cc2 0x9e42128b99903a 0x2e5c4b64b9b894e 0x2e765c88956972f)) (q (w 0x2e7e4b6871d0bba 0xfe44b18b9706b6 0x1f243f74b9784a6 0x2e5a5d0c1750fdf) (w 0x2e0e34a89231706 0x1c9a5cbc4ad0c49 0xf3427c4b839706 0x2e9607b89289747))) (q (q (w 0x23fa5d3c4950c4d 0x1d3423d8ba9947a 0x196432d8677078e 0x101c4af4bab8e26) (w 0x4fc1e68aba975b 0x20f444283530a02 0x23e447f87cb0f86 0x1c7c2cc871304a6)) (q (w 0x19e437289689577 0x2aec3a68baf8cee 0x19843988bab12ce 0xc3407e85990e26) (w 0x1d4437e84fc9577 0x1f0c3e388ff1112 0x25b25d8c8351072 0x9fc54589571576)))))) (q (q (q (q (q (w 0xa55dc7270506 0x26da5d9c7b70f6a 0x1c4c5d84bb58702 0x1f0c44284fc9763) (w 0x1d4419488ff0e0a 0x10825dbc7131762 0x2c925dcc47b1652 0x136c38e84fd143a)) (q (w 0x9dc56b8882964b 0x2b5e1e6867108f6 0x1c9a5ddc4650cad 0x1944af4bbd86c2) (w 0x259c56b895e977f 0x2aec18f8bbc95af 0x2ef65c189230d2a 0x220c195870509f9))) (q (q (w 0x8243134bc19066 0x1d1c2c380e49787 0xcf4123870f0016 0xd845e2c2a10662) (w 0x2f1e393874904c6 0x19325e4c6710845 0x9e438082e5175e 0x220c460881d09f2)) (q (w 0x219c43687c10f8e 0x251403286710846 0x1c4c1298967079a 0xa7c3a34baf8b32) (w 0x19dc5e386589797 0x269a5e6c7310e9a 0x196432d8677078e 0x2f344ae8263178a)))) (q (q (q (w 0x1c4c3a4888311f6 0x12543744bc58b32 0xf1c23084210d42 0xa7416986590cb6) (w 0x1341fc8263178e 0x6940f74bc78e92 0x219c0328bc6979b 0x14b42988bc50f82)) (q (w 0x184c27987250ad2 0x2ef420a83f9175e 0x1a545c189231576 0x2aec4a2804d0cc2) (w 0x1c9c49186951706 0x2dee2ee8b7a975f 0x2ef64b9867912e9 0x10bc2168b7b12c5))) (q (q (w 0x13cc30983f90ad2 0x98c16d82d3175a 0x2aec5d7872512da 0x248c02686951706) (w 0x174c26c853a8d2b 0x5cc31084f9025a 0x1f0c3f388ab110a 0x2aee47d88ff0f82)) (q (w 0x9225bdc4eb15c9 0x1945e44b838056 0x25641e6895a975f 0x1b9c4568ba692b3) (w 0x1d3443486770f86 0x1943388abb0846 0x256e2cc871307f2 0x1b9a55dc4fb11b5))))) (q (q (q (q (w 0x189c3a684950cee 0x1f043e188ab11fe 0x16643898883110a 0xf1c32d8958974f) (w 0x2f1622a874c92b3 0x207a1bcc3790e1d 0x1f24423481f8f92 0x9f41428a96908f)) (q (w 0x189c57c842084fb 0x2a5e18c800a850b 0xa8a5e3c341133a 0x19cc2124bcf84ba) (w 0x2f4e0328bd1894e 0x2f5607e830d0655 0x23fc3e1883512ae 0x196c33b82250e9a))) (q (q (w 0x166438987310cae 0x1f263e4883a906b 0x1404112888b17aa 0x1cc44ab80fd1756) (w 0x20d41e385990e26 0x20ee582829a906b 0xecc09d81310466 0x20e41a7835317aa)) (q (w 0x22243e587c7107a 0x259c5b585011102 0xc345db838b070a 0x1cc412980fd0e3e) (w 0x20d44ab85990e26 0xfca41ac923080e 0x2f5e0108b0588c2 0x8fc37086590cb6)))) (q (q (q (w 0x2f6e150826297b3 0xc64222870f0e8e 0xac00583f309da 0x2f7602686570cb2) (w 0x247416d82d30195 0x12a4010802504c6 0x118421083f3092a 0x13cc02683f9078e)) (q (w 0x1f04433806504ca 0x166433b874d11f6 0x7d25efc7310e26 0x161c4e4893502aa) (w 0xb6c16c8acb0e8e 0x1dc43a482630542 0x2c27683190e1e 0x25125f0c65b048e))) (q (q (w 0x241c5f0895f17be 0x2f643a688f90f96 0x13cc491804d0cee 0x16643898749080e) (w 0x2f7e41a87310d2a 0x2f7c32c823f17b9 0x101c2798771106a 0x2be43134bdf8e92)) (q (w 0x129c104828497c3 0x25144b4891d00ca 0xb4c065828592be 0x1d0c3d082a305b6) (w 0x115c231870f17ba 0xfcc04584ed0632 0xac11f82450016 0xfe432b8659078e)))))))) (q (q (q (q (q (q (q (w 0x129c5e14bdd809a 0x32c4af8969123a 0x119c22d82db05a6 0x1e843a186a10546) (w 0x23ec3e088ab12da 0xc64387872f0e9a 0x91c005808b09da 0x19dc3a4804d048a)) (q (w 0x2f8e3d0896c9787 0x1184131829d0d42 0x2f745ec8bc30cb6 0x2f025e1c749009a) (w 0xf1c32d4bc181fa 0x11ec5eec22517b3 0x2f0607e88831782 0x1f044338bd112d1))) (q (q (w 0x1c4c03289571782 0x2ec41944bc18b32 0x25145e0895e9763 0x2ec25e0c96d0f42) (w 0x13c3df4be58e26 0x196432d83c71772 0x1c3a3dfc4f307f2 0xa8c27687430636)) (q (w 0x1efc120823b0016 0x184c3d68969094e 0x3f44af8be3009a 0x2c2a3dfc5990e92) (w 0x1d5c151800b0702 0xaf4120846508ce 0x195c32d8b070cee 0x1efc4ab4b0b8e92)))) (q (q (q (w 0x2f0412e83f91782 0x248c1fc8bdf1786 0x1c4c206840709e6 0x107a3dfc6950b32) (w 0x21ac4af866d094e 0x25a428088870f8a 0x2f065f1896716d6 0xfe418f80fd106a)) (q (w 0x166438984071246 0xa6a5e1c7bf0d2a 0x2ea427e4bdf904a 0x1bd437b8b7297cf) (w 0x1bf43a64be98e26 0x1c4c44088f909fa 0x2fb637d864c97d7 0x1c4c20383f91781))) (q (q (w 0x27fc0054bc18b32 0x24ac48e80c1133a 0x7dc1028209018a 0x24d413e86e7174e) (w 0x272429785310a5a 0x13412e835b0e56 0x1f2c48387710cc2 0x23fc3a686771102)) (q (w 0x1c4c2cc88850f86 0x2ebc4a240c18e62 0x23fc56983810182 0x22143e087c310ce) (w 0x2dac4af85011106 0x101c27983f912ce 0x30639885990e26 0x108c13ec6711321))))) (q (q (q (q (w 0x1102280c06517a2 0x3043d6488590ea 0x184c5e08771106a 0x1efc34a87491246) (w 0x1dc43a48b468183 0xb4c0b2895a93ff 0xd1c391826306a6 0x1c141c08651044a)) (q (w 0x13e456986f70e02 0x20f444188c111f6 0x219443387cb0f82 0x251433880650846) (w 0x13cc026825307f2 0x259c07385990e26 0xa8a460c95f16d6 0x2f1c4adc39b072a))) (q (q (w 0x230412e8ad386b6 0x1cc441a89ff1256 0x1a542038661009a 0x30407b80e70f7e) (w 0x8f454b48359246 0x24aa4ffc3470682 0xdcc58c4b4792b6 0x2d1c4ff43738e16)) (q (w 0x2c66026825d06b6 0x25125d3c04d04c5 0x23045b5895f0a02 0x23ec3e0886707f2) (w 0xe042cc87130ea2 0x1bf43a84bc18e5e 0x1f0444188fb09f2 0x1942118867178f)))) (q (q (q (w 0x26544aa83cd0ce2 0x1c3a5f7c71312ee 0x14bc299872b065e 0xb645f78bc10f32) (w 0x16641fc8381174e 0x238e47288e29783 0x189c36b8bef915e 0x14ec391834697e3)) (q (w 0x13642e9812d044a 0x13e4310817304ee 0x220c45687eb103a 0x1f043e187c50f8e) (w 0x219c434886b10da 0x26441e686710a02 0x140603287a104a6 0x14042538be117a1))) (q (q (w 0xb643cc450180ca 0xd144c8c2630e16 0x24d44d48609044a 0x1c4c0ff896712d2) (w 0x2be420f4bf38b32 0xf34336862717eb 0x25444a78bf7894e 0x1e844af8bf30a02)) (q (w 0x265a280c5990e26 0x1bf43a686791182 0x1f0444188fb09f2 0x19c4032842310ce) (w 0x25dc4ca8955079a 0xfe458c8bc10a02 0x1c4c2038661009a 0x255c07b80e70b32)))))) (q (q (q (q (q (w 0x1efc5e180c1106a 0x107a060c9230d2a 0x2652280c3cd0cda 0x2dc23dfc9930f36) (w 0x1ba241ac96b0e76 0x20d44b648c1970e 0x1c2c1a248359442 0xd3c37b84fe9633)) (q (w 0x1f2c3e0883d1106 0x16225b8c86510ce 0x2f063a08603034e 0x196241ac6611069) (w 0x13b459c4bc38d36 0x8ec00582a317e7 0x23f43f34bf98482 0x2ff60ba8bfb9066))) (q (q (w 0x9225ffc02b07e5 0x117c3b783390572 0x300632b802b07e6 0x219a5a7c27f169d) (w 0x92a601c653135e 0x2b5a125c3390572 0x24ac4a280f700ca 0x92c3b7858b0742)) (q (w 0x89427982531802 0x300c2114ad784fe 0x251438b80650ce2 0x9fc112896716d6) (w 0x1cf45a7870e9803 0x19dc60086970892 0x257c39383f915ae 0x103420387250a5a)))) (q (q (q (w 0x207c13b4ad79246 0x1943398bd110de 0x2d3e4af894512d2 0x220c600ca990655) (w 0x2d3a601c71b1066 0x101c12983f904fe 0x2b5c3d282251246 0x301e00f808a980b)) (q (w 0x3f443388fd1805 0xfe45a74c038a02 0x2b5c3d2822504a6 0xa8a604c923080e) (w 0x2cde11c8319166e 0x255c5b58c0312cd 0x2cdc601c95f094e 0xfe4005896917f2))) (q (q (w 0x9741128407009a 0x9046018968966f 0x14b46048b37047a 0x2b5c3d28c050e56) (w 0x248c20383f9044a 0x1c6c07e832a95af 0x4dc1da89c6966f 0x2fc0164bf98e3e)) (q (w 0x2c09481f503de 0x6b4387831b06ea 0x112415189350e7a 0x1a4c3458bf907e2) (w 0x1b94102845b099e 0xa0c143892b1182 0x1a7429785310a5a 0x25a43d287250e4e))))) (q (q (q (q (w 0x2fe279804d0c26 0x174c3b587230a75 0x1c2c31386250b16 0x2b5c05f41ad8e1a) (w 0x1034060883504ba 0x255c3308923080e 0x133e3d28968817f 0x1c3a05fc0bf1516)) (q (w 0x259a3aec33f0eba 0x14042108bd997b2 0x259a601c95f094e 0xa42cd865b17ee) (w 0xe7412189ff1256 0x1341fc895f0546 0x24ac12182a2980b 0xc5c0058c05040a))) (q (q (w 0x1d76026875d0632 0x24d405bc0b70189 0x7dc10281ff1256 0x23944354c058c26) (w 0x300c605c7eb1813 0x84405b4c0382ea 0x7d406181ee816f 0x1cfc387837b06ea)) (q (w 0xa5448e82fb0546 0x24d4601804f00c2 0x257c4ab8bf901fa 0xbee07e8ba48187) (w 0xa8a070c0e10639 0x1a642c4870f06f6 0x196422487610eb2 0x30140614ba59676)))) (q (q (q (w 0x14bc298852d0eba 0x101c02683f90e56 0x1b0412e8771081a 0x140406c83528187) (w 0x259c253871f061a 0x4b45d2895f12ae 0x2a0a3aec3f90a76 0x4a42cd802d078e)) (q (w 0x247404a80b71256 0x2fe4601893500c2 0x129c224871b01fa 0x184c1fc895f12ae) (w 0x1b04602800b09e6 0x13ac29a804d0ee2 0x134129875d09da 0x25612e840d080e))) (q (q (w 0x2640e681e9018d 0x824495891d0732 0x18942c5859b03ee 0x259a05bc5d30c3a) (w 0x22b43e188690a02 0x183c22484a7016e 0x2de3b8861307f2 0x18045b883b51269)) (q (w 0x1c6c07e830d0a02 0x255c5b58967016e 0x94c1fc895f094e 0x2fe205bc40d080e) (w 0x255c49a812983fe 0x2dc59a84490c02 0xa1c1ad8723012a 0x2b5c20680c30506))))))) (q (q (q (q (q (q (w 0x30441a80bf04ba 0x29f423d40959246 0x2de4ac89290b36 0x166c5fb8bd91505) (w 0x2dc38d84a71256 0x257c34e84a705f6 0x2a2c2978531180a 0x2fc36080950e4a)) (q (w 0x101c02683f904ba 0x30441a8771081a 0x74204acad71246 0x6b41a240b78126) (w 0x5cc073812d068e 0xc2c1a240bf9806 0x4b400583530242 0x24d40f881f301ba))) (q (q (w 0xe7c05f81f703fe 0xeb44eb40bf87f2 0x5c41a781310276 0x3f4116830d0456) (w 0x9e417680bf12ae 0x20f445687eb103a 0x1f2c3e187c50f8e 0x2194434886b10da)) (q (w 0x2d3c339806517a2 0x1b041fc871f128a 0x3dc60140bf894e 0x25144958065040a) (w 0xb6c16c80be8187 0x94c061804d04c6 0xe7c5ae40bf87f2 0x7dc0ff8361126a)))) (q (q (q (w 0xbbc312872b123a 0xe842e9852f0a6e 0xb6406180bf04f2 0x134129826305b6) (w 0x1f0c4568673094e 0x21b43e3881d10d2 0xfe44a2806517a2 0x30441a840d080e)) (q (w 0x2fe04a8ad71246 0x30e03280611235 0x196206ec99b0c4d 0x4dc1aa41ad8d32) (w 0x2fc4af41e98e3e 0x133c39340bf880e 0x24ac07b8bb88507 0x1944a2469d96d6))) (q (q (w 0x24aa34ec69d0ebb 0xe8434e47c5840a 0xd84197876b0b16 0x1a2c224873d0e1e) (w 0x230437284950d22 0x19841fc872312d2 0x98c169840d080e 0x2fc5d68283009a)) (q (w 0x1dea04ac923012a 0x133c39242838dfe 0x25605f8095099f 0x2fc04a852d099d) (w 0x2fe51887e6812b 0xa267c59709f1 0x2d5234ec7b10f5e 0xed40f447af86b6))))) (q (q (q (q (w 0x30404a896a83d3 0x1f0444184fc812b 0x1ec640b82748183 0x206a41ac9bb1061) (w 0x246e3f5881b91ca 0x4fc4ed89df0a4d 0x1882494c4db0e42 0x2e342934959840a)) (q (w 0x1c8409f830d15af 0x2d763e48b3696ab 0x2da25b8c4db16a9 0x13e437a8ba5878e) (w 0x223444188fb0a42 0x22a445587cb0f82 0x136c2cc87130c42 0x23ec5d284f8975b))) (q (q (w 0x5ba47dc7131106 0x2da25d2c4fd017e 0x13e41a983c70dfe 0x1f1c44088f9108a) (w 0x149c44688950f96 0x1e844b48721027e 0x94c4b684db0e26 0x234a5dcc3f90b32)) (q (w 0x1b0c3568391148a 0xac41b282d108de 0x1d443a6899f0eee 0x22a447c890d0c3a) (w 0x223444887cb0f86 0x17745928b2701ee 0xfe45dc87310e3a 0x234e26d85990e26)))) (q (q (q (w 0x234a522c4ef0e1d 0x258c12983f916e2 0x248c04a896b0d2a 0x2b4e569826291a7) (w 0x24aa5dcc13b02e5 0x13f407380f715a6 0x149c44687cb1102 0x1341fc8721027e)) (q (w 0x9e44a24bd989b6 0x5ac12e86c70d92 0x2c943108bd90c3a 0x22343e588a9102a) (w 0x1bfc3bb86f3173a 0x2114129813f06a6 0x177438e88950f8e 0x2c9c44887c3121a))) (q (q (w 0x72a363c3f909b6 0x39c0fb8b8b16a2 0xb6c4ea817102e6 0x1edc13189450f6a) (w 0x11041cf88750f5e 0x166c2cb858d1256 0x1ddc35386c70b16 0xd4c1d486ff062a)) (q (w 0x94c5ce813f13ca 0x25a43cd8923009a 0x1f942ee871d0f4a 0x1f0c486888d0f96) (w 0x22543e388451122 0x1d2451084db164e 0xfe4469809512c6 0x8b432d89668f5f)))))) (q (q (q (q (q (w 0x7fc4d949d5844a 0x2d460d384489367 0x1e4a5c5c8f30fd1 0x136c5934bd98e76) (w 0xd5437c834c97f3 0xea45ec896c869b 0x22543e38845069a 0x136c09f87210a4e)) (q (w 0x276a1aac25312c6 0x2474326820909ee 0x119c4b380cb0cde 0x1dbc22486770d2e) (w 0xe7c37987030e7a 0x24ac1a982db14c6 0x22fc422894504c6 0x2a2c2c5859b0fca))) (q (q (w 0x2e7436387cb0f8e 0x2fe42ee888d112a 0x1ba44b18969027e 0x10141aa871f170e) (w 0x1c942b4842d085e 0x25446987af0e4e 0x94c30983f909e6 0x2564918661009a)) (q (w 0x25844b6854712fd 0xb6412e8bd906ab 0x1c9404a89230cc2 0x10be5fd832a885b) (w 0x2e9a363c05b02e9 0x2bfc5cf442d885a 0x146c1fc8413090e 0x94c216835b142e)))) (q (q (q (w 0x2544918661009a 0x2582216c7270e4a 0x151c4b147af812a 0x10b6392842d0f5e) (w 0x258a3e3c3df0cad 0x16c422448d38bba 0x1454289845f12ff 0x25fe2e1897e973f)) (q (w 0x35c00580290a22 0x151c272853b173e 0x234c601c04d081a 0x139429d48d38ba6) (w 0x19b45fa8624980b 0x1b243124c0d894e 0x2e7638e8b9c981f 0x94c203896307f2))) (q (q (w 0x1c641944c1191a6 0x209459d8a5912ce 0x1ed430087b70892 0xecc02d8003126a) (w 0x5d409881370276 0x20cc3f48353069e 0x1f2c3e087c3107a 0x189445488ab115a)) (q (w 0x129c20684e51806 0x257c38f830d01ea 0x24ac4ab896912c6 0x1e9402682530f8a) (w 0x258a3dac25d11a6 0x1ed42e389eb09ca 0xd845ce8c11009a 0x234c12983f90e56))))) (q (q (q (q (w 0x1ed6491842d0f5e 0x1ede4ab8b9512c5 0x94c1fc87b50a8e 0x2e423dac7af1246) (w 0x1ed451047c18e42 0x27fa3dac42d0e92 0x209612e835b1622 0x2882469c4051569)) (q (w 0x13446949eb8e92 0x151c2728b9e91a7 0x2e4c4b44a598826 0x2964206896312be) (w 0x13455887a511a6 0x10b43d787b513d6 0x1574395442d9246 0x10b4412894493d7))) (q (q (w 0x1343d787b51562 0x145c010800a885b 0xd0c14a870d0632 0x2ac44ff8239056a) (w 0x2966274800a8f6b 0x2ac41a1870f047a 0x2b4c2e787b51662 0x15742098443088e)) (q (w 0x27fc39583730a8e 0x134558825d06b6 0x1ed6454862086e7 0x10b430983731289) (w 0x149c3828352956b 0xf1c066828495a7 0x14542c581c50386 0x1e5c39187a10a26)))) (q (q (q (w 0x19841fc87090e8e 0x11fc223842d1246 0x70e0268413090e 0x1c920e2c3ef0cb5) (w 0x1a8c37387ad06aa 0x1e64274800b038a 0xce41d381c30e1e 0x2544918661065e)) (q (w 0x184c21683731562 0xb6416d82a1053a 0x121c23f844305a6 0x70e02688d30826) (w 0x1e6400581c5157d 0xd0c38582858632 0x11fc2218ab10c26 0xcbe3938413090e))) (q (q (w 0x2afe0058247157d 0x110c387879909d2 0x1c9c209848708fe 0x234c0e1832f066a) (w 0x184c14e82d905a6 0xcd60268661085a 0x2b4a59dc7050a4d 0x2b4e390883d111a)) (q (w 0xcd43a387a1169d 0x70c393832f044a 0x248c330825307f2 0xa74309842d06e6) (w 0x111c16982d90542 0x70e02688d30826 0x151c2728aab074d 0x10b402681c3081a))))))))) (q (q (q (q (q (q (q (q (w 0x2b320e1c2a1053a 0x22b40ac8627092a 0x1fa438787c30632 0x1f1422481730af6) (w 0x1942c5845f025a 0x257c28985150a76 0x151c2728aab1546 0x1984309840d1702)) (q (w 0x134558842d1246 0xb4c16c829d156a 0x1e5c1aa432f91a6 0x121c04a86610e46) (w 0xcd6491804d0826 0x1c2c18c8799157d 0xd563938341068e 0xa1638583310509))) (q (q (w 0x1c2437387990f59 0xac12385150d46 0x19543738b4e8f87 0x2c12684e90a2a) (w 0xa141a282250f86 0xfe41aa83350e4a 0x2ac4491866104a6 0xa74309842d06e6)) (q (w 0x110c0e182d305b2 0xcbc209848708fe 0x5ca0e1c04d11a6 0x70c131428580ca) (w 0x10b4026861306e6 0x1eb204ac09512c2 0x3e40ba41c38ee2 0x8b43388276865f)))) (q (q (q (w 0xd56555892a866b 0x2aa44b54373809a 0x13942a3830d06e6 0xdcc398896a86e7) (w 0x1ebc2168923081a 0x1f0e0d181ca86e7 0x134209855d1571 0xfe41b987b68fd3)) (q (w 0xdce04a892304a6 0x1d423dbc0970199 0x1fc2469c3290dfe 0x151c57647f191ea) (w 0x2c0a3f4c7e9080e 0x189c07c80530b3a 0x1962551c16f02e6 0x10844b3816b16ca))) (q (q (w 0x1d341e386770cf2 0x129c551861716d2 0x23e43f4840512be 0x1f9441888651152) (w 0x2b4c55487cb1256 0x175437e84e30bb6 0xfe45aa87c1027e 0xc343d7892304a6)) (q (w 0x5ae216896b0e2a 0x3d42d0838d148d 0x1fa41aa84a70f8a 0x10342a384e512be) (w 0x25a40b58963080e 0x25b44b587a10e2a 0x1ebc2168923009a 0x18920b5c30d06e6))))) (q (q (q (q (w 0x17741aac523146a 0x1086605817286e7 0x1caa3d7c68f0cad 0x160430647cb9432) (w 0x25523f4c4870f0a 0x255a4aac94b0bba 0x1e6204ac09502d6 0x1a544b5416b8776)) (q (w 0x22d204ac42d012a 0x10b631080e71742 0x1c54481883911a5 0x291e1ae89568d2b) (w 0x2aae2b08aa38e56 0x2642664ab1812a 0x31e10d80c7019e 0x2dda55aca470129))) (q (q (w 0x1894027806303ee 0x242443288a917a2 0x2fe42ee84a7111a 0x25144b1895f12d2) (w 0x98c16989611442 0x11fc1fc87a5104a 0x159c2aa84130916 0x25402689f90e56)) (q (w 0x2ac455a895712d6 0x2ac65238726904b 0x13c2412c095104a 0x26f45e84ab981c6) (w 0x166c5924abf97f2 0x257c55f8968959b 0x2584510894512c6 0x1c6c5664abf8f4a)))) (q (q (q (w 0x24c62cd8930959b 0x2882576c5550e55 0x21ac472889317f2 0x1d4064486b883e) (w 0x2d3e278870e964b 0x1caa566c1011599 0x159c3954b558ac2 0x205c19a895e96cb)) (q (w 0xe04193883311fa 0x11142bb869f0eda 0x7ac0c6860f009e 0xc2c18e80e101b6) (w 0x191418f82530e1e 0x1b1432941eb845a 0x2074463877716b2 0x21b447988b3121a))) (q (q (w 0x1c7c253850110d2 0x257c5b589690ce2 0x1b1611686450e36 0x184c12981eb0e5e) (w 0x195a0f5c5d30e36 0x1a5c59a881d9706 0x9241f9865a9067 0x1cf4387831d000e)) (q (w 0x259c436c8330892 0xfe4299853703d6 0xb6c150829d063e 0x7ae026826305b2) (w 0x21b45acc4eb0891 0x178c49a486d9066 0x1c3c39786c516d3 0x14ec0a8814d063a)))))) (q (q (q (q (q (w 0x1402362c31f04a6 0xc3438f83b5165a 0x257c4b48935094e 0x7ac362853503e6) (w 0x2b44436896705b2 0xb6c18f829d0542 0x94c1fc804d04c6 0x1c943cd87a51442)) (q (w 0x7ae2aa872b06be 0x22b41078b690c49 0x21a42cd88f31256 0x19c4253841f17ee) (w 0x257c5b5896712d2 0xfe40f581f71442 0x1c94568886d0f4a 0x134131829d0542))) (q (q (w 0xc7c2aa872b06be 0x1b16484881483d7 0x7ac4b0483d907a 0x98c150872515a2) (w 0x1554395835f009a 0x1cac1af8945063e 0x209404a8555081a 0x2b463d286e883d7)) (q (w 0x32c32d80230491 0x21ac48e83c716d6 0x2afc4b0804f00c6 0x257c4b18265063e) (w 0xdcc0a2893490d7 0x299a1b9c1f7042a 0x266404f8abf89d2 0x33c066818700ea)))) (q (q (q (w 0x11fc22183f906e6 0xbbc5cd43738916 0x2d541b9891d00c6 0x129c339886b0ac2) (w 0x94c4b1895f12d2 0x104c245847f07f2 0x99413182d3053a 0xed45024373809a)) (q (w 0x25840f9893510d7 0x15840c4818312c6 0x2b441b987270e4a 0x99413182d305b2) (w 0x104c245847f090e 0x6a45a74373809a 0x1db434c82a306f6 0x22e432187070e5e))) (q (q (w 0x72c220887511e2 0x165c0fb839915aa 0x259c495858b0b1a 0x14045b0861d0c4a) (w 0x219444088a911de 0x223444a89091166 0xc3438d84db17f2 0x177438e825d094e)) (q (w 0x25144af896912c2 0x2d5439387a512c6 0x19841fc8373141a 0x11ac2238825012a) (w 0xdce02681eb0826 0xdcc5108aff12d9 0x1340f58413090e 0x69c0e541eb8cc2))))) (q (q (q (q (w 0x24d41078ade86e7 0xd4c495812d028a 0x22cc440884516c2 0x2fe444688951212) (w 0x258438e830d09b6 0xb644d68a2112c6 0x1e6c131829d05b6 0x1cac392835f170e)) (q (w 0x94c0f584070ace 0x254309804d07f2 0x1c8456b41eb904a 0x166c53e8b60904b) (w 0x38c387487589b6 0x7ac4b54895835e 0xe340808bb083d7 0x208c14d49998e2a))) (q (q (w 0x2aec356482391ee 0x29f633c874c940b 0x3843a38ab90e1d 0x2ae656f81ed06ee) (w 0x6ba568c55512c5 0x258c29d84eb09da 0xb640f981f5041e 0xd7c13182a105b6)) (q (w 0x2b460268ad10e56 0x2542e985dd126a 0x2664528892a95af 0x2b2c387830b01c2) (w 0xb6449a8ad10a66 0xd7c13182a105b6 0x1d2402685550e56 0x29464b18599063e)))) (q (q (q (w 0xe1423782d11409 0x1ddc4cf82b10d86 0x24343a687510c3a 0x242447988f91152) (w 0x1c745fc888d1122 0x11be2cc87310e2a 0x2942361c5670825 0x2541fc8ad708de)) (q (w 0x2d544b0489183d6 0x2b463a3889494a3 0x2b46568858716b5 0x7d40f980e1041e) (w 0x24d415082db05b2 0x134528835f04c6 0x2b3c4b04a51863e 0x2b044b04ad78aaa))) (q (q (w 0x1834209857f0ace 0x121c309804d15ae 0x2cb61af8b5495af 0x1d2404a8ad714a1) (w 0x2b3a448c89103d6 0xc745864a51881a 0x1c7c2ee8b8e959f 0x24e40a88979061a)) (q (w 0x24e609683f904a6 0x23e428c858b0e99 0x2234500890907de 0xfe42ee8523126a) (w 0x258c09687310e2a 0x11fc37386770d46 0x2e1c3a484130886 0x2b22373c177009a))))))) (q (q (q (q (q (q (w 0x26b4373840d09ca 0x1eb414e82a105b2 0x2d541af8b8704c6 0x184c330804d0ac2) (w 0xc7c0f58749012a 0x1d1c5a746e79122 0x7c418e8ad1034e 0xb6449a81510296)) (q (w 0x5ec13182a105b6 0x2b2618f874906be 0xdf61be837b0e1d 0xdf40f8837506f1) (w 0xde60a584f1159e 0x24ea237c5dd08dd 0x111c245846f06f2 0x15542b3817d0826))) (q (q (w 0x1b9c49c8ac90e56 0x1d2404a804d07f2 0x5f6448831f03d6 0x1cac18e835f17b5) (w 0x15fc2b3814b0e1e 0x1fa430684130c22 0xde60268537090e 0x5f229bc35f16c9)) (q (w 0x254309889106f2 0xc345b1417d863e 0x5f60be81eb04a6 0xde6340838b0e9d) (w 0x25b22bfc12d1049 0x83c55c417d82fa 0x4b40a289331286 0xfe412988251332)))) (q (q (q (w 0x262426d831f0e92 0x1872308c30d1306 0x177c50186e7946a 0x222445986948fd3) (w 0x22465b081011113 0x209249cc4a70fd1 0x2040c6812d061a 0x2b5449c895f0ace)) (q (w 0x8040fd891d1256 0x177c4b48bad03ee 0x1341fc825309b6 0x16640be87a1012a) (w 0x2c9249cc96303d6 0xdc41d249838126 0x5ae3a1816a86e3 0x68c501c0790015))) (q (q (w 0xb6c05a4ab98316 0xd7c0428194816b 0x2b540e54ac98ace 0x180c2bb8583124e) (w 0x12fc22487410f32 0xb6c16c83a5019e 0x20414e82a105a6 0x2b3e56482628c07)) (q (w 0x13f2568c04d15aa 0x180c56780e71112 0x254330804d080a 0x166438a831f0e92) (w 0x180c568488983d6 0x166444888888c07 0x249a444c4db03d6 0x222410a821b1122))))) (q (q (q (q (w 0x136c0f58599012a 0xf1c5858b6a9113 0x240c4418ac909f2 0x22cc47e8ad5041e) (w 0x21d445888ab1256 0x136c2cc87150c4e 0x2b441c6892a9107 0x24744af82151112)) (q (w 0x98c44184ad094e 0x7ac04a804d05b2 0x342441c969126a 0x1cac21e8463170e) (w 0x10142b380810892 0x129c48e895f042a 0x22ac3138495095a 0x1cbc3a088fb11fa))) (q (q (w 0x198402688830f32 0x136c0f58599012a 0x24aa441c969126a 0x134444838d0c06) (w 0x7ac3a480950cc2 0x7ca301c405063e 0x15fe16c830d0afe 0x2d4103892b15a2)) (q (w 0x94c2028603123a 0x136c04a804d07f2 0x2d644181f7126a 0x149a2bfc2530afd) (w 0x23ec47e8721111e 0x1e640f9872f025a 0x2d34293488989b6 0x2ae2448c72106ae)))) (q (q (q (w 0x7b4070889515aa 0xc341af8891025a 0x22241d4878704c6 0x104c223848b0afe) (w 0x5ac44181f7016a 0x198402683f904a6 0x258c26d8599063e 0x24e449a809503d6)) (q (w 0x2d60be87a112d2 0x22a4484888d16e9 0x180c48e84ad0c3a 0x121c5d6841303ee) (w 0x258c4b480b50ba6 0x1341fc85991272 0x2d60be87a103d6 0x2b4c28a890915e1))) (q (q (w 0x144a2bfc12d02ee 0x7cc0c2820f0b9e 0x177c0a28b8e830b 0x1c242bf8185126a) (w 0x121c25386730f32 0x104c4af8443088e 0xa7416d82d9135a 0x2834131830d0e42)) (q (w 0x15845aa835f170e 0x94c4b1896112d2 0x184c330804d07f2 0x1e840f58749012a) (w 0x1caa05ac0b502fa 0xb64131818586be 0x2b0456387988aff 0xd7c13182d914a2)))))) (q (q (q (q (q (w 0x19840268b5509ca 0x15540f587490c26 0x71a301c40d012a 0x24ac14e809b074a) (w 0x2a9c4cc82630362 0xd7c0bb817b029a 0x1d0c395853b0892 0x27dc3cc87090e82)) (q (w 0xc342aa831f0e92 0xe962cc85550afe 0x13c03180c71239 0x98c5e8892b05b6) (w 0x2e1c506830b1332 0x21a4395870f06be 0x129c30e88ad11e6 0x1e14299896912be))) (q (q (w 0x25842cc83a50ba6 0x101c2aa840d0c06 0xfe40be87a1016a 0x2543098661009a) (w 0xd7439540b583d6 0x2542aa8aa2818f 0x2d455a417d816a 0x15fe4818a7c874b)) (q (w 0x2daa05ac0b512ad 0x19dc1e386038cae 0x23e4440874d09f2 0x1cc4593888d1212) (w 0x159c1fc84db12da 0x258c3898599018e 0x7ac0be8095016a 0x8944d489668e87)))) (q (q (q (w 0x1c2c5008343048e 0xb64107879903e6 0x1c4c3a482a3074e 0xc64501416b82d6) (w 0x98c1a182950f0b 0x5ac14e82b9056a 0x26441a0416b93f2 0x1fa449a816b13fe)) (q (w 0x258c4b4895f094e 0xfe42cc87430f42 0x27e41d281eb0cc2 0x159c209848b090e) (w 0x5f404a80b5018e 0xe945aa8961009a 0xd7c39340b5812a 0x254026816b84c6))) (q (q (w 0x1584392417d816a 0x1d0e5ff8658874b 0x1c923c3c3a512c1 0x2dfc3cb84870d86) (w 0x258c23789568d87 0xfe4393855506ba 0x25405a87870e4a 0x18444ae47e983d6)) (q (w 0x111c243872706ba 0x1c942aa85670826 0x1b0c3c385990fd2 0x5f416d82d9074a) (w 0x184c04a81eb016a 0x1c9204ac661009a 0x5f64c780b58aca 0x5f436182d902d5))))) (q (q (q (q (w 0x158c4b2416b809a 0x121c392841302fb 0x98c16c8b7f0f2e 0x2dc44ab41eb809a) (w 0x1564491896312c2 0x94c39283f912ca 0x1b0e2b187248c23 0x2540f58a8b0c21)) (q (w 0x15344b241eb8cc2 0x2540f587250c23 0x198404a816b12da 0x7bc2458b5082d7) (w 0x19620f5c9e703e6 0x31a330c65b08c2 0x2e6421147878aca 0x1e5e03283cd04f2))) (q (q (w 0x13e23f4c3c70a31 0xf343ab88839752 0x1ee03d843c9113 0x25b43d1809512c9) (w 0x16944cc416b82d6 0x22562b4872a9123 0x2eda458c20f1591 0x193a47dc38d0b4a)) (q (w 0x257619589398e06 0x194c38184f70655 0x20c445f874d0c9e 0x19bc116871511f2) (w 0x2ea43a849918cf2 0xe3408085a513ea 0x151c39549998e2a 0x10342028568935b)))) (q (q (q (w 0x19cc032827893cf 0x27e654d86ce93ef 0x13f2501c0a9019d 0x1eac3934a0d8b4a) (w 0x2a6e594842694a3 0x1d3c553caad1185 0x17dc29c4aad8ca6 0x13ac2f98538956b)) (q (w 0x2b06276853c9573 0x13f2362c6c51119 0x247a446c9a3143a 0x13fa48fc06500be) (w 0x259c5b58a1d8e2e 0x2b3e2b1872a958f 0x1cc42d28be70ea1 0x1afa568c0f70e26))) (q (q (w 0x26f42114ad38912 0x2b5e47988e095ab 0x14aa578c5ed1341 0x210c44983570e0a) (w 0x2c2e1da81450bda 0x1932461c8f31185 0x286c48348f394f2 0x286e33c874e920f)) (q (w 0x29e61e686791559 0x1d52556c41d0ca5 0x1ca2592c653154e 0x23944624b298aca) (w 0x64c00e818e918b 0x23963d5872c803b 0x1b5c434cad710d1 0x2b5e03184ab084e)))))))) (q (q (q (q (q (q (q (w 0x94c5adc3f90ccd 0x2da626c852696c7 0x268a5b8c1a506fd 0x1a2c3b44b7795ea) (w 0x17b45bb8af096ff 0x199a5bbc721028a 0x174c0f94b8f8086 0x2e4e1e384269723)) (q (w 0xa5cac4ab084d 0x17e429f42c38586 0x2e6e03184269733 0x10ea5cec2a1074d) (w 0x140b04b9f8816 0x1cbc3b64161800e 0x2bd42924ba18cee 0x2eb6055849295eb))) (q (q (w 0x56e0af800902b5 0x1f1a0afc71314f1 0x40450647c78d1a 0x136c4464a798e36) (w 0x2ec615b8658911b 0x24745e8c2ef12d1 0x2f9e398815e97b7 0x23923ffc8590ffd)) (q (w 0x158c39648e58aca 0xd441d487948e5b 0x21725fcc6ff0e5e 0x2c861ec84411642) (w 0x2de415183bb0f29 0x30462f6899e9807 0x304e01182bb0499 0x3824ecc49113b1)))) (q (q (q (w 0x55c52640e186f6 0x29360398a9c86f7 0x260a54ec71b17a9 0x1c4c50649838436) (w 0x2c2e38f8b0a941b 0x27925eac71d1821 0x40447d49e58e3e 0x7ae10981ea91f7)) (q (w 0x26a25f3c66d17cd 0x17ac23b49a98e22 0x2c0638f8b0088ef 0x2dca3cbc6710f2d) (w 0x1c445924b738e26 0x2b5e1778ad6964b 0x2fe20afc66d02bd 0x1eec0014bf98dea))) (q (q (w 0x1ece3d980028f77 0x352001c7b90005 0x1f6c06a47b98fb2 0x3563ee80d48fb3) (w 0xa6a3edc8210535 0x21c4220429b904e 0x208643984408fbb 0x1102413c8770881)) (q (w 0x21ec220487190f2 0x11f643e847c8883 0x15d2439c8990ae9 0x226c2ba4877913a) (w 0x21e645c86428aeb 0x190a43dc8bd0c85 0x22ec321487d916e 0x226647687068c87))))) (q (q (q (q (w 0x1fea383c8ef0e0d 0x24243dc47fb9212 0x11f6484847c8f73 0x1f62439c90910e5) (w 0x23f444c47d991fa 0x1fb645987ec9133 0x21da3fec8b30ff9 0x21643eb48779166)) (q (w 0x35642c80d48faf 0x1f6a42cc8f510bd 0x23d43ee47db91ea 0x1ece47b87b28fbb) (w 0x21f2410c8f71041 0x23c43e7485f91ee 0x1f8647887e08f9f 0x203a404c8f11011))) (q (q (w 0x23c442e480f91e2 0x2186478886090bb 0xa43cc8f110f1 0x235c14d400391ae) (w 0x209e46b88268537 0x1fd23eac8a70fa9 0x229c43f47f5914e 0x1eee45387ba90fb)) (q (w 0x2152438c8a710e1 0x215c405485590ae 0x1fde42b87f69017 0x213a409c8571025) (w 0x215c402484f90ae 0x11de38e8476900b 0x29a42bc67315ad 0x8b44ae40a7800a)))) (q (q (q (w 0x226e116865290ff 0x22761168a43064d 0x932453c3e50015 0x26bc44e48b3803e) (w 0xc9a44ec71914de 0x23fc3e488c31272 0x19bc33c874f120a 0x286a45bc715045a)) (q (w 0x211c1a848b98e22 0x1daa45ec9131177 0x1c2434f88d7857e 0x6dc3a648ed88c2) (w 0x1ffc4e581db1172 0xed457889131216 0x23be33c87310bda 0x1944155845514b9))) (q (q (w 0xff45d948f18c9e 0x23d6292852309c6 0x268a477c71111dd 0x231432748f793ca) (w 0xc9c37d883711fb 0x8b438c866f116e 0x22de45b86ff0cf2 0xf5a484c027067d)) (q (w 0x304c0e843d790b6 0x1bec3a6495d868e 0x1c444d789cb0c9e 0x137c26e8b029437) (w 0x2b5e07b847a9487 0x2a0a608c4a7084d 0x11ea60ac59b01ee 0x30660ba8c17817e)))))) (q (q (q (q (q (w 0x109a60dc59b01ee 0x128c5f84be197c2 0x8943284c1d8cf6 0x13e40738701068e) (w 0x1a7a60fc71708f6 0x26bc60f4c21857a 0x2a641944c1f9462 0x2f9254cca6f1462)) (q (w 0x1e525dbcbb70dfe 0x4c45d94be58e76 0x2a4e2eb8a929847 0x309624d84a30881) (w 0x309e13c834b02e1 0x1b2461287370eed 0x1c2c3b64c298c32 0x25c04c83450d3e))) (q (q (w 0x1b32615c1d11826 0x175c3ba88710cf6 0x20a4614861d0bc2 0x23c2614c3ad09f6) (w 0xc4c133877b0bc2 0xd441a686ff0e06 0x30ac2c58c291526 0x1b0413280e702ca)) (q (w 0x1dfa478c2ed05d2 0xd32616c6190d92 0x1882136c17104da 0xc5c5b845d98bb2) (w 0x5cc1a58278985f 0x30ce189883a9863 0x30d613b834f045e 0x30de36a87750c49)))) (q (q (q (w 0x8bc12b80ed1075 0x9ec13c8c270452 0x18042758b2e984f 0x5540724b2f8e7a) (w 0x68c18c8c3989da 0x1fbc6184c3b821e 0x23a461b4c31903e 0x2c0a618cc31116a)) (q (w 0x13f261bc22f0cf6 0x1a9c61b4c3d8c2e 0x30fe52184f8986f 0x9e4117864b04ae) (w 0xb0a620c71704f6 0x5cc07d80ed0276 0x3b40b74c4382ea 0x1441614c458262))) (q (q (w 0x31146218c4780b2 0x165c2f08440988b 0x312661286270c4a 0x289c3104c4b988a) (w 0x31362c685d71526 0x1b5433d86a70881 0x309445788e30dae 0xd42627cc451896)) (q (w 0x13ec16183130262 0x8bc114825704aa 0xd42628c27b04f2 0x31560988c53862a) (w 0x311e62a8c4718a1 0x27044568c491036 0x313c3f287eb1716 0x2e2e2c684f8915b))))) (q (q (q (q (w 0x313e2c685d70c41 0x2a3e36b858b151d 0x5ba2ecc58d0bb1 0xb0c097c0ed025e) (w 0x27ec4d584fc98a3 0x188445588a91462 0x1c1437b835098af 0x1f9451889c109fa)) (q (w 0x316609b816f0fce 0x316e07382250689 0x312262ec73f0ed5 0x31446124c49989e) (w 0x8444954c518bb2 0x49c0054c5f923a 0xed42f1877e98c3 0x211c40f8c4698c7))) (q (q (w 0x4942894c478882 0x11943b54c658b8e 0x31a620189b898cf 0x144a635c5c31491) (w 0x3a43dd4c6d824e 0x186c6148c2c98df 0x1b345d08776985b 0x163430b84410d4e)) (q (w 0x30a427d858b0b2e 0xd3a5d0cc2d075a 0x165c52e4c298dfe 0x1dec30e86a70e72) (w 0x109a549ca930efe 0xd4a616c065079a 0x95c6194c7184ae 0x9b41a6835101f6)))) (q (q (q (w 0x19dc366426d98aa 0x31ce25186269867 0x5ca1d7c3af0ef5 0x308a09ac051026a) (w 0x101c29c4c238276 0x318a63ac4e50a8a 0xd42607c5e3181e 0x185c23d4c77826e)) (q (w 0x1c7c5d088f11526 0x7dc38b82ed05d2 0x4dc1da826c91e3 0x27ec3f24ba18e3e) (w 0x211c4fd89e298f3 0x189a4f1c8b51152 0x1cc445c4c7b8b32 0x31fe424839098fb))) (q (q (w 0x320e1b48c818fb6 0x321633c85991435 0x321e07d80ed1765 0xd4c27e8bdf04ae) (w 0x322637f86fd0e6a 0x32243a883651901 0x175c623426d84da 0x1b5430e86a70eea)) (q (w 0x311e3ee8c7e8eeb 0xd941dc829b10a5 0x1d5c641874c90a7 0x118c01283f498ff) (w 0x320e09281d10a2e 0x257c09285450a25 0x29fa645c4e51256 0x1cd43a84a7f82ae))))))) (q (q (q (q (w 0xb2c3bc4c8d870e 0xec13b4c8f8592 0x207c3f7805102e6 0x324e07b892a9923) (w 0x32563ee88cd0d11 0xb241638c29191d 0x20b63ed882c9853 0x31944994c8f85e6)) (q (w 0x13942a2853a9267 0x326616e8b10992f 0x9b416482c70699 0x20bc16382f284db) (w 0xf5432587b304ee 0x594098813b08f6 0x9b6155826d02d2 0x2d02325c2c9069d))) (q (q (w 0x1d3264dc68307a6 0x3276341844d17da 0x327e49a860912d9 0x328602c80fb02e9) (w 0x228c07680e90b51 0x16a644288271766 0x209e09d81310f65 0x228e1a2870b0ed5)) (q (w 0xc4c417882706a5 0x2582413cc8f05e6 0x101c3314ca39916 0x329e0328424994b) (w 0x32a634282a90e9d 0x1092655cbed0e9d 0xac0054cad892e 0x1a145918ca8995f)))) (q (q (q (w 0x8442a28c829963 0x320e272839f18ca 0x1446488c5b02e9 0x1445dc4c5b8fde) (w 0x5e00b82769773 0x9ea641c5c71905 0x15ca648c22f00b2 0x2582659c4e50a8a)) (q (w 0x174c29f4cb598c2 0x1ce43bc4cb787f2 0x32ee09b83529973 0x292a65ecc690891) (w 0x32f21cec39d0d26 0x13942a285b30b8a 0x1acc2068492997b 0x12e630380ab0972))) (w 0x176409a812f1605 0x5d99942 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(11,89464347758918367367462917),(14,7969822190145161576581),(61,7969930299079092543621),(74,13356032097),(83,4422080338314117699579800034803847),(90,17181712537),(91,66497856775238581375606917),(95,2793753),(96,15385107025613780828180),(97,756683907134595081),(98,76774980683611986398986382),(99,14496997529),(106,130869245464505973024653331),(108,2695479),(110,1265564827779727392),(112,12081062043),(148,4685909890618882252825),(151,10330559504839942021139),(154,10330361346456337719303),(173,117658348617879),(175,309521886228262385869476298788),(176,117658348609669),(181,13356032126),(190,14564270176),(194,14496899225),(208,1270082716897075218),(213,9224371956933029240979),(214,139103590260900),(224,703187724824897537175839735820),(225,1157563658807279743),(226,125908376912005),(244,1396185706023608345),(245,68009604521225754697244822),(289,828761848849604741),(293,1026924631305814181),(310,704092804306304726699915561696071417625991809824434572212055786498602295821017104),(318,8855464037675323433001),(321,14093884494344268267571),(322,10330505466592283009046),(333,220455974060076),(353,224851335888900),(381,810733700538114069),(402,1387141674136010772),(406,3137905),(407,10330415389651463372805),(410,89464237222577360865640456),(422,170428463366166),(426,29319919505397767626555414),(437,15385107004170954899476),(440,1135011022027194523),(441,66499000599473590939918484),(444,114852565098911132782338093),(445,9408812373322373521543),(446,14094393499),(460,139100905914525),(462,9445881522748665536685),(464,139103053660317),(466,17181614233),(471,115457101795695840444506143),(491,14315051745353585434628),(528,1481701871268839432),(534,45036065872384181066211336),(535,10367592616121956859924),(544,224306412503116),(567,38388006895679902000398389),(571,14094852773211485626383),(573,1531274456545656852),(574,124825649582289029129879566),(604,1085485721589112977),(615,102762974748764479068676164),(637,224854020571180),(640,99136086627470547662479430),(657,1540282755446259734),(660,1265563178176659478),(667,13490266265),(697,972895731106521238),(698,126941712488478997090025498),(703,129359674934286682879205468),(724,2515249074903823188992562502352900),(748,58491711129411381048551171695594168345),(769,1062959476376248389),(776,14564384864),(801,27112800355),(805,11437512777947031134246),(816,15369609380),(842,15790975927630359339028),(846,213856219611140),(865,17181712585),(866,2810153),(867,10330505461644010881029),(872,111229919670204060412805168),(880,9482761486899036364936),(883,1544788004811014224),(899,129359564235807841105625138),(918,140752589496504),(929,8707894643667500597445),(942,92363875885065),(954,2654557679226671121312918853300439094050266037833871728665),(962,6678527591935158329478),(963,15100977305),(971,250089580302853539526126911513),(983,132506520682669),(984,15348159470078624317476),(985,216055242866692),(986,1855536379099578400),(987,62870636653085369849487502),(988,124824616366432827151122451),(989,222652312633348),(990,7748447747163028619411),(991,1157550457016516708),(992,3468379737511440990233),(993,66497856775239681491239059),(994,85768416796697),(995,132506520756425),(996,3547445),(997,12348719176),(999,3252489),(1002,3318031),(1003,3547409),(1004,126033542186047456325828627),(1005,213858904293420),(1006,213861052039244),(1008,3252501),(1012,990910679572709445),(1014,3514649),(1015,3547417),(1016,3186971),(1018,3318043),(1019,3350811),(1020,3514653),(1021,3383583),(1022,3514655),(1023,3547423),(1026,3350817),(1028,3252517),(1029,3350821),(1031,3252519),(1033,3350823),(1036,3449129),(1037,3481897),(1038,8707894626073166807205),(1039,3547433),(1040,216060075294796),(1041,216057927548972),(1042,3210102802481169088534),(1043,51509978438312100810646644203590909956),(1044,222105241501740),(1045,990910679707459732),(1046,167679415926828),(1049,9335083938323723813032),(1050,2810165),(1053,2140029502323630850052),(1054,2548009),(1056,3137847),(1059,3547447),(1063,3350845),(1065,4648863266889523363870),(1066,3350847),(1067,4169450589554852831249),(1068,3187015),(1070,3252549),(1071,26374602851),(1072,3252551),(1076,3023177),(1077,69824827531295),(1078,42041480570875498275222456315264991400),(1080,222657145061452),(1081,124826092304153396034289690),(1082,29319661241973535297241117),(1083,129661795582611912733114394),(1084,26643038307),(1085,27381235811),(1086,3318097),(1087,7221300425027028199148616788811796),(1089,14056941452306693111876),(1090,217709342736460),(1092,2535588435190296797492960519856188),(1094,292188911588520833979833827348),(1096,562996686222671901),(1098,8265105231903792234648),(1100,126035018231867610875183154),(1101,881448370804924729786653646889),(1102,126034354072493372836585513),(1105,77380587498732848476881044),(1107,959377234770149510),(1110,11601985144105667080980045899263898436048485875737),(1112,7416352313389977116820),(1113,1026915284316102793),(1115,4612194980714644938793),(1116,14020088513050473963580),(1117,1950123513998622742),(1118,1724943532630097942),(1120,77380144857950868125048966),(1121,3449189),(1122,3481957),(1129,940927521757207821935511511060),(1131,9445872513899875238061),(1137,3481969),(1138,132506252148889),(1141,124826092412252981700476978),(1142,633901773527709959895014596805),(1143,2576175538829464527156951057145878),(1144,389119630621336617299488242287822589257073462649175897538873768114004600632441186092077817881),(1145,103065206253218178899132484),(1146,983027758704023976658423955460),(1147,38387748627752071184498710),(1149,563017029335293981),(1150,128452648465125391567962148),(1155,3137877),(1156,6936804533563976491141),(1162,5608458756888971116553),(1165,2433305),(1167,900799093062967305),(1172,3210116313278843133972),(1176,9297861642867715055701),(1177,628950012485016626968080138268),(1180,107598678076773038303895588),(1194,9371909852130196578344),(1196,12986944728738600034329),(1197,103915996954781),(1198,4624934140076169162931527503552660),(1215,139103053717710),(1217,7674552683927042113669),(1224,1020100375804530819952653279273),(1228,4612235505416387600413),(1229,2892057),(1230,6936804533563372576901),(1231,14093884498194169839678),(1232,1720444885033271327),(1233,12618104422856248696854),(1234,6383316631413488566420),(1235,940937193163764747767149928516),(1236,37783101282031965672382500),(1237,1720444882952806462),(1238,14430150840),(1239,3416421),(1240,28412966809682178847457288),(1241,3579060201952221798408),(1242,93091568137790504300855321),(1243,1387155418501259289),(1244,9408812373322977894598),(1245,3383639),(1246,2810185),(1247,1481735960290443286),(1248,3383607),(1249,2547993),(1250,35665599313605074752815124),(1251,35666447904376407380402198),(1252,1720444885033295903),(1253,3416445),(1254,1715924790516776992),(1255,309521886338974382107604516944),(1256,309521886338974382107604516896),(1257,7564052382712138514580),(1258,107755696627749),(1259,51510160950290692963499418086367346692),(1260,131401304367238),(1261,1261055726567235604),(1262,544759509646406076895413289100),(1263,2810137),(1264,2393557092255444932944096265420817),(1265,13023973338069114273814),(1266,1544804497485185046),(1267,8265118742703144231064),(1268,1540282755446104086),(1269,14295834808),(1270,77380587570808037050065044),(1271,1396180759832076310),(1272,1396163717401845791),(1273,1153061709319864540),(1274,12544308438262644121620),(1275,89464679944432381115809817),(1276,2576168112700828914875934930616368),(1277,3383679),(1278,3137917),(1279,6936804533563372503174),(1280,87421443301508),(1281,62870636662092569238446216),(1282,4132570614954423861292),(1283,7969952822025367494789),(1284,2535603292889062664220725840937040),(1285,93091568025196665124397081),(1286,12544348966810663755796),(1287,140204713017564),(1288,14496997545),(1289,17249050720),(1290,17247993952),(1291,14564270164),(1292,14563311688),(1293,126035128867289459990429732),(1294,12544240880419607183380),(1295,17249067132),(1296,17248010364),(1297,1148557008301686972),(1298,2892087),(1299,3137889),(1300,1724931989905735712),(1301,17114833112),(1302,3121461),(1303,107598678058756989319151652),(1304,3416405),(1305,2892117),(1306,2892119),(1307,14430052518),(1308,3514721),(1309,12415467544),(1310,3449173),(1311,8302007728900404404374),(1312,14093884494345342271571),(1313,3136320334185749331972),(1314,137453651771539),(1315,12416393268),(1316,8117540287063797637321),(1317,1153061709319864508),(1318,905324691983769735),(1319,65288783377165564008005660),(1320,16175079608),(1321,837769048171552933),(1322,7969952819276588228756),(1323,9445872508951536042172),(1324,117112149426308),(1325,1855536379099480096),(1326,3320765255823988736044),(1327,846777897163399315),(1328,959366236432547972),(1329,9445872513898734067869),(1330,65287861030954679275782280),(1331,9335025395928627650708),(1332,995415378712182941),(1333,121510330744989),(1334,972890232944377992),(1335,3416373),(1336,9445872508949925167261),(1337,2793781),(1338,12581201904967103053844),(1339,287227781813447336650000859156),(1340,12544348966810663952413),(1341,2353017036080758018233946767392788),(1342,114852565098911132782731356),(1343,7969961829224622055559),(1344,9445881522747256250525),(1345,287231408959917638049996210196),(1346,3514709),(1347,25692699239112873404039188),(1348,17114833080),(1349,17181352105),(1350,725165861937872926),(1351,7464560635915423406074285655719984),(1352,8302007728899599098006),(1353,4259921471595861738612417798973396529923342380),(1354,9335052421375286984858),(1355,99517815898244),(1356,126034796722293547827896340),(1357,12581147876616525348872),(1358,1387155418031357977),(1359,9445872513899069612189),(1360,121510666289349),(1361,14496768052),(1362,945889557857612051978509598742),(1363,3121509),(1364,37783433305389451108917273),(1365,14295441460),(1366,7220825053633943386419414843031561),(1367,37783433305389451108974621),(1368,17181122612),(1369,114852565098911131708653597),(1370,8302007728900404797638),(1371,121510733430962),(1372,1013430327178879174),(1373,201764276387884),(1374,959353042293112966),(1375,9335025395925070807187),(1376,972895730300797075),(1377,65289410570967669760229521),(1378,106389051217826614903808017),(1379,12544812900794403274772),(1380,905316444572688532),(1381,1157563659545469103),(1382,38386973832974677473402909),(1383,15101141176),(1384,38388006841633956014825497),(1385,1144046262788087982),(1386,12654934849062871531528),(1387,12544200348022021005337),(1388,2531625),(1389,65288783381671362859958405),(1390,1135039063399112876),(1391,5152286701149998147341654684778638),(1392,125908377215140),(1393,117112150016204),(1394,120410617634994),(1395,11363716812595618291732),(1396,83023128215684),(1397,17181253656),(1398,14429913241),(1399,118759336771736),(1400,1720444885033213983),(1401,3449175),(1402,14130737436900431904790),(1403,3449161),(1404,2892105),(1405,13023869734385554604040),(1406,257520848090832965900962103304),(1407,1153061709319880926),(1408,4686022485557972975654),(1409,3320765255821304053764),(1410,1067469673342738564),(1411,1135039062862299332),(1412,76171182140342292813521032),(1413,15643410979491829563423),(1414,9372081016411411398834),(1415,636377653200362270581901926569),(1416,139100905971886),(1417,3023145),(1418,15385147574505182036028),(1419,309521886338924839761984585760),(1420,1130506872711053460),(1421,1860051520645808150),(1422,9298240002968560173189),(1423,15385651979313117823036),(1424,30226466255621554296102916),(1425,107598936367221066481573924),(1426,2535603290470878943056945564057636),(1427,12618144956902162448454),(1428,140752589357209),(1429,12581147876616525365316),(1430,14295572633),(1431,1139531116677685405),(1432,99517816225964),(1433,139103590523076),(1434,139103590523044),(1435,11363577184513824161817),(1436,139102315307155),(1437,12618104419006816870422),(1438,1396180759832076326),(1439,107598678076773038304157764),(1440,1032477055597741123325957677124),(1441,103916332499109),(1442,4686035998008136040479),(1443,103915996954652),(1444,15839567941),(1445,3514711),(1446,2810167),(1447,9224353939235515285650),(1448,927853684095951003),(1449,6936804533562567082116),(1450,14295695513),(1451,89464348029142593159110694),(1452,118211661643980),(1453,1359943),(1454,15975263202941212065817),(1455,139102919475378),(1456,12544222866021097578525),(1457,581671),(1458,13490389145),(1459,12987016787982039982112),(1460,12618523270815733563414),(1461,125357748035653),(1462,1535780805556273184),(1463,1153054011731607725),(1464,75564874335441879278280861),(1465,37783433354950489835978772),(1466,1540282755446382662),(1467,572025877991956511),(1468,140204578291884),(1469,120410953179314),(1470,12987016787981905764384),(1471,9445872513900143747260),(1472,17181630677),(1473,887308094182588581),(1474,137453047898299),(1475,101716705206406),(1476,1540282755446259737),(1477,102762974748767777804927044),(1478,1544799546729873430),(1479,11141193863),(1480,7010483411371250794591),(1481,12101951378660031799304),(1482,99136086640974748669059080),(1483,12987016787982039646225),(1484,9408852906269715513494),(1485,99135754491495030840434705),(1486,1135011021691650204),(1487,972891882211311751),(1488,51513264225816974002882738508966125593),(1489,102762974766782726070222921),(1490,287229897544375165541547163668),(1491,109413085282471),(1492,3121493),(1493,69217054268010726790176788),(1494,71939277558301698171330705),(1495,99135643779503741924089881),(1496,125905961066660),(1497,218254266122244),(1498,1387212594783625241),(1499,4612100396326377136148),(1500,1261030437799796743),(1501,125908914118852),(1502,8855464086055177527368),(1503,109953914445833),(1504,9408830389920510238877),(1505,125907840114852),(1506,114852565098911131373248581),(1507,126035128903311658865688636),(1508,99135643779503741924089864),(1509,1144052860663316653),(1510,67102393593621030745907350),(1511,102266125492391),(1512,131944684003345),(1513,99136086609449551411879961),(1514,14093884498192089202719),(1515,1067469673342738569),(1516,1153061709319880894),(1517,131951059410985),(1518,15368495141),(1519,217707194990636),(1520,257520848017045989605989679112),(1521,17248952446),(1522,1153061709319749822),(1523,314474553079768617940953825316),(1524,4612222006162847604756),(1525,15200680126069894455316),(1526,107598936367221066481573956),(1527,3023201),(1528,279807093712985204193264795680),(1529,139102650851475),(1530,13023869734385554604100),(1531,279804977834523939713378205728),(1532,11438134387407160565782),(1533,2531609),(1534,1391629878721413128),(1535,954875284611965093),(1536,841892318282196381833751724052),(1537,9445881505701738938527),(1538,999917878962200726),(1539,7379454324941129851014),(1540,3481929),(1541,2695449),(1542,279804977834532940315361837088),(1543,7748752016770343722987338221223967),(1544,99136086640987943144554504),(1545,125355601207437),(1546,287231408701640696420439924761),(1547,1265562078530797588),(1548,27808430103891370167140360),(1549,29319587378409656903999496),(1550,279805884676485125121631453216),(1551,8458230325794783761826883509592132),(1552,1080994217999302821),(1553,218254736023556),(1554,1837530776884428881),(1555,3300891422915496355069089850586679305599918088),(1556,14094708658025489899567),(1557,344405636788797412577180640848649682845841),(1558,812120101569144593535388164121),(1559,75564874335441879479607453),(1560,172882219850887984704335052955104422600712),(1561,13577871053491706593360),(1562,28319894894206185771726388019203423350873290506246),(1563,21103786620226387797692412192226426886),(1564,7932901679850289528979),(1565,968373436358566035),(1566,841834289141923650176471539732),(1567,6896306495139112301317400616288260),(1568,3791529596185481388461767649719649466895900680),(1569,15090697706921468829704),(1570,15090697706922072866841),(1571,222852783929030785421197803548),(1572,123323420680539348937646112),(1573,58491711203696246587450639979370512409),(1574,38387748641265069089865760),(1575,12987079838376621940768),(1576,479164097896686299884905385673452372934660),(1577,1396180759831822355),(1578,1396180759831846931),(1579,2576153251072795879983591515750420),(1580,287229897544285093549402431508),(1581,8782748878546405443401636015972359),(1582,1153060607593251003),(1583,88521356574736),(1584,959366236432646278),(1585,14093884494345342296095),(1586,9335025395928627847325),(1587,9445872513899875115196),(1588,9408812373322977894601),(1589,9335025395928628043977),(1590,8117540287063797440645),(1591,14941993317839235235844),(1592,11437512777946494058503),(1593,12987016787981905797152),(1594,122060220833993),(1595,11437512784544167878681),(1596,3137817),(1597,12987070831176964505632),(1598,14020097521898996146236),(1599,7707625169460289786072603707146268),(1600,2250764014361342476316),(1601,626466576583179770894126129297),(1602,1032479775865302696979031826468),(1603,1787975782988161030),(1604,31060366578949081992931228673227797481486666637334),(1605,8117535783462223020060),(1606,14020088509750529450013),(1607,4132331908230449299472),(1608,89464348029139843910148101),(1609,85767611424789),(1610,37480832969667857997201452),(1611,999917329072070806),(1612,1139542110049312935),(1613,1032479775975983161420953591885),(1614,7708197100478817927867838749089869),(1615,122609975935006),(1616,10330559509787811454981),(1617,8117535765863527415836),(1618,15973671113),(1619,99135754491495030974652441),(1620,114852565098911131976998957),(1621,7708197100478817945883887129886780),(1622,99135754568059523376398344),(1623,108312969494662),(1624,7708197100478817927867835863113764),(1625,118211795820694),(1626,815233455969321044),(1627,972895727079120967),(1628,14093884494345342009403),(1629,11437512777946292805657),(1630,9408834891321316024477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562863,get4 s1562863 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562863 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234643888d10d0d 0x109a65fc3ad0721 0x33063128af995f2 0x16a257dcafb0c4d) (w 0x1fbc62d81751942 0x330e26e84f898b7 0x1df63bf86f50ef9 0x1dfe3f58c09084d)) (q (w 0xaa432786fb0ea9 0x26bc38882ab054e 0x30a417942ab9396 0x219442382ab13f6) (w 0xaae38f886f10ce 0x1e043ea88d90d59 0xe412a86ff0142 0x27ec0ee81e906a2))) (q (q (w 0x5cc3f287fb1382 0x28638f83b5026e 0x20a2179caa70c99 0x1a943bb47818766) (w 0x3440f180ca8fab 0x5cc4e181e883c7 0x198c16e82a28ff7 0x1dac349873f0cce)) (q (w 0x4dc3fd48d98ede 0x7a442089c88ff7 0x2d041368c4083d3 0x272c51887111936) (w 0x145422f83f484db 0x1c0898aa78a26 0x1da639f87689853 0x2f9457f82df1805)))) (q (q (q (w 0x270c62a439d873a 0x22142208bb3188a 0x31163d08b809883 0x14c4662c6b50cd1) (w 0x19dc5a04cc78e56 0x14e402581589993 0x13942a38c290a76 0x4bc6508bb29997)) (q (w 0xf1c211412f826a 0x49c60485151943 0xfe40b9800b0fd6 0x14ec29c812d02ae) (w 0x333627285471852 0x2f84437859718b5 0x33042f08671185a 0x2a8428a4c5b8ce2))) (q (q (w 0x1ac43324aa18a26 0x1ac404a8662999f 0x175c4384ccf999e 0x270c1a64cd18bc2) (w 0x175c4424cd382e6 0x8a461a4cd58bc2 0x211c40f89af0ca2 0x244c48586f30e06)) (q (w 0x30d638f877b1602 0x25843388ccd1995 0x2efc0b1896712be 0x166c07b8c5699af) (w 0x2e2e26e8b8a98af 0x125c24f80fb1881 0x1c7c6268be11832 0x22040cd88729883))))) (q (q (q (q (w 0x13e43f9844119aa 0x290c00182c31766 0x1a14413827890e7 0x1fac5a089c11036) (w 0x21cc5dc87e70fca 0x125c24f80ed01f6 0x1cc45f08c190952 0x306c33887170b32)) (q (w 0xecc1d687fb0e3e 0x12a42c58be0904f 0x12e4206891d11b2 0x2cbc53884490f4a) (w 0x209c4b587a5073e 0x306c49586710d82 0x30d23fdc7fb126a 0x316c1518615058a))) (q (q (w 0x1a4c385872f0e7e 0x1e941cf876f14c6 0x31042c5859912d6 0x334c62681310276) (w 0x333c4b6871f0ff6 0x259c60d892b0ce2 0x30245ad84228c2b 0x19c41a581730fd6)) (q (w 0x1034224434b84a6 0x298c53888d90e7a 0x16644b587a5073e 0xd2c62087fb8b16) (w 0x185412b8ccf12da 0x2dac3388c1b1256 0x2efc66b896712be 0x14542c5842c8697)))) (q (q (q (w 0x10b627285470a22 0x14f460483f91791 0x18560ba81570fd6 0x209e27285470a25) (w 0x32d2439cc4512d9 0x181c55080e70c2a 0x125c05089350c02 0x10b41e38cc10952)) (q (w 0x257c4b386710ba6 0x258427285471852 0x2efc360896110e6 0x332437146158696) (w 0x109c24a86b10ff6 0x5cc3f387eb1812 0x25b464f87a1026e 0x306c49586710e2e))) (q (q (w 0x1e941cf8a708ff7 0x28c45dc8c3e90e7 0x22d445580fb0fde 0x25ac2cc86211832) (w 0x1804303844910e6 0x125c24f80a1126a 0x174c3608cc10952 0x1122050cc1b1256)) (q (w 0x1fea5dcc6010c0e 0x2dac38b86710142 0xd2c30a896712be 0x1e6c52540a1977e) (w 0x2f4c66689408697 0x4b40b987eb1812 0x151c29c853b07f2 0x19cc13e461589ca)))))) (q (q (q (q (q (w 0x1fee48d817284fb 0x10b621683c71981 0x2d0248dc79b17c9 0xd2c3b586770b16) (w 0x74c30a4bc98e76 0x185613e81631996 0x25b44b58a211501 0x2f84624858b0b32)) (q (w 0x129c2138c09115e 0x24ac43787ef1886 0x2dac2538c1b084e 0x2efc30a896912c2) (w 0x1856050895f04fa 0x10b2540c0a112d1 0x3302216c4a70ba6 0x259c2168961079a))) (q (q (w 0x18542e98a81094e 0x2845df895f04fa 0x5cc4cd86248143 0x1856208853c885b) (w 0x11fc0644a8182ae 0x14e404980210156 0x16cc5dc83f50892 0x49428a882708be)) (q (w 0x9b25dfc4e50a8e 0x219c42387ef103e 0x18642f0842710de 0x1943388209040a) (w 0x1872136c71f0b32 0xaac5d74af995f2 0x95c1fc882f0f2e 0x137452185391042)))) (q (q (q (w 0x11ec27c80fb09b2 0x309a155c7170ce2 0xeb41d98685191e 0x27ec47f877b0e9a) (w 0x220451e87ef103e 0x125c24f82ab1116 0x1c8c38f826d15f2 0x1943388209063e)) (q (w 0x1cc42cc86c10e2e 0x1e944b587a112da 0x1e5e18f826c8557 0x8a434282a91649) (w 0xeb41d98c27191e 0x1f9c40b890b0ef6 0x2f1a417c71f0e62 0x20bc592cc1f0702))) (q (q (w 0x19433882090f2e 0x2c023cbc5990e2e 0x110412b884f197e 0x3ec38284dd1486) (w 0x125c23d84f90d0a 0x28c4580cbc71682 0x2ee44178af90896 0x1cc43cb82ab0ba6)) (q (w 0x1e844b5896d0b32 0x81418f86c10f4a 0x19c40ff89350412 0x2d02155c71700ca) (w 0x1e5e38b85990cf2 0x19ec37b88f10ee9 0x82448e8b4109f2 0x26bc51888470e2e))))) (q (q (q (q (w 0x259c3cb896b073e 0x30dc32847758f8a 0x137c01787770c9a 0x2c37b86fd0e02) (w 0x30ac073812109fe 0x1dd42c586170b1a 0x1e5c4b58a21073e 0x26bc4fd88af11c2)) (q (w 0x21946048af71462 0x129c213886f10ce 0x2dac38b82ab12d2 0x19461d8bbf12c2) (w 0x257c49a891d0ce2 0x7dc13287c512ce 0xaae050820903fe 0x1f1449a8bbf1239))) (q (q (w 0x2d0610481ff03ee 0x2c025dfcccf12d9 0x20bc57c8a311936 0x8142cc873104da) (w 0x1c5c1e686710412 0x12e4224426d80ca 0x9b44b58b2f10e6 0x7fc49a87c5063e)) (q (w 0x2efc3608209123a 0x12e638b8bc884db 0x25b44788a8f0ee9 0x23844b5839f0972) (w 0x26bc3cb89fb115e 0x302457b88471462 0x30b4437886710ca 0xf341368969094e)))) (q (q (q (w 0x257c48e89610ce2 0x2d0410487c512ce 0x1122050c0a10556 0x304c0e3426d8806) (w 0x21f441442ab868a 0x1a0c3428471095e 0x7743a686230626 0x1ffc4e58a3906a2)) (q (w 0x244c4858911108e 0x1cc40f489a104aa 0xed409b85e30e22 0x166465144718e3e) (w 0x25ac20a84710b16 0x1e945f189670d82 0x322a257c0a1126a 0x12e620a892b197a))) (q (q (w 0x184c25c89330f59 0x24aa25cc4e50aa2 0x12e43b887ad18ca 0x12e62a8861309ca) (w 0x2f7c48287ef025d 0x22ac2ec412f98fe 0x2fc4642849b0fce 0x16641768229183a)) (q (w 0x4ba2ecc6790cde 0x189a097c3ab0762 0x1fbc51c813518a2 0x309209ac9051206) (w 0xba41c88bf1109e 0x1d3463f873306d2 0x316407d81350eae 0x19bc33c85d9025e))))))) (q (q (q (q (q (q (w 0x1c444b089690b32 0x4be3cd896712d6 0x31346078c791895 0x2e8209ac3b50e3e) (w 0x4d445a88470fde 0x22b209ac2e905da 0x1dd638f8c4d0cde 0x25844b4813512ce)) (q (w 0x4bc09ac96d076a 0x24d418f84af0972 0x168423844af8142 0x2f8c4b3896b08e3) (w 0x19a225cc6c10f4a 0x20be2038c750f12 0x174c63a484f84a6 0x14540368a6090fb))) (q (q (w 0x15ac22483dd087a 0x22b65038495184a 0x99c37f86f51975 0x211c4e58a1b0e9a) (w 0x22b431188b51156 0x139417684fb10fa 0x259c33c87110cde 0x188a133c3b10756)) (q (w 0x1ec2478c6d717de 0x22b427d82291436 0xec4133887d11e2 0x19e433784e50756) (w 0x1b421c426792ce 0x14540898cb50812 0x1d3437d864d078e 0xd3441f89af1396)))) (q (q (q (w 0x1c4433c884f04ce 0x25ac4b4866f0b42 0x31a409b8967123a 0x139425c84f30f36) (w 0x278a133c4150aa2 0xa7434f47b18e3e 0x1604334876d0d7e 0x10ec02484b50892)) (q (w 0x102403685390a7a 0x209c089833b0016 0x15442728c6b140e 0x93415980cc8677) (w 0x2c18c83451826 0x10ec247850f00da 0x9b424a8539086a 0x16c43b286230892))) (q (q (w 0xed43d8833b0b16 0x4dc48e896d0bc6 0x12e413387ad18d6 0x105413284e5140e) (w 0x6cc11089350aa2 0x1d32110c1630c26 0x1f9c51889cb1912 0x2fac0b783b11382)) (q (w 0x176407b8c5917d2 0x25a42d087110cf2 0x4dc4b3896b12c2 0x315a133c7a10f36) (w 0xed423889810e2e 0x1e945f189670bc6 0x88413381350d82 0x28420a8935095e))))) (q (q (q (q (w 0xcee2728a068443 0x11c625f83e10879 0x1d32247c1550015 0x1e844b444af8e66) (w 0x160c1ee826c8973 0x39428a8c970a7a 0x139418c811302aa 0x160e18b834484db)) (q (w 0x10ea2ecc06d0875 0x11242018765896a 0x1dc0908c2b0b92 0xfdc21c4403873e) (w 0x21f6036884f94da 0x1544136833b0015 0x9b62a884e514fe 0x22b626480770875))) (q (q (w 0x199c33182dd04c5 0x2d1c2c182a291e3 0x10f405482ff0056 0x48404980c901a2) (w 0x24ac62f84c900ee 0x2cbc20142ff923a 0x100e48e892b18be 0x10ea238c07708e1)) (q (w 0x2472264c06d0992 0x14204884f00da 0x28cc23d45838aa2 0x101c13288f09267) (w 0x284110826d0b06 0x160e01f80868443 0x260621d8a6d09a5 0x31a4203853d0b06)))) (q (q (q (w 0x99430981630f42 0x154419d84e50172 0x15dc259860e8b07 0x209c20385390876) (w 0x184c043800b0226 0x278e2a8833b09ca 0x12421d86dd0cd1 0x278c204853d007e)) (q (w 0x2e42a8826502c6 0x10ea2c1c58309ca 0x278e29c89810902 0x139419d8087080e) (w 0x14f401f89e28677 0x13942c1833b0812 0x1544132861302c6 0x21c427433b8172))) (q (q (w 0x10ec01084348b07 0x13ac30784b313c7 0x1c0ac853d0a7e 0xfdc21a4a618b06) (w 0x183c22184b314ff 0xfc29e853f09d6 0x101c5308005109e 0x99430981630f42)) (q (w 0x24d2530c0b90aa2 0x4bc49a426784ce 0x4d449a412f84ce 0xc7c19d8a61025e) (w 0x14e2097c2210142 0x12f45dc844909d6 0x58c2c189e30966 0x199a09ac0b904ca)))))) (q (q (q (q (q (w 0x4d4002884f0082 0x5ca09ac551080e 0x25f43df859901ba 0xbbc3378bf081bb) (w 0x25844b486790b32 0x278c24a80dd12d6 0x58c29f8583025a 0x17c05c855104ca)) (q (w 0xdec203879b0ee2 0x1dd206ec5510c12 0x25a433784ad1862 0x17c4b3896d12c2) (w 0x9b409a80dd17a2 0x3760508221025e 0xd02097c1130a29 0x37439541359212))) (q (q (w 0xd2a06ec0a10aa2 0x374392422198ce 0x1d1a06ec0a10aa2 0x13b400542678af6) (w 0xcee513877684db 0x1cc43bb45838c42 0x14e425a8b588eeb 0x154420389e308e2)) (q (w 0x1544304837b0016 0x1324005437b9876 0x21f400544c9915a 0x13243d68c830806) (w 0x1eb2264cc3b123a 0x102400582ff0806 0x30ec2a887250992 0x1f1449a891d06f6)))) (q (q (q (w 0x7fc10282650c26 0x258c05080dd0412 0x3763d687248143 0x1c9217fc7a10e49) (w 0x4dc49d437b8aba 0x102624186be8807 0x2832264c5991351 0xfe429c47bf81ee)) (q (w 0x107c029840090fb 0xf4c4d348ad884e 0x272c51887110d06 0x294049800a9213) (w 0x2c92513c0cf01a2 0x6c0664a618e22 0x17fc29c4a8f819e 0x198c0b5866495f3))) (q (q (w 0x1122592c7711603 0x2e862db8b418b56 0x17362e884450b99 0x18922e8c3e30499) (w 0x1ca25e4c2090952 0xa841e24be38f4e 0x1e8c39443c38786 0x1ca60a288ee878b)) (q (w 0x23be33c873113f1 0x2f8a4fcc5d30a41 0x1a2c3b34be38aca 0x2fae2b2872a97d3) (w 0x28fe2a78151147d 0xf125c7c041171d 0x28d429243c58aca 0x2c544854c0f8c42))))) (q (q (q (q (w 0x16841c6899f0e62 0x307603a8194962b 0x189a60fc0710015 0x6525f7c6d517de) (w 0x198a613c18f007e 0xf942e84c3187f2 0x1a7442d83d88ba3 0x27364e68756986b)) (q (w 0x30de34782450cb1 0x1992373c6e70a49 0x1a9461fc663012a 0x2e8e38b8ba29883) (w 0x1c9a622c7a50e4d 0x19dc32b4c498f42 0x314638e899e9897 0x251a62bc4e50a79))) (q (q (w 0x174428c4c598aa2 0xf3456b45d18aba 0x316e353877695af 0x319e099813d0585) (w 0x31a6442844111ea 0x1a9c1fd847708f9 0x1dda23bc9fb1376 0x2024442447d9882)) (q (w 0x101c21a4c83846a 0xcb43664c898aa2 0x322e38e888c865b 0x1442602c5471809) (w 0x20aa64bc55707c6 0x1845ca45438a86 0x326e43284249057 0x13fa0dbc1b703b5)))) (q (q (q (w 0xf3423d4ca391e6 0x17542708c0e996b 0x15bc27e4cbb8b1e 0x4fc2934cbd8ada) (w 0x14440148512997f 0x306e1028c1a9993 0x76a60bcc1702dd 0x178c48987ff076a)) (q (w 0x1e456d4ccb9392 0xd0418c8cae95b7 0x3d40b74ccd868e 0x3366666851699af) (w 0x336e07b859b08f5 0xca266ec5670e49 0xf9428c4a7394e6 0x10143314cdf8246))) (q (q (w 0xd1a671c6b919c3 0x7ca672c359047e 0xaf41244485890a 0x33a632a851699cf) (w 0x1db2675c4070871 0x278c53f4ced8b8e 0x22ee45d889694ff 0x33be1de86bb17b1)) (q (w 0x4540e8801b0319 0x33ce3d38a9e99e3 0x232267ac35d0e4d 0x121c29e4cf78f92) (w 0x7dc0e84cf98a76 0x2b0e10a8ac299f7 0x33f647588310651 0x209a63bc30d18ed)))))))) (q (q (q (q (q (q (q (w 0x211c4f84cff8b8e 0x85403f818a9a03 0x144c22f851480ff 0x26e620689b89a07) (w 0x1c92682c40714d9 0x2d2c3834d078f46 0x342e3d587249a13 0x14ea63bc3b518ed)) (q (w 0x151c686c5390096 0x1ff44224d0f89ca 0x344e3d28a8a9a23 0x198c130848d0d7d) (w 0x97c3334d158cce 0x14fc2408b589a2f 0x154421d8a6d0a7a 0x342a5acc0410092))) (q (q (w 0x14fc68a8d198a9a 0x199c024854d1732 0x12429e4b998822 0x347634d82489a37) (w 0x196268fc6a50cd1 0x1840b94d218672 0x349618086e89a47 0x1516272854518d5)) (q (w 0x1524693c11914cd 0x102c68b454989ca 0x76c68883509a2f 0x3446186889883b7) (w 0x1462694c831064d 0x47e08f8d2b87c6 0x1da2696c4e90a25 0xb0435047698d16)))) (q (q (q (w 0x34c653984fe9a5f 0x1c92699c2bf0d41 0x13b42b94d358f4e 0x23c45ac86668ae7) (w 0xa41a34b59880e 0x196459a83f30ec6 0xd6c11f89ad0cb6 0x28a6514877c935b)) (q (w 0x5c269bc7a50e49 0x1c40c64d39817e 0x34f62ef86209a77 0x47a69fc25f0521) (w 0x13ac29d411f8abe 0x196c67386569a83 0x350e120865a99cf 0x64601080290321))) (q (q (w 0xd0a6a2c4450c1d 0x64a6a3c23f0216 0xaec1244d49810a 0x1436286865a8577) (w 0x276a6a5c13f1475 0x27a41a94d4d81fa 0x30be1dd8c2e9a9f 0x35461518b7912b6)) (q (w 0x14fc29d841104d9 0x354e16b86be84db 0xcfe11f8317067d 0xe6435a82f70dc9) (w 0xbdc14946e58ede 0xecc52e4d5584ba 0x15643924d57875a 0x295c39f8b429ab3))))) (q (q (q (q (w 0xac1f9845f0ece 0x198c32b865905ba 0x158c6ac86670d16 0x255a5a1c7ab0e4a) (w 0x3dc07e892b14c6 0x166439889d09ab7 0xae45c14d5d8e26 0x295c5c1c6590cae)) (q (w 0x24aa6afc7a50d16 0x12d45d64d61873e 0x160e3988582975b 0x40c1614d638b32) (w 0x16645e34d6581e2 0x35a61bb81ae9acf 0x35ae25884bb0891 0x4fc39089e906a1))) (q (q (w 0xa8a6b6c9bb1382 0x1dac3b382bf06da 0x36c199831c86db 0x35c6423888a9adf) (w 0x299257cc4eb15f1 0x35a40f64a65829e 0x1cc41c68ab29ad3 0x35ce1c587509567)) (q (w 0x29226bac69b0cb9 0x31c411b4a498b6e 0x2f7c3dd8809028e 0xabc3ab4d779052) (w 0x272c537838b064e 0x35ee23683fe9af3 0x35f64228b4b1345 0x35fe39089f1028a)))) (q (q (q (w 0x194257dc4a715f5 0x29042924d81879a 0x360e02f81749483 0x6b26c2c7a70d85) (w 0x1ac45ec4d87848a 0x36262b380c697b3 0x1de26c5c35d15d9 0x1e8c3934d8d9082)) (q (w 0x1cc42ee87769b1f 0x364e2cc89f49b23 0x33126cac68d07e5 0x11845844cc584ba) (w 0x104a6cbc6590cb6 0x366e3328d998912 0x10f269ec1ff1a79 0x1ac45924d9d88b6))) (q (q (w 0x36863d186c29b3f 0x119c6d1c2c10d3d 0x31ce2cb8c729b4b 0x280a6d3c7a71ab1) (w 0x16645db4a0385ea 0x15ce0a68572976f 0x196432b85c917fd 0x118c1fa4da98ede)) (q (w 0x3840d38b0c9b57 0x119c6974b0d86fa 0x1e763ce8bd89a5f 0x34122b9c5530ae5) (w 0xd646a34bd98aa2 0x34161ae8b5486b3 0x226a631c71f18c5 0x1c44654489b8e32)))))) (q (q (q (q (q (w 0x24262d189089953 0x32fa110c73b0441 0x1c545594cbf8e42 0x2a6638d8a989567) (w 0x2f1a616c6711859 0x1c6443f4bc78e26 0x30561028c1490ff 0x3272655c7111955)) (q (w 0xa9c6584c9d8e22 0x289e1088a26854f 0x353a23bc5eb08ed 0x1c745204cb18e42) (w 0x234002808e9483 0xc1c14e8308811b 0x135c22184d4811f 0xc2618c8358860f))) (q (q (w 0x8821acc4e91851 0x1c746c842218f36 0x135e2278c9c89ab 0x2c52153c711054d) (w 0x126423b4b158e2a 0x10e4014884e88ef 0x2b0606b8ac0909f 0x30a622f84630399)) (q (w 0x32762c685970881 0x33a2079c0f318dd 0x1dac3b788a30e12 0x31be092839f0b8e) (w 0x10c437486b70891 0x93434f83f50512 0xd04151802b08c2 0x1cf415e85130a2e)))) (q (q (q (w 0x1dbc384870b0e7e 0x4941cf8a631146 0x24544924ce98b8e 0x36940e84915923e) (w 0x2f7a6a3c76f124b 0xb441b28d4f90f2 0x1d3462887770562 0x2d2c4e588991222)) (q (w 0xc540a089a3111e 0x364626d87130e3e 0xac4168836517bd 0x24443a68c510eee) (w 0x149c4478b4b1396 0x1f8434e83fd028e 0x1e023f0c71f0fbe 0x1d3462882b106ca))) (q (q (w 0x223c5a589cb1222 0x1d341588bde8f03 0xd941d988eb11f2 0x21da6d2c71f0692) (w 0xc842208105036a 0x1dec48589111132 0x14841fd887b1b4a 0x2ecc3dd82c30f02)) (q (w 0x1f8438f8147027e 0x15d40da819a8643 0x233434386a710e2 0xac41b283b30fb6) (w 0x1fd43a68c510eee 0x2bcc3c089cb1222 0xc844d1888f1696 0x136c389871f1b22))))) (q (q (q (q (w 0xf241e783cd16ee 0x6d643d88ea8337 0xff40a083490586 0x27ec290852518a2) (w 0x13f2190c71f1376 0x23e444087510336 0x1c4c1e683cf0642 0x19e4356419b89b6)) (q (w 0x1c1c27d88db10f6 0xd241b283b30562 0x1ddc3a6875107f6 0x240c290852518a2) (w 0x220454289bb13f6 0x1c4c38f819b09f2 0x8cc195419b89b6 0xd2654d84f88643))) (q (q (w 0x24d22bac79f15fd 0x17742ef896d073a 0x1a2c32b439d8ba6 0x11ec38b83c712ce) (w 0x268c4478a31111a 0x1e063908923027e 0x82437482f91239 0x12cc151816f0d6e)) (q (w 0x1cfc3b784490d26 0x298c439839f0e7a 0x1e042c5859b1256 0xe744d188970fde) (w 0x248c09f856312ca 0x15444b187210ace 0x6c217cc4151432 0x73c0e880070426)))) (q (q (q (w 0x24aa3cfcc13049a 0x1acc61f47e18b82 0x298c2da88778892 0x2a6e43987a50e16) (w 0x1acc21b8b6f1165 0x298a259c4b313ce 0x23022dac73d0b6a 0x2364332847f081e)) (q (w 0xa8c62286b70f4a 0x298c3b7873f0d26 0x1e02459c39f0f4a 0x162c622835d073a) (w 0x17044b285c712c2 0x16d443984491166 0x1a2c32c47818f4a 0x39c19e87810142))) (q (q (w 0xd74491835b128a 0x22cc2e08965188a 0x1e942da88730892 0x1c942a88da88f03) (w 0xe7c4b180a10d16 0xd74491835b128a 0x17044b285c7188a 0x16d443984491166)) (q (w 0x10c437148c18f4a 0x1c9432b8da90d6e 0x1a2c3b482450546 0x1c9235bc39f0f4a) (w 0x257c1e387a50966 0x259c38b8ba309f2 0x28c454d83450d6e 0x1c8409f89a3111e))))))) (q (q (q (q (q (q (w 0x1e04460839d09b6 0xd74491835b073e 0x171c4b0858b188a 0x112445985c112ca) (w 0x12ce3d285b510e6 0x236235bc4610edd 0x1ad43598b1112fe 0x26ec65882530cd2)) (q (w 0x5cc1fc87e51382 0x12cc3e280651362 0x4fc6d38965073a 0xe763d28b8112c6) (w 0x1b8e4e089bb1961 0x25141ce837b12bd 0x1e9454587a51246 0x1da64ef8cbe873b))) (q (q (w 0x2b1c65f83f91685 0x1f9c3f28a311376 0x15a44af806502e2 0x136c09f872505f2) (w 0xe744b080f70a36 0x251449184b31256 0x306a3c0c7a51a26 0x257c34580651692)) (q (w 0x1c944b282f90142 0x25143c089631a32 0xe744b080f71a26 0x1e94259892b1246) (w 0x196422f8bfe85f3 0x1e9467a82f8873b 0x13fc6b28c9c85f3 0x149a259c71b1746)))) (q (q (q (w 0x19423c0c4e30266 0x21ce38c832b19ee 0x22ce0b789df1345 0x1c143a88ba91419) (w 0xd3a460c7130dfe 0x5c246cc36506ce 0x4cc29249df827e 0x208445285f0941b)) (q (w 0xf2c33d864c8be3 0x13e2452c7010de2 0xb0c61a84410b26 0x50418a83529537) (w 0x168c5e284f89687 0x4125b7c9cb1462 0x3072082c69d0fbe 0x42c0c74bc58236))) (q (q (w 0x177c4c44c1d829a 0x17744a149898bc6 0x19a249dc9891276 0x1e0c38749438d76) (w 0x32c635d87989313 0x2bfa591cb231171 0x28d44d14cf58f36 0x412689c5990c3a)) (q (w 0x41609f8141028e 0x1b526c8c5c10ed9 0x316a167c2c7059e 0x21fa37bc6fd0dee) (w 0xec0a4487f935e 0x9b20a4c351069e 0x316e00385fb02aa 0x149255cc4071571))))) (q (q (q (q (w 0xffa2f3c1390bce 0x17ac52e4da590c6 0xc3c4da4da98bca 0x18942278620936b) (w 0x1a2c1ce8656889f 0xa0e37c8282873b 0x36b63dd881104b1 0x73a576c35f15d9)) (q (w 0x1c01380230362 0x1f3634e87cc8363 0x129c36a4daf80d2 0x1c8409f88b29b63) (w 0x125c1fd841e9b67 0x36366c68b3c9b6b 0xcaa35bc45f0d6d 0x1a0c52e4db7845a))) (q (q (w 0xa4c00f828c9b73 0x24b607a892c9b77 0x742444c7111111 0x169a6dec2c1057e) (w 0x21ea6dfc7dd113e 0x199a6e0c3fd1aca 0x22126e1c25f0822 0x234a6e2c5db0baa)) (q (w 0x272c53785a50202 0x119422d863a91a7 0x37261e48b029b8f 0xf9408e855f0a31) (w 0x1c8409f83509b97 0x98c3354dcd861a 0x1d0e3a186569b9f 0x198a6e8c0430825)))) (q (q (q (w 0xffa6e9c665009a 0x66a6eac88510c2 0x5c20cdc7310bba 0x1fbc0b84dd781fa) (w 0x376e3408a5c9bb3 0x2e4a6eec13f0dc5 0xb0c6d24b9380ca 0x377e01483f29b4b)) (q (w 0x149240ec81d0cb1 0x11c0624de18282 0x158c2094de38096 0xab44114de58a9a) (w 0xac43274de7901a 0x20421d4de9855a 0x1f3403345538aa6 0x1f364048bde80cf))) (q (q (w 0x37ae39985930e99 0x346a6f6c06504f5 0x129c52d4d1b809a 0x37c62ee861c9bdf) (w 0x19ec52e4df3894e 0x27a445e467b8cfa 0x2e8a4f4c9e5117b 0x37de3a68df59752)) (q (w 0x85c0a8801d04d9 0x8b438c8326803b 0x2e262ee8b889bf3 0xc9a6fdc13102dd) (w 0xf3454c430f861e 0x164c6614a9981fa 0x1f6c4664cc3879a 0x109c2298626919b)))))) (q (q (q (q (q (w 0x1942134dfd893e 0x2f7c12b8bb29bff 0x1ccc2b6874c9c03 0x18942c78c249c07) (w 0xe143a74e058c42 0x1f3c5ef4e078e6a 0x2562034c2ad00d2 0x208c40647cf8b42)) (q (w 0x136c5b7495984b2 0x38260a38bb296df 0x5260a480030fc5 0xa3a3f1c3cd145d) (w 0x40c5d94a2f84a2 0x14409e81709c17 0x383e0a382c29c1b 0xffa072c10f01c9))) (q (q (w 0xb0c43184411986 0x16bc2df84489c23 0x384e01e82768b5f 0x2c8270ac72f0eed) (w 0x5c423980150832 0x114c4d18cbd0a4e 0x106626d84fd09fe 0x21341c882970771)) (q (w 0xa5e3d987bb10a2 0xa6e1c9829b1095 0x2c0a425c3fb0881 0x23aa426c3cf07f6) (w 0x4400b436986d2 0x11b423a86cc802f 0xb9e1738bde90a3 0x11021d7c739075d)))) (q (q (q (w 0xac41c94b218e6e 0x385e4d78653113a 0x21346e0873711d5 0x3c426d83cd0792) (w 0xc3411389d69b83 0x384443d49d7845a 0xd943bd4e198586 0x21c43214e1b8e72)) (q (w 0xba45ef4e1d87f6 0x164c4424e1f85da 0xbac1734e218b46 0xbae3f0896485cf) (w 0xb9c163806704ed 0xc3a163cbb317be 0x114c61a42e7870a 0xb1a187c4fd09fe))) (q (q (w 0x1d32154c2a911b2 0xff442642c78dfe 0xdc70947e18792 0xec019827691b3) (w 0xaea019c8d90a4e 0x1dcc0da40238046 0xaa45ab41b586a2 0x1dcc47542a9845a)) (q (w 0x1dce35d85748577 0xaec46cc14118a5 0x1a6412442bb862a 0x23ae18988ea986b) (w 0x1b5a1b4c31306d1 0x314e36686af05d2 0x17c2475c73511d5 0x17c66ab8a5d0756))))) (q (q (q (q (w 0x1a7a709c3b31b51 0x7443b684671b7a 0x8ec34786589c47 0x38961de82a28d1f) (w 0x53c0588d6903e5 0x35a637f83268163 0x32c2713c3fd0a4d 0x51c7134cb1877a)) (q (w 0x83c10a89169c4f 0x249c10d89189c53 0x19e432949199c52 0x38a611f865a924f) (w 0xbf617b82fd0545 0xa8a715c20f1269 0x7440e58097034a 0x84c49a4e2d8732))) (q (q (w 0x38c610e892a9c5f 0x1894719c4ad1239 0x10da71ac1f70436 0xb3412c4e3788b6) (w 0x38ee5a188d91c73 0x113c633846d0881 0x59407d8625189e 0x53c0c5444f8bba)) (q (w 0x1cfc151446d80de 0x37261e78dc898cf 0xb0a71ec81304b1 0x106271fc0ed01f6) (w 0x1de2720c4ff079a 0xabc1934e438d52 0x40c5d98e209c8b 0x391e27f84f901e2)))) (q (q (q (w 0x20ee07881031075 0xa8a724c8511b49 0xab411b4e4b857a 0x393e2b2818e9c9b) (w 0x19926cdcd9b0ccd 0x8747274e5195a6 0x268c22785209c9f 0x1c7426d8b4b1472)) (q (w 0x394e1588c80889f 0x1d443a6836505a2 0x1cc42cc899f0eea 0x395e17b8dba9cab) (w 0x352272ccdd10525 0x1e9c3934d498ace 0x397611d81ac9cb7 0x24443a881b91ca9))) (q (q (w 0x303c4478b4b1396 0x17742cc888d1346 0x19920dcc73109b6 0x223c65f4e558d6a) (w 0x2de46174e5f87f2 0xbdc14a4c2f8546 0xbdc12d82929cc3 0xd5c71e8c9c84b7)) (q (w 0x1df414186a70d52 0x1fb45a584188507 0x38f641f88451462 0x326e23b83fb1935) (w 0xa8a731c6990545 0xfe429541ad835a 0x2c4419f81ac8a57 0x6b6148829505a6))))))))) (q (q (q (q (q (q (q (q (w 0x36e219fcdf50ea1 0xb1439987350d0a 0xe044ad833f1112 0x29f26fac117068e) (w 0x1eb45454bed97da 0x11b400580791cc2 0xcfc2cc8a8d127a 0xd1c4ad838109b6)) (q (w 0x257c08b83430632 0x39965bb87310ee2 0x62c4ad82811ca9 0x11b4005814b14be) (w 0x8f408b8a8d127a 0x66e2cc819a8503 0xe040af82811319 0x24f4236800b14be))) (q (q (w 0x1cc408b819b151a 0x257c11e822516ee 0x2c92140c7871cca 0x399e4c78e658d76) (w 0x359c6fa88671b69 0x136c1e68e670b32 0x45c1a3895b0702 0x359c73289769acf)) (q (w 0x359e08b834712b6 0x265c6fac6b5187d 0xd0418b82a31cca 0x194437d833f0702) (w 0x13245d18887118a 0x136c1e689650b32 0x177c49b44c9822e 0x39944d1895b185e)))) (q (q (q (w 0x28f427c83d5020a 0x136c53e8b7311fe 0x223c2cc81b30e42 0x83c2364997990a) (w 0xc642ef800b126e 0xe0408283411346 0x13f427c875707aa 0x231c4628a851202)) (q (w 0x223c4cb86fb0c9e 0x16644ba8bbd190a 0x13244bb89711892 0x359c1128239047a) (w 0x136c0d981170502 0x41639087870c8a 0x62a140c19b12c9 0x13261a1846d0f0a))) (q (q (w 0x2fb2140c28112bd 0x221c54288c51206 0x16944c68ba30cf2 0xf344c7892f1892) (w 0x24be037800a8f0b 0xad40068977852a 0xb1440582a3046a 0x1a0c3288a5d0882)) (q (w 0x1bec39987350d0a 0xc5c18c833f1112 0x9941a383430702 0x136c5d18887118a) (w 0x166453088671b6a 0xbf44bb400d879a 0x2c0378d3e85fb 0xa4412f800a8d07))))) (q (q (q (q (w 0x42c08d86829017 0x25b2006c00d0217 0x8944d489691892 0x136c3c28599001a) (w 0x1e1c082828112be 0x41603c892e801b 0xa061a38e6512b5 0xd0a006c00d12d5)) (q (w 0x52c49f4683952e 0x8fc34147858016 0x1a0e08b8b770f0a 0x1a0c4ca83090015) (w 0x8747278c2715b6 0x87608b8565078a 0x2c03c86e10e4d 0x2a3449e830908da))) (q (q (w 0x13221e2c1171316 0x24dc096823f041e 0xf140cd81b912e6 0xf16390811716ee) (w 0x11b632d8add0cb1 0xbf617e80791cc1 0x11b408b82811329 0xe541cd831905fa)) (q (w 0x45c1a3834312b6 0xe5611f896685fb 0x3410e83c505fa 0xc5c15f83a6843b) (w 0x8fc67283430cb2 0x19621a1c96705fb 0x66c4af43a7960a 0x8740858342878b)))) (q (q (q (w 0x8760068395001a 0xd0e08b895b068d 0xd0c17e811b1015 0x41414a829105a6) (w 0x46e4c9823f0612 0x46a006c00d043a 0x14dc00687130e2e 0xa440378d9a801b)) (q (w 0xd1c588806f84ba 0xd2a085c10b0a36 0x259208dc2210d3e 0x28cc5d1421d97c6) (w 0xb4e2cd8d608523 0x2e8c17eca331be5 0x136c4b482d30697 0x1af472c866685a7))) (q (q (w 0x30fc1518bcf05ae 0x28841698341062e 0x311411c8749043a 0x42c4af851b0e4e) (w 0x17743ea421d801a 0x1c9c4b28a21187e 0x13fc37d888113f6 0x1d2426d83cd14f6)) (q (w 0x2f8c4af87210e2e 0x42c112821d01ce 0x28d4593410b801a 0x42c4b3421d9be6) (w 0xd1c3b186588217 0x6b611f81ac85a7 0x340858309020a 0x38fc491400d8a6e)))))) (q (q (q (q (q (w 0x28f4713844109fe 0x168c2c989bb08ee 0x22e419f88f911fe 0x1c5c38e84db0e62) (w 0x257c4b48a15079a 0x108a082c3470702 0x1de400986a51862 0x20241568d57046a)) (q (w 0x388445c85a30b26 0x1c5c398892714fa 0x25a423b8a15079a 0x27ec60488c51206) (w 0x13fc4408887150a 0x1c7413284db079a 0x39c4af87170e4e 0x2944309800d020a))) (q (q (w 0x328a082c9670e4e 0x363c4b6410b8e2e 0x13cc44a8105046b 0x1102082c00d0a36) (w 0x26ec23b8e271c7e 0x26a445f85a30b26 0x1c5c26d8969124e 0xc264918721079a)) (q (w 0x221c462892712d1 0x3426d830909fe 0x8d611a83cd0e2e 0x89411a8a150e4d) (w 0x3692082c613020a 0x4144af4235807a 0xc266ec8896820b 0x2254528810512cd)))) (q (q (q (w 0x41600684f30a36 0x1c9c3708bd70cb1 0x2c1219fc23f1c52 0xe5632d86590052) (w 0x15a43d384f3067d 0x13cc082872b1516 0x2b3c082c00d0a36 0x11b60068922867f)) (q (w 0xa32264c0731a7d 0x30fc5888c9905ae 0xfdc21b428d868e 0xb5c6a984090886) (w 0x97c526840b0cd2 0x1e6c545468380e6 0xd1c18b8a528f0b 0x6e23eac95b0682))) (q (q (w 0x25944b5871d0e26 0x6e6236833f027e 0x202638985991749 0x89450d8e5f1285) (w 0x1f54140867904ba 0x25b4624892b12d2 0x22560ff8c0e9017 0x3dc07384db1015)) (q (w 0x202e4b589670b32 0x320a497c1b912d9 0x193432783d307aa 0x29f43ab86fb1bd2) (w 0x31244b389690cf2 0x2a144628903125e 0x13f42ed85d5110e 0x136c3898599111a))))) (q (q (q (q (w 0x202c09f872104ca 0x11b40dc833f12ca 0x311434141b992d6 0x193e5098726867f) (w 0xd1c11e833f13fd 0x13cc07380f71ac2 0x1a0c005423d8f0a 0xbe4495899d14be)) (q (w 0x1e14279859b1ac2 0x13f438b8966867f 0x268c4478a3109b6 0x177411e813f067e) (w 0x1e14327896d0e3a 0x6e6082846d0372 0x38a411ec4330dc1 0x193e33f8dda88db))) (q (q (w 0x414395846d1515 0x1e9c396446d8372 0x35845a9892a8d07 0x2d4c48b472d8b36) (w 0x202e10282091ac2 0x202c60785dd12d9 0x25943968721027e 0x1f404186831246)) (q (w 0x11b40d6878500e6 0x3426d81050372 0x23cc27c400d92ae 0x2a1437d857e820b) (w 0x19e438984f9020a 0x11b62ef88948373 0x30fc32b86a51865 0x13fc0098d388aff)))) (q (q (q (w 0x361ad800c8027 0x1c8471383fd15a9 0x1cb656a8cbe8d07 0x2c1a3bfc77f02e5) (w 0xb7c1b6480b87e6 0x1cec48d8cf5112b 0x36006895691e7 0x4120b0c1610321)) (q (w 0x2f3c72a4105879a 0x245e39f81918546 0x149c2f580371ba9 0x1f9c44781711346) (w 0x3c470c492f89b6 0x13fc326885107fa 0x28f446188e30a4e 0x23e447f89011376))) (q (q (w 0x1c6c0af88b90466 0x19e444485a3079a 0xff4708415f89b6 0x2a1446f852710a2) (w 0x22fc46389af1376 0x42c32680f10206 0x22242d1815f0df6 0x19e438d84db079a)) (q (w 0x3c40818e488217 0xd4c1948527007a 0x211c3e489bb11c6 0x22e448288f91202) (w 0xc3433c871b09b6 0x2226029817082bf 0x230e11d8bb1051d 0x13e2463c3fd1605))))))) (q (q (q (q (q (q (w 0x2a1420c4937947a 0x20c441c89bb0fda 0x2faa4bbc9b70833 0x4fc4bb498d86be) (w 0xd4c239823492ef 0x8d626d85271346 0x5ba4c7c8670a01 0xd4412499397f6)) (q (w 0x268a341c3fd0d06 0x32746e28db5137a 0x3c40818d651766 0x68c5a749978b2e) (w 0x83c0f780e1034e 0x26a61298352933b 0x1e243c1878b1339 0x26f64c68964933b))) (q (q (w 0x4aa4ffc2411b2d 0x4ae06b815d000a 0xebc1db86a714b9 0x24441bc8bd50eee) (w 0x2d2c2d185931396 0x17b44d1888d111e 0xede39880fd0e36 0x1c6c4db815f0831)) (q (w 0x211c6e6415f81fa 0x28d62f2867f1aae 0x211c23b8d571b99 0x222c44085a30b26) (w 0x42c5638b730716 0x3f426d86450cf2 0x42e20a87310e3a 0x89432c8d2f03a1)))) (q (q (q (w 0x26dc54e86310702 0x42c4b384190e56 0x26644958e2f0256 0x1c6c18f851b09e6) (w 0x1c741db873101fa 0x1eac4b487a312da 0x2666006812d1246 0x7940d38d6b0c75)) (q (w 0x17ac51a41e58396 0x13f44468b731116 0x257a0f2c1e50b16 0x26664de8999159e) (w 0x94c6cd804b0ccd 0x10540858e3d06a6 0x3f4096871b0a36 0x28d6006830d0e3a))) (q (q (w 0x57c1c0838b03c9 0x24ac7178a3512be 0x1c7439883b711f6 0x25a44b6815b0256) (w 0x3f43d187ab0e46 0x146c27989991476 0x1c6c18f826509b6 0x259409689bd001a)) (q (w 0x7961c68ad082b7 0x13fa1dbc139076d 0x28c444c8a9d0c8e 0x168c2c9892f14de) (w 0x1c6c26d867916e6 0x1cc409f830d01fa 0x8dc00c80129133 0xecc009c7db100e))))) (q (q (q (q (w 0x38f420c8dcd153a 0x57c1c2838b1132 0x199c23081ea8033 0x94c112865b0cb2) (w 0x37341a98a9d0752 0x42c4b38e3d0832 0x79449580fd0e36 0x1c741db893509b6)) (q (w 0x4fc00c813f061a 0x25b407e871d0e62 0x1e8c3d589691246 0x3438d826509b6) (w 0x28544de815b12ca 0x56e16688528033 0x214a0afcdcd06a6 0xd4c30c838b059e))) (q (q (w 0x7966e68d4d136e 0xe1416888cd0d0d 0x13544cf895f079a 0x13e43a8874d1ae6) (w 0x272c5b789111592 0x223c5a581f71462 0x22344d18c0f01ce 0x1cc42cc871b09b6)) (q (w 0x38ac6a441eb8bba 0x66c448895f1256 0x7ac096830d16ee 0x341328a3b1246) (w 0x4fc44641eb92da 0x1b042ee81eb01fa 0x3438d87ad12da 0x644b585990c26)))) (q (q (q (w 0x129c564895e83d7 0x303c68980e703ee 0x8de2cc84db111a 0x27fc4b38b6b0371) (w 0x40449588b1076f 0x24d44b4896b01ce 0x10541db461980f2 0xede4b4896b09b6)) (q (w 0x10e44b383c70371 0xedc4af856713fe 0x22044dd852707f2 0x2c03c861909fa) (w 0x177c49a814f0296 0x1c6c26d812d046e 0x28ec4b4896b0b32 0x30fa03cc92304ca))) (q (q (w 0x13cc080892b133a 0x24d4006831f0a36 0xb246468a5c8297 0x24ac1ab867f0d02) (w 0x267412986cd0daa 0x129c61f86670d4a 0x25a418f851b09e6 0x222c423830d0f42)) (q (w 0x2a14481888711c6 0x22044dd852707f2 0x136c38d859909fa 0x6e429b895e8373) (w 0x176c2ea89350296 0x3438d82370bbe 0x391a0a5c7a112d2 0x175428f8dc91656)))))) (q (q (q (q (q (w 0x6e638d84db0bb6 0x28c44ce8a791255 0x6e430e88ab187e 0x136c28d84f3094e) (w 0x1e844b48599063e 0x51449a81470282 0x85471988748373 0x2140c98a4f03ee)) (q (w 0x6e4042c95f0ace 0x1e40a58145126a 0x341328a3b1246 0x1e844b4896b0032) (w 0xc340f2407983d6 0x22ac69e813f1346 0x1fbc3e489bb11c6 0x22044438a31108e))) (q (q (w 0x1e407e84fd1116 0x7ac3b887a112d2 0x1c6c26d896b0b32 0x312a00cc019001a) (w 0x52e3668079878e 0x304431280570415 0x221c5188c091156 0x20146b282c309fe)) (q (w 0x165c2c68c9d109a 0x129c38d84db0b36 0x12b4313405787f6 0x8145b641938412) (w 0x620dccb610b36 0x1c6c69840198e42 0x7ae1dd8bcc83cb 0x8de27e8a330c39)))) (q (q (q (w 0x2e9444581d51a01 0x1c6c26d84fd111a 0x23921dbc13901fa 0x384c4d1461986be) (w 0x26ec1c2838b1b9a 0x222c44081e5108e 0x1c7426d8ac716d6 0x1f6e09f830d01fa)) (q (w 0x199c6f183f913f1 0x201628d8e551b36 0x83444b80611bb1 0x36a440088b31346) (w 0xe141c583b31046 0x106471e89b71b9a 0x168c2d287db0c8a 0x105407e871d0e36))) (q (q (w 0xd4c12988048fb7 0x222c44088471376 0x352c18687db09fa 0x99426d841514a2) (w 0x1c740e986130e36 0x3430c892301fa 0x174c2c58c8a83a7 0x131409f863f0c82)) (q (w 0x3f40e9895f0ac6 0x64006871b1246 0x35f20e9c96d0c32 0x4fc1da89f10bda) (w 0x25b438e8923126a 0x186400681d3098b 0x1f6e30c892283a7 0x26dc0f283cd0831))))) (q (q (q (q (w 0x1c8407e871b09b6 0x74a402c13f061a 0x1fbc6a641d39b3e 0x84c4958a791116) (w 0x74c0fb800d09b6 0x186400684c50fb6 0x162c06041d39b3e 0x74c4b544c5907e)) (q (w 0x28ec594892283a7 0x25da30cc01904ca 0x22623edc0fd0e36 0x42e09f87210216) (w 0xd4c403cb63197d 0x222c44088471376 0x3f426d8415158e 0x191409f830d0e42))) (q (q (w 0x21346d0895e909b 0x18644b4810b12da 0x4a085c00d03a6 0x2a746e68353059a) (w 0x106471e83850716 0xc3409f810b0fb6 0x1c6c13284db0e42 0x25ac006861901fa)) (q (w 0x6600c8aea8027 0xd4c085c38b02b5 0x177442386951b9a 0x13f4446888b150a) (w 0x6407e813f076e 0x2594390830d0b32 0x4c006871b09b6 0xe0445c401392d6)))) (q (q (q (w 0x74e4078dc48033 0x1f821dbc3f91a3d 0x22ec4d146198b1a 0x2266209866a909b) (w 0x265c2138037083d 0x23961c081d09177 0xa6a0dbc1bd036d 0x8145d2429b855a)) (q (w 0x284c00948fb8b36 0x1d242ee8a2092ef 0x22ea4cbc9770026 0x257c2538df309ee) (w 0x25a44958e351592 0x26ec60488a91246 0x4c3d289a31126 0x39c38e899712ee))) (q (q (w 0x15fa27bc00d0202 0x350c563457f894e 0x22ee26d81151592 0xe43fb819f03bd) (w 0xd5c1418c9d0002 0x318c1da83af0d4e 0x15fc56340398b1a 0x24d45008d4912be)) (q (w 0x13fc1e388bb0072 0x24ac71a84f71916 0x2d8451d892312d2 0x28c447188a91222) (w 0x26ec5a588470ffe 0x268c44b888f1126 0x1e9438d826509b6 0x1c844cb89770026)))))))) (q (q (q (q (q (q (q (w 0x20fa01cc00d061a 0x370445440c18182 0x32746f9821d0692 0x62c4af804f1936) (w 0x247471588b1095a 0x4046b2807f1256 0x25dc38d84db01ce 0x4b4006830d0e42)) (q (w 0x248c1328a3b028e 0x51449a87a512d2 0x37ca03fc0130072 0x26ec4558b7500ae) (w 0x1b3202bc8811462 0x19dc23b818b91ba 0x30fc32b8dc90d4a 0x13f456383c70b1a))) (q (q (w 0x1054253805709fe 0x21d202bc71b09b6 0x15c042419f895a 0x248c4b4893500fe) (w 0x5140a381411476 0x341328039025a 0x265c4bb80130f4a 0xe600987491442)) (q (w 0x2a7427f8bdd158d 0x225c44787c91462 0x15a43958d4b1346 0x136c28d84f3082a) (w 0x3f40b1871b04ca 0xd403440578e3a 0x26dc54e84ff002a 0x1f24518835302e2)))) (q (q (q (w 0xeb41d988470fde 0x23dc1048897111e 0xc3409f8db31346 0x3f4510871d00ae) (w 0x1e9c4bb89970072 0x3438d826509b6 0x21ea009c0130e92 0x33f41e783cd0586)) (q (w 0x1daa01cc71b03ca 0x1ae467a40578732 0x2bd463140698c16 0x1fe2ee8721028a) (w 0x2ed2042c01315d5 0x162c44b876b0f92 0x1c6c26d888d0a4a 0x3020efc72101fa))) (q (q (w 0xea44e38dcd0c2e 0x1cec0ef85d30f2a 0x1c8407e871b09b6 0x876488847c8183) (w 0x77c141cb4b0e5e 0x3044b685dd0a4a 0x136c3938d4b0e42 0x4c393435784ca)) (q (w 0xecc6f38258875f 0x37341a98a9d075a 0x1a0c44588470f92 0x136c32283cd158e) (w 0x2014186872101fa 0x141f9425992be 0x94c32d8b351b36 0x38f454e8353044a))))) (q (q (q (q (w 0x9644b383cf8832 0x1c6c28d84f30d86 0x2141ab896501fa 0x1c841328d4b0026) (w 0x96600683af061a 0xb7c6e684c506d9 0x174c3c887950752 0x9644b6873b03be)) (q (w 0x21407e83af1a96 0x99400680130e36 0x8ac4eb400d89b6 0x9665c68524810b) (w 0x1c6c11683cd14ed 0x26ec3f08b2686af 0x79401c88310e6e 0x1c7438d84db0652))) (q (q (w 0x13f430c84fe8073 0x20e44dd8a85164e 0x2120f2c4db1062 0x222c440884706d2) (w 0x1c1c5a5852086d3 0xe4c2c687390fc2 0xda45b084fd09fe 0xb0c34e887b1092)) (q (w 0x79419582ad0456 0x1c6c0a081470072 0xc341ab85dd0e3a 0xa6c195403989b6) (w 0xecc44b87c90652 0x21344d1859b075a 0x1c7438d8039111a 0x2d8201cc5dd061a)))) (q (q (q (w 0x20920f2c839150a 0x2092156c25707fa 0x1994331825307f2 0x121c23f863c86d3) (w 0x223c4248e1686db 0x21344d1869d075a 0x1c7438d84db055a 0x3c40818101061a)) (q (w 0xe4a1d7c3cd045a 0xc9c44d82b11c36 0x221c3e489fb118a 0x162c5d1888b1102) (w 0x8b4186871b0e92 0x29c443b4393879a 0x13163b58d470e7a 0x20e46da8a850965))) (q (q (w 0xe0444e832710ce 0x1a744248393098a 0xebc0a281471c56 0x136c322822d079a) (w 0xc3438e871b0e92 0x33744af800d128a 0x24ac078810301ce 0x104a1c9c5dd0202)) (q (w 0x24d42448adf008e 0x94c1d483b50cce 0x136c28d8259109a 0x3121d7c71d0ee2) (w 0x12ce35e848d0922 0xb7c1708adf0ccd 0x357c262c6bf05ba 0x51449a84b30742)))))) (q (q (q (q (q (w 0x1c940c18189075e 0x17741c98967187e 0x1dc418f851b0c26 0x24ac66e800d061a) (w 0x2d44b241838202 0xe4a0c1c1830727 0xe4e66e895f0072 0x1d241c981830e4d)) (q (w 0x60e491800d128a 0x2e52148c2910c39 0x12a45cd439380c6 0x136c17e84fc875f) (w 0x29ec381835685fb 0x182c6bf893489ef 0x1e4c57f83a90ba6 0x24ac1d086b90e76))) (q (q (w 0x12345f245218202 0x1daa2bfc73b0f26 0x35fa290c73b0a42 0x2bfc49a83a90ba6) (w 0x1cec35d8cef0f26 0x24ac29083990c33 0x2e143ca45218202 0x112415185770af2)) (q (w 0x292c110876b0d32 0x79449542218e76 0x8841c083990652 0x2c942b286b912ca) (w 0x18641ab89670e4a 0x257c38d84db061a 0x25144b6852119ba 0x60e00681831246)))) (q (q (q (w 0x248a0f2c4db0695 0xaa20c1c1831562 0xcc08180f116c6 0x2bcc1958327164e) (w 0x2434423881f0f92 0x30fc35287771226 0x1c742ee84db0e5e 0xaa6116830d0e36)) (q (w 0x12cc24189e31401 0x388a1a5c4050cd2 0x29d45b045218742 0x198a30cc71b0202) (w 0x94c12c812d0966 0x14841a5c4050696 0x18f6205800a8a43 0x61c08a8109109e))) (q (q (w 0x24745e8827a8d07 0x4b40c68ac3009e 0x20dc4dd881b0a4a 0x14841c083271062) (w 0x18644958e2b0d06 0x13cc4b3822d0552 0x251450f87a509b6 0x1c7450985dd001a)) (q (w 0x24d418687230e36 0x1d24510892310d6 0x2a154c18312be 0x199c224840b0136) (w 0x74416e81a70346 0xd2c1d086bf0396 0x23c40968d3a8697 0x2b342cd83f91916))))) (q (q (q (q (w 0x136c1a5892b0202 0xc3438d871d0bba 0x67c495434b987e 0x7dc10a820f123a) (w 0x131625984c4833f 0xd2c1f387630cad 0x5de26281771402 0x3428d82a9187e)) (q (w 0x67c3918a1f0f4e 0x1d24510886b126a 0x284c3d289691246 0x23c2154c18312be) (w 0x13140a7834b9b32 0xaa420a8c3f0a43 0x146c4358935033e 0x1e944b48a1f0f4e))) (q (q (w 0x2884509800d1246 0x248a154c7490306 0x1482154c2a916ca 0x146c4358935033e) (w 0x199a290cc3f12d2 0x1afc209861985ba 0x4042cd82fc8d07 0x1e9c29042fd8e36)) (q (w 0x255c1548a211426 0x1e943a48a1f1246 0x36c2154c00d0306 0x24744578bd111c6) (w 0x3304031891c8a43 0x25740fb821b0e6f 0x166c6b0892b022e 0x259c5b581e50b16)))) (q (q (q (w 0x257c25385dd128a 0x280412382d28f23 0x1fc49a84c502f2 0x28843d387a50a36) (w 0xd743958749143e 0x5e65098c3f0d4a 0x24d431282150a41 0x1a940bc807f03ee)) (q (w 0x257c2538791187e 0x1e944b484db16ca 0x288450985dd128a 0x248c154835d0e92) (w 0x268a0bcc183001a 0x1c7409f81df0506 0x7fc45941838bba 0x38543b542838272))) (q (q (w 0x322c5a5858b1222 0x253a154c71d1346 0x2a7427f82690c8e 0x1fbc3e48a3102e2) (w 0x225c4478b4b0e0e 0x77c4d182590e5e 0x1c6c26d813f061a 0x8246c141df81fa)) (q (w 0xb4e1048b971336 0x195c32c85bd17fd 0x13fa290c68b1abe 0x29bc542892f07a6) (w 0x2a72323ca9d1072 0x20fc71e8a6f045a 0x3f438d813f1b9a 0x8b41ab86468f23))))))) (w 0x3f438d871d09b6 0x1abc30d027e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(6,1139503621437317205),(9,1157518019946799189),(11,10920940888539839766533),(12,14020376745076497195109),(14,68010268680587347479486617),(17,98967322140813),(25,6937316980619277223369842771656711),(28,2576173058113166160119162902749204),(43,9445872513898734010525),(51,21761550277852453192908804),(52,140204712779935),(55,64684910875770694713770137),(60,15368822853),(61,7969930299079092543621),(63,4685968444013389955103),(66,767561209891769560786784108550),(70,900812294652559497),(71,131953274978448),(74,13356032097),(80,8412530502476195242009),(83,4422080338314117699579800034803847),(88,4503234736435614099234905578946695),(90,17181712537),(91,66497856775238581375606917),(95,2793753),(96,5192928284423000323306190218141718),(97,756683907134595081),(98,76774980683611986398986382),(99,14496997529),(106,130869245464505973024653331),(108,2695479),(110,1144052859925168344),(112,12081062043),(114,63475284052849770200481939),(121,1823973793681547270),(130,2353026940507877405003853953908809),(133,38085775287639561577226270),(141,9408979020254293754028),(143,8449599694788474871961),(148,4685909890618882252825),(149,7896161325634938921109),(151,7969952822025031950483),(154,846777897163571333),(164,51509978373943147924231511951496232964),(165,111229624522298881059979333),(173,4648863266889389105182),(175,421971072716437060355389843569280861544470),(176,65289890352963815388422277),(181,13356032126),(187,58129214069945125744080895776467986644670564658647650892994992722884084539445),(188,1139467886168547352),(190,14564270176),(193,633901769358115217764193312793),(194,14496899225),(197,15200626083974951534672),(200,132503634804905),(201,12987016787981905371153),(205,4686035998007800537161),(207,398664753096434776672381345845),(208,1270082716897075218),(213,9224371956933029240979),(214,9335083926778918805640),(216,544759510679549850211432243333),(218,562214267069036821920601037319683971629078),(219,708130115659372115451963482134),(220,29319919496391666742566937),(224,703187724824897537175839735820),(225,1157563658807279743),(226,125908376912005),(233,1328615222764298316),(237,292182261315732151377418469398),(239,42540427879298468957951291957772197913),(241,62870636590030026458628232),(242,314470925859569905735121412169),(244,4686035998004511760409),(245,77077212197062438848536726),(270,15790984951326181171294),(272,77380661434350472684601518),(282,56830784658962432128666317728688259076),(283,287231409033736142291944996884),(286,636377350968907360328410898601),(289,828761848849604741),(293,1026924631305814181),(300,35666780058375668963262486),(301,8892159402078049992839),(307,1144052860663341242),(310,999917878961684612),(318,1080989261941514281),(320,9408668239440116949140),(321,292183169190855145389981638676),(322,10330505466592283009046),(326,76471347307688872708833377),(328,250093207855174734044971270217),(331,20936618876463671189268982585958121476),(333,4575067281746162917404),(339,114861087508177387602190381),(340,348491184375815161870376183106981234655252),(341,4624854909797813294788254985568404),(342,26297162171436536256708615),(349,68627683143845851526741714616642584595),(353,224851335888900),(355,14020088509751603462195),(359,13577312602188096593959),(361,34155733495824480477544465),(371,11363757363134139375652),(373,139103052759068),(377,115154464449364470646194244),(380,16980517045),(381,810733700538114069),(382,314470925711950913299940810781),(383,17114734808),(387,1080987069898621072),(388,1544748417559986184),(391,56494542827986648748514142050712600580),(400,93091568209844249846513669),(402,1387141674136010772),(406,14130714927699797540944),(407,10330415389651463372805),(410,89464237222577360865640456),(413,13023973340269748535390),(415,5132014191137098403362697516916821),(417,6789217066326187810969),(420,2353017033360195295243216618029064),(421,1076477972108869766),(422,170428463366166),(426,29319919505397767626555414),(427,314467298676237652379140694041),(428,8412688192242479177875),(436,1071904545573322774),(437,15385107004170954899476),(438,9445746396615621009568),(440,1135011022027194523),(441,66499000599473590939918484),(444,114852565098911132782338093),(445,17181614281),(446,14094393499),(457,99136086640974748669255697),(458,1031440876323504277),(460,139100905914525),(462,9335137994716143583432),(464,139103053660317),(466,17181614233),(467,8449563658844361752708),(471,99135754568056224505733137),(475,11140980807),(481,17047216286),(482,7379269655362483707989),(487,1551056865050201848901373516838393244839462886045907075092),(491,14315051745353585434628),(513,963857187447447575),(516,1144046262788169902),(524,6267556756440176020243463320813588),(528,1481701871268839432),(534,29319919473846178935914504),(535,10367592616121956859924),(544,224306412503116),(551,1062190940680720776838831611925),(566,292183169117068167445875990550),(567,38388006895679902000398389),(568,972890232943943813),(571,15237582624165011775561),(573,1531274456545656852),(574,14093884496544902422622),(578,67103094659984316997820566),(583,968361341193601156),(599,14020088509751603462235),(601,9372022463565585965206),(604,17249067120),(610,628946084324702648607417032854),(612,905324691513966727),(615,102762974748764479068676164),(618,14093884498193632993367),(619,114861087508177387602452557),(635,157908300263994495514523627814103472701460),(637,224854020571180),(640,99136086627470547662479430),(646,1031443625974988949),(656,626470506108656412743521697960),(657,1540282755446259734),(660,1265563178176659478),(661,103370499912668569754288150),(667,13490266265),(673,1013430876867567764),(674,1139528917520589001),(676,1139528917520195737),(681,7933036810931807658129),(697,118210990121107),(698,1148557009174143198),(703,1153061709319626942),(705,314474553264276597673174990880),(724,2515249074903823188992562502352900),(727,123709890871453),(730,1153060607526084765),(742,1135030266232471708),(744,66498779297098099254927508),(748,7969930299079226695815),(755,103367511418527590241263641),(760,237713202851774116047855403052),(769,1062959476376248389),(776,14564384864),(778,972895731106103431),(780,16040640687),(798,110514274451588),(801,27112800355),(805,11437512777947031134246),(807,37783101318059662709833774),(816,15369609380),(829,34156176249234388490338350),(833,76775645059162305690402950),(839,132506520494249),(842,15790975927630359339028),(846,213856219611140),(859,1153060606586691772),(865,17181712585),(866,2810153),(867,10330505461644010881029),(872,111229919670204060412805168),(880,9482761486899036364936),(881,1860038328989302806),(882,77380587593334831548014749),(883,292183169190877664491053121558),(891,14093884491595489370191),(899,129359564235807841105625138),(916,314474553079768619037713752093),(918,257517825333530544712202788872),(923,2920924503773931374014305013145632),(929,1062975420369567944),(942,92363875885065),(946,7969925795479599325320),(948,1265559329550417945),(953,1148557008301703343),(954,14093884498194169970782),(958,1720444884026638398),(959,257515709381282286892631638024),(960,12618104419006816657427),(962,140204712566953),(963,15100977305),(968,35666521794940442859872281),(971,1032479775865302696979031826500),(974,140204713058494),(975,310374907631947240924395466014091417723028),(983,132506520682669),(984,1589840493758890006),(985,216055242866692),(986,1855536379099578400),(987,62870636653085369849487502),(988,124824616366432827151122451),(989,222652312633348),(990,7748447747163028619411),(991,12544348966810663755801),(992,3468379737511440990233),(993,66497856775239681491239059),(994,85768416796697),(995,132506520756425),(996,3547445),(997,12348719176),(998,161082346160172),(999,12987070831177568067609),(1002,6789217066326523355284),(1003,3547409),(1004,126033542186047456325828627),(1005,35667001419306203416535065),(1006,213861052039244),(1008,27204041057644087159070738),(1009,881448370657337257603008897060),(1012,990910679572709445),(1014,3514649),(1015,3547417),(1016,3186971),(1018,3318043),(1019,3350811),(1020,3514653),(1021,1337586683192983560),(1022,3514655),(1027,1540278906819764249),(1028,309514329408786528776199782420),(1029,76171182104317895183499396),(1031,3252519),(1033,3350823),(1036,3449129),(1037,3481897),(1038,1062975418221822120),(1039,3547433),(1040,216060075294796),(1041,216057927548972),(1042,3210102802481169088534),(1043,120960709206164),(1044,222105241501740),(1045,99136086640974748669124625),(1046,167679415926828),(1047,9482774990003484827814),(1049,9335083938323723813032),(1050,2810165),(1053,25691813727839492241530886),(1054,2548009),(1056,3137847),(1059,3547447),(1061,15052948535947314143303),(1062,35666780058377319036108822),(1064,13577312604388730724423),(1065,4648863266889523363870),(1066,3350847),(1067,4169450589554852831249),(1068,3187015),(1070,3252549),(1071,26374602851),(1072,3252551),(1076,3023177),(1077,69824827531295),(1078,42041480570875498275222456315264991400),(1080,222657145061452),(1081,257522057164172478927826354196),(1083,132505782550625),(1084,26643038307),(1085,27381235811),(1086,999917878962176071),(1087,1032535084037082625523725967380),(1089,14056941452306693111876),(1090,217709342736460),(1092,10330505457795518857223),(1094,292188911588520833979833827348),(1096,562996686222671901),(1098,9445872513900009455807),(1100,8781614062669124649094),(1101,107598382910851808959569961),(1102,126034354072493372836585513),(1105,77380587498732848476881044),(1106,107598567378292547061915721),(1107,959377234770149510),(1110,6653437518338606477285825278672921),(1113,292182262238226981049451331604),(1115,4612194980714644938793),(1116,14020088513050473963580),(1118,115767265332523599726624790),(1120,37782326446705681365180436),(1121,1031419433766404232),(1122,3481957),(1123,222855504085979456873701720068),(1126,200664764760108),(1128,33853944789827131569438764),(1129,126035128903307808897146909),(1131,9445872513899875238061),(1132,1396180761509871635),(1137,3481969),(1138,8117288054694178029629),(1141,124826203092717423957786683),(1142,633901773527709959895014596805),(1143,2576175540341064627155385100779568),(1144,13288931462),(1145,1153061709319749852),(1146,983027758704023976658423955460),(1149,287231408701649682178748104724),(1150,128452648465125391567962148),(1155,3137877),(1156,1878069770868924493),(1162,900803498021822473),(1163,1139548710608666793),(1164,725163654659670032),(1165,140204712902846),(1167,900799093062967305),(1170,594282856124500891624589729940),(1171,881451091183207301929778053156),(1172,3210116313278843133972),(1174,7822122094977765023765),(1176,9297861642867715055701),(1177,1589821251701473300),(1179,15532680978203457241156),(1180,107598678076773038303895588),(1181,1144031963700273247),(1185,140201021530278),(1194,9371909852130196578344),(1196,2140029502325107515398),(1197,103915996954781),(1215,139103053717710),(1216,594278926672802243065335120008),(1217,7674552683927042113669),(1220,1157565308007497906),(1222,15100879001),(1223,125732454658992389506015302),(1224,1020100375804530819952653279273),(1225,1391629878721429524),(1229,2892057),(1231,14093884498194169839678),(1232,1720444885033271327),(1233,12618104422856248696854),(1234,6383316631413488566420),(1235,940937193163764747767149928516),(1236,1396207701625028630),(1237,1720444882952806462),(1238,77682818994183747099074729),(1239,3416421),(1240,28412966809682178847457288),(1241,3579060201952221798408),(1242,93091568137790504703533081),(1243,1387155418501259289),(1244,1148536666665402575),(1245,3383639),(1247,1481735960290443286),(1248,3383607),(1249,2547993),(1250,35665599313605074752815124),(1251,35666447904376407380402198),(1252,1720444885033295903),(1253,3416445),(1254,309520072655047512638869700640),(1255,309521886338974382107604516944),(1256,309521886338974382107604516896),(1257,7564052382712138514580),(1258,107755696627749),(1260,131401304367238),(1261,1261055726567235604),(1262,544759509646406076895413289100),(1263,1261055726097432584),(1264,2393557092255444932944096265420817),(1266,1544804497485185046),(1267,8265118742703144231064),(1268,115759333232571904619429910),(1269,14295834808),(1270,77380587570808037050065044),(1271,1396180759832076310),(1273,1153061709319864540),(1274,12544308438262644121620),(1275,89464679944432381115809817),(1277,3383679),(1278,3137917),(1280,87421443301508),(1281,62870599741582824055120008),(1282,4132570614954423861292),(1283,7969952822025367494789),(1284,2535603292889062664220725840937040),(1285,93091568025196665124397081),(1286,103367511432038389123325971),(1287,140204713017564),(1288,14496997545),(1289,17249050720),(1290,17247993952),(1291,14564270164),(1292,14563311688),(1293,126035128867289459990429732),(1294,12544240880419607183380),(1295,17249067132),(1296,17248010364),(1297,1148557008301686972),(1298,2892087),(1299,62870636590033325060661384),(1300,38387453493361538668937248),(1301,17114833112),(1302,3121461),(1303,564555066070044689668406050948),(1304,3416405),(1307,14430052518),(1308,3514721),(1309,12415467544),(1310,3449173),(1311,1013428127752511641),(1312,115465033918161135642271766),(1313,3136320334185749331972),(1314,137453651771539),(1315,12416393268),(1316,8302007727800893153481),(1320,16175079608),(1322,7969952819276588228756),(1323,9445872508951536042172),(1324,117112149426308),(1325,1855536379099480096),(1326,3320765255823988736044),(1327,846777897163399315),(1329,9445872513898734067869),(1330,65287861030954679141466247),(1331,9335025395928627650708),(1332,995415378712182941),(1333,121510330744989),(1334,972890232944377992),(1335,3416373),(1337,12581201908815595192340),(1340,12544348966810663952413),(1341,2353017036080758018233946767392788),(1342,114852565098911132782731356),(1343,68916741666351189388239046),(1344,972895731106177159),(1345,287231408959917638049996210196),(1346,3514709),(1347,25692699239112873404039188),(1348,17114833080),(1349,17181352105),(1351,7674638256168252850309),(1352,8302007728899599098006),(1353,4259921471595861738612417798973396529923342380),(1354,9335052421375286984858),(1356,126034243319974085320417305),(1357,3791296844209500793609041653652669724245409796),(1358,1387155418031357977),(1359,9445872513899069612189),(1360,8043753310768959438996),(1361,14496768052),(1362,945889557857612051978509598742),(1363,68916741670855888258367620),(1364,37783433305389451108917273),(1365,14295441460),(1366,7220825053633943386419414843031561),(1367,37783433305389451108974621),(1369,14020097521897922011165),(1370,8302007728900404797638),(1371,121510733430962),(1372,1013430327178879177),(1373,201764276387884),(1374,959353042293112966),(1375,9335025395925070807187),(1376,972895730300788883),(1378,106389051217826614903808017),(1379,12544812900794403274772),(1381,1157563659545469103),(1385,1144046262788087982),(1387,102762421323924269040902169),(1388,2531625),(1391,5152286701149998147341654684778638),(1392,125908377215140),(1393,117112150016204),(1394,120410617634994),(1395,11363716812595618291732),(1396,83023128215684),(1397,17181253656),(1398,14429790361),(1399,118759336771736),(1400,1720444885033213983),(1401,3449175),(1403,3449161),(1404,1148538315999994054),(1405,279805884528888644087987830792),(1406,257520848090832965900962103304),(1407,1153061709319880926),(1408,1949822),(1411,1135039062862299332),(1412,76171182140342292813521032),(1413,15643410979491829563423),(1414,76776087650396990673756315),(1415,636377653200362270581901926569),(1416,139100905971886),(1417,3023145),(1418,314474553264218049226603929629),(1419,309521886338924839761984585760),(1420,1130506872711053460),(1421,1860051520645808150),(1422,9298240002968560173189),(1423,15385651979313117823036),(1424,1837538475210555468),(1425,63145550647122476797166260155119534116),(1426,2089198),(1430,14295572633),(1431,1139531116677685405),(1432,99517816225964),(1433,139103590523076),(1434,139103590523044),(1435,11363577184513824161817),(1436,139102315307155),(1437,12618104419006816870422),(1438,1396180759832076326),(1439,107598678076773038304157764),(1440,1013431426489106636),(1441,1396180761509675027),(1442,4686035998008136040479),(1443,103915996954652),(1444,15839567941),(1445,3514711),(1446,2810167),(1447,9224353939235515285650),(1448,927853684095951003),(1450,14295695513),(1451,89464348029142593159110694),(1452,14430052520),(1453,1359943),(1454,15975263202941212065817),(1455,139102919475378),(1456,12544222866021097578525),(1457,581671),(1458,13490389145),(1459,12987016787982039982112),(1460,12618523270815733563414),(1461,125357748035653),(1463,126035128930346450903801933),(1464,75564874335441879278280861),(1465,37783433354950489835978772),(1466,1540282755446382662),(1467,572025877991956511),(1468,140204578291884),(1469,120410953179314),(1470,12987016787981905764384),(1471,9445872513900143747260),(1472,17181630677),(1473,1062975418825867432),(1475,101716705206406),(1476,12618144956902162350105),(1477,12544308441011691626564),(1479,1122439),(1480,7010483411371250794591),(1481,99139185693982980500168729),(1484,15101255815),(1486,1135011021691650204),(1487,972891882211311751),(1488,123709890928846),(1489,12544240884268099321929),(1490,287229897544375165541547163668),(1491,109413085282471),(1492,3121493),(1493,69217054268010726790176788),(1494,71939277553794800009076881),(1495,99135643779503741924089881),(1497,218254266122244),(1499,4612122914324513988628),(1500,122609976574111),(1501,125908914118852),(1503,16174268513),(1504,9408830389920510238877),(1505,125907840114852),(1506,65288783476248604302254213),(1507,15385147558010427047996),(1508,12986944728737324933137),(1509,1144052860663316653),(1511,102266125492391),(1512,131944684003345),(1513,99136086609449551411879961),(1516,118211258949768),(1517,131951059410985),(1519,217707194990636),(1520,257520848017045989605989679112),(1522,1153061709319749822),(1523,314474553079768617940953825316),(1524,9445872513900143747292),(1526,63145550647122476797166260155119796292),(1527,279807698175895011507852148768),(1528,279807093712985204193264795680),(1529,139102650851475),(1530,13023869734385554604100),(1531,279804977834523939713378205728),(1532,11438134387407160565782),(1533,2531609),(1534,1391629878721413128),(1535,954875284611965093),(1536,841892318282196381833751724052),(1537,9445881505701738938527),(1538,122060220833942),(1539,7379454324941129851014),(1540,3481929),(1541,2695449),(1542,279804977834532940315361837088),(1543,292183169190877664491052728342),(1544,99136086640987943144554504),(1545,125355601207437),(1546,35062427820024499074736153),(1547,27808430103891370167156756),(1548,27808430103891370167140360),(1549,3579051193653321211912),(1550,65289927187903518518485139),(1551,905307647540011140),(1552,1080994217999302821),(1553,218254736023556),(1554,1837530776884428881),(1556,7564052382712339865754),(1557,344405636788797412577180640848649682845841),(1558,99135643833552435346219033),(1562,76473302878739515617616004),(1563,132506520559789),(1564,7932901679850289528979),(1565,968373436358566035),(1566,841834289141923650176471539732),(1567,1949793),(1568,909409),(1569,15090697706921468829704),(1570,16980517048),(1571,222852783929030785421197803548),(1572,17114734776),(1574,38387748641265069089865760),(1575,12987079838376621940768),(1576,14093884498192559169598),(1577,7464832944337904382841231724101673),(1578,1396180759831846931),(1579,972895731307823254),(1580,977399327914262568),(1581,1013428677843869843),(1582,1153060607593251003),(1583,88521356574736),(1584,959366236432646278),(1585,1720444884026662943),(1586,9335025395928627847325),(1587,139105066664108),(1588,56826890376898315890425389822840610820),(1589,9335025395928628043977),(1590,8117540287063797440645),(1591,9445872502353392214173),(1592,11437512777946494058503),(1593,12987016787981436035104),(1594,122060220833993),(1595,11437553347727341117465),(1596,3137817),(1597,12987070831176964505632),(1598,14020097521898996146236),(1599,7707625169460289786072603707146268),(1600,2250764014361342476316),(1602,1032479775865302696979031826468),(1603,1787975782988161030),(1604,118211460276420),(1605,314471832295657678928018063380),(1607,4132331908230449299472),(1608,89464348029139843910148101),(1609,85767611424789),(1610,37480832969667857997201452),(1611,8449622216635707965641),(1613,314470925970205327583498280968),(1615,122609975935006),(1616,12101951378659562012680),(1618,15973671113),(1619,99135754491495030974652441),(1620,14020088513049668231213),(1621,940942028867007175288410374204),(1622,99135754568059523376398344),(1623,108312969494662),(1624,1148555358832550047),(1625,118211795820694),(1626,12544240884268099248148),(1627,972895727079120967),(1628,14093884494345342009403),(1629,37783285731457754636484630),(1630,12544308439912179998740),(1631,1540278906820018201),(1632,257520848090832965900827885576),(1633,102763306875734995457712201),(1634,132504440135849),(1635,8892299018614703702167),(1636,990910679573217413),(1637,38388006895649661806395414),(1638,7268863942938726662278),(1639,17114734689),(1640,1824027674583752780),(1641,2287567419519688425480),(1642,1783495277937418316),(1643,10330415389651731947542),(1644,544758000333941088814342766726),(1645,12544222866020157857817),(1647,8117540287063193264261),(1648,15973605577),(1649,17114456265),(1651,1031432078888337540),(1652,9445872501803636400285),(1653,972895730502500488),(1654,9335178530960543547549),(1655,1153061709319364767),(1656,544758906216522944908151144581),(1657,1139548159779184797),(1658,140204713033950),(1659,2924853),(1660,972895731106570390),(1661,8117414155483744403489),(1662,2474746160557239841457292339200020),(1663,1139528917520195732),(1665,972894631594926228),(1666,14295670937),(1667,17114603736),(1668,103669890568996971143118898),(1669,16175079640),(1670,999917878962176135),(1671,122060220833927),(1672,126035018231867610875183157),(1674,1144046261714337927),(1675,13490266247),(1676,16175079639),(1677,972895731106242695),(1678,71637304344289428509073540),(1680,1062975418825908405),(1681,10330505461644010897425),(1682,9445818464105330450577),(1683,9335025395928627650713),(1684,15200639567282351521828),(1685,8449599696438547783828),(1686,990910679572709523),(1687,138554573168781),(1689,1135039063399170237),(1690,16980386008),(1691,16980517080),(1692,1535741218305245192),(1694,12986944727638752878617),(1696,999919528296767638),(1697,125907236102277),(1698,9371954918370355814558),(1699,5192923328738667914020240177209492),(1701,101710664368151),(1702,10330568541177731350553),(1703,450414392455315500),(1704,9408654724793481027741),(1705,1144046262788145329),(1706,1085468677011480712),(1707,4685878361574743728172),(1708,17181712597),(1709,77380587633858423040450581),(1710,38388006945224996063715360),(1711,9335137994716076212392),(1712,139100905971740),(1713,314474553264276597673174933536),(1714,1842018980395655174),(1716,11363748355934951743524),(1717,123709689569481),(1718,1860038328989499417),(1719,102266997989525),(1720,2793783),(1721,114852565098911131373051949),(1722,1031437027764445348),(1723,421969743123357901666981808941357879934980),(1724,126035128903311656718057517),(1725,1468218013576126470),(1728,881448370657337264749968695332),(1730,16980385993),(1731,139103590326445),(1732,13490364569),(1733,14429888665),(1734,38387896309803694757945382),(1735,17114603704),(1736,9335178530961348853917),(1737,102763306875732796166021140),(1738,72846525419913222427287684),(1741,117661167304838),(1742,8744729581171271827592),(1743,2089201),(1745,1080994217999302797),(1746,2878016373705731522564),(1747,16980386005),(1748,38386900045993434027507756),(1749,1026930679424852100),(1750,1697280620208058318852),(1751,21762140573662811898560516),(1752,111225344864159682557190192),(1753,3468379745756368805908),(1754,99135754568063921825587268),(1755,93091568209844249846685716),(1756,309517956776577237110430744620),(1757,828759099802173573),(1758,8744747577974843482260),(1759,29017651170518961356374044),(1761,14429790343),(1762,1783478785128718412),(1763,8744770122914773704864),(1764,27203967239142594794635270),(1765,990909029500002437),(1766,1396163717401845785),(1767,1071965574643646598),(1768,963883583378350217),(1769,1949831),(1770,3320765255824928464902),(1771,10330559516384411435016),(1774,1860038328989302809),(1775,954875284611965077),(1776,12618104422856248672275),(1778,1013429226996031622),(1781,14020088509751603454037),(1782,89464347903039054343864345),(1783,15200626076827186176032),(1784,12987079838376689066064),(1785,106390158108042179981795401),(1786,16174669921),(1787,2535603292888878156238794730913865),(1788,11363649245956354228265),(1789,1261025489527668755),(1790,871608923411475771952847912968),(1791,99135754491495030840434713),(1792,17531121683047830522052612),(1793,14020088509751603486811),(1794,123323420671532149682978848),(1795,14020088509751603191861),(1796,1787976882365546500),(1797,14647097629632178044934),(1798,10330568516986596392967),(1799,1842020077893992452),(1806,30226798351064124178899015),(1807,1783487578738401321),(1808,1783494178157273166),(1810,1148522920823586975),(1811,12618104419007622356999),(1812,125907236200617),(1813,88521223381022),(1814,626464157218668824716580651153),(1815,123705863938078),(1816,123705863905308),(1819,8744680039376146169992),(1820,1324092927747874822),(1821,93702598237121689726115846),(1822,6308121575647479361091357823385620),(1823,1842018978516606982),(1824,3813890259493122497546590849932919702821191700),(1825,115457101795695841719599151),(1826,93091568245876895357747245),(1829,130304611565733),(1830,10773348932546904498180),(1832,1144046260103528614),(1833,4021664959535279095836),(1834,16174669990),(1835,8892159402078050238597),(1837,16980385976),(1838,139103590260905),(1841,1139541013222080686),(1842,2089135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562863 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a743f7826902e1 0x268c20c8259112e 0x1c6c26d813f061a 0xc244d1464781fa) (w 0x5c40da87e48613 0x2a74113826909f6 0x10641d683b306a6 0x4fc18687911c7a)) (q (w 0x3f438d871d09b6 0x8b41e684f6836b 0x6d432344f78e36 0x7e445941b58e3a) (w 0x191e38e81390bda 0x1e462f683b51099 0x1fb45428c3d1a99 0x26541168a9d1072))) (q (q (w 0x1c8409f81df0182 0x77e07e871b09b6 0x214a141c5df0505 0x1f6c54e8255044e) (w 0x38f420c835306a2 0x1c8409f830d0506 0x30220cc0fd0e36 0x191420c40c1827e)) (q (w 0x16341ab41df83be 0x1c6c2ee81b51916 0x77a1abc13f01fa 0x25143a483571442) (w 0xaa20efc00d02f2 0x1fc40ce42a99882 0x1aec1cc822086af 0x257a20ccc3f0d72)))) (q (q (q (w 0x251426d84f70d86 0x284c006817901fa 0x190227bc1df12ca 0x24744af84c70ac6) (w 0x162c02f806503ee 0x1c7464583091166 0x18fc2b1895e80bf 0x24740b884b700ca)) (q (w 0x222c0fb82030fde 0x16b427e8ba50892 0x284c2c585bd05d6 0x6d44a244b792ca) (w 0x6d60bc800d09ee 0x2cdc27f83c713a9 0x1be43f38a6f1462 0x257c032830902e2))) (q (q (w 0x1c6c4a284db0d86 0x284c006817901fa 0x225227bc1df12ca 0x174c5f28575096e) (w 0x1c6c4a284db09ee 0x284c006817901fa 0x25b439d81df12ca 0x6d60bc813f036a)) (q (w 0x2c18c81a30555 0x101421b807700da 0x24d40fb83c7092a 0x303c27c861d12be) (w 0x162c1d081e508da 0x358449580e709b6 0x28c417c896901ee 0x268c4dd88a9111e))))) (q (q (q (q (w 0x77e322871d0bba 0x94c1d084890ccd 0x1bfc39782591ab6 0x136c61f86a50eee) (w 0x177407b892b0e3a 0x1774227891103cb 0x84c0d8444f82f2 0x1dbc15e8d47049a)) (q (w 0x9dc3628cbe8363 0x1994331825307f2 0x257c22480650d7a 0xa8c0d886c30d2e) (w 0x1dbc39f8225057a 0x25941758a9f1146 0xbe4006894509b6 0x24ac2da8d6101ce))) (q (q (w 0x6d44ab817901ee 0x358415441b1889e 0xaa626d85dd11f6 0x257c56380651a71) (w 0xaea175c4db0d86 0x149c1e487e11c3a 0x1f9451889bb09fe 0x257c03281710fce)) (q (w 0xbac32286c31c7a 0xaa44b2805f0bca 0x87202fc71d09b6 0x1c742ee89a31696) (w 0xaee4d48666843b 0x27044dd852707f2 0x257c03281710fca 0x1bbc10e89650d86)))) (q (q (q (w 0x136c0d8805f0de6 0x255c006894502f2 0x5e409f871d036a 0xa7c03483be80bf) (w 0x255c17c811b053a 0x255c6b08419036a 0x24ac1d0857f036a 0x5e439d8d5b01ee)) (q (w 0x32fa034c05f12da 0x16439088d91b4a 0x26ec706817100ca 0x22041d488470fde) (w 0x13f4235857f1116 0x24ac531858b0742 0x46e39d84db11f6 0x6c635c8b110441))) (q (q (w 0x259c49a8c3f19de 0x46c37687170506 0x344a2817900d2 0x17c4b681b512ae) (w 0x1aec5888a2280d3 0x28c427e8b250b16 0x257c03281710fce 0x3dc4a284db0d86)) (q (w 0x1cec4b28a9f1256 0x15d43b981b08237 0x257c03283090ba6 0x1bb438b89670d86) (w 0x2a7c49580f70236 0x25140bc806912ca 0x1cec0da8957001a 0x5e409f805f12da)))))) (q (q (q (q (q (w 0x1a66098b1880bf 0x313c028849b0b51 0x5cc607862518e6 0x225c3f780fb09b6) (w 0x1c744d189bb1152 0x77c615411b8bba 0x24ac07382f912ce 0x13e20d8c0f71ac2)) (q (w 0x77e2c587611692 0x69c15186bd0891 0x72c04c8097034a 0x284c61f81df03a2) (w 0x24ac26d81b103bf 0x7dc43589351ac2 0x1c744d1888f1462 0x46c104891d0bba))) (q (q (w 0x288407380f7027e 0x1d244a282f912d2 0x1bbc10e411b9426 0x284c09f811b0363) (w 0x73208dc7491442 0x1cf40d3876d1b46 0xbae25a84bf0892 0x1a9c3548d571525)) (q (w 0xb9436b86d50cfa 0x2c05282eb019e 0x259c6158121021e 0x216a175c2f912d2) (w 0x1bfc39c80d506ae 0x191410e830f07b2 0x165c2c6861b05d6 0x136c44684ff0b16)))) (q (q (q (w 0xb4c48e8283126a 0x13c44b82f912d2 0x1f140fb805100b2 0x224c471888f1462) (w 0x2d2c48889bb1152 0xc24032895f1346 0x22cc1028d61128a 0x177438e800d0236)) (q (w 0x284c0bc87491442 0x6c40da895700be 0x1d2402f8a211426 0x3442006c179027e) (w 0x21419540518e36 0x1acc1d0892a80bf 0xe461f8d5f0202 0x19c4339896712d2))) (q (q (w 0xd7c51d856712be 0x343a487270e4a 0x5da01cc31f1246 0x30fc4358935033e) (w 0x257c4b38b650ace 0x146c4a286730cde 0x25a43b88613001a 0x260c18240d58f4a)) (q (w 0xa5403784830922 0x28040a782410d06 0x24d471584c50302 0x1dc4309851b00fe) (w 0x30fc352892b06be 0xbf433689671cba 0x14dc1af872b12be 0x25a400684db01aa))))) (q (q (q (q (w 0xe649180390f4a 0x259c11f83950519 0x257c339866d128a 0x31c1ae89690ace) (w 0x367c4b4406f85f2 0x28ec2b3895f0ce6 0x28844b687270e4a 0x248c03789570072)) (q (w 0xe6006874909e6 0xe2037c16306c1 0x192427f407f8306 0x223c3e48a31153a) (w 0x136c09f89a3112e 0x177400680fd0e36 0x4ac0ef40d58e3a 0x223c262891d1462))) (q (q (w 0x268c0fb82090702 0x13cc09f8db30fb6 0x1dc40b186130a36 0xa0c49a871b063e) (w 0x259c61f871d01fa 0x17740dc892b01aa 0xe403f87a509b6 0x1bbc0f282a880ff)) (q (w 0x268c5a5821d1222 0x3562ee871d027e 0x9bc10e86ff04b1 0x136c4a2811b0612) (w 0x4fc2ee871d001a 0x1f540418a028237 0x7dc3e28495123a 0x303c30e819301ce)))) (q (q (q (w 0x191438b833f1916 0x22a417c896909b6 0x177438e89a31376 0x10cc0d6408386b6) (w 0x15a404189671c52 0x24d408d835b0e56 0x146c279813f10d6 0x255c06a81630c26)) (q (w 0x251203fc03900fe 0xbe454589690cde 0x20e00680c112ae 0x88458880c112ad) (w 0x259c61f86b90d76 0x1fc510896d0106 0x32fa01cc7490072 0x1fbc4dd81710836))) (q (q (w 0x5c203fc88b1102 0x1fc563408397f6 0x2a2c4ab8d4b01fa 0x136c3228671128a) (w 0x148203fc95f0e4e 0x994339896905f2 0x13cc1e740c192be 0xc3407e871b0a36)) (q (w 0x2a2c4ab8d4b0e42 0x1c9c27980c1128a 0x1594491807f12ce 0x284c39289650ac6) (w 0x1e42006c00d0072 0x95c12c4039828a 0xc3401c407f828e 0x195c61a865a8183))))))) (q (q (q (q (q (q (w 0xf9c123865a81ab 0x12602486668237 0x350a095c6bb0cc9 0x22ac30e417787ce) (w 0x606728866682f3 0x60e54e8e4d136d 0x4aa0cfcbfb0649 0x2cca095c2a3179e)) (q (w 0x1a4c15141ad87be 0x6d63598ce08363 0x19620dcc0050491 0xeda0efc81d0566) (w 0xeec71241e584a6 0x196435b8bfe843b 0x88634587a50cae 0xc0a137c2c1038d))) (q (q (w 0xa0e06880c905aa 0xce40b888f0065 0x198a146c73f1cc5 0xd2a14ac48308fe) (w 0x33bc1cc42a9800a 0xa343b742d38ed6 0x341a146c3990ed6 0xfcc06a42d58aca)) (q (w 0x67217ec00505d7 0x89c19343058ae2 0x2de08a80b68613 0x38e071858509e1) (w 0x2262156c1470559 0x2be05980af05c2 0x2292187c54b1571 0x1c845a1433f8cda)))) (q (q (q (w 0xeee38a8d7286af 0xc821e7c4e10bcd 0x1c6c4da43218e32 0xde638a837887b3) (w 0x249a1f3c7171985 0x1c4453e44198e22 0x113e3908e268837 0x35e21c9c6730725)) (q (w 0x1694460447f8e2a 0x131638a88d2896f 0x2dba00ec5fb0039 0x2405844f78e26) (w 0x12ce35c84b28163 0x30201cc7210071 0xb6c05740c18e3a 0xb6e38b8a7a815f))) (q (q (w 0x326a290c0011c75 0x1c8412c45378932 0x1fe390807e84b3 0x35da14bc365052d) (w 0x290c54d454b8e42 0x15d61cf8a5e8ae3 0xfd4219825b0d3d 0xc5c151851308c2)) (q (w 0x336400282bd049a 0x1db438685170caa 0xd1c2e383410e16 0x33a212dc39f024a) (w 0xe34262434198de 0x762a7801c8867 0x191a058c4470161 0x1c8429044c581ee))))) (q (q (q (q (w 0x11b609c846c8a43 0x8d22b8c7130ae1 0x1944ef42358e42 0x16161e68a1c8aff) (w 0x16a63458d2116fd 0x6c22f3ca310b09 0xe643b5876f0e7e 0x1c6038843a8363)) (q (w 0x182e30586b91759 0x7ba30dcabb0d5d 0x8ac195463f834e 0x102c13086668c83) (w 0x1d603a818c8c8f 0x1e7a324c6b91649 0x1dbc451873f057a 0x1704679839f0b6a))) (q (q (w 0x7440348d908b6b 0x1ea41cf85c1124a 0x289431340698b6a 0x170634886e48b6b) (w 0x1a0e5888c5d0545 0xc4409989930655 0xc46294816e8267 0x1742294ca6f10fd)) (q (w 0x35415e8761004e 0xf8c570837b0cae 0x17461fc8ca086f7 0x2afa348c3dd0891) (w 0x266c0b746938222 0x177c09c86250d3f 0x71401385188273 0x235c4f946b787de)))) (q (q (q (w 0x48c0e846c58e76 0x344b046e58126 0x354c14e8a2e8ddb 0x1dce12081c48df3) (w 0x20a23c8c6a50cc9 0x22123c9c3830712 0x149447a84e1067e 0x26ec2ee84770f3f)) (q (w 0x1f6e22b83f48f53 0x36b21dbc3b71481 0x79452047e189c6 0x1f0a0f2cb890dc6) (w 0x369c4b047c38222 0x6023ffc00d0fe3 0xa3c180828f05ea 0x1b943e1800b04be))) (q (q (w 0xca41958381044a 0xecc3f042f58b8e 0x26ec6b686e30a4a 0x2b7a3f0c13f0e42) (w 0xea46cd804b008e 0x9644f282530cce 0x20c417a86f10a4a 0x1f140ff89350fc2)) (q (w 0x146c4b2891d0bba 0x1dc418682650e42 0x5bc0fb8171009e 0x16c0308961027e) (w 0x4fc006817100a6 0xedc5c44805882a 0xd4c12989650bba 0x1f944e089bb13f6)))))) (q (q (q (q (q (w 0x4fc39087ff100a 0xb4c49a43b7861a 0x1cec3e281ff0b8e 0x174c5b3896885a7) (w 0x37341d487950f3a 0x1f943f789c1116a 0x25b439d82d302de 0x1ffc4b08a2112ca)) (q (w 0x3409f8749076e 0x5dc31e866685a7 0x1c6412c896704a6 0x7921dbc30d0de2) (w 0x177409f89bb13f6 0x24d41db82f483cb 0x8240ff8693123a 0x5bc02781f70f8a))) (q (q (w 0x7943f2883102e2 0x1c945158a210bba 0x1fc450c895f12ca 0x4fc3a482d312c2) (w 0x1c92169c30d001a 0x255a17ac749142a 0x1c646db42d385a6 0x18f661286d2876f)) (q (w 0x30241a98b6317a5 0x15fc3f287eb1382 0x1f2c186813f0e42 0x396c4a2896512d2) (w 0xb4c0068361188a 0x1bc4271805e85a7 0x95c2ee83ad0a4a 0x17e186872106a6)))) (q (q (q (w 0xb4e49182d312ad 0x24aa02bc5c700ad 0x155c69546d39c5e 0x146447689ec8f3b) (w 0x11223e5c5c714ce 0xf2c46347f187d2 0x26c23ffc427084a 0x3692402c05307fa)) (q (w 0x12845c9484d806e 0x136427088850a2e 0xf6a250c52511ea 0x4f4402484f90b6) (w 0x8b4113854a827b 0x1f8401e8b888a97 0x177409f89bb0dc6 0x1ed62ee87b48dc7))) (q (q (w 0x25ca3f0cda712c9 0x201613e89750cde 0x26ec2ee8c411481 0xf9452c485393f6) (w 0x10ec21e85130816 0x2e3c005486b8aba 0x144c28c802109d2 0x2a92435c55d10d6)) (q (w 0x2d6c5c448758e3a 0x22560178d9a90ff 0x211c1a988a39b5a 0xb1412e887f112e) (w 0x7fc48e89351c5a 0x18942c581f70f8a 0x39c28d84a71be6 0x2f2420a813f0e3a))))) (q (q (q (q (w 0x177413286e31152 0xc3407580f912d2 0x112435e84088dc7 0x10a427383dd0cc6) (w 0x171c4358a670a32 0x21fe495895f1432 0x1dc4073800d0dc6 0x387c13d46e381ea)) (q (w 0x279442383ad010a 0xff42508bb3112e 0x1943398bd30a6e 0x25142e3881510ca) (w 0x39c495896910a6 0x3ac07c80f50e3a 0x21fc371813f0bba 0x1dc4073800d0fc2))) (q (q (w 0x3952042c2d301ea 0x1e942e381b104ba 0x21462283611256 0x344b082d301ea) (w 0x6c62418448810b 0x152a042c08512ad 0x6ac22444a1861a 0x149c2ed884c8357)) (q (w 0x2144b6454b8a4a 0x30fc35d8056810b 0x24ac4b2873b0f36 0xb4c07a8da7010a) (w 0x2164ab80578dda 0xb4e01280210191 0x1f7c08346e387ea 0x138c6f041078d3a)))) (q (q (q (w 0x21604289228fbf 0x1f861d982551679 0x322426c5ed1269 0x115c0d840c9814a) (w 0x51e0a38c708363 0x1eea429c3811139 0x3be3c980ef01fe 0xc823c9c3811bf1)) (q (w 0x139c28840ff81fe 0x139c387487f8b62 0x26ec02f8d6c914b 0x1f9c3f28a6f1382) (w 0x67e0cf817480bf 0x15fa210c4210849 0x17e09f85dd00be 0x3ba457c3c71135))) (q (q (w 0x17f40fa48b1828e 0xf4432840b38166 0x19aa459c671045e 0x19ae35e8261081e) (w 0x357a217c42f0afd 0x1a2c6228a571a42 0x22ee13f86668d17 0x144c0c684e9183d)) (q (w 0x372c500855f1b96 0x279445e88749183 0x1c20a2c3b5028a 0x8144ed48758abe) (w 0x231e6b08956917b 0x10f215ac2b50605 0xc92469c55f0102 0x30420ddc1bd0376)))))))) (q (q (q (q (q (q (q (w 0x33b202ec05d07a2 0x383a0dec5c7124a 0x11043d483258fbe 0x11dc02e859f0b22) (w 0x35223bc9bb1be6 0x47e1f1811f1b96 0x167e3bb82d10d59 0x1f7c1058bb31005)) (q (w 0x164461246ad828a 0x1e7a2c8c6250c42 0x50470448d787f6 0x1ae44bf86c48283) (w 0x1cec6588aff1806 0xfe428f82ba8d8b 0x147e09f8cd68577 0x133422d84570cad))) (q (q (w 0x236608e8ce6899b 0x2832476c4e71781 0x3cc36348f789c6 0x3ce40688110f66) (w 0xd12363c8d70a45 0xd1246bc76d1842 0xb5c14746558caa 0xedc0778df891f7)) (q (w 0x37cc0dd862481df 0x11da0ddc5dd094e 0x20e460488c51472 0x1c743388831106e) (w 0x1f8445844778bba 0x37e41db88b5108e 0x6ee18684770376 0x2142b081190f95)))) (q (q (q (w 0xe9404244778682 0x33b423088d68f97 0x319428c87090e1a 0x49412d839f0e46) (w 0x1c740dd439f8b8e 0x1ab431241bb845a 0x223c455805d075e 0x6f41c0889d10ce)) (q (w 0x5141868e2b00fe 0x58c25385dd0e3a 0x1c2426c83c70232 0x171c08c8d270a32) (w 0x25a44b381bb1256 0x288468289570ac2 0x257c4a288050e92 0x26bc09f87a880bb))) (q (q (w 0x330445588a907a2 0xe7c3e280650c4a 0x129c02e80851246 0x25a438e85dd100a) (w 0x28844a2895f12ce 0x1b1449a405d8e92 0x1ea42e985df12da 0x1f944d789bb0f3e)) (q (w 0x5cc1e883fb0fce 0x1c8409f877f0842 0x2014253820500ca 0x259c4b4892b1246) (w 0x17423b894512be 0x1f2a02ec05d074a 0x25920ddc7a505f2 0x1766d381bb00ba))))) (q (q (q (q (w 0x1dea0a2c5ed0289 0x1e5a0ddc739075a 0xb6a0dec66d079a 0x19c41e688730e0a) (w 0x1534683439f845a 0x1ab62a68d3488ef 0x5ba362c6b30cc5 0x5ba0eac1d503b2)) (q (w 0xf8c32b41d981fa 0x1e5e12a8e008e73 0x18ea3cfc8d90a31 0x1b3a242c5fd090a) (w 0xd4a3d4c6790cde 0x3ac07c87971846 0x66c4b147cb861a 0x19945d386629163))) (q (q (w 0xca4516875491af 0xe3438a81010b4a 0x236638f8c768eab 0x1fb45428b4b1c81) (w 0x29cc53c492589b6 0x194a493c7130202 0x86448e492f8cde 0xf0616f83c092bb)) (q (w 0x7f649a81fd1239 0x2486490806112dd 0xb1a0a1c1431765 0x1bbc3ab42c78de6) (w 0x1a9c3be46f38ea6 0x1cec2e547538bc2 0x5423d496f8e82 0x22d43f780fb02ea)))) (q (q (q (w 0x23b200ac8ab1462 0x440b748ed8b66 0x84147401182e6 0xc22147c2410cb6) (w 0x4942a143098716 0x1cd4399864e8a87 0x25ce0108b088c9f 0x25de2d284db1749)) (q (w 0x16124c1c0a11295 0x19724c9c39f0e02 0x40c0a4465d8d2e 0x382a0a4c30d01e2) (w 0x174c43e499581e2 0x265e1fd852290fb 0x26662cc81bd02f1 0x2662178c82d05e1))) (q (q (w 0x24cc30e482d894e 0x26661d68cb89267 0x2a0a4c9c0fd1325 0x19fc4d3499b8412) (w 0x163c257499d8792 0x23f637d88fc895f 0x29bc4d789390641 0x32fa49cc2330e32)) (q (w 0x16ec28c4835906a 0x19946838ad2934f 0x16ec2a149a98cce 0xdb61b684128a87) (w 0x19dc69788e50e9d 0x153c0a88a9091cb 0x26762d1899c8a9f 0x199c33182dd0d7d)))))) (q (q (q (q (q (w 0x26d62a385149363 0x106a4dec0651bad 0x25c0e349d78dfa 0x2dcc47e888693b7) (w 0x157428848fd89fa 0xe2c1188d6893bf 0x16124f1c71906f2 0x279626d857f017e)) (q (w 0x263a4f6c7131bed 0x32aa0dec4a7037a 0x272c2c286530646 0xf3438d8a31135e) (w 0x156e2ad89a68ca7 0x2c62fe82170161 0x34324c7c5f71a19 0x1bf429349a78be6))) (q (q (w 0x1d0445246f58dea 0x92400f8436914b 0x2c1c32b82bd08b6 0x10de27088ea803f) (w 0x1bf437d86ef0209 0x1eca377c74d020b 0x1b406447b381d6 0x136c41a89b693e3)) (q (w 0x27ce2028a7e906b 0x1f7a493c38d124d 0x14920e9c52103a6 0x41c5d9813f1b8a) (w 0x3ac1168132820f 0x26bc3f184f88267 0x2882290c7171462 0x1f7e45a86270b42)))) (q (q (q (w 0x189a3f1c7fb04f5 0x19421649f98b3a 0x27fe20686c4885b 0x14643ce802b049d) (w 0x93c1f18ce68057 0xae2ac802b004e 0x195a127c30d085d 0x18046a0442f8d1a)) (q (w 0x176c24b83548f3b 0x26d627289b486ab 0x36b2501c29d0d7d 0x377400888f70762) (w 0x1fc247bc7211ada 0x9b429e8577090e 0x123429c448789ca 0x123429f4a0d8cc6))) (q (q (w 0x32dc30e4a138912 0xec0b94a1d883e 0x1244784a2380a6 0x1943fd83348093) (w 0x28962068ab48ff7 0x1e5a097c4e9025d 0x11cc6ea4a2f870a 0x7241b881d09467)) (q (w 0x113622683da86e3 0x10f251ac5f31a81 0x16cc28946df8dbe 0x156e08c855a9477) (w 0x44e27481130a25 0x173a520c14d0a79 0x27ca2e7c443088e 0x198c4d884430906))))) (q (q (q (q (w 0x37745b1852293e7 0x2a8a291c13f1376 0xa7446b4a4b8aca 0x26844fe841a949b) (w 0x4144f649fd8e62 0x188e3d88622820b 0xd82527c0651835 0x294e39287270aaa)) (q (w 0x123a2bcc5790e1d 0x1002247c26d02ae 0x19cc2808c1100aa 0x11844b94401894e) (w 0x25ce12086590cb6 0x295e2ee87131915 0xb143ab864f0ea1 0x1d5e071837c8c9f))) (q (q (w 0x5b252fc3130f2d 0xecc6404a6181ce 0x101c4f94a63875a 0x1c744f4899e94cf) (w 0x19cc17686d693d3 0x29ce1fd8b8894e3 0x29d62ee813f13d1 0xdb2179c70105e5)) (q (w 0x1b0c3318665009a 0x19940268b8686db 0x2fc4fa46c38cc6 0x160438740bf8afe) (w 0x35e06b80db0a76 0x15ec24380df0e1d 0x139406b85130a2a 0x16c0298bb281af)))) (q (q (q (w 0x27d62038af8890f 0x29de2aa81511a81 0x29e62a384e50a71 0x2332256c4ad1589) (w 0x1a2664a86890d56 0x1a243a986a90cf5 0xabe3268651055e 0x186635f84070c31)) (q (w 0x11a2328c4431a89 0x133a04dc3e10136 0x167c3bd43e18792 0x1ae03580c8899f) (w 0x167e2f084970c39 0x11b233dc5ed13f9 0x3012236c59909b6 0x348a344cd0f15d2))) (q (q (w 0x29406646a98412 0x332434488268d57 0x18ea466c4e50a8e 0x2b9c5b049fd843e) (w 0x28c445a87c90202 0x272c6554a7b9156 0xb7c35f4a7d935e 0x9423183f2951b)) (q (w 0x19e459f85849523 0x2a4e4d78a31079a 0xa2c333842b0cb5 0x3e43d9442b850e) (w 0x12fe25f89f08f67 0x21ca257c711095d 0x13bc55b49f18e02 0x2a6e2778ae4952f))))))) (q (q (q (q (q (q (w 0x91432c82bf0689 0x1fc42178448953f 0x91c0e2800a954b 0x13ac5af41c58016) (w 0x11241f6865c9563 0x484016465d848e 0x2ade1228d74956b 0x229635c88a50891)) (q (w 0x2ae608781210015 0x2aee4a4800d1295 0x245648a8bdb04f1 0x12de4488101096d) (w 0x196a448c7f10cad 0x2afe3f888911a3a 0x2b0e23384630cad 0x102c1ef8e370cad))) (q (q (w 0xa843a34ac5971e 0xf8c3d74ac795a6 0x1ee03d82488f5f 0x157c57083e30f5e) (w 0x1ebe1b28e528abf 0x2b261a88e3906a5 0x1dd2566cc871c41 0x29da168cc5105a2)) (q (w 0x86c05b46018c02 0x155e2ab8a48816f 0x6ea524c7151c0d 0x13ac4d341bb8e3e) (w 0x29062768a40934f 0x37aa4ccc71f1331 0x1c840a34a778e26 0x51638e8144828f)))) (q (q (q (w 0xc22567c7171b01 0x103450643098e2a 0x12de1c684b6941b 0xd52192c7210649) (w 0xf34290435587f6 0x4e60ff81388a43 0x1bba4bbc0f712ed 0x147415d46ef8e2e)) (q (w 0x147638988fc8577 0x23f668b81770015 0x8c1b882b903a1 0x34bc6de83708047) (w 0x38a411f83a68573 0x11042f284ce874f 0x2e72267cb2111b6 0xed45144ad1853a))) (q (q (w 0x15b43a84ad58bc6 0x121c621456d8e66 0x2b6e2f08cd50882 0x14c1618e3f1bf5) (w 0xca256ecc4300b6 0x22a572c30d0e2a 0x106a045c0070012 0x192c13a4ae78e62)) (q (w 0x1c541c68a0a8c97 0xd9c1b283509417 0x1b1620786c486cf 0x139c0058449160e) (w 0x146428a812f08ca 0x10bc362844895d3 0x12fe04c84be8d8b 0x17c257ac1111a59))))) (q (q (q (q (w 0xd4c2928473059a 0x27044dd8cbf1b9a 0x17c609f8721061a 0x1c8465f8a330a49) (w 0x3ec0b84a33827e 0xd945024b0380b2 0xac433f8c4686cb 0xac63a8874d06ce)) (q (w 0x108e212844d0845 0x2332212c20f0c7d 0x302c0b8444d8bf6 0x281626d85848c7f) (w 0x2a72582c66d0025 0x1aec5bc4b09844a 0x2c6602484b29623 0x2c864fb883d0699))) (q (q (w 0xe7c445870316b9 0x264e07e822d1326 0x26c2055c0ab05a5 0x1c0c16d4b278826) (w 0x16ec66f42db950e 0x139c2d58c969653 0x104c0258ade9657 0x2b4c24480af05be)) (q (w 0x110c002880a815f 0x268a56fc9b111e2 0x20c41ea89bb064a 0x1c846b283b7150e) (w 0x8b418684db00fe 0x5c41348a9c864b 0x96444b87ef0f92 0x136c09f80fd1346)))) (q (q (q (w 0x23c2134c30d0e42 0xbbc0334b338826 0xa42033c27704ea 0x9141a14275894e) (w 0x8ec1b842779aa2 0xae432b86591522 0x24a415d8db28687 0x8e426443719c7a)) (q (w 0x8e63ea8d511572 0x7a264c4070aa5 0x372200fcae107c6 0x11ec27e84dd09be) (w 0x24a63808ba28aa7 0x17542208c2513f1 0x1a8a4fcce050bb6 0xf5a160c2c108ce))) (q (q (w 0x102c2ec43d78fba 0x1cd42cc841a88cf 0x19e42578a5d07ae 0x17661fd8cac87af) (w 0x27044dd8b3b06a1 0xfac28c46a38e42 0x199c2e8865a9677 0x9e46f68253044a)) (q (w 0x17460328af71032 0x2c3447f84d9126d 0x34cc2c581c70e9a 0xf1c54883ed0cee) (w 0xe5432d86590686 0x1d24109848f0482 0xd0e2fd854d0e26 0x10d4145845b0cbd)))))) (q (q (q (q (q (w 0x2a9a145c3df14da 0x1c3a32fc4e50d12 0x27740e480e10b0e 0x1c3c1b7831c8b0f) (w 0x172c2be857b038e 0x172c4ee45878b0e 0x23c22c3c58709d6 0x1ea344cdd1171e)) (q (w 0x195c58382bd08b6 0x105c5ba445b8cb6 0x22a451889bb09f2 0x105e26d861d1156) (w 0x38e07180e10e1d 0x1d422e8c5d111c1 0x1a6c44847af8f5e 0x1d608a80749033))) (q (q (w 0x167430e84510e99 0x24de62a8ada91c3 0x722340c68114e1 0x1d141bf4a6d8346) (w 0x2abe3988aae86ff 0x954423881f0c95 0x269c4c784488c97 0x269e3a08794931f)) (q (w 0x2c364d789bb0d8d 0xdca286c50d068d 0x4fc71e43738b66 0x234259fc71b1b9a) (w 0x1de423c8a5d1c86 0x1bdc6ab4479933e 0x1f5c43746f79356 0x184255882b017a)))) (q (q (q (w 0x2f62db8b3a80c3 0x297a30ac1530c29 0x2b8c2894a5f862a 0x1a42571c12514aa) (w 0x1a46289851909ce 0xe345b086fd162d 0x189c4558a310e26 0x166427e4b178b32)) (q (w 0x2d2607e8bb69687 0xd4c29281d502b5 0x1c846e6838b14ae 0x16641868ae5027e) (w 0x1f243f7884709b6 0x364c44089bb1116 0x77a0adc71b01fa 0x1ac458041d58db6))) (q (q (w 0xc2451683ba8db7 0x5043e486408777 0x26546c9888d1116 0x1fc2cc87210e36) (w 0x1a1a320c30d09b6 0x166411b8b7308a2 0x13dc2288178846f 0x15c20bcc5990d0e)) (q (w 0x23fc24e84a5147a 0x35743a689cf0416 0x8dc078810302f2 0x1fc3208803119e) (w 0x1cc42ee80c10776 0xc3426d89270e36 0xcec6f840c18b32 0x11bc1ff8d7b08ea))))) (q (q (q (q (w 0xc34192807f10c6 0x1c74398859909b6 0x1c141b5407f8bba 0x3f40ec88090fce) (w 0x236442089a082f3 0x1d2c45785188417 0x17fc6a042378b16 0x255c17d892c864b)) (q (w 0xcee5248a5c85f7 0x196c32c83e90d41 0x1caa237c24908a3 0xafc137406f80de) (w 0x2b7a137c9a50cb2 0x2b4c204826300e2 0x1e8c3d588d71352 0x6a400540718e4a))) (q (q (w 0x119456281cf0546 0x196c5838d2f048a 0x13e407383c70cae 0x166426d87131b26) (w 0x195a0d4c95b0236 0xf8c08d833d15d2 0x36c215fc72b15c2 0xa7440e44758ba2)) (q (w 0xe745f4449d8d7e 0x1a2a252ce5d122e 0x1b0c374439d873a 0x20722b8c63709ef) (w 0x1a841f98659048e 0x9842098443160e 0x235c3328663053a 0x38a411e83a68ba3)))) (q (q (q (w 0x18de55b8d50847b 0x129c339814b1821 0x11220a5cc3f0d4a 0xfbc5dd46419536) (w 0x2912343c6b7163a 0x1a8440e468b8e82 0x1c162a88cea8d6f 0x237c3e48a311801)) (q (w 0x11223a5c71b11d2 0x200e5bc87411032 0x243c57b88e30295 0x21a45e94809921a) (w 0xfe425386730d9a 0x18644d8867712be 0xa7435d86bd103a 0x20664a289690d4a))) (q (q (w 0x9242218005164d 0x195c32d8b07057a 0x1c9c2a687ac9083 0xfb422448af8e56) (w 0x243e3d18964919f 0x245e04287a71309 0x3792496cbcb0e1d 0x118435b49a58912)) (q (w 0x344c249cf903a 0x15644b24a5792c2 0x258c262892a9537 0x13164918961126a) (w 0x25923a2c7450af1 0x2c144b34ab79a16 0x2ba64b4895f12c6 0x2a4a1c25d1285))))))))) (q (q (q (q (q (q (q (q (w 0x1bba372c6e50f86 0x19b408246ef9752 0x219c60841058cf2 0x16c1e880f91272) (w 0x136c08247c38cda 0x136429c49398b32 0x20b408283f90ba6 0x8da0dec599037a)) (q (w 0x26bc50d852901ce 0x2bd40054237845a 0x10e2416ccdf0a53 0x54c0bf88a7914e) (w 0x158465984070ae6 0x2774045828282ff 0x18ec0e885fb0736 0x87c26080990b7e))) (q (q (w 0x87e024853e8117 0x27421cdc40d0bee 0x4122b9c7330baa 0xba452e45bf8b32) (w 0xfec1c783870bef 0x27342b98bf10796 0x16841028be115f6 0x19e403284a70cde)) (q (w 0xcb426a43878e22 0x15ce42b891c865b 0x19e42d286ef15ad 0x273645b89668ddf) (w 0x257a4e8c92b071a 0x2b5e4b389611326 0x2b3a425ce3f1095 0x20dc46285991252)))) (q (q (q (w 0x290241bc839150a 0x17643ff492987f2 0x121c1aa8884959f 0x299a0b3c0eb02ce) (w 0x174c57e4a678aa2 0x2bde29e853b07f2 0x4b4216887d0841 0x26c2216c06515ee)) (q (w 0x2ff41db487d8c0e 0x25ac006896295ef 0xe7c38082da95f7 0xe044808c7c85b7) (w 0x9420c81d1118a 0x2b4c4f94025878e 0x257c1c3892a873f 0x2c8a1c3c9671246))) (q (q (w 0x19e438889af1396 0x2b5e56b89229603 0x25f6389871112f9 0xa4626d85dd0521) (w 0x258c6c9890709a9 0xb6a483c0fd12da 0xb6e1e68671045a 0x1d42582ca6b1991)) (q (w 0x314426a82d106ca 0x220454289fb1206 0x125c4f68ba30d0a 0x177438e829109b6) (w 0xa462cc87310e22 0x3692057c0af1361 0x32fc23982bb062a 0x26ec2918e0d1606))))) (q (q (q (q (w 0x13fc44588810fde 0x1c4c26d87211c7a 0xb4609f800d12d6 0x10421d86dd0811) (w 0xc5633388f105ba 0x175415886ff0469 0x268c07b80ed08e6 0x26ec5818d93197e)) (q (w 0x211c3f78a311396 0x1c8445a88ab1152 0x344b5871309b6 0x273c42042b1827e) (w 0x15940388d0b053a 0xc243258bde86cb 0x2e8c41b82e71116 0xc343898671045a))) (q (q (w 0xa8435e886c892f 0x110c17e46ff853a 0xbf656986bf11e2 0xf1c3e48b090cb5) (w 0x1b8238eca83116a 0xe9c71489ad0042 0x1fb434a43a79516 0x146409383608dc3)) (q (w 0x236c62948419b96 0x237c3258db509f6 0xe2c1c288c910ce 0x19e445b8419046e) (w 0x129c3398721045a 0x33dc20c486d861a 0x2a8246dc22d076e 0x10b24e7c5ab144a)))) (q (q (q (w 0x272c5f6442d8f8a 0x2c2633c8711135e 0x144258ec6d90cb1 0x1ffa591c4e50a8e) (w 0x27044dd8c0903a6 0x1dfc3f287eb0796 0x1c841aa8cbb02e6 0x39943ea41d3827e)) (q (w 0x34cc28647ff824a 0x143632c865b07d2 0x2c9201bc0371465 0x2c9e46f86cd0d4a) (w 0x1f64243863f159d 0x371422087f7033a 0x1b9c10281ff0bb6 0x1bcc19183cb0dfa))) (q (q (w 0x2c2452484af0836 0x1f0c59389cb1436 0x1ffc4ab830d033b 0x25a425386790cda) (w 0x257c09f87211892 0x19b40ce44af8f8a 0x4fc39084a70cf2 0x333c4b4419d861a)) (q (w 0x12bc1ad8957033a 0x58c28d856912be 0xdbc0e644af8c26 0xa8c28281a50e1e) (w 0x2b0c2e282bd0572 0x1124448865b1c52 0x192473288030fe2 0xaf64b688ed0db6)))))) (q (q (q (q (q (w 0x30fc29186a50315 0x237c58688dc8317 0x14164cb8c6886df 0x272c1538a4905e1) (w 0xb2c282888f135e 0x1f0c1b786d70d9a 0x1ffa153c6790cda 0x185c15342f186b6)) (q (w 0x259c257859d0b1e 0x255c042896b057a 0x333c4b482f1094e 0x7fc3e28209126a) (w 0x4fc390826503ee 0x146c2b4895f12da 0x2b22042c61302c6 0x59c408816f1386))) (q (q (w 0xd54186872110e2 0x2c9a153c053027e 0xa9c2ce83cb1612 0x19e433687c303a6) (w 0x1c8465d84a704ca 0x1e046d6436f827e 0xaec00882cd1446 0x26ec2918dcd06a6)) (q (w 0x22d445488470fde 0xc3409f872104ca 0x24ac62f82bc895f 0x259c25786270b42) (w 0xc7c02b896b06de 0x184c0b1851b0ad2 0x333c4b484a7010a 0xb1a15ec95f12da)))) (q (q (q (w 0x3cc4428ac90cfe 0x5cc0748053090e 0x211c3f789cb02de 0x168431388b51156) (w 0x25ac4958cbb06aa 0xaf44ab878505e2 0x9946678969094e 0x257c4b6813f0e42)) (q (w 0x184c0b1851b0ad2 0x26ec47b40e9810a 0x4fc45a88a90fde 0x1e843588d2481e7) (w 0x189424a84a712d2 0x24d42ef813d01e6 0x25b4132891d01d2 0x200a074c08512be))) (q (q (w 0xea432487951cca 0x25ac1b78dcd12ce 0x25a454588f312ae 0x94c44a40f3999e) (w 0x99418683531592 0x4f609f87210a36 0x24ac09e87ff12ad 0x1c8c4fc85a11026)) (q (w 0x333c4b480f3143e 0x189431385d30b16 0x1f943f789c1116a 0x21407486a90952) (w 0x146c309895f0ad2 0x2164b6813f02c6 0x1c4c49587c512ed 0x8e2074c00d12d6))))) (q (q (q (q (w 0x11b449a80e91cca 0x25ac0ad895706b6 0x21420a8a19001a 0x2164b6813f0e42) (w 0x12d451c81931239 0xa1c1a9843b108a 0x101435c866904a6 0x162c2d985c50892)) (q (w 0x3cc68b882c81e7 0x147a079c13f0e42 0x168407a838d0dc2 0x34209ec92b0f8a) (w 0x1fc4697865b0512 0x259c32484cd1122 0x247462f819d009e 0x184c354816f02e2))) (q (q (w 0x24d447681b3027e 0x25a44af84a70272 0x25ac0ad8961027a 0x27040af86948473) (w 0x1f9c3f287ed08fe 0x4e409f87210472 0x4f4079895f094e 0x25ac0ad89610e56)) (q (w 0x28ac5088957061a 0x25b404282ff12d2 0xd4c085832882bf 0x1c8442288391b9a) (w 0x42e38a830d027e 0x5c430b805b0a09 0x42c3f68b4b02de 0x4e40af858f0b3a)))) (q (q (q (w 0x257c253813f0e42 0x2584395813d01e6 0x255c186896b02b6 0xbfc4b48a2b1422) (w 0x41a09cc96d010a 0x167428984d9089e 0x41e07387210b16 0x224422485c50571)) (q (w 0x57e0d988ed18be 0x19240af8d3d1269 0x41c5be819d12ce 0x1fb45a58a390d52) (w 0x56c4b08969027e 0xbfc4b5813d0366 0x3e407580e71456 0xb34451410792ae))) (q (q (w 0x21146e6835304a6 0x4e407580f9020e 0x1cac09e80f312be 0x255c186815b12c2) (w 0x28ac508896912d6 0x146c132808505fe 0x2164b6813f0e42 0x3ce2248a6b1675)) (q (w 0x2740e881e1039d 0x25cc11e409d8b8a 0x4e625c8aea820f 0x10e433481b10875) (w 0x20b4205807304be 0x33fc3498abc827b 0x7861bc833a82bf 0x129c3368c410659))))))) (q (q (q (q (q (q (w 0x2cb449142398cf2 0x2634491423d92c2 0x2c5c495428992ca 0x28040f781f71c56) (w 0x255c07185df126a 0x1e0c0098107082e 0x1c9c4b9878b0f12 0x129c0828967187e)) (q (w 0x66c4b68c490272 0xd7c27984db12be 0x1c4c3a481850ace 0x258c144823d0b32) (w 0xee01d81488273 0x4e611e813915f5 0x23e442389bb0469 0x4e44914149920a))) (q (q (w 0x14bc4a183988273 0x1cec51588f30ed6 0xec1a741858f36 0x246a01dc30d06a2) (w 0x7be2ff8ab106ea 0xfcc59c8bcf146d 0x8d672e800709da 0x2f3c15188fb0cc9)) (q (w 0x22140a18350847b 0x167c07881030076 0x242451c847b07ce 0x242c48888471462) (w 0x166418687791226 0xee1e687310e3e 0x2c2454984f50ca5 0x248a0a1c66d0cf2)))) (q (q (q (w 0x2a09cc13915da 0x265470f428982a6 0x1e5c19a8b5700aa 0x207c3e4830905ce) (w 0x24bc07881031192 0xc34389867911b6 0x156338822d079a 0x51c18482e71075)) (q (w 0x232442387c90c96 0x19e4389889b11b6 0xae6390822d061a 0x21e46b28e210aa5) (w 0x1c4c518805110f6 0x13dc317836c80a3 0xc5215ec7250e4e 0xbc639288d715a6))) (q (q (w 0x272c5e380790de5 0xd4452f834c80f3 0x25942b282f4865b 0xcee33c885685eb) (w 0x4640e880251b55 0xe041c6892b0ab6 0x96322822d116e 0xd3e14e86bf11ad)) (q (w 0x1a1c500846f090a 0x15944b6802512ce 0x257c339831f042e 0xd7e3d58969128a) (w 0x259c35b834b1499 0x24ac058838d116e 0x16ac2dd85b70892 0x1eac4b4894506be))))) (q (q (q (q (w 0x7c4e640b1863e 0x11244958405071a 0x25142d585bb0b6e 0x274200fc31f12d2) (w 0xac4608ae10232 0x2aac18f80b1003e 0x1eac4b48217128a 0x36a429589f2803f)) (q (w 0xf541e98bdf0282 0x264415c838b1376 0x1c7c322866f116e 0xae26d896d0e62) (w 0x12ec1ef807b0cb5 0x259c038829d0d6e 0x25143c389570056 0x25844b489630aca))) (q (q (w 0x1ee3c383648057 0x2f1408b8a01031d 0x291c2d2891d1256 0x1544f6885712ae) (w 0x1ec4b38b6b0cf2 0x258426d802b12be 0x2d43d58969003e 0x85c2b2894512c6)) (q (w 0x195a00fc96d0e62 0x1546e38967119e 0x25844af844912d2 0x1044206800b1a16) (w 0x17ec52384e5080e 0x28fc300854f18b6 0xbd44b5801f003a 0x259449a8565042e)))) (q (q (q (w 0xeb41d983b5128a 0x259200ec3a912da 0x4e400e801f85aa 0x341c4b6401d9246) (w 0x2c6144826c80f7 0x1ea05ac2d512d9 0x248a08bc5650e3e 0x26444b0401f803e)) (q (w 0x19e448589fb046e 0xaa0a0c8b70cde 0x258402a895f194a 0x22dc1c286c10e92) (w 0x12c4348402b928a 0x16ec08c80250c76 0x390c2e986a50056 0x38c40a0899f0ef2))) (q (q (w 0x25b445b838d1256 0x159400e866f003e 0x259409c8945022e 0x342c4b4401f9246) (w 0x25942b2801f004b 0x9c011401f9246 0x196c4958e310492 0x19dc23084650eaa)) (q (w 0x1c414e881d0d6e 0xc3418f874909e6 0x3632015c5651a16 0x26a446b82530d4a) (w 0x2584343846f053a 0x342c683896d0056 0x159400e801f12ce 0x4e408b831f0e92)))))) (q (q (q (q (q (w 0x2d200ec92312ca 0x248c4b2801d0e62 0x7649189651496 0x258400686ad12c5) (w 0x259400e896b1b4e 0x23cc35c83a0803b 0xed4311401f99ea 0xae2e9893503f6)) (q (w 0x332408686150015 0x11f2038c4e5104e 0x21cc41886fb13f6 0x144c1e380e7076e) (w 0x8b4186871f13be 0x26c42418874816b 0x13a461f800b0816 0x43405a8a46821b))) (q (q (w 0x1742ee89eb1b96 0x19bc00e807112c6 0x4e44a2896912ce 0x4365ac895e816b) (w 0xedc41c8a85196a 0x4e44a2830d0202 0x40600e859b12ce 0x24d430e83b50f61)) (q (w 0x14e409681510ba6 0x2f1400541178a7a 0x7dc1038c1d123a 0x166c1fc841117ee) (w 0x36244af84a7022e 0x259c0808957148e 0x166c006896312d2 0x54450e4101803a)))) (q (q (q (w 0x28c449a8c091156 0x9d45d185e3110e 0x2d644af8b6b094e 0x742cd810109b2) (w 0x25144b489670cde 0x40600689630272 0x246448e815100e9 0x178c03180b1126a)) (q (w 0x19bc13a83490ba6 0x25a4253892b0e2e 0x219c4298a468283 0x544200818f19e2) (w 0x24d47158861022a 0x17842f18cd50162 0x258c4b4866f0ba6 0x8400d8468831f))) (q (q (w 0x6343b183070892 0x4546788075081a 0x21f200dc0b10a7e 0x184c107801b0a66) (w 0x6e27584ed0f36 0x318c3bd86fb055d 0x21944d789fb0376 0x6ee1da871f10ce)) (q (w 0x1d429f8d150015 0x140448e83f90436 0x6c49a81bb075e 0x129c38b879b0cde) (w 0x165c0c7858d12d2 0x13b44af84d90282 0x25ac006892b12c6 0x14d4478401b9442))))) (q (q (q (q (w 0x2d645b5801b02a6 0x259c09c8945003a 0x2584080800d12c6 0x1c94510879b016a) (w 0x92c016401b92d6 0x45405b8093032a 0x54c328800b07e2 0xfe410d853d0a72)) (q (w 0x3044280891d009e 0x259c3378613075e 0x257c2538b6b128a 0xf840dd402d92c2) (w 0x28c44fd8b8b1356 0x178c38b886710ca 0x24a40164075876a 0x19bc49a80750a02))) (q (q (w 0x344b1894512ce 0x257c2538b6b12d6 0xc343c9402d92c2 0x4240d189570396) (w 0x231a03ac20f1876 0x2c6788381113a 0x21bc43387c900ea 0x2a0429e83f90a02)) (q (w 0x129c0168151041e 0x259c337895f16d6 0x25840068963128a 0x6c5ac892b12d6) (w 0x258400689630202 0x25a400e8139016a 0x1c94510896b0f36 0x345ac89628037)))) (q (q (q (w 0xb609c85c712c2 0x1f24325814701dd 0x1d6116830d108e 0x12b448e80810ec9) (w 0x10142ee8075116a 0x170c0bf844912c6 0x24ac08089610b62 0x36245b28957005a)) (q (w 0x25a44b3866f003a 0x162c38f8139128a 0x4b40a8802a805b 0x13942068cf90a72) (w 0x170c02e844912c6 0x4e408089610b62 0xb44af84a70b16 0x45a015c969003a))) (q (q (w 0x1034520814109b2 0x25840068b6b12c6 0xac49585c70742 0x162c016895f094e) (w 0x259c3928a210036 0x25a409c8945003a 0x1bfc17e401b92d6 0x24d2015cb590a92)) (q (w 0xb65c78a65028a 0x171c08f81190696 0xac4b1800d12c2 0x28ac00e8c3f0272) (w 0x1c9451080c712d6 0x85439b402b8036 0x12cc057407583ee 0x24d41e38a0100ea)))))))) (q (q (q (q (q (q (w 0x19cc002814501aa 0xdec4af834b094e 0x258c00685dd12c2 0x25a409c89450c26) (w 0x20ca03ac01d187e 0x284c35f8449053a 0x206515860102a2 0x20449a81fb15a9)) (q (w 0x1d45ac895f094e 0x1a94510802b1256 0x30fc3928a2b018e 0x7409c896b0036) (w 0x1dc406e401b92d2 0x7400d86130e92 0x3c43cb80668057 0xe1440b803307aa))) (q (q (w 0x321415c851d0716 0x19bc33c822d116e 0x1d626d85990e42 0x28ba040c0c708b5) (w 0x19c19380af8716 0x2a1c07881030066 0x136c38a830d0e42 0x128c24d85f68067)) (q (w 0x19dc36686cf1492 0x28c401982250cb2 0x238c44587c9103e 0x13e45428903110e) (w 0xce38a859909b6 0xd5c33b82c30c79 0x8ac139826b0cb2 0x19e1868147044a)))) (q (q (q (w 0x359413781f713f1 0xcc0338a8701ce 0x238c45582a5028e 0x221c518856b108e) (w 0x13e435b84491116 0x38c04083c707be 0x1c9432486a50f06 0x24ac03a8967187e)) (q (w 0x25842cc84db096e 0x744b48749128a 0x10544b1802b12da 0x255c38a8139061a) (w 0x202019c01b018e 0x338c224406787c6 0x5c3dd407589ce 0x192c129882906ae))) (q (q (w 0x101435c88c90cd2 0xf1c224841911b6 0x1d428985150b66 0x205c08c814714aa) (w 0xe1411b892b107e 0x8b445b838b071a 0x19c4b3866f0cf2 0x31c4ab830d0066)) (q (w 0x6c3a48139128a 0x1c84015896d12d2 0x8540b0401792c6 0x255c523891d178a) (w 0x19244b6403390ae 0x21b401983f480cf 0x258c4af86450cf2 0xa7c18e4033878e))))) (q (q (q (q (w 0x2ccc063846f0012 0xcc4b386870e1e 0x1d24224874109ce 0xac00b806712da) (w 0x4e44a289690036 0x21b45514033803a 0x251401983e912ce 0x744b4801b0272)) (q (w 0x5c4af89630056 0xc3415d4033878e 0x22ac523841f0c3a 0x28c439588471812) (w 0x136c27c888b110e 0xcc4b087130b32 0x19cc253801b078e 0x257c4b48139128a))) (q (q (w 0xce4b1801d002e 0x2ccc063869b0371 0x192432b865b160e 0x186c235844880cf) (w 0x146417484e70b8a 0x46436b86cd0a2a 0xe1411b892b11be 0x22dc4b0838b071a)) (q (w 0x19e44a2867300aa 0x19c4b38aa300eb 0x5c4af84a70066 0x25a400d87490272) (w 0x5e015896d003a 0x7409c84a700e9 0x19e09c8b588067 0x24ac31381f70045)))) (q (q (q (w 0x25842198a390b32 0x1e7c46f88e7004e 0x1a6c23286cd0492 0x196c58386a50cee) (w 0xcc4b38c3f0cae 0x6c3a48a4706ba 0x19cc00e84a70056 0x251400b806712be)) (q (w 0x9e39589690272 0x24ac2d989b91541 0x39c1c6807109ca 0x15446d88b712c2) (w 0x259c4a28673061a 0x15f40bd826e8067 0x117c2e586b7064a 0xc940bd858680ab))) (q (q (w 0xd7422481ab0c02 0x53413640679522 0x15403340758162 0x184c4b084b71256) (w 0xd7452384150e92 0x1d41f680290d0e 0x1c9432487890f06 0x1cac5238033187e)) (q (w 0x25a400d87490272 0x5c015896d003a 0x5c0868027078e 0x1a6c0ef40178272) (w 0x9ea00dc28301a2 0x23a41e3881f13aa 0xbbc03186d50692 0xd740c4801b123a)))))) (q (q (q (q (q (w 0x159c4af8673148e 0x1c4c26d8969128a 0x15544b1800d12d6 0x3472013c56112c2) (w 0x24d432b865b04ee 0x81c10083c71256 0xbbc0318bef0692 0x1aec38989450ce6)) (q (w 0x144058ac3004e 0x30fc35286891666 0x66c4b68649099a 0x136c2df89670c26) (w 0x2584006896b0b32 0x129c2aa89630ac2 0x25a400e856712be 0x24aa014c139002e))) (q (q (w 0x255c00d84b70436 0xa8c1228bc28037 0xa448e801b062e 0x13c401387271312) (w 0x1440584451586 0x1a9435d86890012 0x30fc3248b33099a 0x66c2cc896712da)) (q (w 0x3426d896b0b7e 0x258c4af8961094e 0x5c2aa85670ac2 0x74309813912d2) (w 0x362c458896a802f 0x61c395401b85f2 0x86c2aa80d10046 0x2abc0cd892b12c6)))) (q (q (q (w 0x7546af830d12d6 0x25b4112801b12ae 0x257c4b0865908be 0x1a342178ac31b3e) (w 0x4e461f87c7154a 0x130c2228443003a 0x1f84647401b802e 0x1e5c41f881716ae)) (q (w 0x40c29083bb05ce 0x1cc441b871f01e2 0x25b433882db0b32 0x34dc17f895f12d6) (w 0x2e436085550992 0x9e1168719061a 0xb6c1568995092d 0x166426d8721061a))) (q (q (w 0x159c17f896c8053 0x25ac014895f00fe 0x9c4b18029801a 0x4e400b8945003a) (w 0x2c03589dc804f 0x171404c811915ea 0x25b4557892b0436 0x158469b82ff12d6)) (q (w 0xc34116802712c2 0x111409c8945003a 0x6c4b380170986 0x2584148895e8057) (w 0x2d944b5896312da 0xbe46c58c4916aa 0x1b0400e8957148e 0x234c5994033802e))))) (q (q (q (w 0x1408e83eb136a 0xcc013802b12c2 0x4e4261801b12ce 0x2a00dc443002e) (w 0x2bd40798963005a 0x24ac2e2811900e2 0x25b4186822d155e 0xbfc523896712d6)) (q (w 0x15845aa8aa51a6e 0x72013c4450886 0x4e400b89450052 0xebc29088668053) (w 0x2d644af8b6b0ce2 0x155469b896b0b32 0x6c48e802912c6 0x7400b802712c2))) (q (q (w 0x4e44a2822d0c8a 0x174c07389328053 0x38ac2aa848f0046 0x24ac5a28963126a) (w 0x25ac55785990336 0x25b425482250442 0x19645c183c708be 0x10bc4678d9f12be)) (q (w 0xa44b387c70d1a 0x1114221831f061a 0x9c4b0801b123a 0x7409c8945002e) (w 0x37 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289377796),(6,16979255381),(8,1261025489527685125),(9,1157518019946799189),(10,13023815693936053395461),(11,16107380760),(12,14020376745076497195109),(13,112710209937432),(14,786456),(15,1153061709319749789),(18,15101263984),(19,8892290022958844092457),(27,6936806939953104838398873562193929),(28,572004987136524319),(29,172884213814586028359152164491922587951128),(36,13288931479),(40,567611759686305652088479914844262395977734),(43,9334863232798682423321),(46,9335079439123485098071),(47,314466089639674505319934009364),(48,2292169798806215298354601328254988),(52,626466576951970530033482834068),(55,118759336771609),(56,990910679707459737),(60,15385615950514085339196),(61,15101263998),(63,2576175535202539494389613666410537),(65,1391626030229389320),(66,761177612768436249),(69,21925033690560495940328908781866584545206383837329),(70,900812294652559497),(71,131953274978448),(74,13356032097),(77,71334740861516989435453573),(78,527424421231330254857652379796),(80,8412530502476195242009),(83,4422080338314117699579800034803847),(85,62871780459304331032797317),(87,37781182604447477131264004),(89,68009715161149553970987158),(94,8302007727800557142149),(95,287229897618175675176329617428),(96,172884213855148371686413828066864351485976),(97,756683907134595081),(98,76774980683611986398986382),(99,14496997529),(100,62870046294216368882516103),(107,69219083819737536342941828),(108,2695479),(112,12081062043),(113,1126017568815349915),(114,63475284052849770200481939),(116,5755821047995695308822),(121,65894427121817113412665477),(127,11363649242107862032389),(130,37783101282031965672456265),(131,5213203262462277893674181917581481),(133,1059714759403681236866694324244),(137,990910679572979859),(141,125907571744901),(148,4685909890618882252825),(149,140200216199337),(151,972894630655205523),(153,287232617701125675311106826259),(154,846777897163571333),(156,1384472),(158,66498963832115372963995805),(161,8458074324795586099749929500573749),(162,8523538463),(163,1396163716596441095),(164,943336607208307166850744205316),(165,911223009280366027766162071560),(173,4612122915425703338009),(175,9335025397028340605062),(179,16118715081180972728989004780991062025),(181,13356032126),(187,125907571646597),(188,2535588431865160322075044725596182),(190,14564270176),(192,139654084280486),(193,762659319474357767117593583620),(194,9408979009258304905373),(197,279807093712985205293246447641),(200,132503634804905),(201,12987016787981905371153),(205,4686035998007800537161),(206,347108785738953750463576344704912831291417),(207,18135842811238431282331656),(208,1270082716897075218),(212,3791469728257547283085561713830312405340184661),(214,139103590523081),(216,131406270963909),(218,16174932169),(219,708130115659372115451963482134),(220,810742502202318983),(222,534855081346283545791690350665),(224,703187724824897537175839735820),(225,1157563658807279743),(226,1031441424804102278),(233,1393938149156274112688648308772157985608761348),(236,10330559516384881221654),(237,292182261315732151377418469398),(240,63140865403075486146672815893079564334),(241,62870636590030026458628232),(242,1860056471602651161),(244,4686035998004511760409),(245,77077212197062438848536726),(247,1148557007898992827),(254,86871082541081),(261,4686035996356250951705),(270,140200551743647),(271,999917878962077864),(282,626466878814630183598726389907),(284,38388006967745193425166409),(286,837764100033642632),(289,828761848849604741),(295,287228385944248190045396344852),(300,3468379744108309430294),(301,1139527816062607517),(307,1144052860663341242),(308,3468379745757778223129),(310,999917878961684612),(311,8449387996465977311380),(318,1080989261941514281),(320,9408668239440116949140),(321,594274089346039146732810502280),(322,10330505466592283009046),(325,69218973089725800596840617),(326,9445872502353861918877),(327,1031421083033845893),(330,1712335),(331,2555739608943097776962134851239940),(333,4575067281746162917404),(339,16118715081180972728989009179507367945),(340,1076477972108869765),(341,4624854909797813294788254985568404),(344,58654477466482801655969616755410935833),(346,1080967826297438376),(349,1396168117126225970),(350,9445818464106471669920),(351,9298190456225833492661),(352,138554371768461),(353,224851335888900),(355,1711436585126035507),(359,13577312602188096593959),(360,247614305129923462254316167188),(361,7674732831760427630725),(371,11363757363134139375652),(373,626466878703913688159286001796),(376,9372026972115767247016),(377,115154464449364470646071364),(380,16980517045),(381,954862087518232597),(382,42208120910084263461581297706465607848),(383,17114734808),(386,10404391531424638009371),(388,11363757328498919055401),(391,123709756727497),(392,28412966809682178847457300),(394,77682855932708440614944936),(400,11363649242107861958661),(402,1148538315999994006),(406,93696104730982525398335492),(407,10330415389651463372805),(410,89464237222577360865640456),(413,37783101282021519170805777),(415,13134590742770001485897),(416,1153060607123431581),(417,190087290009910841339613807506546547920550947613261909),(420,2353017033360195295243216618029064),(421,1076477972108869766),(422,170428463366166),(423,1144046260573282472),(426,3579060206902842753046),(428,8412688192242479177875),(435,1396180759765016598),(436,1071904545573322774),(437,15385107004170954899476),(440,19608465944955837848924695290515210260),(441,66196547783641049131622548),(444,14020088513050473570349),(446,14094393499),(447,8080529691580627828890),(451,4624884612802010346950960798687273),(457,12101573059248096878609),(458,1031440876323504277),(460,139100905914525),(461,1013428677844263080),(462,77380587593330982720700584),(463,628946084324720664108928147630),(464,139103053660317),(466,17181614233),(467,8449577176240515096745),(475,11363649242107862130708),(480,139654017310906),(481,17047216286),(482,7379269655362483707989),(487,12618104421206980812825),(491,4237311747681673070139368161661652881679679492),(492,11363577188362718978073),(499,12544348975607361216585),(513,963857187447447575),(516,1144046262788169902),(524,107599010140684363212816420),(525,14020088513050473963612),(528,257515709381291294091886379016),(529,6653432566578965862610439078215684),(530,67103463518287554891948182),(533,1031434828002959497),(534,35893517124239482121728285762847580185),(535,132506520756420),(539,1022576255735541137062792716347),(544,224306412503116),(550,1013430876867567775),(551,1540278906820042759),(552,9298240002968559911076),(563,972891882211385479),(566,37783285731455555479003161),(567,623994323798576687746836136068),(568,972890232943943813),(570,4644951606934408422084980888641561),(571,17114603735),(572,4259615217133407037070513791978543282611765292),(573,1531274456545656852),(579,1787969185918369801),(583,999917878961758340),(590,628946084324756700052369866920),(592,6287762396230233434063541922578436),(594,77380587593330982720700585),(598,106389641527148872808505361),(601,1076474121133744278),(607,61964864567030738534408327),(610,7896161313540579459199),(614,8855468602854582370504),(615,1010274529158647982460615901260),(618,14093884498193632993367),(619,114861087508177387602452557),(637,224854020571180),(640,99136086627470547662479430),(646,623994323798594720288092889252),(657,227055460081689),(660,8117540287060240285828),(667,38387564205347329960124424),(673,1013428127954018461),(674,1139528917520589001),(677,56826890384325049247278468474989518852),(683,1013427028241260745),(687,596756317797976064657391419545),(694,14020088509750731038780),(696,77380144857960216121516193),(697,5313171259364771135529),(698,1139511872942481555),(700,137453786325170),(703,10330568534579856220180),(705,314474553264276597673174990880),(706,12544240880419607224340),(712,123323420617480157859676189),(719,12987079838376689000521),(724,77380587633869977577529525),(727,123709890871453),(730,1400672816600842272),(735,37783101282034714451525705),(736,77380587593326034448359581),(742,1135030266232471708),(743,1135030266232430748),(744,623994324130690157362028282024),(748,99135754568063921825587208),(755,15385039467770878173204),(760,8376872877999723722237931749212185),(768,120410952949913),(769,1062959476376248389),(773,9408771833228944466065),(776,14564384864),(780,9372026984761090752713),(795,631418638602764752984166621341),(800,927853685975171219),(801,27112800355),(803,13490315399),(804,2089167),(807,940887324973705647062472310844),(808,1144037465621373086),(810,71637304308265030409142420),(814,9335083945472294297733),(815,68916963045298321307009156),(816,15369609380),(821,13892968583),(829,38388006967745193089622047),(832,111225787599515054718165033),(833,9445872497403442348204),(835,9298240002968761573509),(836,963883583378096265),(837,140202430840979),(839,132506520494249),(840,8117540287063529169044),(841,1139529467276009619),(846,213856219611140),(847,1589788262325731348),(849,1860034479557951510),(853,62870636594538024132509831),(865,15973425329),(866,1085493418909008007),(867,59157582688701210367923951380751106052),(872,111229919670204060412805168),(873,123705862897692),(879,77682376308355324911845512),(881,564563529583925776382690467982),(882,544757999522158235036050137222),(886,16980279383),(887,309519165813126859627061026841),(889,1711436585126035516),(890,1540298698364862486),(891,945824577578190843006153228332),(892,345766766479607484551960406334024570699908),(898,118210990473352),(899,129359564235807841105625138),(910,480516753596744155826792108068079856197652),(916,314474553079768619037713752093),(918,257517825333530544712202788872),(924,129757741752521),(929,1062975420369567944),(930,121510733242546),(933,13614079969752927993876),(937,14093884491595690663998),(938,37783433354946639397535773),(939,117661972783259),(942,92363875885065),(948,1265559329550417945),(953,125908376952965),(954,14093884498194169970782),(958,1720444884026638398),(959,257515709381282286892631638024),(962,140204712566953),(968,1359983),(971,2140020493476518051844),(974,986407080079646870),(980,111225787599531549271654441),(983,63140865403076392877940013963686559772),(984,1589840493758890006),(985,1769943792292634630),(986,15200689127221835259936),(987,62870636653085369849487502),(988,124824616366432827151122451),(989,222652312633348),(990,7748447747163028619411),(991,12544348966810663755801),(992,3468379737511440990233),(994,85768416796697),(995,132506520756425),(996,3547445),(997,8052884171139521833736579437502485),(998,161082346160172),(999,12987070831177568067609),(1002,6789217066326523355284),(1003,3547409),(1005,1026935627428962436),(1006,213861052039244),(1007,130573470712340722309398557),(1009,257506036793989633953746829320),(1012,990910679572709445),(1014,3514649),(1015,3547417),(1016,1031444175731146949),(1018,3318043),(1020,3514653),(1021,250085952787394322802864758806),(1022,3514655),(1026,1080989268317118505),(1027,1540278906819764249),(1028,115763096345846591558852616),(1029,76171182104317895183499396),(1031,3252519),(1036,4868370109434115397152108918349849),(1037,3481897),(1038,1062975418221822120),(1039,3547433),(1040,216060075294796),(1041,216057927548972),(1042,3210102802481169088534),(1043,120960709206164),(1044,222105241501740),(1045,99136086640974748669124625),(1046,8117540287063193264262),(1047,9482774990003484827814),(1050,3210116313280722411545),(1054,2548009),(1056,544758907139044817620975288453),(1059,3547447),(1061,1825632291587963895034966016434182),(1062,86869942198359),(1063,14315123807345938309124),(1064,13577312604388730724423),(1066,3350847),(1067,4169450589554852831249),(1068,3187015),(1070,3252549),(1071,26374602851),(1076,3023177),(1077,990909029970157716),(1083,132505782550625),(1087,1139531116745236676),(1089,14056941452306693111876),(1090,217709342736460),(1092,10330505457795518857223),(1094,292188911588520833979833827348),(1096,1062975420772294862),(1098,117661167304711),(1100,8781614062669124649094),(1106,1148549310914855090),(1107,65289853477497762254749830),(1110,6653437518338606477285825278672921),(1111,1144052859925094584),(1113,107598678045244540498288645),(1115,4612194980714644938793),(1116,14020088513050473963580),(1117,108864067674277),(1118,10330613578271906013204),(1121,1031419433766404232),(1122,3481957),(1126,122060556394709),(1127,1031444175261311109),(1128,33853944789827131569438764),(1131,15973335208),(1132,1396185707030241305),(1136,940940819941250617650820399181),(1137,3481969),(1138,517271073270058844266171789271034418380916),(1141,124826203092717423957786683),(1142,1148538315798208669),(1143,2576175540341064627155385100779568),(1144,13288931462),(1146,983027758704023976658423955460),(1150,125907571646610),(1155,5152261915447550433471812006748185),(1156,1878069770868924493),(1159,17249067104),(1162,732933046185504256289761730598),(1163,9482765982252259278944),(1167,900799093062967305),(1168,7822320286348798533641),(1170,8701445908877896846757420702285844),(1171,4612068869479248314397),(1174,9372081016411411333293),(1176,9297861642867715055701),(1179,28319716500497088803839742948599269516431195373593),(1180,37783101282034714585768009),(1181,1144031963700273247),(1194,9371909852130196578344),(1196,2140029502325107515398),(1197,103915996954781),(1198,123705863954448),(1207,9408970004258476425420),(1214,125358553669749),(1215,139103053717710),(1216,594278926672802243065335120008),(1217,68916667739741308687400985),(1220,1157565308007497906),(1223,8302007728900404772999),(1225,3726625148993387438105),(1228,210015244632123),(1229,2352999702199645290905568484163601),(1230,940937193163764750515459170377),(1232,1720444885033271327),(1233,12618104422856248696854),(1234,1076484020563927174),(1235,1153061707239350462),(1236,1080987620123984038),(1238,77682818994183747099074729),(1239,3416421),(1240,139654084542662),(1241,3579060201952221798408),(1243,1387155418501259289),(1245,3383639),(1246,84627943648308485461057558),(1247,1481735960290443286),(1248,3383607),(1250,35665599313605074752815124),(1251,35666447904376407380402198),(1252,1720444885033295903),(1253,3416445),(1255,68010231787099202006958228),(1257,7564052382712138514580),(1258,107755696627749),(1259,14020088508101866258515),(1260,131401304367238),(1261,56825896815999337094086801),(1262,544759509646406076895413289100),(1263,990909030104375492),(1264,2393557092255444932944096265420817),(1265,114859316620751259287593005),(1266,30528587061584315375886356),(1267,8265118742703144231064),(1268,4686035996358532907030),(1269,14295834808),(1271,1396180759832076310),(1272,257522056610770156716539805716),(1273,76775645009623809703616710),(1274,1148538315999994057),(1275,89464679944432381115809817),(1276,123323420671532149682921504),(1277,3383679),(1278,68010268698602297355378833),(1279,16174997711),(1281,1144046262788145325),(1282,12544240881519320178708),(1283,7969952822025367494789),(1284,2535603292889062664220725840937040),(1285,11363757328498918924313),(1286,118761685926095),(1287,140204713017564),(1288,14496997545),(1289,1076479072627450006),(1290,17247993952),(1291,14564270164),(1292,14563311688),(1295,17249067132),(1298,1013428677844287695),(1299,62870636590033325060661384),(1300,38387453493361538668937248),(1301,17114833112),(1302,3121461),(1303,309503447895647244559117860868),(1304,3416405),(1305,846778190912244242968612118534),(1306,1013430327178879126),(1307,14430052518),(1308,3514721),(1309,8080646798916378140820),(1310,3449173),(1313,3136320334185749331972),(1314,137453651771539),(1315,12416393268),(1316,1711436585125765173),(1319,29319587400947447055491097),(1320,16175079608),(1321,140751918235816),(1323,1139533865390080096),(1324,117112149426308),(1325,1855536379099480096),(1326,3320765255823988736044),(1328,10330847735215691055112),(1329,4685756755037345120284),(1330,65287861030954679141466247),(1331,9372026978713776849097),(1332,995415378712182941),(1334,66496823753066854013362316),(1335,3416373),(1336,111225344855139287552073769),(1337,103367843486942514576433177),(1338,4686035998007800348697),(1339,1711436585126027349),(1340,122060220833990),(1341,106691983662512022409879581),(1342,126035128867289459990233148),(1343,68916741666351189388239046),(1344,972895731106177159),(1345,287231408959917638049996210196),(1346,3514709),(1347,25692699239112873404039188),(1348,17114833080),(1349,17181352105),(1350,1144046262788145343),(1351,7674638256168252850309),(1352,116561655931021),(1354,9335052421375286984858),(1355,121510733168787),(1356,126034243319974085320417305),(1357,14564368480),(1358,1387155418031357977),(1359,1031423832416952468),(1363,68916741670855888258367620),(1364,37783433305389451108917273),(1366,7220825053633943386419414843031561),(1367,38388006895661207953637405),(1368,139102919516338),(1369,14020097521897922011165),(1370,59244043621148172366184581),(1371,16175005792),(1372,99516339626118),(1373,1139528367697362984),(1375,567042432309113992829350510724),(1376,972895730300788883),(1377,15369609357),(1378,125907840344199),(1379,76776087835077566113988807),(1380,93702598237101348761026566),(1381,1157563659545469103),(1382,37782363340203722644037638),(1384,138551150108828),(1385,1144046262788087982),(1387,8412670170693921841193),(1388,2531625),(1389,381137354413513131984105391771169612570642),(1390,15090697706924220350489),(1391,628949711139077497543670153384),(1392,125908377215140),(1393,66498890031624430953078941),(1394,1387177408733814804),(1395,14020097521898996146268),(1396,77682339374333681267449941),(1399,118759336771736),(1400,1720444885033213983),(1401,3449175),(1402,990910679572783251),(1403,250079908047615781915729231880),(1404,1148538315999994054),(1405,14362312789),(1406,257520848090832965900962103304),(1407,1153061709319880926),(1408,126035128889807458127020068),(1409,10330559509787341668357),(1410,7969952822025702842501),(1411,1135039062862299332),(1412,126035128889807458127282244),(1413,15643410979491829563423),(1415,636377653200362270581901926569),(1416,140204578824364),(1417,3023145),(1418,314474553264218049226603929629),(1420,8818476021218958114975),(1421,1860051520645808150),(1422,1157557611426259108),(1423,15385651979313117823036),(1424,279796514062316369574277357590),(1425,120960709206212),(1426,2089198),(1428,8302007727800288780421),(1429,1031448024424554697),(1431,1139531116677685405),(1432,99517816225964),(1434,139103590523044),(1435,11363577184513824161817),(1436,139102315307155),(1438,1396180759832076326),(1439,292184075626956419487766880276),(1440,1013431426489106636),(1441,102763306875732796031778836),(1443,103915996954652),(1444,4612122914324513988633),(1445,3514711),(1446,2810167),(1447,9224353939235515285650),(1448,927853684095951003),(1450,14295695513),(1452,14430052520),(1455,139102919475378),(1458,13490389145),(1460,12618523270815733563414),(1461,125357748035653),(1464,75564874335441879278280861),(1467,572025877991956511),(1469,120410953179314),(1470,12987016787981905764384),(1472,17181630677),(1475,101716705206406),(1479,1122439),(1480,7010483411371250794591),(1484,15101255815),(1487,972891882211311751),(1488,123709890928846),(1489,12544240884268099321929),(1493,69217054268010726790176788),(1495,99135643779503741924089881),(1497,218254266122244),(1500,122609976574111),(1503,16174268513),(1511,102266125492391),(1512,131944684003345),(1516,118211258949768),(1519,217707194990636),(1520,257520848017045989605989679112),(1523,314474553079768617940953825316),(1529,139102650851475),(1530,13023869734385554604100),(1532,11438134387407160565782),(1533,2531609),(1538,122060220833942),(1539,7379454324941129851014),(1540,3481929),(1541,2695449),(1542,279804977834532940315361837088),(1544,99136086640987943144554504),(1545,125355601207437),(1546,35062427820024499074736153),(1547,27808430103891370167156756),(1548,27808430103891370167140360),(1549,3579051193653321211912),(1553,218254736023556),(1556,7564052382712339865754),(1558,99135643833552435346219033),(1563,132506520559789),(1564,7932901679850289528979),(1565,968373436358566035),(1567,1949793),(1568,909409),(1570,16980517048),(1571,222852783929030785421197803548),(1572,17114734776),(1574,38387748641265069089865760),(1578,1396180759831846931),(1579,972895731307823254),(1580,977399327914262568),(1581,1013428677843869843),(1583,88521356574736),(1584,959366236432646278),(1585,1720444884026662943),(1587,139105066664108),(1589,9335025395928628043977),(1590,8117540287063797440645),(1594,122060220833993),(1596,3137817),(1597,12987070831176964505632),(1598,14020097521898996146236),(1599,7707625169460289786072603707146268),(1600,2250764014361342476316),(1604,118211460276420),(1608,89464348029139843910148101),(1609,85767611424789),(1615,122609975935006),(1618,15973671113),(1619,99135754491495030974652441),(1620,14020088513049668231213),(1623,108312969494662),(1624,1148555358832550047),(1625,118211795820694),(1626,12544240884268099248148),(1629,37783285731457754636484630),(1630,12544308439912179998740),(1631,1540278906820018201),(1634,132504440135849),(1635,8892299018614703702167),(1636,990910679573217413),(1637,38388006895649661806395414),(1638,7268863942938726662278),(1639,17114734689),(1640,1824027674583752780),(1641,2287567419519688425480),(1642,1783495277937418316),(1645,12544222866020157857817),(1649,17114456265),(1660,972895731106570390),(1661,8117414155483744403489),(1662,2474746160557239841457292339200020),(1665,972894631594926228),(1667,17114603736),(1668,103669890568996971143118898),(1669,16175079640),(1671,122060220833927),(1674,1144046261714337927),(1676,16175079639),(1677,972895731106242695),(1684,15200639567282351521828),(1687,138554573168781),(1690,16980386008),(1691,16980517080),(1703,450414392455315500),(1704,9408654724793481027741),(1705,1144046262788145329),(1706,1085468677011480712),(1707,4685878361574743728172),(1708,17181712597),(1711,9335137994716076212392),(1713,314474553264276597673174933536),(1717,123709689569481),(1718,1860038328989499417),(1719,102266997989525),(1720,2793783),(1730,16980385993),(1731,139103590326445),(1733,14429888665),(1735,17114603704),(1738,72846525419913222427287684),(1741,117661167304838),(1742,8744729581171271827592),(1743,2089201),(1746,2878016373705731522564),(1747,16980386005),(1748,38386900045993434027507756),(1750,1697280620208058318852),(1751,21762140573662811898560516),(1756,309517956776577237110430744620),(1757,828759099802173573),(1759,29017651170518961356374044),(1761,14429790343),(1766,1396163717401845785),(1767,1071965574643646598),(1768,963883583378350217),(1769,1949831),(1770,3320765255824928464902),(1775,954875284611965077),(1782,89464347903039054343864345),(1783,15200626076827186176032),(1785,106390158108042179981795401),(1786,16174669921),(1790,871608923411475771952847912968),(1791,99135754491495030840434713),(1793,14020088509751603486811),(1807,1783487578738401321),(1808,1783494178157273166),(1813,88521223381022),(1822,6308121575647479361091357823385620),(1823,1842018978516606982),(1825,115457101795695841719599151),(1826,93091568245876895357747245),(1829,130304611565733),(1834,16174669990),(1835,8892159402078050238597),(1838,139103590260905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562863 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ac4b183c512d9 0xbe46c58c4916ca 0x258400d8957148e 0x4e44a2801d004e) (w 0x66c5df401b802e 0x1a22011c00d12d6 0x38ac0c68c3f0d66 0x27a4495812d0232)) (q (w 0x291c3908139162a 0x5142ee8d3712d6 0x2d542b082ff12da 0x258c4af802312c2) (w 0x1c3a013c017003a 0x1604273829f063a 0x1b642248009103a 0x4e461f86b30696))) (q (q (w 0x1a245324029803a 0x4e461f86b30696 0x2abc4958119003a 0x25140148967045a) (w 0x25ac06383a50272 0x24d4523830d1a6e 0x158417f896d028a 0x257c011896116aa)) (q (w 0x5c00e801b12c6 0x272c559892a8053 0x11240a7890b084a 0x1a94359834b09aa) (w 0x9c1d48029187e 0x25ac4b68145126a 0x2d5469b82ff148e 0x257c01189610ac2)))) (q (q (q (w 0x6c00b8139003a 0x16cc435402392c6 0xedc55980e71256 0x242c4b387c91396) (w 0x112426a855f1226 0x30fc0da86a50dba 0x258c00d8945003a 0xbfc4b68d3712d6)) (q (w 0x159c0638957061a 0x5c1d281390046 0x258403f80c0804f 0x25ac4b68957004e) (w 0x159c69b82ff018e 0x744b18023082a 0x5c3608139128a 0x9e09c8b590047))) (q (q (w 0x23843a6859f11a1 0x1c44b085990076 0xc24096853b0aee 0x1f244e58a3906a2) (w 0x244c4858911108e 0x24d44e485e3076a 0x11242b5860109d6 0x257c61f86a50d66)) (q (w 0x1c54398871f004e 0x255c4b5896d061a 0x15546c58d3705fe 0x1b0400d80230a36) (w 0x7409c8945002e 0x22942228abe802f 0x10343038a788037 0x192435e82fc803b))))) (q (q (q (q (w 0x9c436886588047 0x238c1958c11044a 0x222c44387c91812 0x1c6c33984a708f6) (w 0x5e00b8922804f 0x28ea014c55d057d 0x1014305402b89ce 0x1aec5988988805b)) (q (w 0xee5c78b9e8067 0x15640e8d5f1405 0x2912031ca1116b1 0x1124005873d0632) (w 0xbc40d686470d7a 0x34dc5088c3f0236 0x1e9c0318a571456 0x1bb405040678e4a))) (q (q (w 0x18c55d8a5700ce 0x1c9450880170f4e 0x1d343e787ae80c7 0x22a41d987130b32) (w 0x7944f4896111f2 0x19e09f87310bba 0x71c1558d2f0cad 0xe043278b4680d7)) (q (w 0x2c18c81a300d6 0x13e41e3843d00ee 0x126c51889cb08ce 0x187444780e7092a) (w 0x1c4c50889a3111a 0x64c62f891d09b6 0x3a40d9859912d2 0x5c2368935027e)))) (q (q (q (w 0xef40f8406b8e42 0x256c4ed40718152 0x43c0d180711aa2 0x11244b7857880eb) (w 0x71c0e68ab9097e 0xb40388d51012e 0x12fc005407192da 0xccc0e3407f88e2)) (q (w 0x35444ad809700e2 0x11243a081a71962 0x1ac2e9807500fe 0x6cc48e8c5f005a) (w 0x3a449a82b10326 0x1054508894512d2 0xbfc09f861300c6 0x11b4395806712da))) (q (q (w 0x16643908957002e 0x1ae0208668805b 0x25ac4b1802d12c1 0x198a016c95700c6) (w 0x324c27e4071862a 0x29b203fc58b0b5e 0x1124238800b0132 0x864263863b0bea)) (q (w 0x10f423181c88103 0x26c00580870346 0x21e31d85f50892 0x195c0e5801912cd) (w 0x21c25d842916a2 0x2ae404086d311ca 0x272c03f87bf1256 0x102c65f888f1462)))))) (q (q (q (q (q (w 0x28440b183f9080a 0x136c00b871312d2 0x25845bb8071126a 0x25b439889631422) (w 0x18c39287ad12d6 0x1eac4b2401992ae 0x243c01687250032 0x251200cc725005a)) (q (w 0xb84066402d8142 0x62031cd530d7e 0x664ab8a1116b2 0x1ea203fc13f0805) (w 0x25a44b3891d05de 0x2063f588e3128a 0x21e0b6813f12c5 0x342c683840b1361))) (q (q (w 0x2c5a081128137 0x6450385570136 0x2b4131409b92ae 0x23c2058c6690926) (w 0x2de20280b59422 0x25a44b1867b12cd 0x162c31a84b3126a 0x39c0fb80868173)) (q (w 0x20405c85130c76 0x10433486a5091a 0x13c05b8467007e 0x26c25884050876) (w 0xa44b58725002e 0x341c4b68d0b1b0a 0x255c508801916b2 0xec630886a807f)))) (q (q (q (w 0x1014224408189d2 0xec04088f10b6e 0x284401f84e71ad6 0x24d201fc01912ae) (w 0x7cc4b289631366 0x13c3c5878913b2 0x1eb4111843d164a 0x11242e1847108b2)) (q (w 0x5741fc840501e6 0x5c0b1800b11e2 0x139427387251422 0x206283850909d2) (w 0x21e2058b8f0871 0x160a04dc4bd0891 0x2764062896b1276 0x1c7c0b180770446))) (q (q (w 0x5c3e286a512da 0x57461f86b50016 0x17144b2801702c6 0x183404d843d0892) (w 0x2042028d370f42 0x13a4283808711e2 0x1c9450884e709ca 0x4bc00540778b16)) (q (w 0xc6454b84488103 0x102c04083dd0016 0x20603b8a07080a 0x26e508800911e1) (w 0x7fc3e281a31269 0x3060f287b4816f 0x16d204dc0810135 0xea421d834d092a))))) (q (q (q (q (w 0x19a43cc82530082 0x12542da83528083 0x94c4c4803b0616 0x15dc2bd80410cce) (w 0x338c3908d030892 0x5c09f80c112da 0x134a020c7250b16 0x10d421c845900da)) (q (w 0x31c2878040818f 0x25b417f800b19c6 0x281c2c580170182 0xfc04d808100ee) (w 0x20ba020c9570032 0xa4050894b1a36 0x284400b879b0016 0x28440388a070e4a))) (q (q (w 0x12d423340298e4a 0xac2e2891d0892 0x1f14104800b024a 0x281c00b80290082) (w 0xfc04d808100ee 0xfc4b289570032 0x1061f288408053 0x2b8c48e84b510d5)) (q (w 0x5c3e28209024a 0x1de2418c3e80e3 0x1f943f781e50fbd 0xcf457080a1117a) (w 0x2b8c348892b01ce 0x284400b894500ee 0x1254038872b0e4a 0x139c0d8866280e3)))) (q (q (q (w 0xea03bc5130a32 0x44c005896500e2 0xa4508872b0082 0x664ab8019007e) (w 0x262c03286710e59 0xa64a68971130a 0xf1c1f78489187e 0x136427285190826)) (q (w 0xfe40058c6d024e 0x2d40898a11002e 0x25a41c3896a807f 0x58c020c94512c6) (w 0x1c402e898280e3 0xfd43c4865080e3 0x1f94142895e8103 0x1c204dc13f03ca))) (q (q (w 0x260c04d896d05fe 0x251400b87c51422 0x206c48a40719422 0x5cc17f87eb100a) (w 0x251404d891f12da 0x7dc12682b30196 0x1144ad81d1068a 0x199c5c7825304c2)) (q (w 0x1dc38683f508c6 0x1c40928aa70a32 0x58c4b28983027e 0xfc0028a11002e) (w 0x2c8c0408668808b 0x139453c8d1b1502 0x1c9401f8005008a 0x1d6436c87ac808b))))))) (q (q (q (q (q (q (w 0xcf44c4870f0cb2 0x1cac39285130666 0x1acc3f886c480ef 0x1c3428586548103) (w 0x146419e865a8137 0xe5c04d876c816b 0x2a7c45282a30f5a 0x20405a850b07d2)) (q (w 0x1dc384870d09ce 0x114331866704c2 0x11601f872b0e4a 0x26e39587f10169) (w 0x32c0b9891f1289 0x74412682b303ee 0x1eb2063c13f068a 0x31c4ad8e550d76))) (q (q (w 0x11c392866500e2 0x118c22b804d0086 0x14386850b0892 0x32fc44b87ef00ba) (w 0x26c1e380291306 0xfc208840f09ce 0x284426c804507f2 0x1da42bf4029802e)) (q (w 0x1c44a68971130a 0xa428c80e7024a 0x5c26c84e70136 0x104420783f91422) (w 0x2eba014c03f008a 0x26144c5857f1816 0x5c038894d12e2 0x11420883f91422)))) (q (q (q (w 0x39c28883c7007e 0x10e0148513024a 0xa402180770cc9 0xa601f8045009a) (w 0xa74289833d08a1 0x1343f889a909ce 0x342c08981c5081e 0xfe69a872b016a)) (q (w 0xcf4199892d08a1 0x1f8a021c72b0a26 0x247448f867305de 0x4fc4a2895f12d2) (w 0x1b4a022c0a712c6 0x1140d98963028a 0x2a7c1818451044a 0x7dc021870d0a16))) (q (q (w 0x111c33584830c76 0xfc4d886631a2a 0x2e3c69a8d0712da 0x1cac05a83e91732) (w 0x28440898017038a 0x1cb201fc0291a16 0x25144af8805123e 0x19946a980cb12c6)) (q (w 0x26c41fc8047009a 0x115c2318017171e 0x13641e383f50886 0x4942a18aa70a32) (w 0xa4508803f1a16 0x278448e4043800a 0x13638f813f12be 0x1a94038c4110cd1))))) (q (q (q (q (w 0x23bc4b1825300ef 0x4dc1da87291642 0x3744035409b8e3e 0x17f40648d5300d7) (w 0x23c04d8935089a 0x5c6d3896b05ca 0x25a44af894512da 0x258c355804c811f)) (q (w 0x26e4b68017089a 0x244c41387ef14c1 0x4dc39489a112c6 0x25ac047809b126a) (w 0x25a42e9896d1b4e 0x25144af80651256 0x18c035408f802e 0x247422685fd0192))) (q (q (w 0x23c0fc8203126a 0x25144b3892b100a 0x24d2035c62d002e 0x19e4394885712ba) (w 0x257c4b4892b12c6 0x18ec0fb894512ce 0x342c392806b0cbe 0x28446d3896b007e)) (q (w 0x10c002896d0052 0x263a035c9570032 0x23e2728b2308c6 0x247410c8d150c75) (w 0x51442b83f9126a 0x19433c89630e5a 0x259c4af8969100a 0x25ac01f8d0b128a)))) (q (q (q (w 0x25b450880171b4e 0x640358029011e 0x174c37b406b92ae 0x258c1c785950cbe) (w 0x24042bf8c7d15ce 0x22fc46287ef13f6 0x201433c864d1192 0x259c4af89691256)) (q (w 0xfd4073844b128a 0x136438085110a26 0xfc685806b0de2 0x284400b8da712d6) (w 0x10c002896d0052 0xcb2035c9570032 0x31f42f2838f1aae 0x272c4e089bb0d8e))) (q (q (w 0x1f9c3f28537135e 0xf441e5813f0afe 0x24ac4b1880500ca 0x25144b3895f12d2) (w 0x1464073808f8e3e 0x342c03583c71646 0x369c4b5896d007e 0x10c0148a11002e)) (q (w 0x37fa035c9570032 0x23c402857f1816 0x39c4a2895f12c6 0x12543ed8b230a32) (w 0x342c002804300d6 0x5c6d3896b007e 0x255c00c80291422 0x864055404392da)))))) (q (q (q (q (q (w 0x51442b8935123a 0x257c4b489630cf2 0x112414a894512ce 0x139428c80bd078e) (w 0x2c636812709ce 0x342c089896d0086 0x28446d3896b007e 0xfe4ab80190052)) (q (w 0x6401f8d070051 0x20f448a402992ae 0xc2c332825306a6 0x58c65786e3068a) (w 0x24d201fc805002e 0x2454059881b1616 0xa8412982d9035e 0x235c36186650196))) (q (q (w 0x4d41a28c13180e 0x122c01f85150e1a 0x1c7c508816307f2 0x112440287a312da) (w 0x4fc68583590016 0x13944e7403f802e 0x374c02480b88087 0x1e8c4b685b912d6)) (q (w 0x112420786291a1e 0x342c50885ab0b6e 0x25a419d891c80d7 0x2c2047c96712be) (w 0x23c1698a110916 0x2c0938515078e 0x2b4415a408f86b2 0x25142498a8f007e)))) (q (q (q (w 0x2c22481271422 0x373a04dcd0b06b2 0x284404d848b015a 0x2134026409b8892) (w 0xfc56880c503fa 0x136404d86630916 0x258c0ae80b9011e 0x2c09384490086)) (q (w 0x58c1ac894500d6 0x16ac6858a11002e 0x18d431985bb0b6e 0x25ac3d1896d0c52) (w 0xa84133403f8b72 0xd2c18c88d70e1e 0x7f402240438016 0x114404f8283044a))) (q (q (w 0x1165c780170606 0x211c4898af11269 0xc2c4b1807f06a6 0x94c2598045153e) (w 0x374c20789a90092 0x1fc451280430cd6 0x1a1c58385070a1e 0x18d44b6871f007e)) (q (w 0x284400b87a30c66 0x16ec2db85ab1a16 0xfe39285b912d6 0x102021c9831309) (w 0x25940b180a10a36 0x2592022c945002e 0x174026c9450142 0x284400b803f008a))))) (q (q (q (q (w 0x1ae01f8964808b 0x141c047c3310e1d 0x1d6c3b086570cb2 0x139c23288908137) (w 0x9141988033114a 0x19cc2538be0813f 0xf1c4af896900ca 0x30fc2c5809f0cb6)) (q (w 0x173c03580170f8a 0x1c9404d803f0f5a 0x1165088945008a 0x224415183310e89) (w 0x30dc35a86d90cb2 0x26e61f896480d7 0xb2035c5cf00d6 0x1ac4b287c50182))) (q (q (w 0x34dc39287a112da 0xfc2c5872b008a 0x284400b80190052 0x21dc4b2404592ae) (w 0x19243d6406b807e 0x171403584490e4a 0xfc02285c70b66 0xa600c89570052)) (q (w 0x253c4a981bd12a1 0x146c05089471292 0x146c0268956807f 0x25a449c8966808b) (w 0x1ae4b0800d12d6 0xff45d98e210209 0x3ec076872d07f6 0x136c03289e5079a)))) (q (q (q (w 0x29e26089fc813f 0x1f4c048843f0145 0x4dc61180f70fa2 0x5cc03081750176) (w 0x21bc3eb87ef0956 0xcec4b540619056 0x17ec247812100d2 0x7dc10181fd1256)) (q (w 0x95c12a822900c2 0x207c4fb8ded1922 0x24745e8882b10de 0x1944b389691422) (w 0xbcc0824061802e 0x1a633c871715ce 0x219c24c8851083d 0xaa4405409191be))) (q (q (w 0xf1c31b40a38ba2 0x28c49a83490d76 0x166438984db0ba2 0x3a4035846d094e) (w 0x1c8409f896512c2 0x19439287ad12d6 0xa44a28673002e 0x258c4ab8a110032)) (q (w 0x1ae00c895f12d2 0x1ac055c6ed12c5 0xa44b0406b8052 0x19cc04f8966815b) (w 0x23c32d409f92d2 0x2456383c709e2 0xfe41a584450e5a 0x27c56f85d10146)))))))) (q (q (q (q (q (q (q (w 0x1cac26d89690ce6 0x1ac69a896b1a0e 0x64014894500ca 0x2b400b89571422) (w 0x1ae00c895f12c6 0x23e12388cf0cb5 0x27e324832504da 0x78c4a2857312d1)) (q (w 0x34bc15b83c70042 0x196c00581590cee 0x262412283190cb2 0x27c20885350066) (w 0x2c942668789043e 0x5c0b187a30c92 0xce4af87251422 0x1c3c5658ac711ad))) (q (q (w 0x2c136831909da 0xe6c3928a35011e 0x235a04fcb991422 0x1c3c56387470542) (w 0x2c4058319088a 0xd3c35040ad95be 0x91c0478659088a 0x2e6404f8535015a)) (q (w 0xcc3d68adf0736 0x24aa019c7251422 0x25844b489670dde 0x28444b5894504fa) (w 0x24c268409f802e 0x2ad2049cb510392 0x117404681d10672 0x18ec04980a708ae)))) (q (q (q (w 0x27c2d78ab90426 0x5c0b1839b0bf6 0xcc4af872b1422 0x316c0ab800b000a) (w 0x2844019803f12ca 0x19b44a7408d802e 0x1e42049c80512a2 0x1c7c59088ef04a6)) (q (w 0x23244238366814f 0x1c7c5f384191902 0x30b43648778815b 0x210c4238c091226) (w 0xbb4056822f065a 0x24d41da80a705d2 0x25844b4896716d6 0x1cc40d9808d128a))) (q (q (w 0x341c4b6809f0e3e 0xfc4b5812d12ca 0x257c0198093002e 0x284400c802900d6) (w 0x2ae4045408d92ae 0x2e64030809f0892 0x25845b5839b146a 0xfc0b18965128a)) (q (w 0x257c0198093002e 0xa400c808d1422 0x28a2019c06b12ae 0xfe66a88850d4e) (w 0x1ac5088045002d 0xcc4ab87250f4e 0x13ac597842c808b 0x1124561806280c3))))) (q (q (q (q (w 0x124509408b899a 0x2dc61c408d881a 0x2c19e833115fa 0xfe42088b350ba6) (w 0x19744d88449091e 0x318c49a8061011a 0x19cc40484a70d4a 0x25144b48c3f00ca)) (q (w 0x25b4022895f12ca 0x1ac01987a71456 0x284400b872b0e4a 0x2592019c01912ae) (w 0x255c4b5804300ce 0x10c28d804c8087 0x5c69b8d0b0052 0x1c943d0896d1422))) (q (q (w 0x24d2021c9570066 0x1b6432c8247091e 0x1e844b68c3f0bc6 0x342c4b285d30e4a) (w 0x358c67d892a808b 0x25844af896b149e 0x117c54883c70e3e 0xcf419c894507e6)) (q (w 0x1b6432b8659048e 0x11455b8c3f0d4a 0x284400b872b1a6e 0x11639287a112da) (w 0x25b400b806712c5 0x1144b587250f42 0xa44ab80190086 0xe5200cc0331a6e)))) (q (q (q (w 0x644b24029867a 0x72a00cc0331a16 0x5140d985af0da6 0x169405f403392c6) (w 0x257c495871301ee 0xcc4b1894512c2 0x1acc35a82a30eae 0x367c4b6835b186e)) (q (w 0x58c2b48a510052 0xce4ab8019002e 0x10e3d585710579 0xce432c8d950cb5) (w 0x10c1a58033000a 0x1eac1ad839d12d6 0x58c2b4895714a2 0x2b7a019c019002e))) (q (q (w 0xcc43878b11158e 0x11142788661048a 0xd6c1a580090146 0x16f419c876e8087) (w 0x1122022cb350d2e 0x1a0c3b586bd0e7a 0x16b43af8b4e809b 0x195c1988339009a)) (q (w 0x361c02283f30cb6 0xd2c00480050086 0x2ac2e8404386b6 0x58c2b487230086) (w 0x255c1ad8019002e 0xcdc4ee84c48087 0x7cc56384f10e1e 0x111456186610012)))))) (q (q (q (q (q (w 0x12c2448047151a 0x2b7c2e880a3134a 0x18c4315896d020e 0x1c9c6c787a70c72) (w 0x58c2b480330086 0xce00c8957002e 0xd1c1e380e705a1 0x35444ad82450cb6)) (q (w 0x5c39387ad0d76 0x5f401940438c8a 0xce00c86110032 0x106a022c6110031) (w 0x1c5c2d183d31106 0x369407d8cbc809b 0x31541a6803d1baa 0x23fc42386a3147a))) (q (q (w 0x4fc390890511f2 0x32fc227884a80c3 0x24244dd83e7140a 0x136c3f387e51462) (w 0x28145668ba280d7 0x2361fe83fb09b6 0xd6c5458a5115d1 0x27e00c856312ae)) (q (w 0x15b414b86850659 0x1c5c1e785e514ee 0x28e09f87211346 0x38fc05184d70881) (w 0x2a144628903185a 0x113c1fd808d110e 0x20fc433888f197e 0x4fc581867109b6)))) (q (q (q (w 0x279407680f700d6 0x1cb4518808c80d7 0x2514338806500d6 0x136c4af8b6b013e) (w 0x258c00c8563002e 0xcc4b2896715f6 0x2bfa019c961008a 0x22ca022c6b90c0a)) (q (w 0x1ae1a8832d0e06 0xce00c8a9b0065 0x37b2046c66d0ddd 0x28e176809f8452) (w 0x1a61e6866d00d1 0x25b2053c4a71829 0x14942e985dd0f2a 0x1c84019870909b2))) (q (q (w 0x2512055c017027e 0x4fc056c7e5050a 0x24c21340b1802e 0x145c4d383c70fe2) (w 0x2df4312858b0ba6 0x1fac3f78c09116a 0x1054253875d02e6 0x25a44ab8125027e)) (q (w 0x7944b68c3f0d72 0x15a405889bb0156 0x6400b81630a36 0x2ae20a80330c26) (w 0x2ce66781e512d9 0xcc00b80b10156 0x29741b38b008157 0x22d40a58dfd12ce))))) (q (q (q (q (w 0xba41768c0911c6 0x1f8c3f387eb0fde 0x251403282850ce6 0x1c8465d835512d2) (w 0x270400b813f0066 0x25b41408225199e 0x58c2b4812503ca 0x1c8c0198613002e)) (q (w 0x146c20a80190156 0x1c8c12d896b12ae 0x146c2b489570156 0x184c00c801702c6) (w 0x4fc05684150066 0x1aec61f40ab802e 0x171404c81d1168e 0xcc32488ed0892))) (q (q (w 0x2664ab81250366 0x1a042ce858f1aad 0x27a445488dd1be6 0x25b42ee81e50a6e) (w 0x146c2b4813f0132 0x1054309801902c6 0x24d4104891d03ee 0x19cc253806503fe)) (q (w 0x5c01980ab128a 0x28c5898a708133 0x26fc2ec40a38ce6 0x25a2056c5db07f6) (w 0x1c8c1a040998132 0x32a404f40b184b6 0x163c3a8409f8ce2 0x238404f8a631aae)))) (q (q (q (w 0x1943388711015a 0x4fc2ee89e90e62 0x2044ad8372813f 0x259c61f834b0d6a) (w 0x23e440a88a9013e 0x264667896d03ca 0x25140fb81250366 0x2c44b581ff126a)) (q (w 0x184c0b1851b0ad2 0x2ac4ab8019082a 0x1eb204cc0170066 0x2143ea87711bea) (w 0x2c4092835b1516 0x5c0b1851b0ad2 0x6420a80330c26 0x26604c809f92ae))) (q (q (w 0x139c18b837d06fd 0x1ad4040895b0546 0x260c61b8c3f0696 0x644ab80170a8e) (w 0x31e43bb40818066 0x39c10880c302ea 0x274c2e9860f03ee 0xdf42a0872f1852)) (q (w 0x1a9438f87710e1e 0x27fc22486c512b6 0x30dc151831716f6 0x12461f86b512ae) (w 0x5c0b185690822 0x105401986130032 0x24d40f4896a8157 0x94c055870916e2))))))) (q (q (q (q (q (q (w 0xc5c4ad84110cce 0x58c04c80810ad2 0x10543098019002e 0x1ad44ab8c370546) (w 0x392055c033187e 0x14b4298800b06fa 0x2dec04780ab11e2 0x255c61b82a3062e)) (q (w 0x264040856913fe 0x184c00c801702c6 0xcc61f86b5082a 0x5c0198957005a) (w 0x2064ab82f90132 0x1a943398475002d 0x2c62047c033187e 0x317c48e808b13ce))) (q (q (w 0x24d4597808f05de 0x30fc40486a518c6 0x25144b480a100ca 0x255c0b180b10ad2) (w 0x6cc20a86130032 0x22e0198771002e 0x2824414867f19a1 0x1dd44cc85990e26)) (q (w 0x258435282e905da 0x19cc61f808f1012 0x1943988547094e 0x25ac4b189690142) (w 0x5c00c8957128a 0x22e04580330e3e 0x3332040c0990102 0x202c3918ddf000a)))) (q (q (q (w 0x11142ff89a7160e 0x2ae00c854712ae 0x5cc03cc0790fcd 0xd8c09b81ff1902) (w 0x9146a882a3126a 0xbb405584490cc2 0x25ac047859905d2 0x1944b481b3082a)) (q (w 0x258c2a389610c92 0x30fc35d895b0032 0x5c04c89450142 0x2044b689570066) (w 0x1e6c1d0828c8157 0x30fc32486bb0156 0xcc4ab89450142 0x2044b680170132))) (q (q (w 0xcc040896d199e 0x1a1453187788103 0x19a43a687510d4a 0x97c20889fb1206) (w 0x11ec0058881150a 0x255c0738121021e 0x2ae398871f0366 0x65c05b81371995)) (q (w 0x2c05487bd126a 0x14b420882e30112 0x1ad46aa8e57198e 0x1f5412e8cc505ee) (w 0x259c4be85990156 0x151c1d3896116d6 0x5c0b1896312d6 0x311404c84150032))))) (q (q (q (q (w 0x333c4b6895706b6 0x1c2044c0330102 0x30fa038c00b04be 0x2a2c019823f163a) (w 0x370c2b4409992ae 0x2a054c1251572 0x37443d684110aea 0x1aec6dd86670526)) (q (w 0x1f5412e82d70d7a 0x5c0b18c3f0152 0x105401986130032 0x2a64ab8a8b06b6) (w 0x1c2040c0890102 0x1f5412e82df1cae 0x25ac61d85990156 0x1e84622896d0786))) (q (q (w 0x2dac4b387170152 0x258c2a38961074e 0x20420a80330032 0x255c545809f06b6) (w 0x27e61f80328113 0x58c2b4851b0059 0xcc309801912ae 0xb600b8089082a)) (q (w 0x237c42389af00d5 0x19e405186cd11d2 0x259c4b584a70e22 0x1054049894512d2) (w 0x23b404e844880d7 0x4fc0354093843a 0x151c05889830e42 0xea40198019005a)))) (q (q (q (w 0x20435280170112 0x2b0c0e7402d92ae 0xddc38788a50a06 0x49404983bf062e) (w 0x255c16f895b0032 0x2043c686b9005a 0x79c137406b813e 0x6cc10e8c5f0f6e)) (q (w 0x320403c82848127 0x24d41b1813703fe 0xbbc48e8093077e 0x166417282e905da) (w 0x258400f896b011e 0x1ac014894512d2 0x1ae43c78727099a 0xcc30989570f16))) (q (q (w 0x5c04481b3082a 0x27c016808105be 0x334c09f808a803f 0x7b40fb82110186) (w 0x1244246804904a6 0x2a34569818106ee 0x7c4b683c30782 0x2041d4809f05be)) (q (w 0xca00fc0170112 0x10ba014c01f199e 0xddc5bd84491852 0x1ad41e0895b062e) (w 0x2844b18c3f13fe 0x251417c896b14ea 0xea4019895703ee 0x24da016c96d002e)))))) (q (q (q (q (q (w 0x112442387ef0896 0x1de418b8b7b1226 0x1a941e08c4d1ac6 0x27fc61f873112c2) (w 0xbe44b1896b0a8e 0xea4019801912ae 0xb44b6871f002e 0x204044801f0052)) (q (w 0x1f9414289528093 0x29d42b48d6d0162 0x12428d813f0bba 0x7c014896d005a) (w 0x58c04083a90112 0x184c00c8957002e 0x1f9200fc4150066 0x7c3e282850166))) (q (q (w 0xa600b813f0066 0x15a40a5805d0081 0x1054309801902c6 0x1fac4718c0900ca) (w 0x4fc00f87c5050a 0x25a40198029002e 0xa64b189450052 0x1124151831716f5)) (q (w 0x25a435986b5085e 0x302447182450296 0x5d41e387eb0cb6 0x24ac4b080f71836) (w 0x255c03280a1187e 0xcc00b801f0f8a 0x6401485470a36 0x33543104029928a)))) (q (q (q (w 0x4c424f88ab090e 0x305c60c8a831462 0xb638b83cd196a 0x24c2020c7c51926) (w 0x1064b380410b32 0x30449585a112d5 0x1044b0854712c6 0x2646248c4512da)) (q (w 0x5c00f87c50032 0xa44ab835b0066 0x7942ee8dee8083 0x1263e2896312d2) (w 0x29a02ec59b0059 0x25845b589690e2e 0x1242a3892b12ce 0x10540198019002e))) (q (q (w 0x1264b68041003e 0x12458789ad0ad1 0x6400b81630f5a 0xd6c20a80330c26) (w 0x10401489571516 0x8fc28681068093 0x255c545835b0032 0x287c046896880d7)) (q (w 0x151c495896712c2 0x1e14042806b12c6 0x2a2c02080490ee2 0x644ab80170052) (w 0x286400fc01f0066 0x28462c40298032 0x644ab80171306 0x261a020c01f0066))))) (q (q (q (q (w 0x319a024c9750aa2 0x30fc61b85a90d6a 0x31143d2835b0082 0x644ab800d0092) (w 0x106014801f0066 0x15444b18067177d 0x1044b5896912be 0x6400b802909e6)) (q (w 0x1ea2014c01f0066 0xa944b383d705d2 0x1a9435d8d510352 0x24d43a486c112ae) (w 0x128c44680fb08da 0x7c158861d0936 0x224c47189cb0052 0x268c4478a3109f2))) (q (q (w 0x1c4c00b813f0e42 0x30fc019859909b6 0xcc00b813f01d2 0x209442c83fe8083) (w 0x2c12a8849005e 0xa941218c7f0722 0x1cbc39a8cb11aa2 0x19e420d82c70de6)) (q (w 0x30fa024c1b312ae 0x184c02489670086 0x1d426d87130e92 0x4fc07481b318be) (w 0x7c1588193123a 0x11b449a86c10b32 0xcc0148721002e 0x10c4064404392ae)))) (q (q (q (w 0x2b140368097160e 0x46c35d800b1aa2 0xcc00c8957187e 0x311a024c0290d82) (w 0x20fc6a88909054a 0x1cbc39a8bf91962 0x10c391841b0de6 0x24d42cc801912ae)) (q (w 0x3a40d9872108da 0x19e40198017027e 0xb241dc40438052 0x152c12b831304f2) (w 0x136c3908da50292 0x23e44dd8905103e 0x18422088551606 0x2d0c27c80ed07a6))) (q (q (w 0x1fbc4dd8a3d197e 0x10c48288f911fe 0x1d402489670cde 0x1042e985db0baa) (w 0x6cc0c9891d18be 0x251407489350562 0x25b409f8749003e 0x136c2cc871312ae)) (q (w 0xa4390801708da 0x58c2b48a190066 0xcc00f86130032 0x2862020c0170a36) (w 0x7c00c804109e6 0x10e00f895e8083 0x104021855d00cd 0x10600b80330032))))))))) (q (q (q (q (q (q (q (w 0x10454581c30109 0x1b043098957002e 0xa601980290e92 0x10c019c55112c5) (w 0xa600c80290083 0x62021c55112bd 0x1aec4b640418082 0x1a941b189990546)) (q (w 0x25ac00680408093 0x7c00c8a190052 0xc7c02b8962801b 0x6600b8163001a) (w 0x6e4131401f8086 0x122435e866704fe 0x2d7a014c00d063e 0x1a5c224404189ce))) (q (q (w 0x10618e80411122 0x199a021c4e91671 0xbac2978699179e 0x10542228a950e86) (w 0x1c3400c8547003e 0xc7c18e800701c2 0x3f44b04061801a 0x13c0fb819f00cf)) (q (w 0xe041d182930392 0x354c3918e5d179e 0x1d9c02a876d044a 0x1a5c3308ac3141e) (w 0xc7406d80610892 0x3418f870b01c2 0x30fc00c8547002e 0x29bc59b896080c3)))) (q (q (q (w 0x2582035c30d0fce 0x7d4036c9350252 0x68c60a892a80eb 0x25a4036871b094e) (w 0x14bc005807512c2 0x26c46e182e10a62 0x233c4b686bf151a 0x195c5078055078e)) (q (w 0x18455884490d2e 0x151c006831f002e 0x15600c801f187e 0x60c1c483830f99) (w 0x22d400a8a7b0f92 0x24ac3e2871b16fa 0x162c1d0896112d2 0x99472e82a3058a))) (q (q (w 0x5c02a8645003e 0x5600c8547001a 0x294c54487610939 0xc7c00b816306c2) (w 0x6402a8015001a 0x12941ce4015987e 0x151c00f84150f4a 0x544b240558032)) (q (w 0x5600c854d00aa 0x1a5c35f81ef0891 0x3418f881d11ae 0x26a030c2a1053e) (w 0xa842a681ef0d7e 0x1d600c8055002a 0x19841208bf30015 0x1846e180750892))))) (q (q (q (q (w 0x5602a8019002a 0x73a030cd7109fd 0x30544958399034a 0x25a4036871b094e) (w 0x1a6416e82a312c2 0x2a441ca84430e86 0x90432d83c712ca 0x199c6e184ed0016)) (q (w 0x279c331802312da 0x105400b81630a9a 0xc7c00c8547003e 0x15400a8649001a) (w 0x1c6c253899a80eb 0x25844b4891d01fa 0x1c9c5c380cb00f3 0x259403a858b0ec2))) (q (q (w 0x196c1e38a910042 0x1d0c276800b0482 0x124424186670886 0x279c33180231b86) (w 0x105400b81630a9a 0xc7c2a38055003e 0x1d600c8015001a 0x3f417d82111241)) (q (w 0x7dc3f6816f02e6 0x5641a981f1108a 0x1c3c2a08375025a 0x1cfc03a837d1672) (w 0x124438f82a31b86 0x94c16e8023091a 0x199c331896d0d32 0x110c4f386490e86)))) (q (q (q (w 0xc7c0b18055002a 0x105400b800d061a 0x642a3854d003e 0x642a38960802b) (w 0x1562e485c08047 0x259407e820500b9 0x7c00c854d0046 0x21da02ec017001a)) (q (w 0x644958b2f00aa 0x3418f83610f4a 0x17400b8163188a 0x151c2a6896500da) (w 0x259c00b800d0032 0x2fec1904055802a 0x2ecc243805d865e 0x271c01f81310276))) (q (q (w 0x165c253871f061a 0xfe07e802d0b1a 0x1b3202ec05b00b9 0x1a9c33e82310e96) (w 0x2b2203ac88517be 0x1dfc3f68053108a 0x1d44078c2303b2 0xfc1d683b300ba)) (q (w 0xc3401685970b1a 0x19b425380fd0e3e 0x137c2f3883e805b 0x203c6118bb31592) (w 0x1d64f88a86807f 0x308c01f87e71111 0xecc14d8bdf1532 0x3f438f830d075a)))))) (q (q (q (q (q (w 0x364213403f8462 0x20609d805313de 0x16143a9833f1485 0x211c51889af1226) (w 0x21a41674089907e 0x2cf40b48dad084e 0x2040448c5506a2 0x129c60a871f007e)) (q (w 0x19b403a802d0e36 0x1d4119830d01fa 0x259c5b589690cda 0x2b5c07e8415061a) (w 0x154016c41502c6 0x642a380150046 0x5c0068749003e 0x8e00c854d12ca))) (q (q (w 0x187a01fc6110031 0x218c456850108e6 0x25a456e84a70cda 0x15c1d08ccf0f8a) (w 0x1e6c0228163063e 0xf3400c802312da 0x221c604888b0fde 0x162c65a8a311156)) (q (w 0x3400b80fd007e 0x1e6c39d876b003e 0x612022c02312da 0x336c65a892b0b16) (w 0x26dc4a28839150a 0x264c1e680450702 0x8c4b68019003e 0xfc006801701fa)))) (q (q (q (w 0x2bda00ac01512ce 0x544b0401f80ca 0x17200ac0190a8e 0x5941a9402381f2) (w 0x205453789c1076e 0x1941868335102e 0x11604183b6807f 0x2c3be8d1b00ed)) (q (w 0x13944668cc90ba6 0x1c9202ac96d002a 0x244c02a405d802a 0x24d446c83b5108e) (w 0x258c272815f1502 0x15c02e879b12da 0x5c0b1800d063e 0x25842e380150d26))) (q (q (w 0x1d63e2801680ab 0x6dc01884ad1b5d 0xca407f816d03ba 0x29bc3f687fd0332) (w 0x24d441f884503b6 0x2ee413289ef0f62 0x31d41b0812d0ba6 0x257c4f585451966)) (q (w 0x1c64186831f02c6 0x1743cd896d0e3e 0x3d400a8d3712d2 0x2fd2018c00d002e) (w 0x174c5918591078e 0x3014161897f07f2 0x4c409d8cf918ae 0x19b401189c5025a))))) (q (q (q (q (w 0x1c7c1868031094e 0x139402e879b12da 0x3d400a8d3712d2 0x3032018c00d002e) (w 0x31ac560895f07f2 0x174c5dc83c70016 0x209c4668b231992 0x24d4540801d12fe)) (q (w 0x25a44958031076a 0x1e6c4b6896309ca 0xc7c02b807500ba 0x5469b801702c6) (w 0xc64b08055001a 0xc402aca1500b9 0x35c3f840318e92 0x1dcc03acb230016))) (q (q (w 0x28341b0897f1b86 0x245c4c584e50e56 0x5c0b1805d0f4e 0x1de00a800d063e) (w 0x6b4014887f0891 0x543958ae107c6 0x2402040819cba 0x26c435f84130542)) (q (w 0x97c021800a8083 0x10435e81810546 0x5469b800d063e 0x10604087731cba) (w 0x28346e1897f00e9 0xd843b9804109ca 0x1e6c4b3872b187e 0x5c0b1807700ba)))) (q (q (q (w 0x258400a800d063e 0xf1c03040318062 0x4b432d825306a6 0x284c014866709b2) (w 0x3f4186840d141a 0x25b438f80310e36 0xc7c1b08e5d1456 0x58c00a872b001a)) (q (w 0x185c56d4041802e 0x2a143bb847b12be 0x20c441c806b13f6 0x2a1c54e86fd09ba) (w 0x8d42258661044a 0x3f4279830d078e 0x18644b6871f0d4a 0x354c147800b01a6))) (q (q (w 0x30fc02089b1012a 0xd846e18a2b0062 0x58c395800d063e 0x10e00a8d37002e) (w 0x1c3c06f879d00d9 0x195c34b87590892 0xa3c00584ed0086 0x1044d88d53012a)) (q (w 0xc42798d371b86 0xd84515896d187e 0x1cac006831f0e4a 0x10600b8163002a) (w 0x94c4ac82c50301 0x15c02089628087 0x5c0068163063e 0x34016895e8083))))))) (q (q (q (q (q (q (w 0x13cc00a8d370e92 0xb602080170062 0x13cc00a8d3714cd 0xb400c80410062) (w 0x5600a8a2b12da 0x5c006831f00dd 0x543a480548033 0x102457c8448802b)) (q (w 0x97421d86dd0906 0x329451b828b0856 0x1c94395840716b2 0xc607e8c16805b) (w 0xc44bd808512f1 0x7dc4c0821100fe 0x1734461826f02d6 0xc6c2c4812b0b16))) (q (q (w 0x1a2c27780e301b6 0x2c1c22483c707c6 0x338c3b8802d002a 0x23f459287890f06) (w 0xc7c39283610856 0x5c0b1872b001a 0xf7c6ce86568063 0x58c1b0842b0062)) (q (w 0x1cac006831f002e 0xc639280150f5a 0x10ac39286df0cad 0x58c006831f06c2) (w 0x198a020c72b002e 0x190202ac4290dba 0x2c0c880578636 0x1a3c02080550076)))) (q (q (q (w 0x1f1c0da836102ee 0x58c39587250062 0xc600b800d063e 0x25944b187c50181) (w 0x5c01585130b16 0xc42015c2ff12da 0x258c3e2813f0bba 0x39c08889650077)) (q (w 0x5c1fc84070056 0xae17f896d09de 0x199c14386dd0875 0x58c1b0802b0cc6) (w 0x1c94006831f002e 0x2144b1402b8e56 0x2be402ac9650083 0x5c4d888f10ee2))) (q (q (w 0x15202ec02b0012 0xd8402ac7ad0ee2 0x5c006831f02c6 0x174203872b002a) (w 0x1c9401883f70056 0x2a5a015c449000e 0x1cac4ef85151ade 0x241c4b0405d89de)) (q (w 0x544b58715002e 0x1dc40204061801a 0x18600b80610083 0x1ae51b82870e09) (w 0x2594036cc4100c1 0x58c1b0806b00df 0x174006831f002e 0x1cac22480570056))))) (q (q (q (q (w 0x27d403089648057 0x29fa02bcb250d4a 0x1ba02ec6630dba 0x15c3d6805d080e) (w 0x1c9401880150892 0x1cac006831f06c2 0x152018c01702c6 0x26c00a80170dba)) (q (w 0x2c03e83e5087a 0xac39284070816 0x1cac006831f06c2 0x156018801702c6) (w 0x199c12f8287114d 0xac1b0803100aa 0x3418f801702c6 0x338c3d6402b8e56))) (q (q (w 0x54392802b036a 0xb3401a89588057 0x1f244f78171076e 0xe1444b88470fde) (w 0x20d429388250716 0x1c8409f80fd09b6 0xc344c2898b12f6 0x10ec14383608063)) (q (w 0x58c24684810cd2 0x1cac00b800d063e 0x24d201ac4070a72 0x82a02ac96d0416) (w 0x15e4c2893d0bda 0xf7459184591911 0x28dc1438bd880bb 0xec4c4896c80c3)))) (q (q (q (w 0x340c073811101b6 0x199c00583f909d2 0x1c9400b828700fa 0x1bc1ee8087187e) (w 0xee015872b00c2 0x10f425e80410f59 0x18403783dd0076 0x1cac0158015002e)) (q (w 0x2bba015c9650e4a 0x58c015800d063e 0x24443ba402b802e 0xe2c1c28b4b1b52) (w 0xfe416288350a4e 0xda44f9839f0d4a 0x544b5800d061a 0x5c09f872109b6))) (q (q (w 0x1b044b3804d12da 0x25ac26d896d0e62 0x33f201dc961002a 0x232c42f88230716) (w 0x4c1d983ad0cea 0xec3228725167e 0x1054186896d0e62 0x3f400a896b0e2a)) (q (w 0x258439084db001a 0x341c00c8265002e 0xac4b180250056 0x270415d85228027) (w 0xc3441a89b71062 0x19a437c86be8033 0x97c03984471656 0x2ca4416813d0816)))))) (q (q (q (q (q (w 0x19dc39c40258b76 0x241445c874f12ce 0x24ac505838d0f92 0x1c541868969004a) (w 0xc7c4f583611a16 0x1cc400b8163001a 0xac4b58d0712da 0x1122009c013002a)) (q (w 0xc3c02e84e5006a 0x341c4f940258056 0xac01680251a16 0x28ca009c013080e) (w 0x32f454384fd08a6 0xc3413484db028e 0x26ec4e080fd0e2a 0x2a7441c8a851062))) (q (q (w 0x154400b8963004b 0x105400a801312d6 0x4c50c800d045a 0x164022402b882a) (w 0x201c00b402d81f2 0x8c41c28958806b 0x20343d9832b15ca 0x1f246e68ac9059a)) (q (w 0xc3401a8897108e 0x3400a896b0e2a 0x5c09f87210056 0x21462084d4806b) (w 0x56c5a589491222 0x158c00b8031197e 0x4c4b585510aba 0xac322800d002a)))) (q (q (q (w 0xc401e80348063 0xce0198012806b 0x32f40b885a3006d 0x4fc38a80fd09fa) (w 0x177404240379462 0x2d2c01b897b1292 0x96441f88450fda 0x4fc018803506a6)) (q (w 0x3418680330e42 0x25ac2ae8563002e 0xac20a80150026 0xcc26d8a188057) (w 0xae20a80130056 0x158c4bd806d1291 0xc600985510aba 0x5c018815b12c9))) (q (q (w 0x54009896b0ac6 0xb42018c033001a 0x8944c5865b078e 0x3407e802502b6) (w 0x4c4b58563002e 0xc40158415002a 0x4e0098a170066 0xc3f981a11551)) (q (w 0x4dc098813b001e 0x5d40b781c1037e 0x168441c87ed0ff2 0x3d41868a0b071a) (w 0xe00b8205001a 0xf1c3aa86770c05 0x1694493847b0dfa 0x20e454280f50026))))) (q (q (q (w 0x5c006830d1416 0x3e00a896b12c2 0x13945128ba11199 0xfa463e893e804b) (w 0x16dc46c85111282 0x17cc2fc844912da 0x139451280250bf6 0x258c685800d002e)) (q (w 0x20c44e087c9120a 0xe3400b830d1416 0x25ac4b2800f001a 0x151c4c2402b802a) (w 0x3e007802b0ab2 0x54007800312d5 0x2a9c08880708007 0x3e27285470026))) (w 0x2c1467c801d02b1 0x5c0b18007000a 0xec4e50a8e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,704541),(6,52),(7,71939498950759076666253444),(8,1261025489527685125),(9,201),(10,253),(11,24),(12,391859900852379673),(13,5172606253488816783631362611806340),(14,118211795460229),(15,250085952787434856848778534932),(17,30528070408622418444886021),(18,1013431976446320853),(19,2553589151140457177472132247706956641966825492),(20,1076474122811572389),(22,30527332525343722908598277),(28,572004987136524319),(31,292184377341758362347238596633),(33,76775644243917303506591750),(34,250079908047615778067237208072),(36,210022761332795),(40,567611759686305652088479914844262395977734),(42,9371657626911362162713),(43,554661820960942898986468417561),(47,314466089639674505319934009364),(49,628946084324630586615332479116),(51,116551789518869),(52,38388006967745193089605705),(60,4868303234977966491832149936087065),(61,15101263998),(65,1391626030229389320),(66,761177612768436249),(72,125732454690528032190963780),(81,279807093602228168109632856089),(86,31435650370187261385031688),(87,37781182604447477131264004),(107,69219083819737536342941828),(130,37783101282031965672456265),(133,1059714759403681236866694324244),(149,140200216199337),(153,287232617701125675311106826259),(161,8458074324795586099749929500573749),(162,8523538463),(163,1396163716596441095),(173,4612122915425703338009),(179,16118715081180972728989004780991062025),(188,2535588431865160322075044725596182),(192,139654084280486),(197,279807093712985205293246447641),(206,347108785738953750463576344704912831291417),(233,1393938149156274112688648308772157985608761348),(240,63140865403075486146672815893079564334),(242,1860056471602651161),(245,77077212197062438848536726),(261,4686035996356250951705),(284,38388006967745193425166409),(286,837764100033642632),(295,287228385944248190045396344852),(339,16118715081180972728989009179507367945),(349,1396168117126225970),(352,138554371768461),(353,224851335888900),(371,11363757363134139375652),(386,10404391531424638009371),(388,11363757328498919055401),(415,13134590742770001485897),(417,190087290009910841339613807506546547920550947613261909),(421,1076477972108869766),(437,15385107004170954899476),(440,19608465944955837848924695290515210260),(444,14020088513050473570349),(457,12101573059248096878609),(492,11363577188362718978073),(528,257515709381291294091886379016),(529,6653432566578965862610439078215684),(539,1022576255735541137062792716347),(544,224306412503116),(551,1540278906820042759),(552,9298240002968559911076),(567,623994323798576687746836136068),(571,17114603735),(572,4259615217133407037070513791978543282611765292),(573,1531274456545656852),(592,6287762396230233434063541922578436),(601,1076474121133744278),(614,8855468602854582370504),(615,1010274529158647982460615901260),(618,14093884498193632993367),(637,224854020571180),(657,227055460081689),(660,8117540287060240285828),(694,14020088509750731038780),(703,10330568534579856220180),(706,12544240880419607224340),(719,12987079838376689000521),(735,37783101282034714451525705),(760,8376872877999723722237931749212185),(801,27112800355),(804,2089167),(815,68916963045298321307009156),(816,15369609380),(846,213856219611140),(847,1589788262325731348),(867,59157582688701210367923951380751106052),(882,544757999522158235036050137222),(890,1540298698364862486),(899,129359564235807841105625138),(910,480516753596744155826792108068079856197652),(929,1062975420369567944),(953,125908376952965),(954,14093884498194169970782),(971,2140020493476518051844),(985,1769943792292634630),(988,124824616366432827151122451),(989,222652312633348),(992,3468379737511440990233),(996,3547445),(997,8052884171139521833736579437502485),(1006,213861052039244),(1012,990910679572709445),(1014,3514649),(1015,3547417),(1018,3318043),(1021,250085952787394322802864758806),(1029,76171182104317895183499396),(1036,4868370109434115397152108918349849),(1040,216060075294796),(1041,216057927548972),(1044,222105241501740),(1045,99136086640974748669124625),(1059,3547447),(1063,14315123807345938309124),(1070,3252549),(1090,217709342736460),(1098,117661167304711),(1100,8781614062669124649094),(1111,1144052859925094584),(1115,4612194980714644938793),(1116,14020088513050473963580),(1117,108864067674277),(1121,1031419433766404232),(1132,1396185707030241305),(1136,940940819941250617650820399181),(1137,3481969),(1141,124826203092717423957786683),(1146,983027758704023976658423955460),(1168,7822320286348798533641),(1170,8701445908877896846757420702285844),(1194,9371909852130196578344),(1196,2140029502325107515398),(1230,940937193163764750515459170377),(1233,12618104422856248696854),(1236,1080987620123984038),(1239,3416421),(1243,1387155418501259289),(1245,3383639),(1246,84627943648308485461057558),(1248,3383607),(1250,35665599313605074752815124),(1253,3416445),(1258,107755696627749),(1259,14020088508101866258515),(1265,114859316620751259287593005),(1276,123323420671532149682921504),(1277,3383679),(1284,2535603292889062664220725840937040),(1285,11363757328498918924313),(1286,118761685926095),(1299,62870636590033325060661384),(1302,3121461),(1303,309503447895647244559117860868),(1304,3416405),(1308,3514721),(1316,1711436585125765173),(1321,140751918235816),(1324,117112149426308),(1325,1855536379099480096),(1326,3320765255823988736044),(1332,995415378712182941),(1335,3416373),(1337,103367843486942514576433177),(1338,4686035998007800348697),(1342,126035128867289459990233148),(1344,972895731106177159),(1346,3514709),(1352,116561655931021),(1358,1387155418031357977),(1363,68916741670855888258367620),(1366,7220825053633943386419414843031561),(1377,15369609357),(1380,93702598237101348761026566),(1388,2531625),(1390,15090697706924220350489),(1394,1387177408733814804),(1399,118759336771736),(1401,3449175),(1402,990910679572783251),(1411,1135039062862299332),(1412,126035128889807458127282244),(1421,1860051520645808150),(1423,15385651979313117823036),(1439,292184075626956419487766880276),(1441,102763306875732796031778836),(1444,4612122914324513988633),(1445,3514711),(1446,2810167),(1460,12618523270815733563414),(1461,125357748035653),(1470,12987016787981905764384),(1472,17181630677),(1479,1122439),(1480,7010483411371250794591),(1484,15101255815),(1493,69217054268010726790176788),(1497,218254266122244),(1519,217707194990636),(1533,2531609),(1540,3481929),(1544,99136086640987943144554504),(1567,1949793),(1597,12987070831176964505632),(1598,14020097521898996146236),(1615,122609975935006),(1619,99135754491495030974652441),(1626,12544240884268099248148),(1629,37783285731457754636484630),(1667,17114603736),(1668,103669890568996971143118898),(1669,16175079640),(1676,16175079639),(1684,15200639567282351521828),(1703,450414392455315500),(1707,4685878361574743728172),(1708,17181712597),(1741,117661167304838),(1743,2089201),(1750,1697280620208058318852),(1756,309517956776577237110430744620),(1759,29017651170518961356374044),(1761,14429790343),(1766,1396163717401845785),(1768,963883583378350217),(1769,1949831),(1782,89464347903039054343864345),(1793,14020088509751603486811),(1807,1783487578738401321),(1822,6308121575647479361091357823385620),(1825,115457101795695841719599151),(1826,93091568245876895357747245),(1829,130304611565733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1562863 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e2015c01512d5 0x1c01082b7144e 0x202c3a186a1078e 0x540068017160e) (w 0x7aa003c01312be 0x2c15181f702aa 0x894120823b02f2 0x1c546e180070cc2)) (q (w 0x30fc35d859909e6 0x184c0098649099a 0x3400b8c9f126a 0x27541b540218ee2) (w 0x9c4de83c70fce 0x1a7c63d403181fa 0x2b0c26680628067 0x90411d880b0052))) (q (q (w 0x25b445787311756 0x7fc1048021123a 0xc44a2803303ee 0x1c543098015061a) (w 0x1a942cc80fd09e6 0x257c25386c1187e 0x86009800d002e 0x18c095860903d5)) (q (w 0x1c3308ac30476 0x133400b8209123a 0x4c61f81f70966 0x392c32b40078c26) (w 0x18241e381eb0cb6 0x251440c87ad004e 0xc7c0fb800714a6 0x13cc3098015061a)))) (q (q (q (w 0x257c00b800d01fa 0x1b0461f86a50026 0x1c38e8c7a800f 0x840968137126a) (w 0x166407e8715094e 0x3400b801312be 0x15bc1e48d56800f 0x1de45a1847b0b3e)) (q (w 0x27ec5428a390eea 0x89419588311072 0x25b438f87311756 0xe2c00389691b3e) (w 0xc3461f86a51692 0x257c2cc80fd0e2a 0x1e00680170026 0x1d342eb83b31b71))) (q (q (w 0x1cc42cf87750ef2 0x367c352896d0e3e 0x27ec0068715187e 0x240c51888ab1102) (w 0xe1454e8231150a 0x32d444587c9136e 0x166407e801312be 0x16fa010c00d002e)) (q (w 0x240c010896913ae 0x1c4b38cb5150a 0x3f42cc895f1256 0xac009800d002e) (w 0x3c3c48b80800f 0x7fc4b6801f128a 0x2c54089350416 0x197c07381110ba6))))) (q (q (q (q (w 0x341868967154e 0x4c4af801d09ca 0x2bd2007c547002e 0x370c00580d714d2) (w 0x3c3958a0d06c2 0x24ac2a384e5003a 0xc7c00b816312c2 0xc003802b001a)) (q (w 0x3e0328044800f 0x20ac400820d15b9 0x164c410844111b2 0x20fc3f388670b46) (w 0x19e40a180690122 0x25844b48b6b0cda 0x346438a895f12ce 0x544b58013002e))) (q (q (w 0x762a6807b001a 0x174c2fd85f900a9 0x342a6801d004a 0x259400a896b002e) (w 0x7e3b98528803b 0xd8468580130685 0x3418f854d0e56 0x25b4398801702c6)) (q (w 0x11e40f0402188ee 0x26741bc8e43070a 0x28c44e58913136e 0x211c2f785e914de) (w 0x23641da820b107e 0x5c4b08021126a 0x1c7c322800d0e2a 0x257c23b896d0e62)))) (q (q (q (w 0x153468589690026 0x842dd801e8043 0x2e6439583611256 0x25ac00e89650a9a) (w 0xc7c00b8163000e 0x258c0018015001a 0x1d3c5168ae48007 0xf458d40078e2a)) (q (w 0x14c0b984210fca 0xb2c414401d8276 0x278c52486cd0dae 0x210c53789cb11c6) (w 0x74a00fc679107e 0x32ec1868023054e 0x22aa010c13f0e42 0x16741e58b7d1612))) (q (q (w 0x8400640258cda 0x94253866d0006 0x4cc5174021802e 0x8445b80a30ff6) (w 0x19e438a813f094e 0x3418680030046 0x4cc0574021802e 0x1c5409f88b70ff6)) (q (w 0x29f2012c30d0046 0x2b2441f801f083a 0x14c3d987bb101a 0x19b433c817302de) (w 0x17c2013c30d0046 0x22e41e586fd0e66 0x29bc4e58a7d13c6 0x19b433c87e70fca)))))) (q (q (q (q (q (w 0x5bc07580268053 0x9409f87210052 0xd4c1668958804f 0x27140b787e51382) (w 0x6186800101d6 0x1bd419f849903c1 0x36b41fe844f003a 0xd4c36382cd1c06)) (q (w 0x272c4e089bb1b9a 0x1c843f387e5135e 0x19b433c8715027e 0x76012830d0046) (w 0x20fc00f89af1559 0x1ecc3dd880d1592 0x5cc0b780530646 0xe2c1c28001003a))) (q (q (w 0x8c0108025004e 0x4fc390830d0cda 0x3438a80170006 0x4c4af40018cf2) (w 0x2bba000c001003b 0x5c0b1801f8ab2 0x6a010c00d063e 0xa7433381810912)) (q (w 0x14237829f063a 0x24006831f002a 0xc28d80130696 0x7942ee8a5a8013) (w 0x6e0018017010a 0x5bc5be859d02cd 0x21143f68a3902e6 0x30fc004825306a6)))) (q (q (q (w 0x56c00d894f1292 0x3418684a71976 0x4360813f0e42 0x2600b8003003a) (w 0x252400dc0fd06e1 0x34186894d0042 0x5c001813f0e42 0x1c84186801a8043)) (q (w 0xe2c411401b827e 0x29bc4fd8ae50092 0x1ecc0b787e70fca 0x2e3c56488c3101a) (w 0xb346cd8665005e 0xc346e6835304a6 0x1c8428d8013001a 0x8e00b8003027e))) (q (q (w 0x25944b085591351 0x1bd41bc8bdf058a 0x199446183f90092 0x20fc4e5801b0cce) (w 0x13c42389131696 0x14c0b780eb1766 0x21143f6801102e6 0x400480210046)) (q (w 0x4fc00686c10e2a 0x4600b8003003a 0x156428985bb1255 0x25843b98a59004b) (w 0x39c008825f12ca 0x29bc3f68a0b02de 0x6c011883f108a 0x5c001813f061a))))) (q (q (q (q (w 0x1c5400080090042 0x2fec5724009801a 0x244b3401182de 0x75c18240098002) (w 0x128447a84e30f72 0x1f2c3fa824f0456 0x37344dd8bdf1052 0x1c844e0835304aa)) (q (w 0x169a00dc30d027e 0x228432189f9086e 0x3ac5d987bb0586 0x4411587510cfe) (w 0xb9c39a83d91492 0xc240a3801b070a 0x272c4e088b51416 0x1f9c3f287ef14de))) (q (q (w 0x74004806502e6 0x4fc390830d0002 0x3438a80170006 0x30441fd8dbe8003) (w 0x23ac1ed842309c2 0x1eec34e864310b6 0x8ac3a8867f01d6 0x1cd41ec8a4915ca)) (q (w 0x51c00d838505ce 0x272c4e08c090612 0x1f9c3f287eb14de 0x19438a8721061a) (w 0x11541ed40098ce6 0x302447183930dae 0x4617784ab0ce6 0x29243a8867f0b4d)))) (q (q (q (w 0x1c5410680111202 0x2822008c735070a 0x1abc442859d0cfe 0x138400884a7015a) (w 0x2284321885b11d6 0x1eec34e880111aa 0xeb41d587b31766 0xc344e08dcd028e)) (q (w 0x19cc03287150e42 0x3e4075813f137a 0x1cd414c80090afe 0x30443ee884e8023) (w 0x3422010c0ad0b1e 0x15b43dd85250c86 0x108c2d383fd09c2 0x8e3a8885b113e))) (q (q (w 0x95c65386cb04f1 0x84011869d07fa 0x219452487510cfe 0x1cd400888f9102a) (w 0x1c54390830d070a 0x4fc4de867300ca 0x242bf80f901d6 0x2ecc1fe84228023)) (q (w 0x219413c8e1f10ba 0x19400d8797102a 0x2b646f6401b8ce6 0x19cc17682270612) (w 0x3d40418a0a8043 0x26f4075801a8047 0x24008857f01f2 0x19401180210e2a))))))) (q (q (q (q (q (q (w 0xc00b830d027e 0x29ca004c001001a 0xde42c78a5d15e6 0x187447083ad121a) (w 0xecc26a88f91152 0x1cc40f285dd14ea 0x2512008c4a70e2a 0x30fc3528011010a)) (q (w 0x5c001800d0012 0x94c44a89588023 0xd4c1c583850762 0x38f400c8b3f0216) (w 0x35644b080fd124a 0x4c186896d0f46 0xc09f87210a36 0x6e0068715002e))) (q (q (w 0xe2c1c283b31a9d 0x249400c8b3f0e0e 0x1c8418680fd09b6 0x8e3988715027e) (w 0x11c16f8b910f81 0x199c0c083f90096 0xbc12f8dd30086 0x24ac2dd8af50016)) (q (w 0x5c1c6838b070a 0x25143b98003001a 0x2c7c41f40278ab2 0x94c13f83530cb2) (w 0x8942918d288053 0xb7c0f984510ba6 0x366c0258047053a 0xa433381810cca)))) (q (q (q (w 0x25842ac872b004e 0x1cc40a289350046 0x25944a2801b0ee2 0x146c0098015061a) (w 0x3438a813f0e42 0x444b380170006 0x40fb86c10012 0x5c11c80848013)) (q (w 0xe2c2f840118006 0x6444085a30b26 0x3f426d8585020a 0xc00b89610033) (w 0x2da200dc009001a 0x26ec29180250576 0x23e407380f5108e 0xc3463e8007120a))) (q (q (w 0x2433c813f0e42 0x1564683896d0e62 0x1e00b800d0006 0x4c12988950085) (w 0x8f2011c0030a36 0x1af46e8800504a2 0x19946cd829d0542 0x3418f81810cce)) (q (w 0x16001851b0026 0x247409187e91055 0x1412f86e50016 0x8c1a988431812) (w 0xe1449585bb15ea 0x1c1c0838d0716 0x341c4b68145126a 0x444b2801b0ab2))))) (q (q (q (q (w 0x4fc390800d061a 0xc00081f70d82 0x243368645002e 0x6400f8948800b) (w 0xc7c00b81630c26 0x140048003001a 0x185c0ce8954800f 0x1c4a684a70316)) (q (w 0x146c00b800d000a 0x19b433c80010006 0x3ac3cb40058012 0x84016800f070a) (w 0x2400288b7007e 0xc09f8721061a 0x74000800d002e 0x23d2000c01512d6))) (q (q (w 0x1c845ef87cb169a 0x15fc002c0f9027e 0x1f94418830912be 0xc009800d061a) (w 0x17740f2802b002e 0xc53a83b3075a 0x2b22003c0170056 0x16c02988f5169a)) (q (w 0x2262004c13f0e42 0x133c12986a508d6 0xff448887c109aa 0x23d45d98b4b005e) (w 0x1c8428d84fb17be 0x29d41d983ad027e 0x177439888f911c2 0x3ac38a81e51152)))) (q (q (q (w 0x39143a7400b81f2 0x5c2007c7150716 0x177409f800b0012 0x208c4068bdf0fca) (w 0x79447c8831001e 0xeb41d9830d0e62 0x1c4af800994ea 0xc0098017001a)) (q (w 0x196a003c02b0002 0x29420987271176 0x33c3598a910582 0x132c37486eb01a2) (w 0x5c4a489210602 0xc28d8013002a 0x2e02787ab1ab2 0xeb41d9838b12b1))) (q (q (w 0x20e46e68353136e 0x7dc0058925108a 0x15fc0b8816f00a6 0x1c5409f8721061a) (w 0xac00b8003001a 0x25b400b800d00ce 0x142005c7ab1ab2 0x16144d1844f0bd6)) (q (w 0x26ec4b080fd09b6 0x2c3f387e51462 0x1c8400687ab1ab2 0x25b43988017027e) (w 0x1c4b280030056 0x257c000896912da 0xe449a40078026 0x1eac6ac8961061a)))))) (q (q (w 0x1c4b6800d0006 0x3c002805e8017 0xecc47c88310012 0x177453a81e5075a) (w 0x3402b8731061a 0xc28d8013002e 0x1c015896d0002 0x16009895f0016)) (q (w 0xc00281451281 0x367c003896d0002 0x112d2 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h28 h32 h44 h64 h96 h113 h115 h116 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s1562863 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,Z786,(R (R Z1791 u33 33) u51 51),Z2421⟩,⟨⟨Z185,Z3707,Z185,Z185⟩,Z1018,(R u101 Z1986 101),Z2768⟩,⟨⟨Z478,Z3877,Z478,Z478⟩,Z1227,(R Z2143 u44 44),(R u57 Z2926 57)⟩,⟨⟨Z600,Z4122,Z600,Z600⟩,Z1500,(R u101 Z2316 101),Z3237⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z826 u96 96),(R Z1840 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z323 u5 5),Z3745,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),Z2023,(R Z2803 u117 117)⟩,⟨⟨Z502,Z3907,Z502,Z502⟩,Z1294,(R Z2191 u44 44),(R u57 (R u27 Z3015 27) 57)⟩,⟨(R Z644 u5 5),Z1546,Z2345,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,Z925,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2487⟩,⟨⟨Z383,Z3776,Z383,Z383⟩,(R u85 Z1112 85),Z2052,Z2859⟩,⟨⟨(R u27 Z528 27),Z3977,(R u27 Z528 27),(R u27 Z528 27)⟩,(R Z1337 u122 122),(R Z2222 u123 123),(R u121 Z3143 121)⟩,⟨Z697,(R (R Z1601 u91 91) u96 96),Z2371,Z3331⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,(R u115 Z981 115),(R u101 Z1937 101),(R u115 Z2639 115)⟩,⟨⟨(R u65 Z449 65),Z3828,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1171 85),(R u57 Z2076 57),Z2900⟩,⟨⟨(R Z564 u91 91),(R (R Z4068 u32 32) u96 96),(R Z564 u91 91),(R Z564 u91 91)⟩,(R (R Z1441 u91 91) u96 96),(R u124 Z2265 124),Z3198⟩,⟨Z753,Z1751,Z2390,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1800,Z2427⟩,⟨⟨Z189,Z3713,Z189,Z189⟩,Z1026,(R u101 Z1996 101),(R Z2777 u53 53)⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,(R Z1234 u96 96),Z2150,(R u121 Z2940 121)⟩,⟨⟨Z610,Z4132,Z610,Z610⟩,Z1517,Z2325,Z3245⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,Z896,Z1845,Z2464⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,(R u21 Z1078 21),Z2029,Z2815⟩,⟨⟨Z508,Z3944,Z508,Z508⟩,(R Z1311 u28 28),(R Z2195 u44 44),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨Z650,Z1553,Z2354,Z3304⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2557⟩,⟨⟨Z401,Z3783,Z401,Z401⟩,(R u21 Z1131 21),Z2056,Z2869⟩,⟨⟨Z534,Z4023,Z534,Z534⟩,(R u27 Z1353 27),Z2253,Z3158⟩,⟨Z719,Z1723,Z2375,Z3339⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,Z992,Z1957,(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z460,Z3832,Z460,Z460⟩,Z1189,(R u121 Z2100 121),(R Z2910 u116 116)⟩,⟨⟨Z570,(R (R Z4075 u32 32) u96 96),Z570,Z570⟩,(R u21 Z1456 21),Z2271,(R Z3206 u122 122)⟩,⟨Z765,Z1755,Z2398,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,Z805,(R u115 Z1811 115),Z2433⟩,⟨⟨(R Z272 u5 5),Z3719,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1039 u116 116),(R u101 Z2000 101),Z2793⟩,⟨⟨Z492,Z3885,Z492,Z492⟩,(R u57 Z1245 57),(R Z2164 u122 122),(R u57 Z2951 57)⟩,⟨⟨Z615,Z4144,Z615,Z615⟩,(R Z1521 u32 32),Z2333,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,(R u1 Z89 1),(R u1 Z89 1)⟩,Z901,Z1855,Z2473⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,(R u21 Z1085 21),Z2042,(R u115 Z2837 115)⟩,⟨⟨(R u27 Z515 27),Z3959,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1316,Z2205,(R u57 Z3106 57)⟩,⟨(R Z670 u69 69),(R u27 Z1570 27),Z2361,Z3318⟩⟩,⟨⟨⟨Z149,Z3608,Z149,Z149⟩,(R Z934 u81 81),(R u37 Z1908 37),Z2565⟩,⟨⟨Z405,Z3816,Z405,Z405⟩,(R u21 Z1144 21),Z2060,Z2882⟩,⟨⟨Z545,Z4030,Z545,Z545⟩,(R (R u27 Z1364 27) u28 28),(R u124 Z2257 124),(R Z3181 u64 64)⟩,⟨Z723,Z1728,Z2381,Z3375⟩⟩,⟨⟨⟨Z176,Z3661,Z176,Z176⟩,Z1001,(R u37 Z1962 37),Z2663⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,(R Z1203 u32 32),(R Z2112 u97 97),(R u57 Z2917 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4105,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3211⟩,⟨Z774,(R Z1759 u97 97),Z2406,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3510,(R u1 Z45 1),(R u1 Z45 1)⟩,Z812,Z1822,Z2444⟩,⟨⟨Z288,Z3733,Z288,Z288⟩,(R u21 Z1050 21),Z2017,Z2797⟩,⟨⟨Z498,Z3897,Z498,Z498⟩,(R u121 Z1271 121),(R Z2169 u122 122),(R u57 Z2955 57)⟩,⟨Z619,Z1536,Z2341,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R u1 Z100 1),(R u1 Z100 1)⟩,Z920,(R Z1868 u116 116),Z2480⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,(R u85 Z1107 85),Z2047,(R u115 Z2849 115)⟩,⟨⟨Z519,Z3970,Z519,Z519⟩,Z1325,(R Z2217 u123 123),(R u57 Z3118 57)⟩,⟨Z683,(R Z1577 u32 32),Z2367,Z3323⟩⟩,⟨⟨⟨Z155,Z3620,Z155,Z155⟩,(R (R Z959 u17 17) u51 51),(R u101 Z1933 101),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z437 65),Z3824,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1166 85),Z2064,Z2887⟩,⟨⟨(R Z559 u91 91),Z4038,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1434,(R u124 Z2261 124),Z3186⟩,⟨Z743,(R Z1735 u33 33),Z2386,Z3401⟩⟩,⟨⟨⟨Z181,Z3668,Z181,Z181⟩,(R Z1014 u28 28),(R u37 Z1972 37),Z2764⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,Z1218,(R Z2138 u44 44),(R u57 Z2922 57)⟩,⟨⟨Z595,Z4114,Z595,Z595⟩,(R u85 Z1488 85),(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨Z778,Z1765,Z2414,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3471,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z788,Z1796,Z2424⟩,⟨⟨Z186,Z3708,Z186,Z186⟩,Z1020,(R u101 Z1987 101),Z2770⟩,⟨⟨Z479,Z3878,Z479,Z479⟩,(R Z1230 u96 96),Z2144,(R u57 Z2927 57)⟩,⟨⟨Z601,Z4123,Z601,Z601⟩,Z1506,(R u101 Z2317 101),Z3239⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z829 u96 96),(R Z1842 u44 44),(R Z2459 u64 64)⟩,⟨⟨(R Z326 u5 5),Z3746,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2025,(R Z2804 u117 117)⟩,⟨⟨Z503,(R (R Z3925 u32 32) u96 96),Z503,Z503⟩,Z1305,(R Z2192 u44 44),(R u124 Z3097 124)⟩,⟨Z645,(R Z1547 u96 96),Z2346,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,(R u101 Z1889 101),(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53)⟩,⟨⟨Z387,Z3778,Z387,Z387⟩,Z1128,Z2053,Z2862⟩,⟨⟨(R u27 Z529 27),Z3980,(R u27 Z529 27),(R u27 Z529 27)⟩,(R Z1338 u122 122),Z2250,(R u121 Z3144 121)⟩,⟨Z713,(R (R Z1602 u91 91) u96 96),Z2372,Z3333⟩⟩,⟨⟨⟨Z160,Z3651,Z160,Z160⟩,(R (R Z983 u81 81) u91 91),(R u101 Z1938 101),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123)⟩,⟨⟨(R u65 Z450 65),Z3829,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1180,(R u57 Z2080 57),(R Z2906 u116 116)⟩,⟨⟨Z565,(R (R Z4069 u32 32) u96 96),Z565,Z565⟩,Z1447,(R u124 Z2266 124),Z3199⟩,⟨Z755,Z1752,Z2392,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3496,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z798 u32 32),(R u115 Z1801 115),Z2428⟩,⟨⟨Z191,Z3715,Z191,Z191⟩,Z1029,(R u101 Z1997 101),Z2790⟩,⟨⟨Z488,Z3882,Z488,Z488⟩,Z1235,Z2152,(R u121 Z2941 121)⟩,⟨⟨Z612,Z4133,Z612,Z612⟩,Z1518,Z2329,Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1848,Z2467⟩,⟨⟨Z335,Z3759,Z335,Z335⟩,(R u21 Z1080 21),Z2030,Z2826⟩,⟨⟨Z509,(R (R Z3946 u32 32) u96 96),Z509,Z509⟩,(R Z1312 u28 28),Z2196,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨Z651,(R u27 Z1565 27),Z2356,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z931 u81 81),Z1905,Z2560⟩,⟨⟨Z402,Z3794,Z402,Z402⟩,(R u21 Z1133 21),Z2057,Z2875⟩,⟨⟨Z539,Z4024,Z539,Z539⟩,(R u27 Z1358 27),Z2254,Z3178⟩,⟨Z720,Z1724,Z2376,Z3341⟩⟩,⟨⟨⟨Z172,Z3656,Z172,Z172⟩,Z993,Z1958,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z462,Z3833,Z462,Z462⟩,Z1194,(R u121 Z2102 121),(R Z2911 u116 116)⟩,⟨⟨Z576,(R (R Z4077 u32 32) u96 96),Z576,Z576⟩,(R u21 Z1467 21),Z2276,(R Z3207 u122 122)⟩,⟨Z771,Z1756,Z2399,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,Z807,(R Z1813 u97 97),Z2435⟩,⟨⟨Z284,Z3721,Z284,Z284⟩,(R Z1040 u116 116),Z2009,Z2794⟩,⟨⟨Z495,Z3886,Z495,Z495⟩,(R u57 (R u27 Z1248 27) 57),(R Z2166 u122 122),(R u57 Z2952 57)⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,(R Z1524 u32 32),Z2335,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,Z903,Z1859,Z2475⟩,⟨⟨Z346,Z3763,Z346,Z346⟩,(R u85 Z1103 85),Z2043,(R u115 Z2838 115)⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,Z1317,Z2207,(R u57 Z3111 57)⟩,⟨Z671,(R u27 Z1571 27),Z2362,Z3319⟩⟩,⟨⟨⟨Z150,Z3610,Z150,Z150⟩,Z936,(R u37 Z1910 37),Z2567⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,(R u85 Z1156 85),Z2061,(R Z2883 u64 64)⟩,⟨⟨Z547,Z4032,Z547,Z547⟩,(R (R u27 Z1365 27) u28 28),Z2258,(R Z3182 u64 64)⟩,⟨Z724,Z1729,Z2382,Z3385⟩⟩,⟨⟨⟨Z177,Z3663,Z177,Z177⟩,Z1002,(R u37 Z1969 37),Z2666⟩,⟨⟨Z470,Z3861,Z470,Z470⟩,(R Z1206 u32 32),Z2117,(R u57 Z2918 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4106,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1482 85),(R u37 Z2296 37),Z3227⟩,⟨Z775,(R Z1760 u97 97),Z2409,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,Z814,Z1828,Z2450⟩,⟨⟨Z291,Z3737,Z291,Z291⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2019,Z2798⟩,⟨⟨Z499,Z3900,Z499,Z499⟩,(R u121 Z1280 121),Z2170,(R u57 Z2956 57)⟩,⟨(R Z639 u5 5),Z1543,Z2342,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3570,(R u1 Z102 1),(R u1 Z102 1)⟩,Z922,(R Z1869 u116 116),Z2483⟩,⟨⟨Z378,Z3773,Z378,Z378⟩,(R u85 Z1108 85),Z2048,(R u115 Z2850 115)⟩,⟨⟨(R u27 Z520 27),Z3971,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1326,(R Z2219 u123 123),(R u121 Z3132 121)⟩,⟨Z684,Z1595,Z2368,Z3325⟩⟩,⟨⟨⟨Z156,Z3632,Z156,Z156⟩,Z968,(R u101 Z1934 101),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z440 65),Z3825,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1167 85),(R u57 Z2067 57),Z2889⟩,⟨⟨(R Z561 u91 91),Z4042,(R Z561 u91 91),(R Z561 u91 91)⟩,(R u124 Z1435 124),Z2262,Z3187⟩,⟨Z747,(R Z1737 u33 33),Z2387,Z3403⟩⟩,⟨⟨⟨Z182,Z3670,Z182,Z182⟩,(R Z1015 u28 28),(R u37 Z1974 37),Z2765⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,Z1220,(R Z2139 u44 44),(R u57 Z2923 57)⟩,⟨⟨Z597,Z4115,Z597,Z597⟩,(R u85 Z1490 85),(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨Z781,Z1770,Z2415,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,(R u115 Z1797 115),Z2425⟩,⟨⟨Z187,Z3710,Z187,Z187⟩,Z1021,(R u101 Z1988 101),Z2771⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,(R Z1232 u96 96),Z2147,(R u57 Z2928 57)⟩,⟨⟨Z603,Z4124,Z603,Z603⟩,Z1507,(R u101 Z2320 101),Z3240⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,(R Z1843 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z331,Z3752,Z331,Z331⟩,Z1076,Z2026,Z2806⟩,⟨⟨Z504,Z3928,Z504,Z504⟩,(R Z1309 u28 28),(R Z2193 u44 44),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨Z647,(R Z1548 u96 96),Z2348,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R u65 Z126 65),(R u65 Z126 65)⟩,Z927,(R u101 Z1891 101),Z2541⟩,⟨⟨Z389,Z3780,Z389,Z389⟩,Z1129,Z2054,Z2863⟩,⟨⟨(R u27 Z531 27),(R (R Z4019 u32 32) u96 96),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1339 u122 122),Z2251,(R u121 Z3150 121)⟩,⟨Z717,(R (R Z1604 u91 91) u96 96),Z2373,Z3335⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,Z989,(R u101 Z1939 101),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,Z1182,(R u121 Z2093 121),(R Z2907 u116 116)⟩,⟨⟨Z566,(R (R Z4070 u32 32) u96 96),Z566,Z566⟩,(R u21 Z1449 21),(R u124 Z2268 124),Z3200⟩,⟨Z763,Z1753,Z2394,Z3432⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,(R Z801 u32 32),(R u115 Z1808 115),Z2429⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,(R Z1037 u116 116),(R u101 Z1998 101),Z2791⟩,⟨⟨Z489,Z3883,Z489,Z489⟩,(R u57 (R u27 Z1239 27) 57),Z2158,(R u121 Z2944 121)⟩,⟨⟨Z613,Z4137,Z613,Z613⟩,Z1519,Z2330,Z3252⟩⟩,⟨⟨⟨Z87,Z3545,Z87,Z87⟩,Z898,Z1849,Z2471⟩,⟨⟨Z336,Z3760,Z336,Z336⟩,(R u21 Z1081 21),Z2031,(R (R Z2829 u51 51) u53 53)⟩,⟨⟨Z512,Z3950,Z512,Z512⟩,(R Z1314 u28 28),Z2198,(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨Z660,(R u27 Z1566 27),Z2358,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z932 u81 81),(R u37 Z1906 37),Z2562⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,(R u21 Z1140 21),Z2058,(R Z2880 u64 64)⟩,⟨⟨Z542,Z4025,Z542,Z542⟩,(R (R u27 Z1362 27) u28 28),(R u124 Z2255 124),(R Z3179 u64 64)⟩,⟨Z721,Z1726,Z2378,Z3351⟩⟩,⟨⟨⟨Z174,Z3658,Z174,Z174⟩,Z995,(R u37 Z1959 37),Z2659⟩,⟨⟨Z463,Z3835,Z463,Z463⟩,Z1195,(R u121 Z2106 121),(R u57 Z2914 57)⟩,⟨⟨(R Z586 u28 28),(R (R Z4078 u32 32) u96 96),(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1475 85),(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨Z772,Z1757,Z2401,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,Z808,Z1818,Z2437⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,(R Z1041 u116 116),Z2011,Z2795⟩,⟨⟨Z496,Z3895,Z496,Z496⟩,(R u57 (R u27 Z1251 27) 57),(R Z2167 u122 122),(R u57 Z2953 57)⟩,⟨⟨Z617,Z4147,Z617,Z617⟩,Z1532,Z2339,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z904 u17 17),(R Z1865 u116 116),Z2477⟩,⟨⟨(R Z349 u69 69),Z3764,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1104 85),Z2044,(R u115 Z2839 115)⟩,⟨⟨Z517,(R (R Z3966 u32 32) u96 96),Z517,Z517⟩,Z1319,Z2211,(R u57 Z3112 57)⟩,⟨Z677,(R u27 Z1572 27),Z2365,Z3321⟩⟩,⟨⟨⟨Z151,Z3612,Z151,Z151⟩,(R u27 Z941 27),(R u37 Z1911 37),Z2586⟩,⟨⟨Z429,Z3820,Z429,Z429⟩,(R u85 Z1158 85),Z2062,(R Z2884 u64 64)⟩,⟨⟨Z551,Z4033,Z551,Z551⟩,(R (R u27 Z1366 27) u28 28),(R u124 Z2259 124),Z3183⟩,⟨Z734,Z1732,Z2383,Z3388⟩⟩,⟨⟨⟨Z178,Z3665,Z178,Z178⟩,(R Z1011 u28 28),(R u37 Z1970 37),(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,Z1214,Z2124,(R u57 Z2919 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4110,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1484 85),Z2299,Z3231⟩,⟨Z776,(R Z1761 u97 97),Z2412,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3514,(R u65 Z63 65),(R u65 Z63 65)⟩,Z816,Z1831,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,(R u85 Z1060 85),Z2020,Z2799⟩,⟨⟨Z500,(R (R Z3903 u32 32) u96 96),Z500,Z500⟩,(R (R Z1282 u81 81) u91 91),Z2187,(R u57 Z3011 57)⟩,⟨(R Z642 u5 5),Z1544,Z2343,Z3292⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,(R Z1870 u116 116),Z2485⟩,⟨⟨Z379,Z3774,Z379,Z379⟩,(R u85 Z1109 85),Z2049,(R u115 Z2851 115)⟩,⟨⟨Z521,Z3972,Z521,Z521⟩,Z1328,(R Z2220 u123 123),(R u121 Z3137 121)⟩,⟨Z687,Z1599,Z2369,Z3327⟩⟩,⟨⟨⟨Z157,Z3635,Z157,Z157⟩,(R u115 Z969 115),(R u101 Z1935 101),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z443 65),Z3826,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1168 85),(R u57 Z2070 57),Z2893⟩,⟨⟨(R Z562 u91 91),Z4049,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u124 Z1436 124),(R u124 Z2263 124),Z3188⟩,⟨Z749,Z1749,Z2388,Z3410⟩⟩,⟨⟨⟨Z183,Z3680,Z183,Z183⟩,Z1016,Z1983,Z2766⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,Z1221,(R Z2140 u44 44),(R u57 Z2924 57)⟩,⟨⟨Z598,Z4116,Z598,Z598⟩,(R u85 Z1493 85),(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨Z782,Z1774,Z2417,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,Z792,(R u115 Z1799 115),Z2426⟩,⟨⟨Z188,Z3712,Z188,Z188⟩,Z1023,(R u101 Z1995 101),(R Z2776 u53 53)⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,(R Z1233 u96 96),Z2148,(R u57 Z2929 57)⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,Z1510,(R u101 Z2322 101),Z3241⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,Z894,(R Z1844 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z333,Z3756,Z333,Z333⟩,(R u21 Z1077 21),Z2028,Z2814⟩,⟨⟨Z505,Z3940,Z505,Z505⟩,(R Z1310 u28 28),(R Z2194 u44 44),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨Z648,(R Z1550 u96 96),Z2351,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,(R u101 Z1895 101),Z2551⟩,⟨⟨Z400,Z3782,Z400,Z400⟩,(R u21 Z1130 21),Z2055,Z2865⟩,⟨⟨(R u27 Z532 27),Z4022,(R u27 Z532 27),(R u27 Z532 27)⟩,(R Z1340 u122 122),(R u124 Z2252 124),(R Z3155 u117 117)⟩,⟨Z718,Z1712,Z2374,Z3337⟩⟩,⟨⟨⟨Z163,Z3653,Z163,Z163⟩,Z990,(R u101 Z1941 101),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123)⟩,⟨⟨Z459,Z3831,Z459,Z459⟩,Z1188,(R u121 Z2096 121),(R Z2908 u116 116)⟩,⟨⟨Z567,(R (R Z4071 u32 32) u96 96),Z567,Z567⟩,(R u21 Z1452 21),(R u124 Z2269 124),(R Z3205 u122 122)⟩,⟨Z764,Z1754,Z2395,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,(R u115 Z1810 115),Z2432⟩,⟨⟨Z193,Z3718,Z193,Z193⟩,(R Z1038 u116 116),(R u101 Z1999 101),Z2792⟩,⟨⟨Z491,Z3884,Z491,Z491⟩,(R u57 Z1242 57),Z2161,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z614,Z4140,Z614,Z614⟩,Z1520,Z2332,Z3257⟩⟩,⟨⟨⟨Z88,Z3546,Z88,Z88⟩,Z899,Z1853,Z2472⟩,⟨⟨Z343,Z3761,Z343,Z343⟩,(R u21 Z1083 21),Z2034,(R (R Z2832 u51 51) u53 53)⟩,⟨⟨Z513,Z3952,Z513,Z513⟩,Z1315,Z2201,Z3105⟩,⟨(R Z669 u69 69),Z1569,Z2359,Z3317⟩⟩,⟨⟨⟨Z141,Z3604,Z141,Z141⟩,(R Z933 u81 81),(R u37 Z1907 37),Z2563⟩,⟨⟨Z404,Z3813,Z404,Z404⟩,(R u21 Z1142 21),Z2059,(R Z2881 u64 64)⟩,⟨⟨Z543,Z4026,Z543,Z543⟩,(R (R u27 Z1363 27) u28 28),Z2256,(R Z3180 u64 64)⟩,⟨Z722,Z1727,Z2379,Z3353⟩⟩,⟨⟨⟨Z175,Z3660,Z175,Z175⟩,Z999,(R u37 Z1961 37),Z2660⟩,⟨⟨Z465,Z3840,Z465,Z465⟩,Z1201,(R u121 Z2109 121),(R u57 Z2915 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4103,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1478 85),(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨Z773,Z1758,Z2402,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3509,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,Z1821,Z2439⟩,⟨⟨Z287,Z3724,Z287,Z287⟩,(R u21 Z1044 21),Z2016,Z2796⟩,⟨⟨Z497,Z3896,Z497,Z497⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R u57 Z2954 57)⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,Z1533,Z2340,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z906 u17 17),(R Z1867 u116 116),Z2479⟩,⟨⟨(R Z352 u69 69),Z3767,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1106 85),Z2046,Z2842⟩,⟨⟨(R u27 Z518 27),Z3969,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1322,Z2214,(R u57 Z3117 57)⟩,⟨Z681,Z1573,Z2366,Z3322⟩⟩,⟨⟨⟨Z154,Z3613,Z154,Z154⟩,(R u27 Z944 27),(R u101 Z1932 101),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1159 85),Z2063,(R Z2885 u64 64)⟩,⟨⟨Z556,(R (R Z4035 u32 32) u96 96),Z556,Z556⟩,(R u27 Z1367 27),Z2260,(R Z3184 u64 64)⟩,⟨Z740,(R Z1734 u33 33),Z2385,Z3399⟩⟩,⟨⟨⟨Z180,Z3666,Z180,Z180⟩,(R Z1013 u28 28),(R u37 Z1971 37),Z2753⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,Z1215,Z2135,(R u57 Z2921 57)⟩,⟨⟨Z594,Z4113,Z594,Z594⟩,(R u85 Z1487 85),(R u101 Z2304 101),(R Z3232 u64 64)⟩,⟨Z777,(R Z1763 u97 97),Z2413,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3515,(R u65 Z64 65),(R u65 Z64 65)⟩,Z818,(R Z1839 u44 44),(R Z2457 u44 44)⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),Z2022,(R Z2802 u117 117)⟩,⟨⟨Z501,Z3906,Z501,Z501⟩,Z1288,Z2188,(R u57 (R u27 Z3012 27) 57)⟩,⟨(R Z643 u5 5),Z1545,Z2344,Z3293⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,(R u37 Z1873 37),Z2486⟩,⟨⟨Z381,Z3775,Z381,Z381⟩,(R u85 Z1111 85),Z2050,(R Z2856 u117 117)⟩,⟨⟨(R u27 Z522 27),Z3973,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1336 u122 122),(R Z2221 u123 123),(R u121 Z3138 121)⟩,⟨Z694,(R (R Z1600 u91 91) u96 96),Z2370,Z3328⟩⟩,⟨⟨⟨Z158,Z3642,Z158,Z158⟩,(R u115 Z972 115),(R u101 Z1936 101),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z446 65),Z3827,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1170 85),(R u57 Z2074 57),Z2899⟩,⟨⟨(R Z563 u91 91),(R (R Z4067 u32 32) u96 96),(R Z563 u91 91),(R Z563 u91 91)⟩,(R u124 Z1440 124),Z2264,Z3192⟩,⟨Z750,Z1750,Z2389,Z3412⟩⟩,⟨⟨⟨Z184,Z3694,Z184,Z184⟩,Z1017,(R u101 Z1985 101),Z2767⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,Z1224,(R Z2141 u44 44),(R u57 Z2925 57)⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1496,(R u101 Z2313 101),(R Z3236 u64 64)⟩,⟨Z784,(R (R Z1788 u33 33) u51 51),Z2420,Z3467⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
