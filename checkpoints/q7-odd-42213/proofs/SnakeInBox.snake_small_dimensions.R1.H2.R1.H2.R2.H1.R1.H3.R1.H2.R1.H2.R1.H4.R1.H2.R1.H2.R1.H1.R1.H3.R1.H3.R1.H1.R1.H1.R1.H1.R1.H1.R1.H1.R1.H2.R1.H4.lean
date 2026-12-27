import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1877090 : Store4 := (node (node (node (node (node (lf 57349) (lf 31339772813353) (lf 9298167940976408625308) (lf 3211543)) (node (lf 46731190509587) (lf 125908377247941) (lf 61029808365639) (lf 3162443)) (node (lf 18144022421519) (lf 5302181903) (lf 1153052362330144976) (lf 125354929586206)) (node (lf 3288702989) (lf 119311441764553) (lf 9445872513900345000124) (lf 3288702989))) (node (node (lf 4764917767) (lf 68723570860061) (lf 69825364353055) (lf 3195173)) (node (lf 30238650327047) (lf 127007486189767) (lf 57731273498665) (lf 3342687)) (node (lf 999903581552427150) (lf 12396576851988690042896) (lf 16980582645) (lf 100066832859176)) (node (lf 4228243471) (lf 16711950553) (lf 9445881521099197104318) (lf 4228243471))) (node (node (lf 25840603766799) (lf 69823216705567) (lf 9371954918371161129118) (lf 3326251)) (node (lf 14496743560) (lf 8560262142083443753096) (lf 15638241481) (lf 3162491)) (node (lf 10773348923201055662084) (lf 5839151123) (lf 17114783927) (lf 109963377180726)) (node (lf 3959840787) (lf 68725987057755) (lf 17249050849) (lf 3959840787))) (node (node (lf 2951623176328392572936) (lf 17181425852) (lf 1876069) (lf 3244351)) (node (lf 51131384569883) (lf 7315628109) (lf 15906676941) (lf 109961632350236)) (node (lf 26940786663433) (lf 9003002017000365523092) (lf 8255135803) (lf 138552693194836)) (node (lf 134153036538004) (lf 121510733455517) (lf 3350935) (lf 134153036538004)))) (node (node (node (lf 1409359877) (lf 4228358203) (lf 53332690001999) (lf 3326231)) (node (lf 46732801187861) (lf 125358554316997) (lf 495453140528414758) (lf 3293515)) (node (lf 17044242358287) (lf 14966989007) (lf 1007667) (lf 1376296)) (node (lf 7315234853) (lf 136904298930391) (lf 69827243663455) (lf 7315234853))) (node (node (lf 40134925950983) (lf 68723570745373) (lf 123710025162959) (lf 3326245)) (node (lf 10256632915856606773254) (lf 126457663258823) (lf 66527500738633) (lf 3309923)) (node (lf 53328528777233) (lf 123709085573265) (lf 16980549861) (lf 126455112319016)) (node (lf 1450033) (lf 6376104027) (lf 17249067261) (lf 1450033))) (node (node (lf 113260302041231) (lf 69823216607263) (lf 436900847076114464) (lf 3326257)) (node (lf 32437673631771) (lf 181425459019852) (lf 128108474212521) (lf 3309947)) (node (lf 56628003282983) (lf 119861130461395) (lf 2039929) (lf 136351656640566)) (node (lf 33538661834773) (lf 53332555767885) (lf 2105593) (lf 33538661834773))) (node (node (lf 936845489248256140) (lf 1613893) (lf 59930430971973) (lf 3350935)) (node (lf 51129237020685) (lf 15906513101) (lf 1957999) (lf 125354795368476)) (node (lf 3837174991453258285064) (lf 51682885648454) (lf 17114816731) (lf 125359358771296)) (node (lf 30239992635415) (lf 123709890928797) (lf 3178765) (lf 30239992635415)))) (node (node (node (lf 2483200005) (lf 4228341787) (lf 53332689936415) (lf 3277083)) (node (lf 12147990677) (lf 56630687899719) (lf 135255904026855) (lf 3342673)) (node (lf 52231030431767) (lf 16040845519) (lf 67076786634802) (lf 1736788)) (node (lf 3984766962290204639244) (lf 123709622493385) (lf 69827176546366) (lf 3984766962290204639244))) (node (node (lf 11342585993) (lf 11658900734476825231388) (lf 140202833862815) (lf 3260711)) (node (lf 14429905047) (lf 468418346611163204) (lf 15638257893) (lf 3309933)) (node (lf 1297089471455658000) (lf 15101206729) (lf 16443547829) (lf 109963242962996)) (node (lf 11879653521) (lf 8255168603) (lf 141304358969569) (lf 11879653521))) (node (node (lf 9346855575561) (lf 11732696719070832476190) (lf 9445746397716005191888) (lf 3326259)) (node (lf 10404369013426501156891) (lf 14631420108) (lf 136904835670185) (lf 1179664)) (node (lf 56628540203047) (lf 50583239802948) (lf 1153058410315186392) (lf 125357748158536)) (node (lf 270246767524986900) (lf 68725987057693) (lf 3187075) (lf 270246767524986900))) (node (node (lf 1812111379) (lf 46734143692805) (lf 468429893160960036) (lf 3293509)) (node (lf 103914386186389) (lf 15906611405) (lf 1648386740299874350) (lf 139648446742556)) (node (lf 15570698409) (lf 135804653068487) (lf 68726792364093) (lf 139653010145376)) (node (lf 252231819058266134) (lf 121510330736797) (lf 3211535) (lf 252231819058266134)))) (node (node (node (lf 4764803079) (lf 4501284810151336230938) (lf 69825364451359) (lf 3244321)) (node (lf 1237015) (lf 56630687883271) (lf 135255904018630) (lf 3342685)) (node (lf 122608365592731) (lf 53331750412305) (lf 2056439) (lf 1884262)) (node (lf 7449485359) (lf 14564368585) (lf 141304358756543) (lf 7449485359))) (node (node (lf 9887797121271134789636) (lf 139100905971869) (lf 140202699579599) (lf 3195179)) (node (lf 10067542152) (lf 114912455614661) (lf 15638257865) (lf 3285391)) (node (lf 55528894308389) (lf 5839167571) (lf 16712130775) (lf 126455917625396)) (node (lf 3959857203) (lf 14832853147) (lf 17249067233) (lf 3959857203))) (node (node (lf 18143082815497) (lf 17114325151) (lf 1153045214564909264) (lf 3277117)) (node (lf 14631010459) (lf 7315529805) (lf 1639378441399468108) (lf 86871887822876)) (node (lf 10847144912193109417990) (lf 9003002018649834406084) (lf 8389615707) (lf 139651399532616)) (node (lf 16376103093) (lf 105181121531399715726917660) (lf 3260675) (lf 16376103093))) (node (node (lf 3422740499) (lf 11953940561512800755716) (lf 129757943210180) (lf 3227975)) (node (lf 1302559) (lf 6376005711) (lf 16040960233) (lf 109961766567966)) (node (lf 483375) (lf 9076770979996205891734) (lf 563017030879117372) (lf 136354877866086)) (node (lf 16510337207) (lf 8265136760400524181660) (lf 3227925) (lf 16510337207))))) (node (node (node (node (lf 155653) (lf 66524279136309) (lf 1826911) (lf 3227927)) (node (lf 46732801122323) (lf 116561924391109) (lf 56631493189671) (lf 3195211)) (node (lf 34636831121431) (lf 7449862223) (lf 1153051262549885104) (lf 126454441230366)) (node (lf 7315267629) (lf 136903762043093) (lf 9445872513899808129212) (lf 7315267629))) (node (node (lf 4765048839) (lf 33538661785629) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 47830836371463) (lf 127008023060679) (lf 66527500755017) (lf 3162467)) (node (lf 18144022470673) (lf 12396644407632502292496) (lf 16712114405) (lf 109962437656616)) (node (lf 7449600047) (lf 16711885001) (lf 9445881518900173848766) (lf 7449600047))) (node (node (lf 9961593105863934074886) (lf 34638307647519) (lf 1843297) (lf 3178801)) (node (lf 14496727176) (lf 647245) (lf 15638241449) (lf 3187075)) (node (lf 10773348927599370608644) (lf 14430150867) (lf 16577781975) (lf 123157516910646)) (node (lf 11289668611578937106450) (lf 53332555816989) (lf 2105597) (lf 11289668611578937106450))) (node (node (lf 2951695233922430500872) (lf 140750240579760) (lf 59930162520133) (lf 3277119)) (node (lf 33537319477269) (lf 6241755149) (lf 16980484301) (lf 116558702215196)) (node (lf 26940786647049) (lf 9003002018649834291348) (lf 13946306041455445753914) (lf 139652204838996)) (node (lf 1499191) (lf 139103053766813) (lf 3178761) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 4094124083) (lf 69825498701911) (lf 3162395)) (node (lf 46732801122309) (lf 1630279) (lf 468430992672604198) (lf 3342667)) (node (lf 34636696870935) (lf 14966972615) (lf 811091) (lf 1474612)) (node (lf 4094009357) (lf 15101272279) (lf 69827243532351) (lf 4094009357))) (node (node (lf 40134926016521) (lf 11658617006051033448476) (lf 140202833862871) (lf 3162407)) (node (lf 10256777031044682629126) (lf 1646665) (lf 66527500738601) (lf 3342691)) (node (lf 1297054836638056464) (lf 123709085556937) (lf 16980549845) (lf 138549740404776)) (node (lf 26941189333009) (lf 8255152219) (lf 141304359002337) (lf 26941189333009))) (node (node (lf 13825605775) (lf 11732412989545260630046) (lf 53332622934048) (lf 3162419)) (node (lf 50029859676187) (lf 1695949) (lf 16712016073) (lf 3342715)) (node (lf 30239321546759) (lf 1744981) (lf 1153058410315284712) (lf 138550679928886)) (node (lf 29140480991253) (lf 68725987057749) (lf 17249018081) (lf 29140480991253))) (node (node (lf 936845489248256136) (lf 46734412161093) (lf 59930162274341) (lf 3178821)) (node (lf 51131384569877) (lf 14832738501) (lf 69826438291535) (lf 126454307012636)) (node (lf 3837174995301750325256) (lf 51682885648406) (lf 2072701) (lf 126458870415456)) (node (lf 34638307581975) (lf 139103322218701) (lf 3244301) (lf 34638307581975)))) (node (node (node (lf 4630683653) (lf 8254906427) (lf 69825498701855) (lf 3326235)) (node (lf 14295474325) (lf 47833655336967) (lf 130857454854342) (lf 3178845)) (node (lf 52231030431759) (lf 16040714383) (lf 2023669) (lf 1753174)) (node (lf 3288719399) (lf 136904298930389) (lf 69827176415294) (lf 3288719399))) (node (node (lf 13490069641) (lf 12685058205) (lf 140202699612375) (lf 3309863)) (node (lf 118209782210711) (lf 468414498119122952) (lf 128108608659657) (lf 3342701)) (node (lf 29140078370853) (lf 123709085524113) (lf 16443416757) (lf 116560312827956)) (node (lf 1450153) (lf 8255135771) (lf 17249067257) (lf 1450153))) (node (node (lf 26939175854089) (lf 11732696719070564040734) (lf 1013431976714764496) (lf 3178813)) (node (lf 10404369013426366930962) (lf 1679437) (lf 1941613) (lf 98965710602256)) (node (lf 56628540137479) (lf 50583239802900) (lf 1153058410180968664) (lf 126457259802696)) (node (lf 252230719546621972) (lf 68725718556749) (lf 3195139) (lf 252230719546621972))) (node (node (lf 3422724115) (lf 55531042086981) (lf 486445941139210276) (lf 3342661)) (node (lf 121506572230805) (lf 15906480269) (lf 17114718439) (lf 1294366)) (node (lf 15570641032) (lf 9076798002144061571270) (lf 68727664902236) (lf 126459138850916)) (node (lf 279253966913847318) (lf 139103053717661) (lf 3244303) (lf 279253966913847318)))) (node (node (node (lf 2617368583) (lf 1548349) (lf 69825364418639) (lf 3293473)) (node (lf 30238650327059) (lf 12027664488512367419398) (lf 1908841) (lf 3211615)) (node (lf 855771350710796430) (lf 53331750395921) (lf 2023635) (lf 2031736)) (node (lf 4228243495) (lf 16711885013) (lf 9445881521099734106334) (lf 4228243495))) (node (node (lf 112710479126669) (lf 1564735) (lf 122609976598687) (lf 3244331)) (node (lf 118757323341960) (lf 128106595147913) (lf 15638257833) (lf 3309935)) (node (lf 55528088969221) (lf 6107603027) (lf 16712130743) (lf 136351522422836)) (node (lf 3557187603) (lf 16846151899) (lf 17249050873) (lf 3557187603))) (node (node (lf 26940249612297) (lf 140200551833759) (lf 1153045214430691536) (lf 3309885)) (node (lf 1286173) (lf 6241755205) (lf 1639370194458083372) (lf 1277980)) (node (lf 1384489) (lf 8117540287063797563540) (lf 8389615675) (lf 117661971955796)) (node (lf 134153036538004) (lf 123709890978005) (lf 3293443) (lf 134153036538004))) (node (node (lf 3025491222364862709779) (lf 117111747322053) (lf 134155989721284) (lf 3260743)) (node (lf 18144022454295) (lf 7449747535) (lf 16040960209) (lf 116558836432926)) (node (lf 163831125229612) (lf 9076798002144061472918) (lf 68726725247036) (lf 138553901154406)) (node (lf 135252682399894) (lf 9298167940976811344028) (lf 3277077) (lf 135252682399894))))) (node (node (node (node (lf 155655) (lf 66524279136297) (lf 53332690034775) (lf 3277079)) (node (lf 29139004465157) (lf 125358017413317) (lf 61029808136231) (lf 3244363)) (node (lf 52229017165847) (lf 6375989263) (lf 1007715) (lf 138549069316126)) (node (lf 4094009381) (lf 14564384981) (lf 9445872510601273245884) (lf 4094009381))) (node (node (lf 1122313) (lf 68723570810925) (lf 123710025195735) (lf 3260709)) (node (lf 47832447049751) (lf 127008023109831) (lf 66527500754985) (lf 3195235)) (node (lf 53328528793629) (lf 123709085573321) (lf 16712114389) (lf 123156577386536)) (node (lf 7449468943) (lf 9150593986187843240136) (lf 9408965512754617893054) (lf 7449468943))) (node (node (lf 9961593105864873598982) (lf 69823216672815) (lf 53332690051153) (lf 3244337)) (node (lf 1269787) (lf 745549) (lf 136904835899593) (lf 3219847)) (node (lf 30239724216359) (lf 14698586323) (lf 16577781943) (lf 125356540198966)) (node (lf 1482805) (lf 68725718605909) (lf 17249050849) (lf 1482805))) (node (node (lf 2951695242168969052172) (lf 17181425840) (lf 59930162520101) (lf 3309887)) (node (lf 51129505521685) (lf 14027432133) (lf 139104127590605) (lf 117658213859356)) (node (lf 3837174995301750325284) (lf 1761367) (lf 17114833147) (lf 138552827412566)) (node (lf 34638307680295) (lf 123709890928845) (lf 3211529) (lf 34638307680295)))) (node (node (node (lf 1409392645) (lf 4094124059) (lf 53332690001951) (lf 3195163)) (node (lf 10182836931262867980292) (lf 47834058006599) (lf 495453140528185382) (lf 3178833)) (node (lf 34636696838159) (lf 16040714439) (lf 811059) (lf 1490998)) (node (lf 7315365933) (lf 14564384969) (lf 69826438225983) (lf 7315365933))) (node (node (lf 9740061023700435124228) (lf 11658900734477227950108) (lf 123710025162911) (lf 3211559)) (node (lf 12282224791) (lf 44535120453701) (lf 57731139051561) (lf 3178861)) (node (lf 1297089471455674396) (lf 15101206733) (lf 16980549813) (lf 139649252048936)) (node (lf 26941055115281) (lf 6241869851) (lf 17249067261) (lf 26941055115281))) (node (node (lf 13825720463) (lf 11732696719070832541742) (lf 53332622835744) (lf 3277107)) (node (lf 50031738740763) (lf 1794253) (lf 16712016041) (lf 85771570872336)) (node (lf 56628540153895) (lf 51132995624981) (lf 1153058410315284696) (lf 139650191573046)) (node (lf 33538661720085) (lf 53332555767837) (lf 2105569) (lf 33538661720085))) (node (node (lf 936845489248239752) (lf 55530505183301) (lf 486445941139456068) (lf 3227973)) (node (lf 2213753419977885646860) (lf 15906480325) (lf 69826438291503) (lf 136349911810076)) (node (lf 3837174995301750308872) (lf 47834259308566) (lf 68727732019293) (lf 136354475212896)) (node (lf 279253966913945638) (lf 139103322218653) (lf 3260685) (lf 279253966913945638)))) (node (node (node (lf 4630814725) (lf 3959840795) (lf 69825364451415) (lf 3178785)) (node (lf 14295670933) (lf 56629748359175) (lf 135255501365446) (lf 3244381)) (node (lf 2287540397372235497486) (lf 1712209) (lf 2056437) (lf 1835104)) (node (lf 4228259887) (lf 15101272277) (lf 69826371108926) (lf 4228259887))) (node (node (lf 13490266249) (lf 16980091061) (lf 122610245099679) (lf 3326247)) (node (lf 117659959279767) (lf 468418346611163144) (lf 128108608659625) (lf 3211631)) (node (lf 55528357437477) (lf 15101206673) (lf 17114800375) (lf 123157382692916)) (node (lf 1450129) (lf 4501428942933745877018) (lf 17249067233) (lf 1450129))) (node (node (lf 44531361898505) (lf 12819292319) (lf 1153045214564942040) (lf 3195197)) (node (lf 10404369013426501148690) (lf 5436448837) (lf 68726792429645) (lf 138548129792016)) (node (lf 10846928735012546469894) (lf 46734747664404) (lf 2056315) (lf 136352864600136)) (node (lf 270246767524872212) (lf 51132995575837) (lf 3227907) (lf 270246767524872212))) (node (node (lf 5570207763) (lf 55531042021381) (lf 1099008067021611204) (lf 3162439)) (node (lf 846763051944411276) (lf 1695823) (lf 16040911055) (lf 98966650126366)) (node (lf 385069) (lf 8191327264458147414166) (lf 68727664902204) (lf 138553766936676)) (node (lf 279253416822489110) (lf 139103053652125) (lf 3326223) (lf 279253416822489110)))) (node (node (node (lf 4764852231) (lf 33539064504349) (lf 52232641437727) (lf 3326241)) (node (lf 47830836371475) (lf 12027736546106405347334) (lf 66527500755045) (lf 3277151)) (node (lf 999886538786652302) (lf 53331750363153) (lf 2056403) (lf 2064508)) (node (lf 3154436111) (lf 136904298930377) (lf 9445881521099734106302) (lf 3154436111))) (node (node (lf 13691388045) (lf 34638576148511) (lf 140202699579551) (lf 3260715)) (node (lf 14496743572) (lf 8560262142083443769540) (lf 136904835915977) (lf 3342703)) (node (lf 55528894341157) (lf 5704933395) (lf 17114783975) (lf 138550545711156)) (node (lf 3959873587) (lf 1810525) (lf 141304224751841) (lf 3959873587))) (node (node (lf 44533509529617) (lf 139650796011678) (lf 6913040483) (lf 3326269)) (node (lf 33537051025429) (lf 7315497029) (lf 1639378441399271468) (lf 98966515908636)) (node (lf 26940786663461) (lf 9003002018649834406036) (lf 8523833435) (lf 126458065109076)) (node (lf 16376045716) (lf 139103322218715) (lf 3318163) (lf 16376045716))) (node (node (lf 1220629) (lf 125907840344261) (lf 134156258156740) (lf 3293511)) (node (lf 34636831121435) (lf 6375989319) (lf 16040960177) (lf 117658348077086)) (node (lf 3288703013) (lf 9076798001593970114710) (lf 9445872513900345131228) (lf 139653412798566)) (node (lf 16510279830) (lf 9298167940976811278492) (lf 3293461) (lf 16510279830))))) (node (node (node (node (lf 141838207991812) (lf 66524279119913) (lf 69825498701915) (lf 3293463)) (node (lf 46731190509573) (lf 125358554284229) (lf 495453140528414790) (lf 3260747)) (node (lf 52231030448159) (lf 14027448519) (lf 1007699) (lf 139648580960286)) (node (lf 3020201997) (lf 123709622509769) (lf 2089087) (lf 3020201997))) (node (node (lf 22541129293831) (lf 68723570810909) (lf 140202833862875) (lf 3309861)) (node (lf 47832446984199) (lf 117661570236615) (lf 57731273269289) (lf 3228003)) (node (lf 53328528793617) (lf 15101206735) (lf 16712114357) (lf 125355600674856)) (node (lf 4058562945784431820814) (lf 1794139) (lf 141304359002361) (lf 4058562945784431820814))) (node (node (lf 113810124972175) (lf 69823216672799) (lf 53332622934096) (lf 3260721)) (node (lf 17044376608787) (lf 745551) (lf 136904835899561) (lf 3277179)) (node (lf 25841275035655) (lf 14698602707) (lf 16577650871) (lf 126456051843126)) (node (lf 33538661834789) (lf 51133398294557) (lf 17249018081) (lf 33538661834789))) (node (node (lf 2951695242168969035784) (lf 17181409456) (lf 55531981545509) (lf 3326271)) (node (lf 33537050976269) (lf 14832771277) (lf 138554371768524) (lf 123155772080156)) (node (lf 3837138962656239321096) (lf 52232641372183) (lf 16980599003) (lf 139652339056726)) (node (lf 34638307680279) (lf 139103322218709) (lf 3227913) (lf 34638307680279)))) (node (node (node (lf 4630618117) (lf 8254890043) (lf 69825498701903) (lf 3244315)) (node (lf 10182981046450943836164) (lf 56630151028807) (lf 1108016365787996358) (lf 3211601)) (node (lf 52228882882575) (lf 13893165199) (lf 679987) (lf 1638472)) (node (lf 7315234829) (lf 16711885015) (lf 69827176546398) (lf 7315234829))) (node (node (lf 9740205138888510980100) (lf 11658900734477227884572) (lf 140202833862863) (lf 3227943)) (node (lf 14429708439) (lf 40136939708425) (lf 66527500509225) (lf 3244397)) (node (lf 1297089471455674384) (lf 14027432081) (lf 16443547861) (lf 100067638165556)) (node (lf 1369121227842879504) (lf 6376087635) (lf 17249067257) (lf 1369121227842879504))) (node (node (lf 1187857) (lf 11732696719070832541726) (lf 53332488618016) (lf 3309875)) (node (lf 10404368998033204142098) (lf 1794255) (lf 15638012073) (lf 86871082516496)) (node (lf 56627600613383) (lf 51132995510293) (lf 1121531563521933528) (lf 123158724870216)) (node (lf 270246767524986916) (lf 68725987057741) (lf 3162371) (lf 270246767524986916))) (node (node (lf 1543675923) (lf 55531042054213) (lf 486445941139456036) (lf 3260741)) (node (lf 3394471143134332141580) (lf 13758931085) (lf 1648378493358686254) (lf 138548935098396)) (node (lf 11812544648) (lf 51682885550102) (lf 68727731888189) (lf 138553498501216)) (node (lf 279253966913945622) (lf 139103053717709) (lf 3326221) (lf 279253966913945622)))) (node (node (node (lf 1543577607) (lf 8254873627) (lf 52232909938719) (lf 3211553)) (node (lf 116560313417877) (lf 56630687948871) (lf 1108016365787996358) (lf 3277149)) (node (lf 3468267126628559306766) (lf 53331750412361) (lf 2007251) (lf 1867876)) (node (lf 3288719375) (lf 136903762026697) (lf 572024230268092478) (lf 3288719375))) (node (node (lf 109962438246537) (lf 16980091037) (lf 140202699612319) (lf 3162411)) (node (lf 14563844233) (lf 468418346611146760) (lf 16712016103) (lf 3244399)) (node (lf 29139809902597) (lf 1728595) (lf 16712130791) (lf 125356405981236)) (node (lf 3691421747) (lf 14967087323) (lf 2105599) (lf 3691421747))) (node (node (lf 44533509398543) (lf 17114325175) (lf 1153045214564942032) (lf 3244349)) (node (lf 120407194837147) (lf 6241787981) (lf 68726792429613) (lf 139647641436176)) (node (lf 10847144907794660253702) (lf 50583239688212) (lf 8523849851) (lf 138551887888456)) (node (lf 12617949332) (lf 68725718556701) (lf 3252619) (lf 12617949332))) (node (node (lf 1812127763) (lf 11953868503918762827780) (lf 134156258181349) (lf 3211591)) (node (lf 990895282651824268) (lf 5436465223) (lf 17114718415) (lf 100066161770526)) (node (lf 483373) (lf 9076798002144061571222) (lf 68727664771132) (lf 139653278580836)) (node (lf 12752183446) (lf 9298167940976811344076) (lf 3178773) (lf 12752183446)))) (node (node (node (lf 2617434119) (lf 68723570860085) (lf 69825364418591) (lf 3178789)) (node (lf 47832446984211) (lf 12027736550504854511622) (lf 57731273498697) (lf 3318163)) (node (lf 999903581552459926) (lf 12396644407632502292552) (lf 137455464251602) (lf 2080894)) (node (lf 7449468967) (lf 15101272265) (lf 9445881521099733975230) (lf 7449468967))) (node (node (lf 13691486349) (lf 69823216705591) (lf 140202699514015) (lf 3309867)) (node (lf 118757323341960) (lf 8560262142083443769480) (lf 16712016101) (lf 3252619)) (node (lf 55528894275589) (lf 6107619411) (lf 17114783959) (lf 139650057355316)) (node (lf 3691405331) (lf 53332555817045) (lf 17249050873) (lf 3691405331))) (node (node (lf 1771031555610981269512) (lf 12752224432) (lf 194620404039779) (lf 3211583)) (node (lf 51129237069845) (lf 5167947789) (lf 16980484325) (lf 100066027552796)) (node (lf 22542605918217) (lf 9002984002601856041108) (lf 8523833403) (lf 136353669906516)) (node (lf 134153036538004) (lf 139103053766869) (lf 3326211) (lf 134153036538004))) (node (node (lf 29139004465171) (lf 125908377215173) (lf 1892455) (lf 3342663)) (node (lf 52229017165851) (lf 7449731143) (lf 15906709681) (lf 123155906297886)) (node (lf 4094042157) (lf 123709622509781) (lf 9445872513900345131196) (lf 139654889193596)) (node (lf 135252682399894) (lf 9298154428528259072156) (lf 3326229) (lf 135252682399894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda23c0c29106d1 0x164a3c1c2970812 0x1e1e12387858aae 0xd423c4c33906d5) (w 0x164a3c5c5730a0e 0x16e422d478d8a0e 0x161428a85828f1f 0x160e11981da8a2b)) (q (w 0x1e1a2c2c29106dd 0x5140f647918826 0x18ec0a0817b048a 0x17542e885d70c3e) (w 0xa123c9c0070b9e 0x159c2be835909be 0x7ba2b3c3450a56 0x1e5e2c987958a12))) (q (q (w 0xd6a3ccc50f06d5 0x7ba1adc3630a2e 0x1e6e0528363836e 0x1e7629585650af9) (w 0xdda3cfc33906a5 0x1e8e05787a18a7e 0xdea3d2c5570aed 0x76a1bac3750a36)) (q (w 0x1ae4318437b8a26 0x1cf426f87368c63 0x1ea622e84868f4f 0x1eae1d183a10e9d) (w 0x1eac3b6839f0ea9 0x15942d685808eab 0x14d42bf877e8edb 0xda23d5c54d0a32)))) (q (q (q (w 0x144c2a847ad8672 0x1b1434145518aa6 0x8d4296876c8aa7 0x134626885508f5f) (w 0x7ea3d8c50b08e1 0x74a3d9c54104b6 0xa8c24a47b58406 0xecc10b80d48f6f)) (q (w 0x1ee6151837881ab 0xdda3ddc5210a99 0x9ec1ac47bd885a 0x1d641cf87708f7f) (w 0x1f0e2b2857e8f83 0x1542306c6c50c19 0x25437147c58996 0xe8c39d47c78dba))) (q (q (w 0x6740f647c98e62 0x9ec1ad47cb8342 0x1f3e0d982668f9b 0x1b9a3e8c33108b5) (w 0x1ed23e9c6e1073e 0x137c28a47b5836e 0x17762ee86068fab 0xb2431f869f0d11)) (q (w 0x14e42a6460782f6 0x1f6629d854c8faf 0x16023edc23b03f5 0x1f7e29687dd846a) (w 0x19023f0c25904c9 0xd72320c17b0bc2 0x96409047e38686 0x1f9e28684708fcb))))) (q (q (q (q (w 0x180a21ec43d0f45 0x24c39946038d7e 0x1822399c7c70122 0x138c28a46098bc2) (w 0x8e40ed47a387ea 0x1fa626985148f8f 0x5ca3f5c55d0b25 0x15040fe47ed899e)) (q (w 0x18fe31f817a8fdf 0xb423f8c5350a99 0x116c18583b705d6 0x6cc13247f388b2) (w 0x1f9621887e48feb 0x30a3fbc78d06d5 0x2bc37947f98122 0x7f23fec7130ff7))) (q (q (w 0x1f1a3ffc70d0a8e 0x8dc13347c78a5a 0x1f361f887cc9003 0x302401c0330175) (w 0x14942a748058066 0x202613f847a900f 0x154e16485530d69 0x15942cd480b89de)) (q (w 0x203e35f85d4901b 0x1a12408c0070c76 0x203e1648007101e 0x1a12409c1b7039d) (w 0x141423748158d7e 0x20662058368902f 0x11c240dc1b703d9 0x17842ef481d8272)))) (q (q (q (w 0xd44285846c8bbf 0x8ec2aa85928bc3 0x208609c8164903f 0xd4a411c5570ae5) (w 0x11c2412c3cd0112 0x1402413c139095a 0x9bc1a8482989ce 0x175c2ea80069057)) (q (w 0x74c28783528bab 0x1cc413787368baf 0x1d141378740905b 0x20c616e8572905f) (w 0x5ea408c81102f5 0x14340f6463b8c76 0xd4c28385729067 0x20de282846c906b))) (q (q (w 0x15da342c6850591 0x20ee1a888398a0e 0x1a41ec5090b25 0xd4a2e7c5d10b9e) (w 0xf3422545d1879a 0x210604c836e907f 0x7c2421c5650b39 0x14242bb4845836e)) (q (w 0x182a424c1d1108f 0x16fc2a5460b8d86 0x21361e6879e9097 0x2132427c5c90aa1) (w 0x26405c484d8112 0x201e1cd880690a3 0x1542429c3a30aa1 0x4942254855871e)))))) (q (q (q (q (q (w 0x21661a1837690af 0x26442dc0250171 0x217e01a80c290bb 0xd6a430c3a10aa1) (w 0xc1c229486384d2 0x219e1a1835e90cb 0x11ba434c3d70aed 0x1e7a435c1d30a1a)) (q (w 0x142c243486d87ae 0xe243eb486f86da 0x21c61eb83528faf 0x21ce29283930a99) (w 0x21d629385cb0fad 0x167a43bc42906e5 0x155c43448798862 0x13ac276860690d3))) (q (q (w 0x21f6285848a90f7 0x209a430c5cb10c1 0x21fe22e882784de 0xfac440c32b08b5) (w 0x221626587409107 0x122a443c4bf0e89 0x21b4388488988ba 0xce441683549117)) (q (w 0x10b422c488d8556 0x1534293870a911f 0x1ffa448c3a10b96 0x10a422c47ff8162) (w 0xa441b64893864e 0x1c5a44bc339112b 0x117438b4899904e 0x153429188911132)))) (q (q (q (w 0x1c3a448c3a10b96 0x2540ee48998996 0x227605287889137 0x1d943bf841f0e09) (w 0x172c25b85508ecb 0xd5403e81da913f 0x228e43e836c9143 0x22962a0825703f1)) (q (w 0x11c242cc37f10b1 0x12943a948a784d2 0x173413348a9895e 0x22b626f857e9157) (w 0x1b62457c41f0f09 0xce43c2841f10e2 0x22ce1de87a49163 0x126245ac4f30b35))) (q (q (w 0xba422d48b78a86 0x177e2ef80069173 0x125245dc53d0921 0x22fe25888bd8a86) (w 0x982460c02b056d 0x1e943c2821b0476 0x231613783569187 0x7ea463c45d0911)) (q (w 0x10ac3d048c98a8a 0x233614888889197 0x1f62467c2910565 0x78c3ff47d98b96) (w 0x1f404a888a8fff 0x21a4388488b83ba 0x1c7436d888b0a66 0x1c7c10d82350466))))) (q (q (q (q (w 0x222e3ff8713114a 0x1c4411d80ad1161 0x2440fe81f90e3a 0x144c296853300fa) (w 0x1c7c44581d903ae 0x222e3ff8713114a 0x1c44458c8690e3d 0x25429a871d0db6)) (q (w 0x153410d82350466 0xe842e581d903ba 0x1c34102871b0a4e 0x224438488b9116) (w 0x234e12a81f691a3 0x227c38c88911131 0x2b405e48918742 0x1cec102872e9133))) (q (q (w 0x81c10087488e77 0x155c2c8473b8e76 0xe761ce87c48e93 0x154443988910e21) (w 0x1c341d085cb0a76 0x1c2c10382010e36 0x205433648739116 0x1eca336c2790592)) (q (w 0x2943a547b3815a 0x14642d148158e0a 0x9bc3ba45a18b42 0xc4c02545a38eae) (w 0xe762e3839c9117 0x20222c1c0910b05 0x127c46645c78a5e 0x2246294847c9013)))) (q (q (q (w 0x228244fc3d110ad 0x14b40f048a18a5a 0x176e2ed800683c3 0x1a2e9c5d3000d) (w 0x18dc0bd40078bb2 0x18de31c817a8bb3 0x70a0bdc63d02f5 0x193c0e146398c9a)) (q (w 0x192e32581c28c7b 0xb220e1c6510385 0x1a0c164464d8d02 0x194634382c88c9f) (w 0xb22340c6890591 0x1a9c22f42c98d16 0x1a1e355845e8d07 0x117a344c6a508bd))) (q (q (w 0x1a8c22f468b8d52 0x1a8e363856288bf 0x158a352c6cb0ac5 0x1b042b146a78d92) (w 0x18ae361862a8ac7 0x176233ac6c30ce9 0x1b0c32545d98d86 0x1936361864c8c97)) (q (w 0x158a22fc6c308bd 0x1b1431045638d86 0x195636286548c43 0x18da2e9c6c50ba5) (w 0x1b1432746378d8a 0x1a2636286888c9f 0x17e22f3c6bf0bcd 0x1afc31145f98d7e))))))) (q (q (q (q (q (q (w 0x18be35f862e8c47 0x1a0a33cc6bf0cf1 0x1ae431246838d7e 0x19be35c866e8c4b) (w 0x191a2f6c6b90bd9 0x1ae433d46478d72 0x1e35c80068cf7 0x19420bdc6b902f5)) (q (w 0x1a7c2fe46518d72 0x186e34f861a8bfb 0x19f2338c69f0ce1 0x1a7c2ed467d8d3e) (w 0x1a0634f86808bb7 0x17d2333c6690ccd 0x19a431445f58cd2 0x184e33486128c53))) (q (q (w 0x17fa31ac6690c69 0x19a432e45ff8cd2 0x17be33485ee8cbb 0x192230ec6690c39) (w 0x19a40e146498cd2 0x159e16685668387 0x11ca334c13910d5 0x1f9c0e7469f8272)) (q (w 0x12ac3a846a98272 0x2940f746ab895e 0x1afe2a284948d73 0x91c360c2030f35) (w 0x80c0db81d08d87 0xcc426782be8d8b 0x60c16e8606857f 0x1ce2363c46f08e2)))) (q (q (q (w 0x1752364c7310522 0xdac1b783410526 0x107420b86808d97 0x1ddc13787588fcf) (w 0x2336134836090d7 0x15ca46ac09906f1 0x203a46bc46f0a0a 0x75a46cc33d0676)) (q (w 0x204246dc35700fa 0x167a46ec149029e 0x8ec12f48df8aca 0x238e20387ea91c3) (w 0x231a03bc077019d 0x6fc0f748e5829a 0x23a612a81fa91cf 0xd42059c5470166))) (q (q (w 0x101c2254547877e 0x23b60ac816491d7 0x94a477c3bd0fd1 0x1bda127c24f02f2) (w 0x1c1a129c74d04b2 0x94e129825504ae 0x23aa478c4630a21 0xbc42c043c38786)) (q (w 0x23ce1f787be91d7 0x237a47ac14b03e1 0x96413148f78b5a 0x906120859291f3) (w 0x824128817b0cc5 0x23ee17782848cc7 0x23f6110855b0aed 0x23fe0ca81990b21))))) (q (q (q (q (w 0x24060ca81990b29 0x1372481c5ad0f85 0xb64482c64d0d5a 0x16dc47c49078306) (w 0x6bc2ec864291f3 0x242e00984729213 0x2436190864d0d19 0x243e2a182a306e5)) (q (w 0x19ca488c18309b9 0x9de00982770bbe 0x203212dc25b11bd 0x64c0f9491389e6) (w 0x6540f64915832a 0x24660bf857a922f 0x178626a82730bc1 0x231a48dc0210915))) (q (q (w 0x77a48ec1990326 0x117423741df846a 0x24861818486923f 0x248e11a82330ddd) (w 0x246a0efc52d03bd 0x8ec0f6491b803e 0x22f615188bc924b 0x84c12849278972)) (q (w 0x24ae22e846c9253 0x242a496c0d3022d 0xc5c342490b8276 0x14b411a81d8925f) (w 0xb6c17084729263 0x244432086b29267 0x170c2db877e926b 0x24e6170846c926f)))) (q (q (q (w 0x246a49dc4f30b41 0x134c2be493d88ba 0x250626b8472927f 0x250e26b817f0ae9) (w 0x25162b684650a21 0x11ca41bc8370ae9 0x117428849478ae2 0x24b60cb892c9293)) (q (w 0x252e0ca81970229 0x205e26b88171285 0x24624a1c01102d1 0x8d438e49198306) (w 0x14fc2798496929b 0x253e11d8592892f 0xff24a8c55f0b21 0x136a1fec35f05d6))) (q (q (w 0x6344a9c6810d62 0x255e35e84ee92ab 0xed224bc2a3092d 0xcec1a8495981ba) (w 0x125e25c849692b7 0x128447282ff0915 0x243a4aec14d08ba 0x163a487c3810686)) (q (w 0xa2c1ba495f89d2 0xd44234857292c3 0x103c203868092c7 0x151e19d854692cb) (w 0x1f0a46ac28b11a9 0xc6c22749678b4e 0x25a611986da8637 0x25ae46d821b1075)))))) (q (q (q (q (q (w 0x1b6a4b6c23303ad 0x23ac4b3496f8b06 0x259e2ab858e91d7 0x1e724b8c03b01ed) (w 0x24824b9c4e307de 0xa2c1b94921851e 0x9e433886b092eb 0xd4c0c6801309b6)) (q (w 0x1354139878a92ef 0xbec17b848692f3 0x25f6219837292f7 0x25fe29c838f0a99) (w 0xfea4c0c4bf0e4d 0x76a166c401059a 0x181405443fb812a 0xfc0344401800e))) (q (q (w 0x260e04c81f680d3 0x4724c2c32508b1 0x16f43dd49878096 0x16c62d887f08f77) (w 0x147a4c4c5c10af9 0x100c1b443498692 0xe8429d87ba9317 0x14a426f857c8f77)) (q (w 0x263e1378354931b 0xaca4c8c23b03ed 0x10a4154499384de 0x11e24cac37706f2) (w 0x148c2d8499789a6 0x16cc3f849998742 0x99c27f857e8fe3 0x16fc2a6499b8436)))) (q (q (q (w 0x267e2d68842933b 0x111a4cec5211339 0x2444b649a18806 0x1c8c25187289347) (w 0x226e299889a934b 0x9824d3c0af0179 0x155c4b149a98b6e 0x173c335827892c7)) (q (w 0x26b62db85a09357 0x982035c1b500d5 0x157c2c949af8b86 0x26ce43e87809363) (w 0x152a4dac21b0f49 0x96413049b78a6e 0x14dc25b854a9373 0x26f625f854a9377))) (q (q (w 0x16ec4de45af8b5e 0x26f613784708b77 0x11624dfc3310a05 0x270e1c389c18662) (w 0xebe1d483af06a5 0x215a4e2c5570a21 0xcd422b4857881a 0x123a4e4c5c1138f)) (q (w 0x14f445a49cb8542 0x21962148864916b 0x2736214832508a5 0x273e27b842f0b41) (w 0x20024e8c2370a29 0x26405e49d38366 0xd405f49d586da 0x1ee62a187b8817f))))) (q (q (q (q (w 0x14a44ebc2370b01 0x9fc1af49d98b5a 0x13dc21f85a093b7 0x27761d080bc887f) (w 0xe0e29c838306ed 0x25fa1c4c3890f79 0xc405c47bd8a42 0xff61fe835c93bf)) (q (w 0x9922d7c5230b5d 0x137c23b49e18476 0x276e29789da93c7 0xd0c1c0852b11e5) (w 0x279611381d091e7 0x217a4f3c4fd04c5 0x13dc2d049e98732 0x22e645c851493d7))) (q (q (w 0x115a4f6c5c508a9 0x8d43e749ef8862 0x27ce2e6845a93e3 0x22b23eec5c50fb9) (w 0x14742be48ad8a52 0x14ac17282e906b2 0x27d604880bc85d3 0x214e26585c910a5)) (q (w 0xd424fbc3850185 0x2640f849f98796 0x2541c287e293f7 0x16ee29185ba8fc7) (w 0xb024fec34706ed 0x16cc2a542c18662 0x280603e80b893ff 0x15f2501c5c10fa9)))) (q (q (q (w 0x14a42b284df0b52 0x1fb601a87ec940b 0x24fe23683bd127d 0x302425c5211095) (w 0x14c40ee4a07806a 0x282e1cf8a069413 0xa2615e82ed0511 0x153a506c79903e1)) (q (w 0x283e29b83a30a42 0x123a508c33906d9 0x150c1534a138a7a 0xb2250ac4910926) (w 0x284a50bc2e10752 0x9143034a1389e6 0x67c0aa4a19847e 0x14520aac4870916))) (q (q (w 0x177a50dc2370b86 0x20ea50ec0830116 0x1e640f7483b8796 0x442ef8a168f33) (w 0x73c2bb81d10aea 0x7dc0568048943f 0x14fc1a3897c8093 0x2886112857692fb)) (q (w 0x1132511c3990185 0xe92512c31d024e 0x289e05c80bd0066 0x6dc0dd80150801) (w 0x28a61a781d103aa 0x1efa25ac4b50d7d 0x23d40a046bf87ca 0x18ec2ed8623014e)))))))) (q (q (q (q (q (q (q (w 0x6242bd47bf8c7e 0xdb2515c225039e 0x28b605381f10046 0x16c2517c2f70539) (w 0x16e413045b18742 0x28ce14887ac9463 0xe044ed4a358816 0x14f442143818686)) (q (w 0xb74158484389e6 0x28de293897e93b7 0x16962d2851d06f9 0x28e62ab840b0b1d) (w 0x25aa51dc53d0b3d 0xc1c50a496b84de 0xab42234a3d8926 0x154e2a984f0947f))) (q (q (w 0xc36248830d054d 0x97a4fdc9fb0179 0x13344304a418366 0x1f461cf87d09487) (w 0x9823f4c21b0fd1 0xe7c42f4a45846e 0x2e401a83a490bf 0x4ac2264a47817a)) (q (w 0x9e433786589493 0xfb42c04a4b845e 0x293e1cd8550949b 0x116a431c07d10c5) (w 0x102c22543098612 0x294e2ae851094a3 0x2956198839108b5 0x23ba52bc54503f1)))) (q (q (q (w 0xfac45c48ef8436 0x296619a84589173 0x23ea3d1c2370f45 0xd7407b835b0a5e) (w 0xe0e1a1838286bb 0x1c42421c5a91085 0x14cc3f148fb812a 0x1e8e2e187a28fc7)) (q (w 0x24f2444c49d1111 0x6d447c493d893a 0xba617382e891f3 0x27321c4c5390711) (w 0x14b43ee49cd870e 0x12f625e8a0e8fbb 0x247a2b3c3df0acd 0xf4c4bc4a0f893a))) (q (q (w 0x23ae2b288ea92f3 0x76252dc51303b1 0x15140fe4a5d8a5a 0x205e0be881694bf) (w 0x23922d7c5350b5d 0x169c47548e58942 0x17861e985e08b4f 0x23ae25284ab0ee5)) (q (w 0xb22530c1390f69 0x2072531c3bf0792 0x22a44d2481d88ba 0x299624e881c934b) (w 0x1aa441588ef0d3d 0x2042533c4a9040e 0x654104806f1236 0x7c40b281d3039e))))) (q (q (q (q (w 0x29a60a681b71036 0x29a40b2817f039d 0x592534c14d036e 0x240e94a6b923a) (w 0x29a60b481b714d2 0x29b622e814d0942 0x1adc2784a6f8272 0x29c634385108d6f)) (q (w 0xa4404f81e70bbe 0xda41b587850526 0xce4137827114e7 0x74a53ac33906a2) (w 0xce44154a77827e 0x29ee2d5880c94f3 0xd4a4e3c5b5138d 0x145253ec57d077a))) (q (q (w 0x287453142ed85da 0x96a53fc82b06aa 0x82c0f6425b8a82 0x20cc2444a818412) (w 0x121a419c199032a 0x2a1622e8a838522 0x28ee2b285ad1475 0x2a1e198839108a1)) (q (w 0x1c12544c5ad13a1 0x1d2c3bf8a8b8f66 0xe441f4845a951b 0x862547c5cd0662) (w 0x3362b080cd021a 0x108a548c4ab0e59 0x2a563278a938d36 0xd1e29f834706f9)))) (q (q (q (w 0x2a5e16483c506a1 0x7c254cc5df1356 0xd4254dc09f037e 0x232418c3d31062) (w 0xad254ec5cf0bee 0x2a7e14687ad05f2 0xc8a550c17d0285 0x4a42274aa3835a)) (q (w 0x2a9e1e8831d154b 0x1d9a554c1b302dd 0x1c1a3b3c413081a 0x1c1e3b386fd0816) (w 0x1b623b3c53303b1 0x1b32367c6cf0252 0x1b363678125024e 0x2a72184c30908a9))) (q (q (w 0x115a367c09f014e 0x21e2555c325085e 0x7c055487984b2 0x163a556c1ef03da) (w 0x1642557c55d082a 0x19fc14e47958f2a 0x105420d86069563 0x16ae2d5825a9567)) (q (w 0x2ad622682d70895 0x45a220c3b70881 0xc40b74ab78086 0x11bc16e84dc9573) (w 0x2aee09c845d103a 0x189a55ec5cf0bc5 0x24b255fc1410bb6 0x176c2ea863f0c1e)))))) (q (q (q (q (q (w 0x2b0620d8594925b 0x1444351840b0b29 0x14d429b877c9587 0x2b1e17b880e958b) (w 0x74a176c2eb05d9 0xe2c22d4ac98272 0x7440088abe9597 0x67c40d4acd839e)) (q (w 0xf1450c86070e92 0x2b3e112821f07a6 0x12a41aa81cd08e5 0xa341b44ad184de) (w 0x1a1a56ac41b15a7 0x2b5e1488293143a 0x200a56cc13d039d 0x1bc54e4adb871a))) (q (q (w 0x1024202868495bb 0x6660cc84ee95bf 0x204570c26b101d 0xce44368351010e) (w 0xd6a571c293051a 0x1f43da4ae58732 0x2ba6258849095cf 0x2bae34286790539)) (q (w 0x2022576c20502c9 0x5340f64aef829a 0x155c2058a7495e3 0x2bce0a6816a94eb) (w 0xd8a578c1b715e1 0x80457843638406 0x2bde015816c95eb 0x982579c20515e5)))) (q (q (q (w 0x14f42ce4af98b92 0x2bf62ef8ab095f7 0x21024abc64112ad 0x151424c81ff0516) (w 0x2bfe1d0899c83ff 0x1c22580c09f06d5 0x21a44a64b0390e6 0x20f40f64b058436)) (q (w 0xd864538360960f 0x7ca453c1cd06ad 0x11ba584c88906ce 0x11da585c185031a) (w 0x177c33f4b0d8a5e 0x9bc40e4b0f8536 0x2c4e09b816c9623 0xba4d9c2911365))) (q (q (w 0x29c4514abd957a 0xf142b948a38532 0x190435e4b158ab2 0x2c662ab8574962f) (w 0x53424688d503e1 0x2c6e04980bc91ab 0x25aa58ec139039d 0x6e40e74b1f8796)) (q (w 0x103c275858e9643 0x10b41bf84529647 0x9bc1e2895a964b 0x2ca62428168964f) (w 0x2cae09d827508e1 0x2cb60a782991111 0x114a597c2090e91 0x52c2ea4b318666))))) (q (q (q (q (w 0xea42b94b338c76 0x87c2ba4b358ab2 0x33c10c4b378ab6 0x34610880d09673) (w 0x20c259dc25504c9 0xfb44e84b3d8672 0x5f40e749d18b8a 0x2d060488a46967f)) (q (w 0x2a6a5a1c26f0d51 0xac15a4b45829a 0xc6e1e7831a968f 0x12225a4c1531145) (w 0x73a5a5c19b0346 0x18125a6c81b02ba 0x2fa5a7caad000e 0xf2c2bb4b51871a))) (q (q (w 0x281e1c68a0696a7 0x29a609c845d14d1 0x5aa3d8c26f0f61 0x2d5614e80190046) (w 0xda45abc02115b9 0x5b25acc3390f12 0x16aa09dc0090276 0xbf41b645ab8862)) (q (w 0x2d764d5835096b7 0xb2413c83a912b5 0x5c5084b5f8ce6 0x28460a7829902d6) (w 0xd4210ac2150769 0x13c249cc2731272 0x574463888905fe 0x1acc35e8911141e)))) (q (q (q (w 0x9e454b4b61923a 0xeac2884a978ce6 0x59409a887a96c7 0xbfc4b34b65918e) (w 0xf625b3c41b06d2 0x20325b4c6510d2e 0x244a406c4f30a7a 0xb1c1ec49138a8a)) (q (w 0x24e4282859096d7 0x2db635e82c90332 0x1ad428689390c9d 0x25442af84ef0432) (w 0x2db43098641019e 0xf142ac857692a3 0x2dbe34e842296db 0xa724a8c9511529))) (q (q (w 0x2dc633f82c9164e 0x135c2ba4b738bbe 0x2dde139835096eb 0x2de60a68a9b101d) (w 0x85628482150c79 0x2dee37887ef0dbd 0x1df2474c54511d1 0x2df63f781fb0a8a)) (q (w 0x115c2d083331115 0xcce21885b90fca 0x1dec3a588e90e09 0x5b40c9815891d3) (w 0x28c43bf4b7f82d2 0x1932518c76f1246 0xccc3a14b8185fa 0x2df437b87410e9a))))))) (q (q (q (q (q (q (w 0x10741b682530132 0xd4c1de82fd0836 0x8c0b44b7d8672 0x28ee12c8a3a9707) (w 0x105450c8b0b16e9 0x2e162ad857496eb 0x50c0b5817502b1 0x1c125c3cb7f1542)) (q (w 0x2dfa5c4c74b11a6 0xbfc1648b8b8c6a 0x1dc10c4b8d890a 0x2e461058510971f) (w 0x263411c85650de1 0x1a9c28842398faa 0x18b43138b868d4f 0x5a25c9c5d30bb6))) (q (q (w 0x189c0a68af31542 0x1d325cac5db15fa 0x5aa5cbc74b0f5e 0x16825ccc1691542) (w 0x16b4481826309fa 0x1ddc3ba82590a5a 0x94227ec9230e02 0xabc4d54b9b8346)) (q (w 0x5ec32c4b9d8016 0x181a0bdc17f045e 0xb2232cc96705fe 0x105420d8557167a) (w 0x18b42438b7e973f 0x64c30386370606 0x19625d0c16902da 0x19664b387850346)))) (q (q (q (w 0x1f425d1c13502c9 0x252414e4ba58b82 0x1a142ef867900f2 0x259c2ab82ff0592) (w 0xcc415e4ba78042 0x2eae1cf8ba98972 0x1df2417c82f0e8e 0x9a43e0886b1752)) (q (w 0x1c72435c26f08c2 0x24c43b74bad9262 0x2ec65d2873c975f 0x11845d68735105a) (w 0xcce12c83329767 0x227422a84310db1 0x1bc45bd87d30b72 0x268c37347d39346))) (q (q (w 0xb423e9c7d3176b 0x1e3c22a832b084e 0x1e3e1cf85b91556 0x1f4c39a882d0e7e) (w 0x2ecc43683c5174e 0xef41b487890132 0x9d4230835305b6 0x2aae19c835504de)) (q (w 0x1a1430f862f170d 0x29cc5c34ba78c9a 0x155c33682af0522 0x29ce16486350c52) (w 0x2e623e3c0910f8d 0x2e1a5d9c51103d2 0x117c343861f0c6a 0x14441d58ba6976f))))) (q (q (q (q (w 0x2e9e5c98079176e 0x1a1c31383ab1765 0x2ee62b2898c9767 0x5a42418b8b0d0d) (w 0x144433e868a9717 0x2eee16383ab053a 0x5a25dec14302c9 0xa440a689ab002a)) (q (w 0xa344074bbf973a 0xe7c4014bc184e2 0x18a42418b989007 0x1e41d586730a22) (w 0xb6c4d5866d04f2 0x25341334bc38042 0x170c3ea4bc58b9a 0x2f143b4876f046a))) (q (q (w 0x1cd45d88730978b 0x540b681a9178a 0x1e241de8bc31763 0xce41b482970522) (w 0x14442408aae9787 0x2e7433680790756 0xa4414b8bc30016 0xce41b4802105b6)) (q (w 0x18a45c34bc38f12 0x9e433586730c56 0xa345d34bb19762 0xef419c8bb104e2) (w 0x1daa5d8c02105b6 0x23a43ee874314be 0x1cc41cf80c0978b 0x14442aa8bc50e6a)))) (q (q (q (w 0x1e404e866b08be 0x2c1578b9d04f2 0x2645e18bb1004a 0xda401082db077a) (w 0x2b025d8c7890672 0x7a45dd8aeb05fe 0x26ac00a816903d6 0x8404f8bbf173a)) (q (w 0x176c5d94bbb85b6 0xce41388bc10bbe 0x8404f8bbf173a 0x2ec45dd8bb385b6) (w 0x2ec63c4833906d2 0x1dc43bf85190fb9 0x2eee5cb87ef03fa 0x2f0e39f87ef0e5d))) (q (q (w 0xef404c8bbb9776 0x8d42e28266978b 0x1c142dc87e0978f 0x1dc25e3cbc70efe) (w 0x2f265e3876f0f5e 0x1bd41cf843113d9 0x1cd4398873d0e7e 0x540b681a91792)) (q (w 0x27c5d98b9d1356 0xef45d88bc5113a 0xce41b4802105b6 0x2ca414e4bb18f12) (w 0x29cc33c8271002a 0x844b382ff0d0a 0x29ce3c4833906d2 0x2ca65e189a316f5)))))) (q (q (q (q (q (w 0x1cc25e1c53112dd 0x1cd439f86f50666 0x22745d983338fa6 0xef404c8a731652) (w 0x1e2419c836905b6 0x2ca2539cbb1078a 0x19b404f82ff12ce 0x29cc00582af173a)) (q (w 0x2645d8886d078a 0x841a9835505b6 0x2aac3c4833906d2 0xa5c0a4860694e7) (w 0x1f1e3e386f09557 0x2e9a5d8c20f0a21 0x9c414682af1766 0x8416d83390f02))) (q (q (w 0x5a40f58ac0974f 0x26ac575801505fe 0x8404f8bbf173a 0x2d9409a86c69767) (w 0x117424284ed10f6 0x16540a4824a96cb 0x14442af8b65118e 0x177c22e8079013a)) (q (w 0xce45318aeb0cce 0x1baa5b2c3bf0042 0x8ec4d186df1192 0x2d943c182ff1582) (w 0xf3419c83690132 0x18ec0d48ba29193 0x8fc12281eb04be 0x298c17f8ac10476)))) (q (q (q (w 0x232404f85df0baa 0xce41b480211246 0x1f6a464c3cd0796 0xbfc39c8ac10a8a) (w 0x2643978b650f06 0x2bb22a2c33906d2 0x7ac31d8135035a 0x2b04095823f048a)) (q (w 0x186417b82ff089a 0x27c2ef85d514c6 0x844648545113a 0xf343c4833906d2) (w 0x1f6e4d186ee8a8b 0x7ea464c92314ba 0x1ebc3784a5d84ae 0x267a5b2c9a30dde))) (q (q (w 0x227437a825913ce 0x16042898a5d0e5e 0x15942d68a89046e 0x2d9439e873f0dba) (w 0x26413a826f0a8a 0xf2c3c482db077a 0x8ec4d74545879a 0x1e0c17f88e91582)) (q (w 0x2644d5866d013a 0x267e1b48bb30042 0x165417f848515d5 0x5a40d4825f0476) (w 0x267c005801502da 0x267e1b480211246 0x26ac04e88d30de9 0x279e1b480210132))))) (q (q (q (q (w 0x5b40d485c31001 0x1cbc4f3800b002a 0x2ecc4cf873d0dba 0xef45b2499f86d2) (w 0x27624f3c3cd0796 0x1cfc39b86dd0aca 0x267c4f3873d13b3 0xda43c48545174e)) (q (w 0xefc16d83bd0672 0xd5453983cd0796 0x2eba2a2c33906a6 0x267e4d186e707ae) (w 0x23224f3c7350f3e 0x298a464c3cd0796 0x1bd417f809d0bbe 0x8411d82550b2a))) (q (q (w 0x1b7439d8237135e 0xda413a88c90e7a 0xce42a4878906aa 0x21cc4f383cd0796) (w 0x95c52248c98a8a 0x1cfc36e873b0b5a 0x23244d7cb650e7a 0x15241de83cb079a)) (q (w 0x1e7c2a2887313ce 0x29164d186e89193 0x25ba52ec5c30fbd 0x160c3774a738a5a) (w 0xf345228a730a62 0x21cc4f388c90796 0x207c1304a458a8a 0x1db439f85c30b02)))) (q (q (q (w 0x1cdc36e8529046e 0xf2c1e68a450e7a 0x151443989e7077a 0x203a2a2c79f1192) (w 0x1b7604383c707aa 0x5b240fc0091285 0xba464c0090022 0x12e4509494380ca)) (q (w 0x228611a88a093cf 0x2e344b34a138672 0x843ed83d3078a 0x2d64004801102d2) (w 0xce41b481c50a8a 0x248c0eb4a458f12 0x284c52281eb0f0a 0x2d64004801102d2))) (q (q (w 0x1e242a2834f00fa 0xd3c4504a13838a 0xe7c3ab48a18672 0x1dbc36e80bd051a) (w 0x8450983d71142 0x1e2404c806f06d2 0x7142a2807d0672 0x2284439899e9143)) (q (w 0x267e13582c89143 0x23f411481a30c75 0x284e43489670f0a 0x5b2522c1ab0c75) (w 0x28242d14a7390b6 0xe7c0eb821b10d2 0x1dba560c099017a 0x17541a88ac11426))))))))) (q (q (q (q (q (q (q (q (w 0x1e2419c83690042 0x2f040f587ea9427 0x189c137826b1732 0xce41b480210bb6) (w 0x24c45094ac18f12 0xda4009802115ba 0xce43c4806f06a2 0x22840e2854500fa)) (q (w 0x76c28981fa9143 0x4cc0bf81d483b7 0x9062af82409427 0x2e3650989010c75) (w 0x164c17f855d0591 0x2c2c5ce4ba38b2a 0x74c0ea816d0a1a 0x2e8c124863b0266))) (q (q (w 0x1faa5c6c241171a 0x26ac3c98bc1047e 0x27c3da81390266 0x1e241b48021036e) (w 0xce41a9835505b6 0x1aa40c6822e8fd7 0x2b5c5294ba788e6 0xce4137826b1782)) (q (w 0x9bc5c94baf8106 0x130415e4bb38026 0x2b0215ec39f0662 0x2b0619c8369055e) (w 0x13725e2c8a10e15 0x19a40ea8bcb831a 0x4dc3f54bcd8272 0xb6c5c647eb8f6a)))) (q (q (q (w 0x177c2ea835306aa 0x1e2419c83690042 0xce41b480210802 0x280c38b4b8d8f12) (w 0x4e45e7c21b1407 0x2e340dd81d303a2 0x2f4619c8353077a 0x4dc13a8bcf03a9)) (q (w 0xd4c1de835517a2 0xb225e7c7eb0672 0x5a414b8485155e 0x9cc05c802516fe) (w 0x1a7c47786a897a3 0x4e45e888ef86a2 0x1b825e8c5c50672 0xfb45014bd3857a))) (q (q (w 0x2f4e38b8bd3046e 0x2241458269175e 0x263428c81fc97ab 0x1c5c50182370dbe) (w 0xd441de8a038b8a 0x2240e58bd517af 0x22c2e9862d17a2 0x8403e8a1d0106)) (q (w 0x1e2404c833906d2 0x2f661488b7e97ab 0x9a45e98bdb855e 0x18b45e880890516) (w 0x2874041808b0ba6 0xce41b4802100fa 0x2f545eb87890132 0x22403e809917a2))))) (q (q (q (q (w 0x22c2e9862d143a 0x1e2419c83690042 0x2af25e8cbcf0106 0x2f5e0b68bd580ca) (w 0x165a5eec17f0316 0x2f74117823f0abe 0x28bc57e82ff0602 0x299a2cbc5d50cae)) (q (w 0x73c2cb8a6784de 0x6dc2b5813914da 0x4cc5ee81ce8b2f 0x91411f863b008a) (w 0xb0c16a8afd15e2 0x28743398baf04f2 0x20c04585d50be6 0x8fc4d84bdf836e))) (q (q (w 0x6dc09987929363 0x1604294871697c3 0x53434385110aaa 0x86c117817f02ca) (w 0xef44d88be1039e 0x4b42cb8bdf06a2 0x195c5e8889d036e 0x28742ea867f0c32)) (q (w 0x2f3c044808b0106 0xce41b480210b8a 0x165e5e2856b0f12 0x9d40e981bb1719) (w 0x227619c83550272 0x1c525e2c13917c1 0x7dc39745978b2e 0x177c5b98686979f)))) (q (q (q (w 0x79c2888481103e 0x8ec17f8bcf03d6 0x155c3c289671062 0x22842a2873d00de) (w 0xce41b480210132 0x19625b9c5970f12 0x7445c483c5043e 0x1e2404c81bb013a)) (q (w 0xd4c1aa82db06d2 0xf1c1174bcf8672 0x2dfc2428aab12ce 0x18ec2ec862f0ca6) (w 0x5b40dc81931426 0x2c0e981d502d2 0x1e241b48021026e 0xce41a9835505b6))) (q (q (w 0x74c0998bce97a3 0x2f3e5e88b8d0376 0xbfc34283c50769 0x1e144b388310216) (w 0x15743424be18aae 0xd4415b851105ae 0x1d5c1468baf15ae 0x2f405c839f004a)) (q (w 0x175403e83390ede 0x19622aec08b0106 0x155c5b682411062 0x4cc0e581cd0aba) (w 0x20c20080990272 0xda45e780210116 0x1d5a2aec3390f12 0x2e41cf802517b2)))))) (q (q (q (q (q (w 0x15745f0876f017a 0x17542e984010c5a 0x2f3c03e808b0106 0xce41b480210132) (w 0x91431d455d8f12 0x1c7432cc785044a 0x17544d88bc5039e 0x6dc04f87eb0116)) (q (w 0x842cb8b730aba 0x157619c878906d2 0x157443982070e69 0x494200455d9142) (w 0x165e037883f010e 0x193c318878316fd 0x2dfa318c6010c0a 0x5a431d8aab0c5e))) (q (q (w 0x2286081844c9063 0x1e04242890d0b2a 0xbdc450490d8f06 0x18d432788a19746) (w 0x6b44868b7f0c5a 0x18c405482411062 0xd442a389010792 0x4c00888c902d2)) (q (w 0x842cb8b590012 0x1e24037833906d2 0xbdc16a83208c63 0xd4422381291582) (w 0x177c1e6883f0d22 0xce41b4802115ba 0xc86318878900de 0xbfc34086bb0331)))) (q (q (q (w 0x7ac0a683c90b2a 0x23240b483510a8e 0xc8400480130022 0xda43c485450c62) (w 0x19b2190c55d0672 0x164a318c7830f02 0x8ba41fc55f0412 0x24361e58a630cba)) (q (w 0xa345254ac1907e 0x6ec0e8883f1582 0xda409b8133171a 0x22741e48355104a) (w 0x227619c83530796 0x74c0dd8bd11719 0x2284531489d913a 0xb545d148a18792))) (q (q (w 0xd4422584470206 0x20c50e84011142 0xda4010889d0116 0x59244ec7890672) (w 0x292e0f5822f02fe 0x16540a282ff09dd 0x19645258af11036 0x195c4d88bc5039e)) (q (w 0x22c50e85d50d7a 0x22740db809f0fd6 0xda40108321104a 0xc862ae87890672) (w 0x2a417f860914c5 0x842af82410b1e 0x4ac48080628483 0x180c33286190496))))) (q (q (q (q (w 0xc04054844d0bba 0x298c4508ba305ee 0x92e12083c90042 0x180e51381df0da5) (w 0x59a332c7db0e79 0x59a3edc901033e 0x28940d6829d090a 0x16543ed863f0c06)) (q (w 0x6b402f47db8886 0x924081810d0c7e 0x1a0432786770fb6 0x113202fc0210132) (w 0x180c02f812705ee 0x92c30480a90cca 0x151c1e483cb0482 0x4c006801106a2))) (q (q (w 0x1f40378a9d0012 0x81c10285450b2e 0x2641b480210642 0x15242ae84430f12) (w 0x17e19c83650696 0x1c5c120c4df1121 0x1c02125c2690493 0x1d143b487770b56)) (q (w 0x1dfc3f7874a8643 0x26ac5e083c50496 0x92e16d81370272 0x19a4585857109b9) (w 0x1acc3168bdb1356 0xd5416d85df0ba6 0xce41b4802106a6 0x74c28681d50f12)))) (q (q (q (w 0xf141174547840e 0x17644188653078e 0x5a40b68a130326 0x7540dc85470016) (w 0xb6c04c824b03a6 0xda4010835306aa 0x92e10387890672 0x1934337828d04f1)) (q (w 0xb6c1ec86930d2e 0x1576340868a8a8f 0x117a2d5c28d0522 0x9e4336866b052e) (w 0x151c2b785110b56 0xc7c032460385b6 0x1c7a337c16b005e 0x2e2419085290eda))) (q (q (w 0xef419c8603078a 0x1a0435346978436 0x1442353c28d0b56 0x19c414b85630d16) (w 0x1a9c13c866d0cd6 0x1a5c46883c7043a 0x2740e981d10272 0x26412580030376)) (q (w 0xda41a9835505b6 0x151410387890672 0x2e943a8424b80be 0x2ee438f45638ed2) (w 0x8dc36f45638ac6 0x1f063e080bc8d2f 0x1f6e1e983c50d09 0x1ba23f5c1ad1489))))))) (q (q (q (q (q (q (w 0x1b82448c76907da 0x11e244ec74f07da 0x2ada450c4df0982 0x2af40b449018262) (w 0x175431d87eb0326 0x292e10f8b20948b 0x5e4107894902b1 0x2b0655e8b7e9293)) (q (w 0x2c8614882af1765 0x8862ad82210af1 0x1cd44168bab0e71 0x20bc3a14b7384d2) (w 0x2daa417c2690fde 0x141410c4b6b8586 0xadc01589009713 0xf640bc821305ae))) (q (q (w 0x1a641d586a5042e 0x66c0ce8116971b 0x65c0ca8116974b 0x2ada5d5cba502ca) (w 0x34a55bcbab049a 0xac0988ab7075a 0x14440dc81cb16fe 0xa4456b87db171a)) (q (w 0x287419c8369051a 0x186430785f30cc2 0x22c2e9862d0baa 0x69a5c6c34f0112) (w 0x2af4020866f0206 0x2ece2e985e502d6 0x65c0ca8131022d 0x18ec5d981978fd6)))) (q (q (q (w 0x17542f580390c32 0x2f3e03081ae9767 0x19bc0b18bd1863e 0x5e406682190206) (w 0x144424184811766 0xf6401c83ab075a 0x17942ea86450bd6 0x845b58afd0ba6)) (q (w 0x69c0818064819b 0x1060b58abd0082 0x34c2888481032e 0x183c35288dd0c76) (w 0x120601085d50c32 0x3ec5d9cbd502d5 0x144410c84830212 0x4040314bd58042))) (q (q (w 0x19c02141018262 0x12240af8101022e 0x17cc5ea8505042e 0x8457e85d50c32) (w 0x120c0b5406782f2 0x84c0328511157a 0x13c40338103021a 0x19e0bc802115fa)) (q (w 0x2f560bc84f10911 0x3ee08180fb0431 0x18408681090431 0x2f5428281af01f6) (w 0x5e4033815d02c6 0xb8c16b80678902 0x72c0e680cd058a 0x191435e86910266))))) (q (q (q (q (w 0x1a645b58afd0baa 0x592066c06f0042 0x64207dc8dd148a 0x16602c810d89b2) (w 0x16408b80510219 0x2ada028c16d157a 0x14402cc7eb0262 0x72407d8175049a)) (q (w 0x18642f986610372 0x45a028cafd0baa 0x16c02987eb0412 0x2e2c2418abd02ca) (w 0xeb402881cf0a22 0x2bf42ea83d90756 0x1640c8405196d6 0x6e40e480d301f6))) (q (q (w 0x186430785f30cc2 0x120c0b240598baa 0x8bc352817f0a22 0x16c0298116821b) (w 0x120c55e81650903 0x82410685111716 0x73c08684d9841e 0xb1417182e100b2)) (q (w 0x2dac57e80cd00a2 0x195c35986990802 0x146010806f0baa 0x57c066c1011749) (w 0x1062ea86190082 0x1fac0ca81311259 0x156c069863b0082 0x4cc0e580390a22)))) (q (q (q (w 0x175430c860f0bd6 0x21745bf404180de 0xda401085d30c5a 0x1a2c02087890672) (w 0x1f6c17b82ff052e 0x2e3402883d3078a 0x100450e820700fa 0x1bc04585db0baa)) (q (w 0x1e2419c83690042 0x3340b540418112 0xecc2b0863b032e 0x4cc0e580390a22) (w 0x2b5c1358bdb1782 0x22419c82af055a 0x175430c85eb0802 0x8404585d30c5a))) (q (q (w 0x15ec033405180de 0x1af409981cb039a 0x8457e85d50c8a 0x894086406780de) (w 0x3362ea865701f6 0x19c02c81cf09b2 0xb5416e82df15fa 0x1444d582c3058a)) (q (w 0x2874103804106a2 0x1bc010808b0802 0x2243c4833906d2 0x5e410489008083) (w 0xf645d3802b075a 0x2d0c3ed8b7f1266 0xa34148826f1056 0x195c30c85f30672)))))) (q (q (q (q (q (w 0x15c45b540518272 0x1a7c40e86a915fa 0x1a640458089069e 0x216c5bf4059943a) (w 0x18b403e80990272 0x17c020808b0ba6 0x1bc1b48021040e 0x19e19c824b0f12)) (q (w 0x283c07d818314e5 0x14403e80990272 0x287434c85d30c5a 0x22404584010baa) (w 0x84103805f0082 0x92c3c4806f06d2 0x2af2033c0670672 0x83441081690902))) (q (q (w 0x6e40e789490412 0x10409c805100ce 0x17542e986990c5a 0x2240458a1d0802) (w 0x92c037805f040e 0x1e2419c83690042 0x14636e83508083 0x19e19c828d1642)) (q (w 0x2eea080c163179d 0x2d6404c83bd07ae 0x424077410d8f12 0x5ac55e812300ca) (w 0x2bf435285110906 0xb1416a863d0af6 0x6140c481870586 0x10040a189ab02ee)))) (q (q (q (w 0x842ed86270bbe 0x69409181168213 0x5ac4638abd0346 0xb1c0658afd11ba) (w 0x20ba065c5d50c76 0x8361458197852e 0x32c1d9c5610a21 0x9cc10682c9042a)) (q (w 0x424230813508ce 0x176c2ef84010132 0x1f0453983390042 0xecc31d40cb8132) (w 0x2bf4164891d042a 0x4262ed85d50bbe 0x11842338273032e 0xa2c19c817d1542))) (q (q (w 0x14420cbc5db0c4e 0x246455e86a51716 0x177c31e8a450fd6 0x6ba106c5db0baa) (w 0x2e2a10ac5d50c8a 0x83c08b851100a6 0x48c07782090416 0x5dc0bc80c9042a)) (q (w 0x26ac16282df041a 0x205c5b0882e80a7 0x9cc23085df148a 0xa5c22e81088193) (w 0x9cc0648177105e 0x32c0cb805308c2 0x19c3e0810d06a2 0x26403e8b590802))))) (q (q (q (q (w 0xda4010828b00de 0x1cc2029c7890672 0x2ca2033c7350f1e 0x92c02f8053010e) (w 0x10602087890132 0x21cc3b887ef0e85 0x17c3c480990082 0x2f043458b628083)) (q (w 0xd4c1aa813905b6 0xa4419c81b70f6a 0x206c0af82b680a7 0x32e0a2863a8193) (w 0xd4c1aa82db1355 0xb0c5b58b5c8213 0x48e10786a4821b 0x5140b241978756))) (q (q (w 0x22c09b87b4841b 0x29840298108842b 0x92e10a85db0672 0x1a9416b82130191) (w 0x1a641a783ab07b2 0x6540b540c98112 0x15843df81451036 0xd44157826b0592)) (q (w 0x6dc19c81330192 0xabc0b640c9851a 0x65c117835102fe 0xce406481cf041e) (w 0xd42064c089036e 0x3243ed8559133e 0xce40db8ad70a22 0x2f2a064c28d0cae)))) (q (q (q (w 0x2d0c34f87db1266 0x32409c826f1056 0x177c3598339051a 0x29c12582150baa) (w 0x4321d5c205013e 0x19ba086c5df0d32 0xb5c5d943b38072 0x1f2c1d9c3b305c6)) (q (w 0x17542f585df0d22 0xeca240c5d30bca 0x177c3488481008a 0x17942ea85f30bd6) (w 0xece57e814d0ba6 0x2f3a240c03917a1 0x11424082e305ae 0x1a441d9883302c6))) (q (q (w 0x19142f985eb0bbe 0x18640968afd029a 0x68402243b38baa 0x2ecc41981008343) (w 0xd444d582d505be 0x6dc099812d0766 0x6840a686450c32 0x2240868afd15e2)) (q (w 0xece2ea85f30672 0x13660bf8a811489 0x5341d98165039e 0xce40db810d15fa) (w 0x5845e743b38112 0x5e454085e597ae 0x2f7401c822f0c7b 0x28bc09682730602)))))))) (q (q (q (q (q (q (q (w 0x29b40e7835115fa 0x6dc1d9813900b2 0x17ac2ef867f0672 0x175432b86450c32) (w 0x32c5d943b38112 0xc0428880390ab6 0x2bf4517868b0586 0x17ac2ef867f0bb6)) (q (w 0xb742bd40cb8baa 0x1f6c54c83510cdf 0x65431d478f8baa 0x5742ad881b0f97) (w 0xa5c34580cb0a22 0x6dc09981cd0f1e 0x2242ed85d50672 0x291407d80ca82bb))) (q (q (w 0x5740e7821f044a 0x186419c81b7025a 0x2f5a065c0890baa 0x87c0968301148a) (w 0x28ac57e8a2f0072 0x1645368979039e 0xeac1d980cb0272 0x17ac30c824b0112)) (q (w 0x8542ef85d50cfe 0x29c052809f036e 0xabc0284059840a 0x1b74415405182da) (w 0x26442d8b948197 0x27c03e833906d2 0x5761028789014e 0x18ea125c53d10f1)))) (q (q (q (w 0x6f40f381e9034e 0x1d5c40186d483cf 0x144c43c43ab8132 0x1f742be873f0dea) (w 0x1ebc3b743ab8756 0xeac1d9c7710e6a 0xd4428883bd0aaa 0x2af40b6846b08ca)) (q (w 0x134c03e87890672 0x3a407280648757 0x151403e885088cb 0x17c3c4836900b2) (w 0x15f601283390082 0x1af457e84f111c9 0x84c28847dd8bbe 0x77c3b7482f83da))) (q (q (w 0x88431d48518e6a 0x5ac09a846b028a 0x1f404c885b02da 0x1e24053809f0baa) (w 0x8145ac83d706a2 0x24743ee485d8672 0x35407747dd95fa 0x18c0f48511025e)) (q (w 0xd4415782ad1732 0x61c0ba80450dba 0x17cc0288143030a 0x189c2ea86190c1e) (w 0x4bc07740518bb6 0x18ec3f5817f0302 0x7a428880d50ac2 0x9ac5e08b99028a))))) (q (q (q (q (w 0x14436e8351055e 0x29414682910d16 0xda402c854516b2 0x1864307805f0672) (w 0x27c2ed86270baa 0x1041028789014e 0x26ac161815c80a3 0x5763c480a7013e)) (q (w 0x50c28881770d49 0x2ecc5eb868b03d2 0x1b7417b8301052e 0xd4407483c701ca) (w 0x2d6419c836902ba 0x27c2ed86270bbe 0x5761028789014e 0x2a040f6821101dd))) (q (q (w 0x2af402d87eb037a 0xb7c57e8b95029a 0x8141a789ab0586 0x16e4125405b8baa) (w 0x1bd439c873d0aca 0x1b745e382970e7e 0x6a4428805b06a2 0x29404f805102ba)) (q (w 0x15145ac807d014e 0x1e2419c836900b2 0x2562028c04100be 0xf5c19c8b6d0ab2) (w 0x5341148bbc81df 0x16c1618b550f1e 0xd440778ae31356 0x15145ac805107ae)))) (q (q (q (w 0x17c19c836900b2 0x176c31385df0cfe 0x8143c480a7013e 0xa3406540518082) (w 0x15f457940cb8672 0x29c5ac80cb15fa 0xda402c8545013e 0x17c02087890672)) (q (w 0x25340eb415d80a2 0x57414b8b730303 0x144230807d0516 0xda402f80590a8a) (w 0x57602087890672 0xeac31d8b8908d9 0x5140f581e9026a 0x11945d98bd7126e))) (q (q (w 0x39436e82f70602 0xd4407580e901be 0x32c2ea80a502ba 0x1642a28b5900a2) (w 0x29c19c836900be 0x1041028789013e 0x21445e38b7281bf 0xa2c05287dd052e)) (q (w 0x144065846100fa 0x17c02c854516b2 0x27c053833906d2 0x37c0d480410f12) (w 0x10c41cf845481cb 0x1cfc37a87310b72 0xd441de8851178e 0x29406f81a901ca)))))) (q (q (q (q (q (w 0x2d6402880cb00fa 0xda402f80590a8a 0x1e2404f80a70672 0x14242b940df8082) (w 0x11ac074c1ed01cb 0x24245228145032a 0x23f442e89190fd6 0x32c06f83d706a2)) (q (w 0x27c5ac85d500a2 0xda402c8545014e 0x10410287890672 0x16e44f7405180be) (w 0x21445e4873f0dea 0x23240d4807d014a 0x1440098351077a 0x1e241b480590a8a))) (q (q (w 0xce4020820500be 0x156c55186408197 0xb2432785110d1e 0x32c3ed83c50d06) (w 0xa3415b831505ae 0x51400983511192 0x240b481e9029a 0x1642a280510022)) (q (w 0x8143c4805f06d2 0x26419983390082 0xd441de8087014a 0x1642a280510026) (w 0x10402f878906d2 0x8c410c40cb8672 0x1acc1d6865d01bf 0x60c26e8935120e)))) (q (q (q (w 0x181c3098b8e81d7 0x3ac5938b710ae2 0xce41a8828d056e 0x19c39f40eb8306) (w 0x24cc28280eb0fa6 0xef40658b2b1216 0x5140f5814d03d2 0x2324043816906a2)) (q (w 0x14400480130022 0x29c1b480590a8a 0x8143c48099014a 0x10602f83390082) (w 0x742028ca3f06a1 0x2f040dd86a71762 0xd5402cc3390b56 0xefc1e48a63143a))) (q (q (w 0x144033c28d0672 0x81c3c483690042 0xf2c02840cb8672 0x14619c83690196) (w 0x32e4d58b9d1625 0x83c28886310d15 0x19c4099865d045e 0x9e40e881d30ce6)) (q (w 0x20c2075c0030376 0x74c0b481b90326 0x32c09b82151426 0xd3c07589ab173a) (w 0xce41b48021104a 0xefc02882070f12 0x2eac0ac40cb8792 0x6e40e580d302ca))))) (q (q (q (q (w 0x85c109811681d7 0x3ae07585110d4a 0x5640e581791585 0x49c55e816b02da) (w 0x1c20080eb0206 0x174c31685d50c1e 0x18c52440eb80de 0x73c40d803902be)) (q (w 0x1a940cb821302ee 0x3ac0db80a50a22 0xbdc17f83010d16 0x17ac2ed82070f06) (w 0x8403785d50c32 0x1fac56040eb86d2 0x18b42ea81b90396 0x49c0d741038ba6))) (q (q (w 0x84c0bb8179022e 0x40c28886a5042e 0x1a2c2ea86450802 0x2d32081c06f0bb6) (w 0x144435281970426 0x3ac3458103036e 0x176c53187830602 0xd54037808b143a)) (q (w 0x20941df83c90196 0x1e2419c83690042 0x1b82065c051040e 0x3ae45088ad046e) (w 0x22c4d582d5088d 0x32c1a9835100de 0x1e2419c83690042 0x32e02f804100a2)))) (q (q (q (w 0x287417b82d5152d 0xd4c1a884470116 0x8402880cb0796 0x17c19c878906d2) (w 0x281439e40518082 0x1f1a065c73f0e6e 0x19944ec81038f5e 0x17c1de83cb079a)) (q (w 0x11220aec0510082 0x10044d5812505aa 0x84009806f1642 0x24dc3ef80ca830f) (w 0x11240948abc8423 0x26ac16182d5172a 0x845ac8187147e 0x1bc1a883690026))) (q (q (w 0x151402083390f12 0x2d5a0c3c15d00a2 0x1e241a883690026 0x77c39f42178672) (w 0xda401085968463 0x85c125c3390f12 0x5740c382050603 0x14602080510a8a)) (q (w 0x6e42ea8657045d 0xf2c13a818d0376 0xd5433481d303aa 0x4e4412820706a6) (w 0x1a7c5e586a882bb 0x287435983c9069e 0xda43c4802102ba 0x2dfa0c3c2070672))))))) (q (q (q (q (q (q (w 0xf2199c16d16c2 0x1b7c34b80f50f46 0x1c7c3f7874b0fde 0x5d41268117018a) (w 0x28bc02a8abb02ee 0x2af402781270892 0x26410384010666 0x1984359867f0272)) (q (w 0x842e9862d0baa 0x3164f3871880ab 0x1d4c37c82591085 0x1dea062c71f018a) (w 0x3143bf85a313ce 0x17c02a80a514da 0x1f4145882508c2 0x5740458083143a))) (q (q (w 0x4e41b487890042 0x61c1a882731056 0x14419c82070082 0xb2410f8b6c80ab) (w 0x135c17b8a2f01f6 0x25e446b882b088e 0x20c33f80550796 0x840ae808b143a)) (q (w 0x81c09c878906d2 0x15602880410672 0x2940f5807701bd 0x182c315865d02b2) (w 0x244449a86ad0d66 0x11740c181930042 0x242c0b4850d0a0a 0x24008813b1656)))) (q (q (q (w 0xefc1e483cd16b2 0x1542a280510082 0x31619c83690f12 0x28bc55e87dd15e5) (w 0x112c223812905ee 0x2d642ef867f0496 0x314415835104ea 0x1bc028804100be)) (q (w 0xda401080550a8a 0x2b1a062c7890672 0x85c223827501de 0x3141e5897906a2) (w 0x1e2403783690042 0x151402880410672 0xf344d7405180aa 0x8c43bf40c5877a))) (q (q (w 0x1524062830081bf 0x1542a2804100be 0xc0202fc051040a 0x144102805f0796) (w 0x10602080550a8a 0x1b543ab8315168d 0x16d44e387d108ae 0x156149805880a3)) (q (w 0x16a412d40598eae 0x3163a2870100bf 0xa4c5e040ef940a 0x96c3a0411784d6) (w 0x9a4120415d8df2 0xdb40518a1c82ef 0xce413581170592 0xe7c4e041878106))))) (q (q (q (q (w 0x107420b8186842f 0x1b5418a88c0830f 0xd441de89c708ae 0x1d5c3d98705030e) (w 0x100c19c85b5042e 0x1d0c12d86fe8463 0x2e0a0aec15d042e 0x28c1b6824b8032)) (q (w 0x107420b82c9143a 0x9cc0ae824d8672 0x23bc09c840304de 0x1c0a0aec3390b52) (w 0xc062d486f71226 0xc0412d880d0e8d 0x9cc56f85d5165a 0x100c19c85a911de))) (q (q (w 0x81c0ae840d040e 0x5a20aec0830116 0x92c1b6801f002e 0x96e4e486d08497) (w 0xc06164893316ed 0x1dbc10b805900a1 0x9a449b82490efe 0x904077877680a3)) (q (w 0xcce545874a80b3 0x14420680591519 0xebc1de826905b6 0x100c19c835306aa) (w 0x1f0c2a0869680a3 0x1c7c29484df11be 0x227202cc32104a6 0x61c2b188911142)))) (q (q (q (w 0x9a4044840300b2 0x1d2c118876e80b3 0x24dc02c877f0643 0xeae5dc871680b3) (w 0x1641a883bd0642 0x16649b871f0672 0x3141de817706a1 0xccc201833901de)) (q (w 0x14438f8059081a 0xc9c024812080a3 0x115c12a80ad066a 0x1d2c3b787050b9a) (w 0xd541de82690492 0x8dc3ea404986a6 0x280a02cc7010db2 0x1c5c3ea8697015a))) (q (q (w 0x1b9c26f8a1a818b 0x16602c80c50ed2 0x22402c82411121 0x1641de835104d2) (w 0x16604483390b86 0x1c14062c0ad11a5 0x12402c80ef8e96 0xce4028840b083e)) (q (w 0x175435740498806 0x24cc13a81bb179a 0x4e41a9835503a6 0x1ecc206870480a3) (w 0x5743a582310ede 0x4e412580510e3e 0xce410380410092 0x105420d830080b3)))))) (q (q (w 0x92c0288a1d00b2 0x10419c80490272 0x17143b84049840e 0x95c46f40518b5a) (w 0x22943a540598a82 0x940b5415d8efe 0x285c0dd85de82ef 0xd5433481d304ea)) (w 0x118c13906a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(32,4464580491881843695657),(36,307045703586132277939554132009),(40,141304223744096),(41,4504915241225854248544508072544144529685626886),(42,11510708176311071727596867257751602416709357969428),(44,1153061709319749815),(45,6076872072835956050872149872825040682739602931604088611192836),(47,1148557008100057247),(51,1405115744178739614720775288243487724418801670),(52,7674764365754650468494),(53,114358941237384),(59,10404368998033204142103),(89,14429905055),(95,972888031773245588),(98,1499295),(100,167861351477516305075515056452998810306502990237890808695325081604),(101,8117378109642684268596),(102,11264074699910499097611364267713142653828485815119345355688262283422646276),(104,10404369016175280226331),(106,1270082716897075218),(111,1143995677669294132),(114,68726725247027),(116,37782916774042337309810726),(117,77380587633863378292244508),(119,138546787041310),(125,141574579910033241026689820594279102332932),(128,50512286553927123424369565660654714892),(129,1139531664151527452),(132,247613700556333164107648778244),(134,168796671290054585869378190158191243870212),(139,27204041057644087159070738),(145,15053110685878018850877),(157,31435797804511218035236869),(170,727940178971584252433408524294),(174,138546921832502),(187,5054876281347210813478),(189,4575067281746364317724),(192,12147916924),(195,235234904737074163655513464853),(203,15053110685878018875453),(204,1648378493358686257),(208,9961593115210722435078),(225,15089697890763104739346),(237,7010609525357037142164),(239,16980025492),(240,139100838862996),(243,980481758603432138102689423374),(255,8781690615065555484759),(262,31434137593040984951037988),(264,76473782453523345652351028),(266,4464494902046164852741),(267,140752589668553),(272,563009333223710749),(280,141574248069596572303103698583589052645382),(284,77380587539282837308948508),(288,16980418756),(293,31435281412775142526058503),(294,141573250986340454972785257658132562436117),(295,1432213954964668446),(297,105011816611870),(301,1139534415682830352),(315,25390246441303524251942918),(324,586853704731496090487578239174),(350,1031448023216472260),(351,8302007721203017785480),(352,8560302678878136598664),(356,224306412503116),(358,1135030266232471708),(372,9445872495206566863053),(374,1153060606586691772),(388,1153045214430691535),(390,9076843046386605293767),(397,563003284902903825),(419,9408839397120100843670),(420,9224480056518159024340),(429,990910679573102740),(430,544758907139085352216846114964),(432,4949452701291341344343972727504932),(433,544969643463712790),(442,999917878962077846),(445,135802303979668),(448,1031442526463664276),(449,1121518367436087446),(452,9187491976835109216406),(462,16711950537),(469,1153061709319733348),(471,52232909922324),(473,8265132206217455468596),(481,572010485097168925),(509,134154714316981),(510,5111771402567281864138860839272596),(512,1992383480595044417540),(542,1148536666665402527),(543,1153061706232479903),(544,9371954918371362455710),(559,213861857525859),(576,2059901511211824873253911927196953621683941141623047520260),(587,140203236450505),(602,1040457421293019305),(606,139104932913353),(616,1153058408301666473),(620,1159736761781765052623338001986205096999960580),(638,564567759975410893685535260700),(650,1153060608667254972),(675,20605062413339159585956242541011763204),(680,140754200363224),(681,4649079455616703496238),(686,3763586205431351590988),(691,9445872496856035664072),(705,16376045725),(706,463922444504735766),(720,1153061708313116862),(721,9298185943824139460677),(722,631423777755100336306609701014),(723,9408979025203169960124),(725,30226798351064124178899015),(727,17114800357),(728,140204444647649),(733,139104933036261),(739,127558718496969),(743,213856219611140),(744,436895898602283028),(745,216055242866692),(746,218254266122244),(747,3394583746320766631956),(748,213858904293420),(749,222652312633348),(750,3318039),(751,224851335888900),(752,563007134804648013),(754,15266548998475092274338974368315739403656458924235358128357380),(755,3252489),(758,3285261),(759,3350797),(762,3350799),(764,3252501),(766,3318037),(767,3350805),(769,1115167943809529880737083957033292312701272068),(771,3320765255823988736044),(772,3350807),(773,3186971),(774,3219739),(777,3350811),(781,3318049),(782,3350817),(784,3219749),(785,3252517),(786,3285285),(788,3350821),(791,3252519),(794,3350823),(795,216057927548972),(796,14757656497436332810258),(797,217707194990636),(798,125063569395507956368249110870820010805923681013061917536849805316),(799,222105241501740),(800,224854020571180),(803,3285297),(804,3350833),(805,14351828127814722674706),(806,213861052039244),(807,216060075294796),(808,220458121805900),(810,3219773),(812,980486899120903332527761449013),(814,3350845),(817,4648863266889523363870),(819,3350847),(820,32644834507256671550906388),(822,30226466255621554296102916),(823,563000536124137532),(824,3318085),(826,3187015),(828,3252551),(829,3285319),(830,3318087),(832,222657145061452),(833,218259904036963),(834,217709342736460),(835,224307217989731),(836,216060880781411),(837,222108194734179),(843,1139514621787815964),(847,3984965149812410720297),(849,14757962780698666025018),(850,15053110685878018850874),(851,171522917990551467650971406959234030977074),(852,31435797858561011640344617),(853,1026930674324283433),(859,1783494729120989230),(860,3210012722792375926815),(863,73752777004220180550230217),(864,4464503913093844607007),(865,4686017978109585170463),(866,544968543952085012),(867,2109620692289712716710386317246500),(868,8486403092793753395252),(869,14647138180724011745284),(870,711654512695975969),(871,26296165952668867930267652),(878,28110661603829374198628358),(899,1144031963700273247),(921,81919253839900),(925,1116992775226073129),(932,69827377872958),(938,119305065463880),(946,9372081014208897974367),(947,14295728309),(950,1148557009576755388),(960,463922444504809545),(962,69827377741886),(963,572025878461472799),(964,51682885672982),(965,563009333223923780),(966,69825297276990),(967,20771215885574268216997494331359150084),(968,572025878662799391),(969,172880058922302473808577337630568917024772),(970,4685968424769855873046),(971,4685896367175817945110),(972,3468379733113595944982),(973,3210012722792375951391),(974,9445881522748330311893),(975,50583374045204),(976,9408839395470833500310),(977,16980222109),(978,69827377725500),(979,1067452076055625780),(980,495453140528439366),(981,633900564749459787656670986364),(982,51682885673030),(983,140204712886453),(984,3837377677628765970468),(985,17114259615),(986,544965795038658580),(987,1108013067185873097),(988,8523368657784919367830),(989,139104932864183),(990,140754468937943),(991,136127403299347969266239420352513815232516),(992,9371621610760874754120),(993,9445881522748867313852),(994,140754200232137),(996,977380083239551028),(997,1783460090947706924),(998,7969952819276588228756),(999,17181409449),(1000,140752589652169),(1002,1153060608197492924),(1003,1153058410180911319),(1004,1121530462735106231),(1005,1783494178157273166),(1008,140754602557599),(1009,120960709206197),(1010,1148541610709139598),(1011,1824010081726464031),(1012,1153060607592603709),(1013,1783457341564592145),(1014,1646761),(1015,17114259606),(1016,140204444647640),(1017,9445746394416664862917),(1018,17181425833),(1019,572008835561537558),(1020,118759403790472),(1021,14429642782),(1022,10134143006),(1023,1761463),(1024,140754468339869),(1025,1013420427144495249),(1026,118760745910417),(1027,136905708339413),(1028,463926292795432998),(1029,4095636601008770613294),(1031,3320765255821304053764),(1032,2140029502323630850052),(1033,270246767659229220),(1034,9297978755151536250903),(1035,563007134804353069),(1036,572010484829143110),(1037,279253966913970214),(1038,3837386693623106936873),(1039,3837174991453258162181),(1040,31435797804513967284232230),(1041,69827377856604),(1042,436895898602479645),(1043,3726683702386955296809),(1044,77380550686333686760734924),(1045,454914145604223049),(1046,8412616116498780954676),(1047,29621708112329671178600486),(1048,77830261101491778691125758663104042795388234125869062),(1049,31435871591491361701224486),(1050,563009333223923732),(1051,4612172464368527114300),(1052,68725651431484),(1053,563003285440069692),(1054,69825297104947),(1055,69825297096763),(1056,83019436843078),(1058,252231819259592726),(1059,68725651243059),(1060,4612100382582213353492),(1061,139104933036264),(1062,436896998315434013),(1063,16712007896),(1064,1008887688713732148),(1065,2040009),(1066,140754200363223),(1067,436899747228540957),(1068,9076811516241478590614),(1069,10067542025),(1071,123708548391060),(1072,16712007905),(1073,990910679572062229),(1074,8302025743849005637831),(1075,9002984003701568995476),(1076,572025877857533981),(1077,5152289172191679818659719159652421),(1078,562997787881611284),(1079,4058752127208035762198),(1080,562996688168656916),(1081,15099961385),(1082,136904298913973),(1083,74357239914028594649227462),(1084,9445881521099733999775),(1085,38387490413869084560539692),(1086,468430991665971238),(1087,3800484189480675614761),(1088,9445746396616225038537),(1089,9445872500154570481865),(1090,1121524412534292534),(1091,1121524412534521910),(1092,544992186539229222),(1093,16040198287),(1094,68915412937760300121620500),(1095,9445746394417134698655),(1097,1153045214162247887),(1098,463918595878494230),(1099,463918596079820822),(1100,118759538024596),(1101,1745077),(1102,9335047906772287815708),(1103,563003286043746333),(1105,3837386685925653004295),(1106,2089143),(1107,3394583752918373408805),(1108,1035937873579024425),(1109,15101034672),(1110,1153060609606852796),(1111,572025877991768095),(1112,1143983030533586973),(1113,121504558719036),(1114,1153061709118496990),(1115,130857387614406),(1116,9445872500154570481852),(1117,140203706351847),(1118,127558852731081),(1119,127008962699462),(1120,3837283095438514528273),(1121,1152991331984588892),(1122,454914145604149268),(1123,495453140528439334),(1124,3837174995301750185989),(1125,9408852906269715611798),(1126,9003002017000365129797),(1127,3837386685926861209608),(1128,562996688168853533),(1129,12282224790),(1130,334873742567327673627435443438789675335721),(1131,4612172464368527310884),(1132,3136320334185749331972),(1133,846776241922678852),(1136,12617908287),(1137,69825498669118),(1138,495452590638030889),(1139,279253966913716243),(1140,9297834621270286057502),(1141,1035953266741813289),(1142,48851238468251133071095738901568192518),(1144,4501496501875354673202),(1145,1139528917520589001),(1146,2066283061725517496327),(1147,1148557009710989502),(1148,140200350310545),(1149,12147925076),(1150,68725651234845),(1151,69827176046639),(1153,1148557009576886460),(1154,4575283472122610548780),(1156,261235719509737488),(1157,3984965149810598518789),(1158,240188478282967620299298013212),(1159,1040453574143418569),(1162,252231818991230998),(1163,2066283061726054572070),(1164,68725651152941),(1165,468430992672219143),(1166,468430992873758767),(1167,486445941273698340),(1168,3837386691975651647561),(1169,103915996545052),(1170,860218318844739622),(1171,15503909065),(1172,11732696752056516853790),(1173,486445941273698372),(1175,14610258205025279508553),(1176,2072757),(1177,468429892825489444),(1179,17248010364),(1180,3837377684775725842509),(1181,1153061707843354814),(1182,544992186538844167),(1183,5192923331761572236401782127566916),(1184,4612154448318535409700),(1185,43866146631948389887044361614792900612),(1186,37782953708079925550268453),(1187,37782769240639187515318308),(1188,5963278512146756822074980332527622),(1189,1807992606000289103894),(1190,12685058172),(1191,105011884277854),(1192,350521272111656759660538240724738656163632997490716954155179808358418),(1193,4021840617514677665836),(1194,4021840617514677665853),(1195,4095636594410358423596),(1197,50583642480708),(1198,463926292258414633),(1199,131400163344478),(1200,999917878961684551),(1201,38388006931716396070641746),(1202,1824027674583752780),(1203,69827377872990),(1204,12685058076),(1205,6678284360167790911561),(1206,12147990676),(1207,16376045596),(1208,8117490733720443977873),(1209,1153061709319676109),(1210,9076798002144061571143),(1211,2211030262614319319231187575676989),(1213,468430992672694351),(1214,1148538315999994054),(1215,140754200461527),(1216,1121524411594997800),(1217,12752183319),(1218,9445746397715736682697),(1219,8191282197671789641872),(1220,9335178535360133865692),(1221,122601385640006),(1222,1153060609606852828),(1223,454910297112125460),(1224,12282150975),(1225,3837377677628094857224),(1226,609136020865042665328319463574),(1227,127558718357613),(1228,140204444524769),(1229,9445872513900345106493),(1230,139104933036248),(1232,122602056810576),(1233,1482909),(1234,1035937876733272169),(1235,118761685508244),(1236,17114316988),(1237,30225949719762040749342724),(1238,140203706269886),(1240,69825297080375),(1241,3837386689776091471910),(1242,103912372674652),(1243,1153058410180968679),(1244,140754602655903),(1245,140754200461543),(1246,3837377684775725768740),(1247,9445795942809799827632),(1249,1153045214564901065),(1250,572025878730129458),(1251,1148541614937571473),(1253,9076870068535266238665),(1254,1013430876867518665),(1255,1153061707440578750),(1256,139104060448925),(1257,140754468282525),(1258,972858889211625542),(1259,9445872513900345000093),(1261,4021858626415561875526),(1262,136904298381460),(1263,92918800089233),(1264,17181311039),(1265,139104597377253),(1266,4611938249146934468628),(1268,117111478624404),(1269,1153061707239252158),(1270,1139534415682830552),(1272,140754468380841),(1273,123709823844560),(1274,118759403790486),(1275,118211795386504),(1276,563003285440184388),(1277,7969660003377394106406),(1278,9076798003793396162710),(1279,1148554810687914216),(1280,10067443733),(1282,140204712960220),(1283,118210990252182),(1284,15369412756),(1285,123708548391062),(1286,3468379729814993813526),(1287,544994935452770340),(1288,257522661221330479463602135047),(1290,1071984270166835400),(1291,1837528577726980174),(1292,38386715538020300621275180),(1294,1842018980395655174),(1295,20771662123343139749479963945970319366),(1296,563017029805056045),(1297,117111478452360),(1298,436900845800644625),(1299,74961665921338909268279441),(1300,1886474563802468113945743834931206),(1301,4612100380382988746797),(1302,3210102794784923336711),(1303,12027736547755672788998),(1304,76169337213690457744998428),(1305,463922444504834121),(1306,4685936918815998386249),(1307,140754200223925),(1308,572025879535558743),(1309,1148557008704356511),(1310,1071984270166859976),(1312,12752224425),(1313,16711950505),(1314,141569428867590886150781606559958345760772),(1315,74961665921338910543364244),(1317,562982392772861988),(1318,77380587633871626576560285),(1319,140754200363221),(1320,572010485164728352),(1321,572011034853392434),(1322,1153045214430666953),(1323,15503704247),(1324,1153045214564909201),(1325,16577429685),(1326,139104999932085),(1327,15503646870),(1328,4464566959640202780692),(1329,1837521980522930254),(1330,4464575992129231691817),(1331,5192923292768438699446070352977961),(1332,257522661737708708588855566374),(1333,257522661737708704190003724324),(1335,3800484173536549052457),(1336,15053092659383337893938),(1338,314474552489432276285918879799),(1339,3726494533608875917317),(1340,454914145738465353),(1341,9408979023553500029150),(1342,633901773896676370955582980116),(1343,2048763556029139360751868812107782),(1344,274752016621166630),(1345,4058752127208774099017),(1346,4058752127208975425609),(1347,9445746397716005167305),(1348,1148557009039884445),(1350,1134976383651856414),(1351,123709353959581),(1352,9371702663459204046949),(1353,118479379334138030998536222),(1354,38084705520614419095715870),(1356,20771215885574268217015515326938398724),(1357,391843957598109715),(1358,1918587496001439842308),(1359,3837314627233714348040),(1360,10773348927599706152964),(1362,436899746758762513),(1363,563003284634443793),(1364,1384584),(1365,2089311044680134223620899460161575),(1366,688320656035441644330211852306),(1367,69826371084375),(1368,15053002574194771812358),(1369,38386900045993434027507756),(1370,53332622811168),(1372,11812544657),(1374,2656412220204165152772),(1375,30224768984008543076139012),(1378,136905774579814),(1380,3726494533608876089364),(1381,1153045214430683344),(1382,2028389530096798342708507990704134),(1383,2576175532784245092756994428166197),(1384,299614134230816775455837233205),(1385,423386199232208969),(1386,572004986935435337),(1387,247617931981227831982626873365),(1388,3726512549656854413357),(1389,968384430870790289),(1390,1918587497101152796676),(1391,1783478785128718412),(1392,222854899623056136557652131844),(1394,990909029500354708),(1395,671102868623106084),(1396,135255904018661),(1397,30830929165428868883472390),(1398,36573843213834234657816612),(1399,3800484190580187258921),(1400,3800308533151081603113),(1401,36573843430010865532084232),(1402,463904850171043881),(1403,31434764786843090300469265),(1404,16711663804),(1405,9445881521099197178046),(1406,30830486416546749686530052),(1407,139104933036257),(1408,423386199232012307),(1409,15100870713),(1410,851279843898859549),(1411,4685896367175817945126),(1412,2454426608218827128124894301577254),(1413,468429893160902701),(1414,129757943210197),(1415,25994783138088232987705348),(1416,31435871794169839217975337),(1418,68726725238869),(1419,201764276387884),(1420,69827377856572),(1421,118761551274134),(1422,3726512549656854413353),(1423,6678284360168126455881),(1424,9500730840775140449233157662932253350397340696582),(1425,572024229798355023),(1426,8302025743299115614367),(1429,3837377684775725506565),(1430,4464575992130506661895),(1431,572025879535263803),(1432,8302034753247350694033),(1433,143617668984422448746939432964),(1434,68726725271643),(1435,68726724976693),(1436,46857761528237877659098425386554589202),(1437,140749770719391),(1438,563017029469773901),(1439,2213861519564692922413),(1440,614085967227608361769584795798),(1442,3800421123141765767187),(1444,468430991934283783),(1445,468430992672546863),(1447,1744440747405905885262942849515524),(1448,968384432145875092),(1449,563017030140862524),(1450,6612323053149102333850735174090793),(1453,427889798859579414),(1455,1010189298707624892906248667140),(1458,990891432280555548),(1459,572025877991931983),(1460,37480242601799905253621788),(1461,12839492374438441771036),(1462,68725584339004),(1463,120897230973367289347948574),(1464,8275532634131037903363990971015174),(1466,1416267481562991595131506756624639025998192695),(1467,454914145604223053),(1468,17115636078020264207270655277385433092),(1469,702644013698039836),(1470,2069043492775211508421072492347412),(1471,5963285945831437142463892603076614),(1472,1751952487889862727),(1474,68726724984891),(1475,3278607011270598256519489436786753319976615940),(1480,549493036112388155),(1481,141574414324436284450127576055788496535556),(1483,8117387147078643187766),(1484,5922721126019670882801484392628228),(1485,11732696745459447185438),(1487,15053115190025522962517),(1488,77830991941532481580265816858798378814708060363227142),(1489,15053115172981817532478),(1492,8523409190730717511876),(1494,1482876),(1495,21103259213192929372145870189560504326),(1496,441397847553171506),(1497,9500652770469437436107568274426499716190048403460),(1498,123157449801756),(1499,141574414324542747898042865095279531573252),(1503,1159778963275878535142117317719323794070454278),(1504,1825632291587963895034968969199622),(1505,15369412636),(1506,21102670951508460364754357702486966276),(1511,6166050604727432058633913649692680),(1513,76472860017278949668749340),(1515,9500652770469437436107567669963589908875461050372),(1517,400189345227719233163686481308197662785542),(1518,9500652770470268365874115103216712745535425003524),(1519,778585565934411567406711171688613817108348085493913788422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1877090,get4 s1877090 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1877090 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92620e840106d9 0x8c413a81bb05fa 0x4e419c835503a6 0xc060dc80fa8463) (w 0x1a4c1b6809f0b9d 0xc8616d83d90a8e 0x1a2a193c09f00f5 0x5142888303091a)) (q (w 0x1efc35180530592 0x176c08485df178a 0x8740708327000e 0x7441d78a2d042a) (w 0xd4c1aa82db036e 0x81c3da81330672 0x15404f836c80a7 0x102c56f866d0baa))) (q (q (w 0xb6c02983210812 0x8541a98355075e 0x81c19c81b7145a 0x1560a68afc80a7) (w 0x61c1b6833383e2 0x6dc19c80a5083a 0x68c27843ad8106 0x11260a68af1091a)) (q (w 0x2d7c2888ad70d16 0x6dc16382c50762 0x1a92232c6bd0672 0x123434385110426) (w 0x1442109c1b71036 0x57c34381cf0246 0x43415a8213029a 0x108c17e82f90606)))) (q (q (q (w 0x1194086c6a1036e 0x20c2ed8a1d0112 0x862091c339075a 0x7343c9823f0abe) (w 0x1232109c1b70266 0x15160a68af10b1a 0x8bc0ba804517b9 0x15143438511041e)) (q (w 0xb5410981cf041f 0x106c06782c904d6 0x4b40918bdf082a 0x22419c81b7075a) (w 0x173c3298615143a 0x174c2f880070c22 0x32402a41238106 0x434052836d03e2))) (q (q (w 0x287404481b70672 0x29c202ac0830baa 0x7c40f7814d0b16 0xd9c158820e8193) (w 0x33c10981cf0192 0xb5c02a841f025a 0xd441d483d916d6 0x287434c80890246)) (q (w 0x18442e786530c2a 0x20c2e985f1000e 0x28b410a804100a6 0x1241038339036e) (w 0x33e1b3833280ab 0x2bea075c0eb0e2d 0x20543bd825909e6 0x155449b80eb0efe))))) (q (q (q (q (w 0x6dc0f186870a22 0x9ac067836d0892 0x2b7c531835104d2 0x1af402a84090816) (w 0x2240418a1d0baa 0x28b410a804100a6 0x1241038339036e 0x2f5c0b0848080a7)) (q (w 0x17a418f8bdd0072 0x51402285cf0c86 0x9cc2e985f10272 0x173c30a812d04de) (w 0x4e426c882080ab 0x33c3488054819f 0xe42f2405584de 0x15417c830517ba))) (q (q (w 0xeb409680cf028a 0x22409c826f04e6 0x190c30a85e9143a 0xf6202ac0830b9e) (w 0xd42067c9330752 0x4e419c80cf00aa 0x15650e86990112 0x102456f8a6316ed)) (q (w 0x20c50e85d500aa 0x14c09c87b5039e 0x1240db8215145a 0x12610380410672) (w 0x177c5e082490591 0x14e19c81bb1356 0x524211887b0919 0x177c341869b013a)))) (q (q (q (w 0xb24342864f0c0e 0x12340af82b480ab 0x33e339868704f2 0x3ae0b1815f034d) (w 0x19ac22f81490919 0x93c07582b504f2 0x107406786670c82 0xbe418283030836)) (q (w 0x180c288836d00aa 0x744099821f0ade 0xf2c468805303a6 0xd541d7835307a6) (w 0xc8a029c339040e 0x51c15a816b0356 0x181c14980290d1e 0x15d2075c66d0c9e))) (q (q (w 0x19c4358810d89b6 0xdb400b82b504f2 0x71c07582fd05f2 0x92c09985090372) (w 0x19c43454123840e 0x7c15a848d04f2 0xdb417c8303002e 0x15bc30180eb0a22)) (q (w 0x4cc09181d1043e 0xf2c46880530496 0xd541d7835307a6 0x2e82029c339040e) (w 0x6e411281931062 0x7540b4816d0a1a 0x409b800b03a6 0xd541d783d300a6)))))) (q (q (q (q (q (w 0x14e19c820706a6 0x26ac2008bdb06d9 0xd3c2bc82dd049a 0x174c31681c90a12) (w 0x22c19c81cb0496 0x10045ad40eb8106 0x92c2ea824d0fb6 0xf4c041808b0672)) (q (w 0x72c07583510247 0x3ae0298339040e 0x45c56b83b10a21 0x22c0c3840106da) (w 0x2ba20a3c3390106 0x167a0b1c53d09e6 0x15ea0d3c54104ae 0x41403241b9839a))) (q (q (w 0x594017836d033a 0x3ec5228b7f053a 0x73c10f82250c7e 0x176c10384230372) (w 0x174c31685cf0bc6 0x87c0668afc81f7 0x10043c7836d039a 0xb7416f80fb081a)) (q (w 0x9e416182c505aa 0x19fc3508b9f028e 0x22c4688a1d0ce6 0xce410380eb0106) (w 0x2a4a066c053069e 0x22c336864f030e 0x167c29e874681f7 0x15ea0a3c253034e)))) (q (q (q (w 0x19c4358818789b6 0xdb400b82b504f2 0x22c07d82fd05f2 0x92c0e68133069e) (w 0x1e945b6866f0672 0xd3c066824b039a 0x81c02480530672 0xb744a940fb8082)) (q (w 0x3ec20484050af6 0x3341258133039a 0x1040248053069e 0xdb2066c339040e) (w 0xbf420e80a98152 0x287400382c90c0a 0x3ee041808b0672 0x6e614980290565))) (q (q (w 0x71e26d86830d5d 0x6ac0ca81310229 0x14442ad860701a6 0xa6400e816b0d06) (w 0x28c1b680190046 0x34e164861d0c26 0x34c21185570219 0x1a0432786b10d36)) (q (w 0xea41e583390fb6 0x71c2ba40d387a6 0x16dc0d3410d8a22 0x16d40a341ab8e86) (w 0x43608685550356 0x4320a3c24f1671 0x26400f87c1091a 0xc0c20d841d06da))))) (q (q (q (q (w 0x3ec0dc80d305fa 0xf4c0918133039a 0x3341a883cb0752 0x14c03e808301d6) (w 0x12446880410806 0xc02029c339040e 0x1174507851109ae 0xb1c1d8836d15fa)) (q (w 0x48c07d84011056 0x8c40458083049a 0x14c09c85e10496 0x12410380410672) (w 0xc0c2ef80ce80a7 0xdb402a809f05f2 0x87c2b786030a22 0x7441e583d30266))) (q (q (w 0xd4c1aa87b5075e 0x6dc516821511a2 0x123202ac2070672 0x6545d940cd829a) (w 0xe43df81451036 0x173c2f481b70266 0x33c2b781ce819f 0x33434385110ab6)) (q (w 0xc0c20e82b1025a 0x1f6c17e82f9060a 0x23441e5834f07a6 0x173c30a85d5143a) (w 0x6dc51680550106 0x33e10382150672 0x85404185db08c9 0x28b402a8a1d173e)))) (q (q (q (w 0x34e1038339036e 0x87c3f5820d0c7d 0x28ac2bd812b039a 0x108c16a82dd089e) (w 0x1a840db82070592 0x73c099818681d7 0x3ee16181b7040e 0x51440d819502c9)) (q (w 0x3ec0e682250c7e 0x33434385110ab6 0x34c07582fd0606 0x18540678351075a) (w 0x176c2ea86b3173e 0x1540418a1d0b9e 0x85402488d10082 0x81c19c81b7145a))) (q (q (w 0x65440d405580a6 0x176c31f81451042 0x73c041821f044a 0x28b402a81390f6a) (w 0x12402981b7042a 0x2e1a024c339040e 0x14e1b68895055e 0x1c7c4528b970e5d)) (q (w 0x1dbc498873480ab 0x2a3408180ca819f 0x104206840b079a 0x32e3cf83bd0092) (w 0x31e063809d00f5 0x2e6413c86710c4d 0xdb400b801f056a 0x34e00082fd05f2))))))) (q (q (q (q (q (q (w 0xa45cc801f06d9 0x1a0433686270526 0x7ea075c00101a6 0x262412a80ad0a32) (w 0x1cbc3d386f50a52 0x107c49887350e6e 0xce41a983bd00aa 0xef402a841f01de)) (q (w 0xce4020804906a6 0xa645aa40558196 0x6e40518aa106da 0x20404386dd0496) (w 0x193c5b486270cee 0x32e1a783390d02 0x3ee39e8a090ee9 0x105c20e80eb101d))) (q (q (w 0x189c31980528207 0x3ac336805380de 0x107400981030fce 0x2c841b6410d882e) (w 0x48e00983390802 0x16639f80590e5d 0x3ec0c3c0511262 0x48a0d5c07d0806)) (q (w 0x9ac075868100a6 0x19b4029c3390026 0x85c3a041c78026 0x7ee04086dc839b) (w 0x83639780c50de9 0x3ec0d5841f1262 0x154024804100fa 0x1cbc02f86f481f7)))) (q (q (q (w 0x102c20684030e7e 0x16202fc07d03be 0x2a320d5c73f0b5a 0x3ec206840b00be) (w 0x156024804100aa 0x17e08181bf018d 0x1ce436484e90199 0x21e412c853d0b42)) (q (w 0x1442063c5c50aca 0x7bc2d580fb8b16 0x177c04f81bf06da 0x31c39f841b0592) (w 0x9c4190805f0dea 0x3ac4f6839f0e62 0xef41d784030e6a 0xce41a9835505b6))) (q (q (w 0x2efc14e420f840a 0x17c33b800304e2 0xdb40758b690c9e 0xb6c1d780a5083a) (w 0x81419c835306aa 0x84e2d483aa80bf 0x137c10ac4b108e9 0x14b410987770efa)) (q (w 0x8be04f88e68427 0xbf418180cd0425 0x3ec1174213952a 0x7a41b640fb837e) (w 0x9c40058169053a 0x3ec28885df002a 0x6fe20d83390d16 0x177c00a800b02d1))))) (q (q (q (q (w 0x155452e42319536 0x19dc118814d037e 0x3ac340864f0592 0x83c109841b0672) (w 0xb6c13483bd075e 0x81419c835306aa 0x2534130420f80be 0x1dfc109c5b904b2)) (q (w 0x3b2124c76f0e0a 0x5b40bf81ad025e 0x2acc00a800b001e 0x3ec2af80d50bbe) (w 0x5140a6868b037e 0x185c33b86110462 0x1a0432786510592 0x3ac124841b16d2))) (q (q (w 0xb6c02f820f0e7a 0xce41a98355075e 0x45c57e400b840a 0x2415b400f8026) (w 0x8bc11e86a680bf 0x107c081866d00e6 0x2941b68417083a 0x24c438540d58026)) (q (w 0x9ac15e875681db 0xdb4145826901aa 0x1dd419c8205014a 0x32c1ea896e81ab) (w 0x1dbc29880d506a2 0x105c076873d0eea 0x2c1028339083a 0x35600c8b988197)))) (q (q (q (w 0x3541b6412f8296 0x18842e980a70296 0x19d40a6829c81ab 0x18a4335812f0462) (w 0x6b61628b5f04f2 0x13a428689250b41 0x6fe0a680cd0916 0x1c62107c3a50175)) (q (w 0x93638f871702c6 0x2a6c00381ad16dd 0x9340a68299112a 0x93e009833906ce) (w 0x1c6429e84f314f5 0x7a45cc8025041e 0xec44d585110556 0x1a1c30f8423058a))) (q (q (w 0x3542ef85cf0d36 0x6fc04c806f014e 0xd941a5824f06da 0x14400984030672) (w 0x1bd20dfc07d0e3e 0xfac16840c7818e 0x83c06387af07ba 0x26ac1558a9f004a)) (q (w 0x34c1b6809900de 0x6fc17a82c305fa 0xce41b2834b0e3e 0x31e009807d0806) (w 0x1ce43d385290429 0x5f448441bf8e6e 0x6f431189150fd6 0x28b4125812f16aa)))))) (q (q (q (q (q (w 0xd441de8210825f 0xce438f80c70aca 0x2c06582050a92 0x104024856b00aa) (w 0x17e16b805e818f 0xe7c5b486cf0e62 0x15ac39a89ed0dba 0x77c053806f077a)) (q (w 0x2c03e840306da 0x31c20d84150092 0x15ac02a83510082 0x6f428840cb8672) (w 0x2da402f8a9c83d3 0x1e5202fc1b903f6 0x1554277851103ca 0x19f452e86890d76))) (q (q (w 0xa740b489150cee 0x400480111192 0x19dc097420f840a 0x17c10780d515fa) (w 0xef4063841b082a 0xd9c19c820506a2 0x15ac02a800b0196 0x642097c0410092)) (q (w 0xa7415b816102be 0x1974320867d045a 0x1a2c17182e105ae 0x2da40648145047e) (w 0x1cc54d822f01f6 0x2c09780050102 0x31c20d84150092 0x15ac02a820506a2)))) (q (q (q (w 0x10406583670672 0x1cc4460825a8193 0x27b422b839f062a 0xef406487350b8a) (w 0x124201833906a2 0x1f40ef40c98082 0x32413481bf0197 0x15ac02480550016)) (q (w 0x32c00540c98082 0x15ac02a80410092 0x9ac10b8730825f 0x4bc39a85c50592) (w 0x105402484030462 0x228c02080c70836 0x15410280c9029a 0x7ec54e412f8ad6))) (q (q (w 0x228c0978351103e 0x106c064814d1536 0x10419c800b018e 0x15ac02a82050092) (w 0x3260de882e818f 0x1bd439f8a3b0e71 0x5864948510825f 0x100c02480cb025d)) (q (w 0x104063840b081a 0x14340d181ec8197 0x534066848b09e2 0x9ac5528abc8323) (w 0x101420482c905aa 0x2a741a78041018e 0x173c30f8b990462 0x5340248a9b1146))))) (q (q (q (q (w 0x15ac02a82050026 0x24dc11c40cb8196 0x2320dfc56b09fa 0x4ba0efca9b103e) (w 0x77c0dfc14d037e 0xf341e4864d0bee 0xce40658351077a 0x15410284030092)) (q (w 0x102c204840d0ad6 0x32e02080c7080a 0x3ac53181bf0461 0xd541de83cd0792) (w 0x12419c80cb06a6 0x15ac02a82050806 0x10142058409081a 0x2ec2063c041018e))) (q (q (w 0x12cc23d40cb837a 0x14c4134826b0eae 0x1cc0b0822e837f 0x4c11885df028a) (w 0x1a0c07581618cce 0x102420682c915be 0x1dea107c4050816 0x6fe39e8775037e)) (q (w 0x1b3c0b08ab106d9 0x142428280e3145a 0x6fc59e857b089e 0xce416a826b05ba) (w 0x102420680c70092 0x4c1a780410816 0x1240208339041e 0x24640c288ec837f)))) (q (q (q (w 0x195431a822b02ea 0xdb414e86770cfe 0x18940a1420f95ba 0x92c04681850bf6) (w 0x156c071820f000a 0xb7459e857b089e 0x15402981c705aa 0x10340248339037e)) (q (w 0xd3c02084050812 0x2b405c40538026 0x26a20dfc74d0e0e 0x59c01281bf04a6) (w 0x5d448c818502b2 0x19fc32a86350456 0x2b741b6829d0cee 0x1024206807d06ca))) (q (q (w 0x18a108c21b0816 0x61401381670036 0x1864115812b1232 0x2342fe85f90cb6) (w 0x156c0718211000a 0xb7c59e844f0af6 0xce416a826b05ba 0xd3c020840d0092)) (q (w 0x18a00dc2050026 0x5d448c818b008a 0x6240a140278456 0x50e48c84da80c7) (w 0x59c0ac817509b5 0x9c2bd80630286 0xabc2ad844f0256 0x1cc1b68511055a)))))))) (q (q (q (q (q (q (q (w 0xce42ef806f0102 0x4c336840d0092 0x197431a86290bea 0x2b7c34182c90c3a) (w 0x15400d86810d62 0x10141a78053040a 0x2752013c0410812 0xaac1d280270526)) (q (w 0x81402a801b0cda 0xd941a5801300a6 0x110c03e85490672 0x6e02084050812) (w 0x14c41a883cd12dd 0x6c4fc873d0eea 0x6e06380490672 0x18e2013c8730e29))) (q (q (w 0x189422f85110416 0x2cd45b680630c3e 0x4c02a81c70762 0x124069824b000a) (w 0x2eda029c3390082 0x1cc1b68511055e 0x12419c812300de 0x117c28840638026)) (q (w 0x2a6413c80730cd6 0xce40e383b100c6 0x4c02a80490082 0x1bc200406380a6) (w 0x14c0318b5b0247 0x14e19c80130082 0x7c031c0171731 0x2a845aa812b86da)))) (q (q (q (w 0xa741b641438496 0x19ec0a1812302eb 0x108c34d869d0c42 0xb1413582dd1046) (w 0x10419c80530586 0x4c1a780550092 0x374071811480a7 0x8842ec81950af6)) (q (w 0x189c0be85fd011a 0x8c5cc816b0c3e 0x28c1b68019003a 0x7601380050496) (w 0x88455e87eb00c9 0x43c56e8b930baa 0x15ea011c06f020a 0x1a24288855b041e))) (q (q (w 0xa7404080730cee 0x74011836d001e 0xb5413582dd05be 0x14c20e8417021a) (w 0x10419c834f0026 0x12400d802700aa 0x189417e812a801f 0x2342fb85fb0c9a)) (q (w 0x2a5200ec0050002 0xbf457585ab138a 0x48c54e836d00e6 0x177417e80a88047) (w 0x2dfc31686330c9e 0x8c00180090022 0x1b4a00ec027003a 0x107c1264023938e))))) (q (q (q (q (w 0xea41e9801d00a7 0x154007835107ae 0x6c02080490672 0xdb414981ac801f) (w 0x10419c80a701d6 0x136a00ec2050092 0xec42b98b6d031a 0x177c35982c90082)) (q (w 0x216c54f40a9803a 0x34c1b689ab0132 0xce404080a905fa 0x81403e80410092) (w 0x2a6009834f001e 0x199c12882090aed 0x2a541d885110d0e 0x208c0c68a1881bb))) (q (q (w 0x51406e84150f4a 0x2a740398a9b045e 0x1b3c1b682fd003a 0x12402083390152) (w 0xd3c00782050036 0x1a0c07d401d8026 0x3ac16486850bbe 0x84c3bf84150836)) (q (w 0x7439e87050ede 0x31c02080490672 0x4c00782050036 0x19ec0a18160803b) (w 0x1a7435086210d12 0x2a600984230d36 0xb7405488230e39 0x7416182c504d6)))) (q (q (q (w 0x31c02480410672 0xd3c00782050036 0x740298040803b 0xf4c124873c803b) (w 0x1642054c3a9152a 0x2a740f288c90332 0x52c35d80fb0a22 0x17fc0ef86810d06)) (q (w 0x155c1eb83d30fb6 0x8140248339173e 0x50a06ec0410752 0x20404381fb00be) (w 0x1a145b486290cf2 0xd441d480490592 0x1cf2075c0410672 0x1dd407583d51786))) (q (q (w 0x12402080a901ba 0x741a8801b018e 0x3e19c800f040a 0x104007841b0499) (w 0x6e2ad81e8801f 0x3e0208053001d 0x15cc2bb822909b5 0x2254356891b0a0a)) (q (w 0xb24336864d0bbe 0x113c071857a803b 0x20400e82d505ba 0xf2c02084050812) (w 0x7619c89f90026 0x17fc44a806f0119 0x14e00982c90cda 0x2a637a87b30e7d)))))) (q (q (q (q (q (w 0x15ec10d81d70e76 0x27e400e805305ba 0xce410280550796 0x3c03e80490a92) (w 0x10142058409081a 0x189455040dd8082 0x2a742fd824b1422 0x3ae0248339011a)) (q (w 0x75c054c0a90e5d 0x15ec10d80eb168a 0x4c00e805305ba 0x12419c83cb13f2) (w 0x1024206800f00fa 0x37402084050816 0x740c0873c803b 0x7603e80c70092))) (q (q (w 0x86c5b64053804e 0x1f40208a9503ae 0x53c031836c81bb 0x18e31085d30532) (w 0x10421182c501b9 0x20404380630d36 0xdb2031c3390092 0xb0c17e80d30246)) (q (w 0x74031800e81a7 0x21c1eb835101a6 0xce4020804900a6 0x732031c0490152) (w 0x1c7c38a85b9114a 0x124031810d04d6 0xd4400e80410806 0x18e19c805307ae)))) (q (q (q (w 0x106c2ab8b3d038d 0xd44031841f082a 0x124020833907ae 0x2f0c38b406380a6) (w 0x1cbc452873e8153 0x1b2415940d38152 0x2e41cf80250e62 0x1cbc37a80ad017a)) (q (w 0x2cf40e380a90e6a 0x107c20a841b0aae 0x104024806301a6 0x74007847f00fa) (w 0xc0c0c8406380a6 0x6b421140d3819a 0x7406982fd0522 0x2e7c06a86b50d36))) (q (q (w 0xf5c1a880410bbe 0x228c024881f153a 0x18c007814d1536 0x2eca069c33900a6) (w 0xb7c083811300b6 0x7cc44a836d05aa 0x10419c80a50206 0x228c024881f153a)) (q (w 0xd44069814d1536 0x228c40f8a9d07ae 0xce4031814d1536 0x14e029800f0092) (w 0xe7c04c88950ead 0x2e6401280c30172 0x207c45185cf0c3e 0x1dbc102814d1536))))) (q (q (q (q (w 0x3c00e805300aa 0x31c024833900fa 0x7604886da801f 0x12443680a90e15) (w 0x24dc1304053801e 0x9641a983cd1246 0x1dfc005840d0e0a 0xce402980550e7a)) (q (w 0x3c06380490082 0x14c005805480b7 0x104007805b0816 0x28c56e400b8092) (w 0x14e452870c801f 0x70c47840558e3e 0x1542ab8b9f1046 0x10419c835111fa))) (q (q (w 0x156040800b0092 0x8aa02dc2171059 0x26b40df40639616 0x59c012840304a6) (w 0x181c463891d09d2 0x15ec23584d71556 0x1174288855b00c6 0x1bc039836d15d6)) (q (w 0x17e432e808d000a 0x9bc1398adf0592 0x102c20289f904ea 0xce41b2840d0812) (w 0x1f400580410092 0x2aac53540a980aa 0xbf45758607018f 0x135c1258add06da)))) (q (q (q (w 0x15dc2bd855b08d6 0x1784024804116da 0xce41a882751056 0x156c03140d38016) (w 0x2bac22e851101ab 0xdb4046800500e6 0xb2400785f90cba 0x2a7206eca950d0a)) (q (w 0x118c125851100e6 0x3ae1d88b3508d6 0x11ac32d80d50ae5 0x23412585fd08ce) (w 0x10741b6806f0246 0x34c07580dd05fa 0x1540208049004e 0x9d441585e10152))) (q (q (w 0x9e005833906a2 0x118c04680730a21 0x155c5cf88230bfe 0xce41a88275004e) (w 0x15400580490082 0x2ed439a40278f3e 0x6740cd811480ab 0x23b2054c94b02ca)) (q (w 0x4c405480d3835e 0x11745bf8aeb0056 0x1cc0388511128a 0x19241b6808d000a) (w 0x3c2fc862f0c3a 0xea454a86850592 0x15b40ad80551606 0x5e45e7400f89ae))))))) (q (q (q (q (q (q (w 0x18643258039025a 0x17e44a285ed0c8e 0x92c0b585f70bf6 0x48c00f8017011a) (w 0xc1420e836d00de 0x2c0c00782fd05f2 0x3e26b815b00aa 0x18dc3f38661028d)) (q (w 0x18b4319862f0c1a 0x143422e819316fe 0x4409d8b2b103e 0x3c00180010012) (w 0xce441b856d09ae 0x2c0c1e980410752 0x2c1e583d700aa 0x9c1a7815b0092))) (q (q (w 0x4c402181148007 0x15c02e8114801f 0x3c460802b02d6 0x8ac0bc82091292) (w 0x17d431a865d0c3a 0xbf45b88aeb152a 0x14037807106da 0xf4c02083a90672)) (q (w 0x4d4236845d0a1a 0x2c0c1a7857108e6 0x9c1e583d700aa 0x3e005815b0092) (w 0x40400f801702d5 0x8ac096836d02f2 0xbe4182841d0072 0x191c32d861905fa)))) (q (q (q (w 0x17f42fc864d0bda 0x23454e85f70bf6 0x242c2398135001e 0xea419c80030ae2) (w 0x15458183d30082 0x12400583cb07ae 0xe013834f02b6 0x5940cf819b0e91)) (q (w 0x34c007c55711fe 0x135c4a28b7f0056 0x13bc2c8401f906e 0x4d411581790412) (w 0x2bac00f857108e6 0x1cc1b6851108ba 0x1aec2ab800500de 0x11745bf401f8d02))) (q (q (w 0x400480111656 0x1974324801f011a 0x106c5cf86350bfe 0x1041d483390006) (w 0xf5c02a8b0307a6 0x56c024800b0796 0x18fa000c027069e 0x135c28881c1018e)) (q (w 0xe22e846f0ada 0xc7c03d80ff00c9 0x15d401781a50a12 0x524031816b118e) (w 0x11740028179123a 0x156c5c88b84803f 0x11ac01c801f0c0e 0x2bac22e8003026a))))) (q (q (q (q (w 0x19742f7868d06da 0x1a04326809d0bce 0xea454a86850592 0x140ad80551606) (w 0xbe2b688f0803f 0x982021c5cd00b5 0x10c2e682530466 0x10741b6809916f6)) (q (w 0x104201801f05fa 0xd54137827507a6 0xf5c02a83390002 0x12423080270796) (w 0x268c370401f8016 0x21ac02185b5042e 0xa2c137846100aa 0x175459680a306da))) (q (q (w 0x100c19c8a950d0a 0x2c13a80490082 0x10045968b7c8087 0x10c17e841d06da) (w 0xf4c02083a9003e 0x41aa826f04ea 0x9c1e583d70672 0x11ac001401f8016)) (q (w 0x1e4031836d0aea 0xe22e85110382 0x205c0cc8b2f0c7d 0x119c007815902ca) (w 0x1e401785110aea 0x140018aeb06da 0xe34086bb0aae 0x14442ba820b0385)))) (q (q (q (w 0x177c125846708d6 0x2e7c31a865d0006 0x9bc00f841b0aae 0x2c0c000835504ea) (w 0xea41eb83d300aa 0x10419c80270796 0x6005815b0092 0x94423182090af1)) (q (w 0xec420a866702c2 0x5345758b71082e 0x1454d822f028a 0x20ac1a985e1040a) (w 0xce4005800106a2 0x5aa001c04105fa 0x6f40f981350f96 0x28b40a5824b0032))) (q (q (w 0xc0468a9d0bf2 0xd4413a86cf06da 0x814024833906a6 0x2a52001c00b0002) (w 0x3e50c8607047a 0x9bc00781351281 0x5140a682fd15d6 0x27c54d822f06da)) (q (w 0x17841028339000a 0xea41e5800b0002 0x29140f3401f8082 0x118c26b802f0036) (w 0xe431e40278baa 0x17ac2ba8bdd0456 0x14142ea86570c8a 0xdb4096802708de)))))) (q (q (q (q (q (w 0xbe41828303083a 0x175430c87db05fa 0x81402083390496 0x1241e580010bc2) (w 0x9bc13a8003003e 0x14242ba40278016 0x4b45d9819503da 0xbe4182841d028a)) (q (w 0x1f6c31d803900c6 0x17542f586190cae 0xf2c2f082050082 0x9d4001801f0092) (w 0x6c235813504de 0x4005802708ce 0x90c54a402f8672 0x7cc17e8b75001e))) (q (q (w 0x28b40a5836d0a12 0x4d4233802f014e 0x17841028339004e 0xea41e5800b0002) (w 0x2542013c0410006 0x10419c800f0d72 0x2c00085e1040a 0xe60968060805f)) (q (w 0x10e31f89090c36 0x191c30a8039035d 0x86403b86110c16 0x10741b681eb0086) (w 0xbc17e82f9060a 0x3409d881f028a 0x143422e8a9d0012 0x92c2b684d70ae2)))) (q (q (q (w 0x814024847308e2 0x7c02083a90796 0xce401383550006 0x17da006c00b0002) (w 0x1b3c046836d1702 0x9c1aa800d0022 0xce400183a9003e 0x42f080490082)) (q (w 0x51457640038016 0x6c006ca450c76 0x1754102846309ae 0x1754102800c803f) (w 0x14141148578801b 0x7c110846f001a 0x1a12006c2050496 0x1042f0846b166a))) (q (q (w 0x204043800d0baa 0xf5c415835110e2 0x400583390006 0x9e1eb857a803f) (w 0x39c5d9819501d1 0xbe4182802701c6 0x175431d8145003e 0x6c09a82050082)) (q (w 0x21c006846b08ce 0xd4441588710102 0x400183d70672 0x394516401f8016) (w 0x21c006846b003e 0x21c441583510102 0x81419c800307ae 0x296a000c00b0002))))) (q (q (q (q (w 0x2a3447b81ab046a 0x103420580df04a6 0x1e7c03e88510007 0x402084030092) (w 0x100c001400d90e6 0x7e0c3815c8007 0x63c18f894302d9 0x11409a8a0f0d8e)) (q (w 0x157c46381491556 0x117409685110b12 0x179c2fa861d0d1a 0x1a14164864d15d6) (w 0xc00f841f082a 0x1cc037836d05fa 0x341a9807d0102 0x100c0248339000a))) (q (q (w 0x9bc13a80010082 0x1cf2006c00b04e6 0x37c2dc818100b2 0x7e0018403019e) (w 0x1d2c3b280ad11d1 0xe7c44c40279262 0x9c397882d0dea 0x1a142ea8b2d019e)) (q (w 0x161c20f84150836 0x9cc0068003003e 0x124020836504ea 0x1f4000800b08c2) (w 0xce41a8833906a6 0x27c5bc81748007 0x65431f400d800a 0x6f40f9813516aa)))) (q (q (q (w 0x52c1258b2d06da 0x342ea80a7145a 0x101456f86810cf2 0x28c2006c2050812) (w 0x7e491826100a2 0x7c013c12f0e79 0xbf45758417082a 0x2041b6814d0476)) (q (w 0x1404f8a9b045e 0x1610284030672 0x5340648b9b1611 0x7e102845d11ca) (w 0x7c01389310491 0x1a12017c4030672 0x1984017841d082e 0x197c017403984e6))) (q (q (w 0x6540078637082e 0x7cc09a82fd16aa 0x92c596836d037a 0x17540538a2d0296) (w 0x1410280390cf2 0xd441398275001a 0x2c19c83531056 0x10402480010006)) (q (w 0x4d41228ab2805f 0x52c12581bd03e6 0x1a142ea80a7145a 0x1401784150836) (w 0xd4413a8273001a 0xc10283531056 0x2c02480410672 0x6ac39e40038002))))))))) (q (q (q (q (q (q (q (q (w 0x1240008403175a 0x24c407740058082 0x124002841f041a 0x9a002c0010082) (w 0x298c333801f16ca 0x1034204840b079a 0x420180490672 0x140208003077a)) (q (w 0x7ec1aa400d8016 0x1d5c2d18293003f 0x107422a836d073e 0x1dfc12485b9014a) (w 0x100c19c8b651262 0x2c002804108c2 0xc1de800d0766 0x8a013c0490002))) (q (q (w 0xc54398882d1182 0x1444f68457073e 0x100c013873d0e7e 0xecc00584610082) (w 0x400183bd001a 0x45d640238092 0x2da40af8932804f 0x223402f81fb1536)) (q (w 0x1cc441681b9056e 0x27b422b839f062a 0x9c39a873d0b8a 0x423084030092) (w 0x81400183a9077a 0x106c006800b000a 0x1f3a000c0410046 0x438440038466)))) (q (q (q (w 0x6cc3f086f2800b 0x2e00087090b6e 0x360db82031459 0x8e17e82f90561) (w 0x1c7a013c00d1439 0x20ac387400b8016 0x1c5403e885f0672 0x2c002840d0f3e)) (q (w 0xd426782c08017 0xe65048716805f 0x6cc38b84c302e1 0x26e2005c00b000a) (w 0x16b436d86f3046e 0x9e19c80268083 0x73a021c91b02a9 0xe7c05f40458a12))) (q (q (w 0x14624181568093 0xafa022c0450aed 0xba02ac39f006a 0x13a42d0402f873e) (w 0x16626789be80af 0x1b6a02dc7af0e39 0x16c00583d71346 0x176385800b077a)) (q (w 0x1b141218225001d 0xb2410180270f36 0x8bc0688326801f 0x74c1aa80150baa) (w 0x80c00681b7004e 0x14c02fc6130672 0x102453183c90d0a 0x103400583cd0752))))) (q (q (q (q (w 0x28741aa406180ba 0x2a5421182db0d42 0x17c34a40638752 0xea40318b6b0d32) (w 0x1c5202fc339001a 0x187c0a0406180c2 0xac400c806280e3 0x2cc2011c023056e)) (q (w 0x6c44454063873e 0x1f9412c87e10b42 0x1c203bc6f90b72 0x28a43da85cf044a) (w 0x8c1a7826f04e2 0xea454a82f90406 0x27c505807707a6 0x2a5417e836d0132))) (q (q (w 0x3422183a90002 0x17402983d30672 0x1403084030016 0xea420e800e8047) (w 0x110c005802307a6 0x3e02e805300c2 0x18b4011c0510a21 0x20c01385d30d4a)) (q (w 0x8f416d83550116 0x2da40f8836d0486 0x17c20e80a50f36 0x2c1d48001001e) (w 0x3410180610886 0x17402981b70672 0x14442338140801f 0x177c2e786a50c3e)))) (q (q (q (w 0x8740708223064e 0x1ed40e88355002a 0x6dc007808907ae 0x1740298203001a) (w 0x2c1d480010672 0x3e179803c8017 0x48a005c00b0e3d 0x9bc03340518116)) (q (w 0x1e2404c87ee80bb 0x18603e8a4680bf 0x15241b2834b0f3e 0x1c63c480990886) (w 0x177c23381970a21 0xd5400a810900f7 0x2e403e87b50d8a 0x2060db82ab006a))) (q (q (w 0x19c146805d14fd 0x1cf410180810eae 0x1041b486ef1682 0x264052809f014e) (w 0xce41b2834b0f12 0xf341e584430a92 0x2c029800500e2 0x74453b807a80bb)) (q (w 0x1c32033c35503a6 0x9bc387405f80be 0x2e41a880350072 0x26419c879f00fa) (w 0xf5c36d40718f12 0x1c41de89a300b6 0x16e385800b000a 0x7a038c5590769)))))) (q (q (q (q (q (w 0xf1c19c828d022e 0x14442338602803f 0xda400a856f078a 0x744468835306aa) (w 0x17438a407b8f6a 0x1c5c25a87188103 0x1be42188076810f 0x2b5c2ac851080ef)) (q (w 0x1f6c1a8882b022e 0x1c240248077051a 0x175404c80a506d2 0x14c0db800d0f12) (w 0x1f400580010672 0x20402d808b0106 0x294020871c80ef 0x22403b80530f12))) (q (q (w 0x17a020c05b0016 0x6dc03d40778016 0x2c19c80770406 0x176020805b00ba) (w 0x540c28067157d 0x1ed40e8835306aa 0x6dc0068789013e 0x10402e805f0406)) (q (w 0x16c00580010672 0x10650587568017 0x27c2005c00b0e3d 0x914011405b8b8a) (w 0x8e0f781f10b16 0x25a2001c5cd0005 0x17600581d7160a 0x16ac288405f80fa)))) (q (q (q (w 0x21b400e805c80cf 0x763858bad00be 0xaca02ec19f02ad 0x17e13883550012) (w 0x19a03bc27115c1 0x19e19c8557078a 0x294a03dca0b0e81 0x216c15b40818d0e)) (q (w 0x27620f86f2811b 0x2c20f80c50de5 0x45c0dd80668153 0x2a4386406784de) (w 0x22c2ea87da8153 0x3161aa83510106 0x19c0fb807b0e85 0x26411d83c50796))) (q (q (w 0xbfc0628557167a 0xce41b4802112ce 0x20c045881080f7 0x1e941a98a21107e) (w 0x259c01081a300f6 0x155c3c2878906d2 0x2a400e800b0672 0xadc5e9804080f7)) (q (w 0xb4c16b89390506 0x26442c98ba30a0a 0x1242ef80b9004a 0x224045828b0042) (w 0xd541b4807d0106 0xce41a587890132 0x1ec054801d0016 0x31e52f87188083))))) (q (q (q (q (w 0xd52067ca0b0e1d 0x3463c4809900c2 0x152419c83650696 0x3da020c0410152) (w 0x1a5c4e8800f801e 0x1b7c1de80b90062 0x2641aa807d0112 0x2a400e83390f12)) (q (w 0x34403d80410e96 0x152419c83650696 0xa4406340418152 0x2641b480cf0132) (w 0x31e05483390f12 0x1041378291010d 0x2a419c83690516 0x1b842e189d28083))) (q (q (w 0x3463f680878eae 0xce406888250e29 0x31c03d801d0082 0x42c1da40418e1a) (w 0x2ebc03b8ba30a12 0x20c1a8826b15aa 0xd4c1b48021143a 0x8402880cf0672)) (q (w 0x2c3c4809906d2 0x10419c83530152 0x2640304051803a 0xd941a587890f3e) (w 0x10405480510a92 0x3141e280668083 0xce456a8557167a 0x4020870880a3)))) (q (q (q (w 0x1a1c5688ad88083 0x8fc31b8a170a22 0x18b431a819b0b16 0xa4401181f103de) (w 0x6dc101833906ce 0xb5c15840678836 0x177c03b82c900f7 0x19c1b6805f013e)) (q (w 0x10419c800d0002 0x2c20d8415003a 0x1444241829c80bf 0x7bc319858b0cfa) (w 0x106c1b3802303e2 0x155c5678a1e8047 0xf2033c1b70406 0x1b8411b80f713be))) (q (q (w 0x2da402482d30eae 0x110c1de807d0112 0xb6c00a880e8153 0x2a4062c35503a6) (w 0xdb404c809f00ce 0x105420d805f0046 0x340db82030002 0x10400e800b0672)) (q (w 0x2abc12284ee80cf 0x2a635e8b691746 0x17640d805d0b29 0x18ec032817f167d) (w 0x174122823f0342 0xb5c17182b7005a 0x178c316812d0152 0x173c2e985f30c32))))))) (q (q (q (q (q (q (w 0xd5404580270baa 0x2b5436181b70002 0x7c00580510522 0x27c19c800d0f5a) (w 0x10400e82030f12 0x1dc2ef8080803f 0x7c016c27104de 0x6dc0058ad50522)) (q (w 0x27c3d68339001a 0x7e020801d0f12 0xd5403e80490e1d 0x18ec1228ba280a3) (w 0x540c285df0baa 0x28a40e9805d907e 0x7c028834f05b6 0x1eb43c48099013e))) (q (q (w 0x340db820300ce 0x7400586c30672 0x31200fc4430082 0x26404f80351402) (w 0x17c3a7802306da 0x420584150836 0xce400681b70406 0x7c020801d0016)) (q (w 0x74416d805c80a3 0x1840db835503a6 0x1eb43c48099013e 0xd941a5801f00a2) (w 0xce400682030a92 0x7e020801d0016 0x2645238049010d 0x2e7c03b802306da)))) (q (q (q (w 0xd941a584150836 0x6dc10180010a92 0x22403e83510016 0xd4c041800d004e) (w 0x740208339003e 0x1e9411f86588003 0x277c00740238f0a 0x1d5c44e89d1046e)) (q (w 0xd2c52380490dc2 0x1174529400f80fa 0xb5451782790592 0x8c007844705ee) (w 0x1eb43c48baf0132 0x1754339867f0002 0x20c044808b004e 0xd9400f835106a6))) (q (q (w 0xce400681b70a92 0x14020801d0016 0x1618684948003 0x2932005c0010e35) (w 0x94159400d8b7a 0x170419a845a801f 0x7e1e58a74803b 0xd42011c53513fd)) (q (w 0xcc43f94027927e 0x11e2017c02f00aa 0x1342020c4e104fa 0x72c23840498746) (w 0x124a028c51106aa 0x86c470405589d2 0xe8400780c080bb 0x225c04c829104de))))) (q (q (q (q (w 0x17e1128662801f 0x1334030c1b302e1 0x1da2033c00b00cb 0xa2c02a408190c2) (w 0x42400a835480ab 0xa641b6401583a6 0x1442aa8026810f 0x9e19c845d04de)) (q (w 0x1c7a028c9d30dd1 0x12438740a98a6a 0x3161d187c48093 0x6dc56440c78e46) (w 0x4dc5e240cf8402 0x27c053801481a3 0x33c10081b70672 0x1b841d180bc802b))) (q (q (w 0x6a40bb40cf80fa 0x22406788010172 0xdac04c801500fa 0x102c063814d0402) (w 0xe7439240c78672 0x7c2067c0c70e46 0x8040a681b7002a 0x21e053808681a7)) (q (w 0x804069807d13f5 0x31c3aa80cf029a 0x31e0db80670a92 0x1c94430800f1301) (w 0x8042a28368801f 0x26741d08714819f 0x86c1de85810a32 0x34e29081d106a6)))) (q (q (q (w 0xa4451a80cf001d 0x3e0338339018e 0x1ca4392853715fd 0x6dc19c80d2818f) (w 0x32063c0c70402 0x146429b86eb046e 0x1daa006c52115fe 0x224290800d1376)) (q (w 0x45c1b4400d818e 0x27c1a98355077e 0x102c3c483390816 0x298c0168350818f) (w 0x102c0db833915a6 0x1e240538a1d0106 0x19c006840b018e 0xe743a9400d801e))) (q (q (w 0x1d542a685370ed6 0x1c8a016c5210a92 0x1e22063c729097a 0x1c3a00ac40b002a) (w 0x26405e80d38746 0x31c00a807d0f12 0x3c006802d0816 0x134c34f400d80ce)) (q (w 0x14ec3a3400f8a2a 0x267200ac54b136e 0x31e29d802d81a6 0x148400a84b70e31) (w 0xc744604015801a 0xe8c29d874081a7 0x221206ac5510a96 0x28cc29080d5018e)))))) (q (q (q (q (q (w 0x31e00a800d0816 0x14ec3a1839d0e81 0x3562a48755133a 0x1d0c588888710c1) (w 0x1da206ec0d50e42 0x1c942a58b11097e 0x35406e87bb0a76 0x19c2908015018e)) (q (w 0x4e4237400d801a 0x13fc2a8401588ba 0xe8c11b88010f56 0xb429a87590de2) (w 0x1dda063c5210ad6 0x12dc3be80270b76 0x14842a58089018e 0x31e11b86da804f))) (q (q (w 0xd2206ac4ff1001 0x1b6c3b6856507c6 0xd2c01380c70a42 0x9e054808906ca) (w 0xfe41db84f90b35 0x14843e185a70eda 0x134c00a40c78aca 0x1544262877714fa)) (q (w 0x2b1439687590746 0xce401685190a6a 0x35406340158a42 0x2bfc290854b0f86) (w 0x263c2dd8716818f 0x19c01380150672 0x1f12006c00d0152 0x8d400ac7310f92)))) (q (q (q (w 0x152452d8014804f 0x342a48027005a 0x12dc0f08738802b 0xce440c8734804f) (w 0x9c0ee802d8522 0x9e57f85210a96 0x9e01381d70e7d 0x1cfc01684b70e71)) (q (w 0x9c054c23500cf 0x9e290854b15fe 0x277206aca790e6d 0x11843d340dd8132) (w 0x15fc2c083bd01aa 0x1464290856b06f6 0x37444a40df804e 0x11da016c339005a))) (q (q (w 0x37625f84610f4e 0x8d439f802d0e71 0x9e013853701be 0x152c29081d900cd) (w 0x152c57f80a90a42 0x296c06a402d8a42 0x14842c083bd115a 0x2232016c02d0a32)) (q (w 0x1f4016823501ba 0x14842b58015004e 0x14d40634015801a 0x8d438540278696) (w 0x3400a8027005b 0x1fa4334400d8b7e 0x13d4249401583aa 0x3424d884a804f))))) (q (q (q (q (w 0x2a629b871880cf 0x154402483a30e45 0x2a424f84a10936 0x12603385bf001a) (w 0x1dcc054c52113c5 0x1d42063c5370936 0x154425383a30152 0x1c9a06ac49b0b7e)) (q (w 0x1cda06ec49b0152 0x2a402889f1109a 0x126c06380d501ba 0x1242df8067001a) (w 0x144054808080a3 0x36006849b0092 0x137c024c4b108ed 0x2a033c52900a3))) (q (q (w 0x3438d400b801a 0x2061038708801b 0x12ac38b852913c5 0x2c054c49b0e12) (w 0x2c24d8061001a 0x3654887768017 0x1c24387803502e5 0x9e1508026806b)) (q (w 0x272a063c4e30a05 0x128448f40d589ea 0x34606881ce81bb 0x1c4206fc133039d) (w 0x10cc1a340e18126 0x396056870c81c7 0x9a020c4c10081 0x128440e40278972)))) (q (q (q (w 0x35625c80d481cf 0xba074c4a515e5 0x544419402f873e 0x3be24f8a8481d7) (w 0x23ac393849d0e51 0x206402a859481f7 0xb9414140558816 0x127438c40ff8572)) (q (w 0x13cc45d41018e2e 0x4e400a41038e3e 0x1b6c1f98710802b 0x41e25985c6820b) (w 0x14ac272828108f9 0x874111863e8213 0x43e1728284821b 0x156205878d00a9))) (q (q (w 0x253c2aa895f03fd 0x4cc3df41138aaa 0x23a08ac1b70272 0x1b2a047c5cf0bee) (w 0x2c02051c5d50146 0xf0c49741178682 0x206a091cab5089a 0x2f2095c245028a)) (q (w 0x29c47a412d872a 0x4c610d86a8825f 0xc242b3832d05a1 0xe541f387d108b6) (w 0x1f4466413b8b82 0x50e29580150d52 0x51e354886303a9 0x52603f80850bb5)))))))) (q (q (q (q (w 0x4320a7c13b0e29 0x53c388410d8292 0x21453b41498016 0x7540dd8276829f) (w 0xf7c1a2835882ab 0x15c43741578a56 0x5660a68a0c80af 0x5c426785850e1d)) (q (w 0x1c220aec7190366 0x1034052815d02b2 0x57e10187190de6 0x1c5c27c8a650069) (w 0x1e742d082ab04d2 0x10dc2b38157140a 0x10fc168871907be 0x14c4b9815f04b2))) (q (q (w 0x12e418582a682af 0x22d40afc1030932 0x161c29e84f30aca 0x566052815882c3) (w 0x14c20680a502b9 0xa44391415d8de6 0x1034052836f02b2 0xe6438c86f300a6)) (q (w 0xd940b0815d0102 0x1c5c10d814282b3 0xf7c1a28a050eda 0x20438480a905a2) (w 0x96421f89730a56 0x168427c81708287 0xb441ef84370f3a 0x25cc21f81430366)))) (q (q (w 0x2941b7414384b2 0xcdc285836082bb 0x5ae100870882cf 0x5b629583f313ad) (w 0x4320b9c2690d3d 0x6dc09587b5025e 0x107c123879882eb 0x2c2c4824177814a)) (w 0x39c58e8a0f04da 0x5e622e84a90272 0xa44257887d019d 0xcf829a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,123707206213789),(2,1108013067185864904),(3,220453289377796),(5,16979255381),(6,9371972902526926135401),(7,5192923322692562553955805833895977),(10,5192923322689463487415883728756756),(13,563003834994483255),(14,1139534415548579985),(15,38388006895679902000422967),(17,140204444647656),(19,15503843529),(22,16980090932),(23,140752589496489),(26,15569846312),(28,12147916900),(32,15369609417),(33,727940178971584252433408524311),(34,4612100382582213353508),(36,134156258173157),(40,139104597369061),(41,2089014),(42,8560329651540653170750),(43,5192928275057256392261615642787862),(44,9445795938959898312873),(45,139103321890985),(46,11811676221),(47,38085775287639561577283614),(48,1900713),(49,1013431976714641553),(50,2039977),(51,16980435173),(52,7674764365754650468494),(53,114358941237384),(56,4612109407376003186714),(59,27203967239142594794635270),(61,3837341644433029382212),(64,92367097372725),(67,463918595878346759),(70,5534689812037690269764),(71,3099179116718851145732),(78,86869942198359),(81,119989355976491104821460996),(84,139099496194153),(89,14429905055),(95,972888031773245588),(98,17181909193),(99,9445872504002324308144),(100,3615931166055868063782),(101,441397847553171511),(102,4058752127206894788649),(103,314473343784951064844527116329),(104,21102711521279730130532656992615546886),(105,3837359656632179826705),(106,135255434059977),(110,486445391383175204),(111,2213861519564692889641),(112,10537312340),(113,1148538315932745878),(114,10671546422),(115,463926291520200745),(116,4464575966839121977352),(117,3837386668883222863919),(118,2072628),(119,495452590638293065),(125,1035953269896061033),(127,116562259927237),(128,126459139006569),(129,15571148926),(130,139103052660764),(131,127008962683081),(132,139103590588621),(134,2250741493063529701382),(135,125358352957637),(137,9261305957129955033175),(138,14456530972583881000257842599520518148),(139,51682885427219),(145,119688342051743856322674717),(149,4685725226541485776937),(150,123709353541780),(151,3209985700644520271879),(152,57125582354459509609898025),(157,16980386005),(161,77380661434341673436913717),(163,36558151411953467799060793886410874916),(164,16979329111),(167,3726494533608875991045),(170,13958435597155716033786825627538849798),(171,42540468506033420191862965844671389749),(172,42540468506029491072021055878090907701),(174,423386198426705951),(175,9076870067984973611134),(176,1153061709319823574),(177,17114652901),(179,604181237950323944081884602404),(181,92362802389045),(182,1153060609606721693),(185,7268503610982702424105),(186,21103948820067586355157589001503014941),(187,572004985190408223),(188,168800160655560004998178138048258080391209),(189,4575067281746364317724),(211,1153061709118423223),(237,7010609525357037142164),(267,140752589668553),(288,16980418756),(293,31435281412775142526058503),(294,8456552548),(315,25390246441303524251942918),(324,586853704731496090487578239174),(350,1031448023216472260),(356,224306412503116),(358,1135030266232471708),(372,9445872495206566863053),(374,1153060606586691772),(397,563003284902903825),(429,990910679573102740),(430,544758907139085352216846114964),(433,544969643463712790),(442,999917878962077846),(448,1031442526463664276),(449,1121518367436087446),(452,9187491976835109216406),(462,16711950537),(509,134154714316981),(510,5111771402567281864138860839272596),(512,1992383480595044417540),(542,1148536666665402527),(544,9371954918371362455710),(587,140203236450505),(650,1153060608667254972),(680,140754200363224),(681,4649079455616703496238),(686,3763586205431351590988),(705,16376045725),(706,463922444504735766),(720,1153061708313116862),(722,631423777755100336306609701014),(727,17114800357),(728,140204444647649),(739,127558718496969),(744,436895898602283028),(746,218254266122244),(747,3394583746320766631956),(748,213858904293420),(749,222652312633348),(751,224851335888900),(752,563007134804648013),(771,3320765255823988736044),(772,3350807),(785,3252517),(791,3252519),(795,216057927548972),(797,217707194990636),(799,222105241501740),(800,224854020571180),(807,216060075294796),(817,4648863266889523363870),(820,32644834507256671550906388),(822,30226466255621554296102916),(828,3252551),(834,217709342736460),(847,3984965149812410720297),(852,31435797858561011640344617),(853,1026930674324283433),(859,1783494729120989230),(863,73752777004220180550230217),(864,4464503913093844607007),(866,544968543952085012),(870,711654512695975969),(899,1144031963700273247),(921,81919253839900),(947,14295728309),(960,463922444504809545),(962,69827377741886),(963,572025878461472799),(965,563009333223923780),(966,69825297276990),(968,572025878662799391),(969,172880058922302473808577337630568917024772),(971,4685896367175817945110),(972,3468379733113595944982),(975,50583374045204),(976,9408839395470833500310),(977,16980222109),(978,69827377725500),(980,495453140528439366),(984,3837377677628765970468),(986,544965795038658580),(987,1108013067185873097),(988,8523368657784919367830),(989,139104932864183),(990,140754468937943),(998,7969952819276588228756),(999,17181409449),(1000,140752589652169),(1002,1153060608197492924),(1003,1153058410180911319),(1004,1121530462735106231),(1005,1783494178157273166),(1009,120960709206197),(1014,1646761),(1015,17114259606),(1016,140204444647640),(1017,9445746394416664862917),(1018,17181425833),(1019,572008835561537558),(1020,118759403790472),(1021,14429642782),(1022,10134143006),(1023,1761463),(1024,140754468339869),(1025,1013420427144495249),(1026,118760745910417),(1027,136905708339413),(1028,463926292795432998),(1029,4095636601008770613294),(1033,270246767659229220),(1037,279253966913970214),(1039,3837174991453258162181),(1041,69827377856604),(1042,436895898602479645),(1043,3726683702386955296809),(1044,77380550686333686760734924),(1050,563009333223923732),(1052,68725651431484),(1053,563003285440069692),(1054,69825297104947),(1055,69825297096763),(1056,83019436843078),(1058,252231819259592726),(1059,68725651243059),(1060,4612100382582213353492),(1063,16712007896),(1065,2040009),(1066,140754200363223),(1067,436899747228540957),(1068,9076811516241478590614),(1072,16712007905),(1074,8302025743849005637831),(1075,9002984003701568995476),(1076,572025877857533981),(1078,562997787881611284),(1079,4058752127208035762198),(1080,562996688168656916),(1082,136904298913973),(1083,74357239914028594649227462),(1085,38387490413869084560539692),(1087,3800484189480675614761),(1088,9445746396616225038537),(1089,9445872500154570481865),(1092,544992186539229222),(1095,9445746394417134698655),(1097,1153045214162247887),(1098,463918595878494230),(1101,1745077),(1103,563003286043746333),(1106,2089143),(1107,3394583752918373408805),(1108,1035937873579024425),(1109,15101034672),(1111,572025877991768095),(1112,1143983030533586973),(1113,121504558719036),(1114,1153061709118496990),(1115,130857387614406),(1116,9445872500154570481852),(1118,127558852731081),(1119,127008962699462),(1120,3837283095438514528273),(1121,1152991331984588892),(1122,454914145604149268),(1124,3837174995301750185989),(1125,9408852906269715611798),(1127,3837386685926861209608),(1129,12282224790),(1130,334873742567327673627435443438789675335721),(1131,4612172464368527310884),(1132,3136320334185749331972),(1133,846776241922678852),(1137,69825498669118),(1138,495452590638030889),(1145,1139528917520589001),(1147,1148557009710989502),(1148,140200350310545),(1149,12147925076),(1150,68725651234845),(1153,1148557009576886460),(1156,261235719509737488),(1158,240188478282967620299298013212),(1159,1040453574143418569),(1162,252231818991230998),(1163,2066283061726054572070),(1164,68725651152941),(1165,468430992672219143),(1168,3837386691975651647561),(1169,103915996545052),(1171,15503909065),(1173,486445941273698372),(1176,2072757),(1181,1153061707843354814),(1182,544992186538844167),(1187,37782769240639187515318308),(1191,105011884277854),(1193,4021840617514677665836),(1194,4021840617514677665853),(1195,4095636594410358423596),(1197,50583642480708),(1198,463926292258414633),(1200,999917878961684551),(1201,38388006931716396070641746),(1202,1824027674583752780),(1203,69827377872990),(1205,6678284360167790911561),(1206,12147990676),(1207,16376045596),(1208,8117490733720443977873),(1210,9076798002144061571143),(1211,2211030262614319319231187575676989),(1213,468430992672694351),(1214,1148538315999994054),(1215,140754200461527),(1217,12752183319),(1218,9445746397715736682697),(1219,8191282197671789641872),(1221,122601385640006),(1222,1153060609606852828),(1225,3837377677628094857224),(1226,609136020865042665328319463574),(1227,127558718357613),(1228,140204444524769),(1229,9445872513900345106493),(1230,139104933036248),(1232,122602056810576),(1233,1482909),(1234,1035937876733272169),(1235,118761685508244),(1240,69825297080375),(1241,3837386689776091471910),(1242,103912372674652),(1246,3837377684775725768740),(1249,1153045214564901065),(1254,1013430876867518665),(1255,1153061707440578750),(1261,4021858626415561875526),(1262,136904298381460),(1263,92918800089233),(1264,17181311039),(1266,4611938249146934468628),(1268,117111478624404),(1269,1153061707239252158),(1270,1139534415682830552),(1273,123709823844560),(1274,118759403790486),(1275,118211795386504),(1278,9076798003793396162710),(1283,118210990252182),(1285,123708548391062),(1290,1071984270166835400),(1292,38386715538020300621275180),(1294,1842018980395655174),(1295,20771662123343139749479963945970319366),(1297,117111478452360),(1298,436900845800644625),(1299,74961665921338909268279441),(1301,4612100380382988746797),(1307,140754200223925),(1308,572025879535558743),(1310,1071984270166859976),(1312,12752224425),(1313,16711950505),(1317,562982392772861988),(1319,140754200363221),(1320,572010485164728352),(1322,1153045214430666953),(1323,15503704247),(1324,1153045214564909201),(1325,16577429685),(1328,4464566959640202780692),(1329,1837521980522930254),(1331,5192923292768438699446070352977961),(1332,257522661737708708588855566374),(1335,3800484173536549052457),(1340,454914145738465353),(1344,274752016621166630),(1345,4058752127208774099017),(1347,9445746397716005167305),(1348,1148557009039884445),(1351,123709353959581),(1357,391843957598109715),(1363,563003284634443793),(1364,1384584),(1366,688320656035441644330211852306),(1367,69826371084375),(1370,53332622811168),(1372,11812544657),(1380,3726494533608876089364),(1381,1153045214430683344),(1382,2028389530096798342708507990704134),(1386,572004986935435337),(1389,968384430870790289),(1394,990909029500354708),(1395,671102868623106084),(1397,30830929165428868883472390),(1399,3800484190580187258921),(1402,463904850171043881),(1403,31434764786843090300469265),(1404,16711663804),(1409,15100870713),(1410,851279843898859549),(1411,4685896367175817945126),(1414,129757943210197),(1415,25994783138088232987705348),(1418,68726725238869),(1419,201764276387884),(1420,69827377856572),(1421,118761551274134),(1422,3726512549656854413353),(1423,6678284360168126455881),(1425,572024229798355023),(1426,8302025743299115614367),(1430,4464575992130506661895),(1433,143617668984422448746939432964),(1435,68726724976693),(1437,140749770719391),(1438,563017029469773901),(1444,468430991934283783),(1445,468430992672546863),(1447,1744440747405905885262942849515524),(1448,968384432145875092),(1449,563017030140862524),(1459,572025877991931983),(1462,68725584339004),(1492,8523409190730717511876),(1494,1482876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1877090 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c620bec14d14d1 0x1ada0bfc36502c2 0x20243c0819f1242 0x4c13b85d501de) (w 0x2c740ea850f00e6 0xb7426989030436 0x4e459680e708de 0x1c5c2c3800b08ba)) (q (w 0x2694040870902fe 0x3b41b2852b02c2 0x1e040f5878c80e7 0x23220bfc9b30b0a) (w 0x20fc08b808f02f6 0x4bc205812b02ea 0x2c7438f812b836e 0x1c24255813914c2))) (q (q (w 0x6dc040800b0ad6 0x13ac0bc41498292 0x1e04077850f067e 0x1c2438f870f0816) (w 0x28a077c0810ad6 0xef400a807f010a 0x28e092844b0246 0x44c051816d0db5)) (q (w 0x1c34379870f0e32 0x1c1c38484ab0e3e 0x28e077808106ca 0x1c3438c825514ad) (w 0x52438a80ef0146 0x1c3a039c71700e6 0x1cc07640a395de 0x9dc1de800e80e7)))) (q (q (q (w 0x3e0058ab50896 0x55c077c14302b1 0x50e1b281610227 0x1bc00782770261) (w 0x1f40b3836b0496 0x2ad422583bd002a 0x4e4255852b0016 0x3b40a1871e801f)) (q (w 0x29840958b1c8263 0x12ac005856b036e 0x2f2095c1390102 0x59c1b580990732) (w 0x12ac295801500fa 0xfc03641438272 0x1b3418a81b50066 0xef41f983ef088e))) (q (q (w 0xaac205800f0286 0x59c4c1836a807f 0x12ac295801500fa 0x11c03440158272) (w 0xc543688069836a 0x41422382d10252 0xef41f983df07de 0xfc3868255002a)) (q (w 0xaac205800f0016 0x1c2407680810256 0x1c5438b80730262 0x5645a8112801f) (w 0x1c7c29580510225 0x8fc068403f81da 0x1460db812f022e 0x146402881f90e19))))) (q (q (q (q (w 0x164c11d87d50436 0xfc205898d0aaa 0x14401687d480a3 0x1b4403486f280a3) (w 0x1b6c1688129024a 0xc541f783df07e6 0x1441de844b088e 0x3c384803f0816)) (q (w 0xfe040802c801f 0x14ac01f83fb0e15 0x3e38a800f0102 0x4bc0a68a9b011d) (w 0x534362881f036e 0x1460ec870a807f 0x3e22185c3001d 0x4e458e81550d51))) (q (q (w 0x163c0d184ee80d3 0xdac0108aea80db 0x24c1ad407386d2 0x142c021836e81a3) (w 0x2b92021c7810522 0x154c541410584fe 0x1e040a8850b067e 0x44c3be412b9366)) (q (w 0x12ec08141318b86 0x50c09887388287 0x113455a83170256 0x3bc36b412b801e) (w 0x2f404780310252 0x73c03e80110172 0x86c00581b70d8a 0x3c0d985c304ce)))) (q (q (q (w 0x1e6404c80a70e16 0x226c09582650476 0x3c0d985c3022e 0x12ec4f08054814f) (w 0x170c053817f0e32 0x44a02ac00f0366 0x29e0a1871f0b86 0x154077c7ed0e1d)) (q (w 0x29c0074055801e 0x1c6425d8170814f 0x56c091862f0086 0x6cc40086db0366) (w 0x23a021c0ef0b86 0x440108401024a 0x7440e7836900de 0x8ec41e878d0fee))) (q (q (w 0x10c13382650436 0x170c02a800b014e 0x226c385800f0366 0x4410180ec8023) (w 0x8644d870a8023 0x6cc021cab90da1 0x1134007831d00ab 0x49c02a800e80df)) (q (w 0x2cec379406f80de 0x3c2e181b30e1a 0x3c077806f0022 0x1be1cc80be8023) (w 0x52053c0950e15 0x159400884030b52 0x44205871f0042 0x5626485c68023)))))) (q (q (q (q (q (w 0x4405fc49b00c1 0xe64068400f801e 0x4ec00787148023 0x1684201815c801f) (w 0x1c3a068c4e9090a 0x2c72089c7170952 0x1132086cac9021a 0xfda08bc31d0252)) (q (w 0xdfc1b941238772 0x13d424741258686 0x4ae28b8372824f 0x206c098c1451665) (w 0x10ec15441438ab6 0xd520a4c37706f2 0xf744f6415584e2 0x56621381a682af))) (q (q (w 0x3c0adc00b0e21 0x1d7a0b3c71302c3 0x56c389416d8276 0x5d6137892a82e3) (w 0x5e61c384291309 0x5c20bdc7ff0e25 0x3c0bd41718ffe 0x1eec0b8834b02da)) (q (w 0x25c01b80c282db 0xaa20b8c3ed0716 0x22436d417b860e 0x5fe10d82370d8a) (w 0x23040c0c26f0e2d 0x1c3c38486d109be 0xc542e2817f0a2a 0x2b2c3de871b0152)))) (q (q (q (w 0x5b438687110b8a 0xd2c1c5870b003a 0xfac19482d0803b 0x8743c940a987ba) (w 0x7bc362814b0136 0x4dc09c81331036 0x6dc04482470bae 0x1c3436d871f0de6)) (q (w 0x223c215871b0e12 0x1ef41c5816d08b2 0xfb41de8b030b8a 0xd2c05481708267) (w 0x4cc38540a9803a 0x1c4200ec01d0152 0x76498801d0276 0x1b12054c42502ad))) (q (q (w 0x1c6c36d87110112 0x8dc174870d0e16 0xfac45c8acb0436 0x17143de838b02da) (w 0x7405482d100b6 0x144c095401d8716 0xe2c449801c80b7 0x5e4168401d8b8a)) (q (w 0xe2c054801d1106 0x89406f401d8b8a 0x37e266884e8153 0x18da095c8bd0e25) (w 0xa6c46c86770192 0x1c5400e871c8193 0x2eb2099c3bf078a 0x286423581330ae6))))) (q (q (q (q (w 0x7c40f981690a12 0x1c2c064891b0032 0x9d413982ab02fa 0x257410280010e26) (w 0x53424484ed1112 0x60c0b2413388ba 0x814099813501ba 0x6f431b40dd829a)) (q (w 0x13c448d86b503e2 0x2c3a064c0010192 0x7cc0f6801900f2 0x8140758b4b01d2) (w 0x117400080c9029a 0x534444895d040a 0xaac06e807991ca 0x1c5a064c27504e6))) (q (q (w 0x14ac28f40dd898e 0xb6c03d41338686 0x4ce2b2813280f7 0x116422a82e705a1) (w 0x55e0008710826b 0x1c3a0b8c53f0265 0x5e624d84a30b8e 0x128c0bfc4a50069)) (q (w 0x139423e41838936 0xb420c3c52904fa 0x2d3a0c5c4330872 0x63e0db80830116) (w 0x128c08080410e1d 0x24f40f8419188fe 0x188c2ea814102a6 0xc4c2d241978c76)))) (q (q (q (w 0xaa20ccc53f061e 0xb444fe80e3071a 0x482071c18b0a7e 0xa542ea41998332) (w 0xd5c15880830116 0x298c223896504d6 0x66e31d863f0c82 0x1232046c31d0119)) (q (w 0x2320cec153052a 0xd4a0cfc35700fa 0x1dc04181a1867a 0x1634203819d033e) (w 0x74a0cec31d088e 0x3dc03e86c5030a 0xef41e5871d046e 0x128c18e819b033a))) (q (q (w 0x1b4401e838d0e1e 0x36411f824506ea 0x47c38f830f008e 0xb3c21d81990242) (w 0x181a01ec23b036e 0xd5c387822304d6 0x2241e68adb0d8a 0x12c06b86db012e)) (q (w 0x48408f823f048a 0x38c1d384350e3e 0x71423f803d05a2 0x181a01ec23b0696) (w 0x11e285833b1696 0x11c412890d06a5 0x1b140e98209030a 0x25c436840d7836e))))))) (q (q (q (q (q (q (w 0xd3c38e808d046e 0x66603e83bd0796 0x1b44544819d0e3d 0xfd407b803b05e6) (w 0x48201dc191046e 0x1b44025831d1342 0x16dc3d2871e833b 0x6d412f82650436)) (q (w 0x66401d871d033a 0x1f4165823b0e1e 0x64406b80890db6 0x1c4c3fe803d05a6) (w 0x10438b403b8de6 0xec5a8870902fa 0xb4c0c880d700fa 0x1ff438986f3007a))) (q (q (w 0x18c07980968077 0xc3c02582a91006 0x10b4090811f06ea 0x6d412f403d8716) (w 0x18c10d884880c7 0x12a031c0bd00fa 0x12e08d811f0876 0x18c02580f115f1)) (q (w 0x2f438e80970796 0x1c6c29c838f133a 0x8ec01e87150076 0x1c4c37981c508fe) (w 0xad201dc34b0ffa 0x131c0c0403d8946 0x145c1e5854f06ae 0x14e44ce83770e3a)))) (q (q (q (w 0x1c5418e803d0e36 0xdd414582a910ca 0x3cc0788a410232 0x25c503870f08fe) (w 0x18e06080250696 0x18dc30081a10155 0xf2c4248225043e 0xe2204bc15102a6)) (q (w 0x1c542e587d70a2e 0x14e44ce871d012e 0x25e3fe87130de6 0xdd44c3830f0239) (w 0xc744d8819a81e3 0x3c4201842d0e2a 0x128c36281d3030a 0x96438f80970e36))) (q (q (w 0x5440db80630096 0x1bcc3898a070e1e 0x12e0e286d10ffa 0x12e02580b71551) (w 0x236430f80cb0bb1 0x9c4135826f0282 0x1b140e9808d030a 0x128c18e803d0906)) (q (w 0xe2c012871b0e2a 0x12c05e80b9071e 0x5440a981b70da2 0x1c4c3848a070e1e) (w 0x6c4021404b8ffa 0x54c0c7804b009e 0x2bd40f7881b0e12 0x1c6a01dc1b70076))))) (q (q (q (q (w 0x10e101816b00ca 0xaec154403b8076 0xe0c06083790876 0xe141a18539100e) (w 0x11fc0bc81008097 0xc3c06c811c809f 0x18e1b882a9059e 0x23621a843b05a1)) (q (w 0xddc03182bb0b8d 0x1c74084808d06ea 0x1b6c03e81d1044e 0xd0c58d80bd0182) (w 0x13042e3408d870a 0x11fc0db808c812f 0x10b408b8714811b 0xc41ba86d10806))) (q (q (w 0x1c3c0a486db00c6 0x1c245038b1b0182 0xd0c046871702fa 0x12c38d804f070a) (w 0x12c38d820308fe 0x1c4c3fe803b0e22 0x1b6a01dc6f308fe 0x2c6c03e804b93ca)) (q (w 0x1fc0cb4063817a 0x1b144098a2b11fa 0x6dc0a7822707a2 0x9418e803c811b) (w 0x2e64ef80b90da2 0x54404686db01c2 0x1c5438782911012 0x1c2403183950732)))) (q (q (q (w 0x1c741a581b702fa 0x1b6a031c04f001e 0x384025408d844e 0x2d2c0a1404b80fa) (w 0x15dc566863f0a0a 0x6dc1e88a2b11fa 0x1b1403f80850bb6 0x4b438a407f844e)) (q (w 0x13c02586db00fe 0x1fe0db834b0e3a 0x9413488cf0e1d 0xfa405d835b020a) (w 0x3ac08a4085872a 0x3a454d8a81026e 0x32e0a6803f02d2 0x5438782910171))) (q (q (w 0x3340d18662802b 0xe643878291019e 0xfc06580250176 0x543848af50152) (w 0x1fc06d80850e2a 0x2d2403187170096 0x6dc007804f0e3a 0x266c0e840158696)) (q (w 0x16fc4ce8a4f0a32 0xd2c0db804b0e3a 0xe6c05e807d0a4a 0x5602180150e36) (w 0x132c38b80a30e11 0x287a01fc4bf099a 0x141c1a0858d00be 0xa4444a886f06de)))))) (q (q (q (q (q (w 0x54438489e90e1e 0x7c40258b49029a 0x1c6c007871d03de 0x10c1a581b7007e) (w 0x126c01d80150132 0x17e0308708807f 0x10c01f81f1029a 0xec0db80150132)) (q (w 0x10e0a68844807f 0x1c5c38f85230045 0xe8c3878a79003e 0x218438a83cb109e) (w 0x1c5a011c00b0e3a 0x29e438f80638b5e 0x2c38e83cb003e 0x17543ed8352803f))) (q (q (w 0x1c744ee807d02aa 0x27c19c80870016 0x1c4438480430132 0x1fe01d870f007e) (w 0x1c3c03f801f0e29 0x132c01d803f0e22 0xec01f87110046 0x2011c06502d6)) (q (w 0x8c38d407f8306 0xec01f871100fe 0x1c240b580428047 0x37a01dc0a500ca) (w 0x8c01d8713071e 0x1c7c3c88714807f 0x1c744bf87f10b96 0x10e1c78539133a)))) (q (q (q (w 0x2162e480c50e1d 0x10c291871710fe 0xec389803f0e12 0x2bd4384403b8046) (w 0x14943f8871f048e 0x1334527403f8736 0xec388803f0b92 0x1bc387403b8046)) (q (w 0x12c384886f0522 0x8ec38e814d01a2 0x1b04007871f03e2 0x1c4c05a8177014a) (w 0x13c07c81b703c6 0x1c2201fc2030e22 0xe0438b817d13d2 0x10e02782030e1e))) (q (q (w 0x10ac44982a90249 0x25d2037c53f070a 0xc74512803d0806 0xc4368806f0e2a) (w 0xd0c23f80c3004a 0x1be155853f070a 0x2c6c46583bb07f9 0x26429785a10b3a)) (q (w 0x7c411d871709d2 0x53457a817d11aa 0xd0c0db806f0e12 0x14fc0998043070a) (w 0x1c740258203009e 0x80c0db853f0266 0x152037c711007e 0x1c7400e8715144a))))) (q (q (q (q (w 0xc1c22c40558f0e 0x104c1ba87150552 0x21e15580550806 0x2640438a070e1d) (w 0x91c57a81ef0e12 0xfc1c2806f0e3e 0x80c38881b708fe 0x1c2404c8a06807f)) (q (w 0x1be0db8af503de 0x1c74021c04b0085 0x91c38f853f0266 0x80c0db870f00de) (w 0x16dc01f404b8e22 0x104c2e68714810f 0x91c57a870900aa 0xfc02580870e3e))) (q (q (w 0x1562db871e8097 0xfc025871302ee 0xec38d82030046 0x1bc12380548097) (w 0x1fc38982030046 0x15601d871b0096 0x104071818b13d5 0x91c04c87170e3e)) (q (w 0x2bd40f8817d0476 0x1fb4384814d094a 0x8c0db847f00aa 0x12c03f87130406) (w 0xdf2020c03b0e36 0x168428e84f70552 0x1c7202ac53f0b3e 0x298c16487a300e2)))) (q (q (q (w 0x22c50e86db11b2 0x1c5416980d70112 0x44402a842b0316 0x11fc04c80a10216) (w 0x8ec101870f0946 0x156123871f0b6e 0x7c40a687f50e11 0x91c38f85b700aa)) (q (w 0x1c4c01181b70476 0x80c020804b00fe 0x137202ac03b0e36 0x176c46c86b10036) (w 0xb6409e813f032e 0x9bc0ba89bd056e 0x5bc38b802508ba 0x54403081b30986))) (q (q (w 0x206c384809b0142 0x6dc02a8af503de 0x1c3c251804b0046 0xec38d82030082) (w 0x5343f687088037 0x8e1238413160e 0x80c0db80430e21 0x10611d806e8077)) (q (w 0xb42021c49b02fd 0x11641ed83e5064a 0xf94440404b88aa 0x10bc21382d100ab) (w 0x7f2025c5b90096 0x1c4c148853b1082 0x1bcc20f80850ffe 0x1c7c29d81fd01ca)))))))) (q (q (q (q (q (q (q (w 0x1c343ff871300a6 0x21e45786f280df 0x7f40fc80e50476 0x58438e80530e3e) (w 0x22638687ff0e26 0xd7c03480e10119 0x11bc596826905ba 0x1c24040813901ce)) (q (w 0x1c4402781610e3a 0xe6415580ef08ba 0x1c44044851b0a26 0x1c343ff871300fe) (w 0x1c5a027c06f0e36 0x1fc388804f012e 0x1c6c38687ff0e26 0x954043404f80de))) (q (q (w 0x2742c240698476 0x1a40fb809901ca 0x58438e804f0e1e 0x1ffc389806f0e36) (w 0x6c38680530e3e 0x115410d88b28037 0x100c1c585cd04c2 0x9743c887870e2a)) (q (w 0x1c343fe8587015e 0x1c4403f87130ffe 0x6a445540699136 0x1c2436d80e9160a) (w 0x3045058091004a 0xe343ff870d017a 0x226c388807f0e26 0xd5c0648716810f)))) (q (q (q (w 0x1f43848531031a 0x2f450380511046 0x1c541e587a50436 0x1c34034838d010e) (w 0x1c4403f87130ffe 0x21e38581831136 0x1c5c10d853100a1 0x1c2c1e58b1f0f4a)) (q (w 0xcdc52d89948113 0x24436d8871160a 0x1c541c580bd00fa 0x1a4043870f0112) (w 0x1c4403f871308fe 0xffa034c70b1136 0x5ec4be805b0b06 0x10ac22c845505ce))) (q (q (w 0x16e44d838b0b72 0x1441a9821b1071 0xe4298808780fa 0x1c541e58b1f0e2e) (w 0x226c38882ab00b6 0x77202dc71d0e16 0x1c22043c70b010e 0x135c03c808981de)) (q (w 0x86c41d857b04ea 0x1fc38987ff0e1a 0x14c438b85e10796 0x1e644d87110306) (w 0x284114804703e9 0x143c41c88fd02a6 0x9d41a986db11b2 0x75c46d807d0122))))) (q (q (q (q (w 0x1c5c37985e100f2 0x21c28b8531087a 0xe343ff870d0796 0x1a438f805b0e1e) (w 0x1c4c23f81830e3a 0x1c2c44d871100fe 0x10ac4e140478036 0x11c38a85b900f3)) (q (w 0x1a438f805b0e1e 0x1fc389847f0e3a 0x6c385889b0e22 0x25bc2d888b0808f) (w 0x86c38e889b0e22 0x11c38d852700a2 0x23600d870b01da 0x1c4a04dcb050e21))) (q (q (w 0x14c2d98a37003e 0x25bc028809b0e3e 0x1c6c293889b0e22 0x6c38580ed008e) (w 0x1c6c042808d0e2a 0x6e00d80ed008e 0x1c2200fc9670e39 0x1ff40a68047940e)) (q (w 0x14140b084890e26 0x8c4b3858f0e3a 0x103c275804f0406 0x1a438e40238036) (w 0x10c011806981da 0x8e38780850e36 0x1174208897b088d 0x14c421e87170de6)))) (q (q (q (w 0x1c4c1c680870a2e 0x1c7438883cb00fe 0x6c38580ed1136 0x10c011871f0e1e) (w 0xbdc0668088810f 0xec1e5844705f6 0x5201dc0430036 0x1c440ae836f0132)) (q (w 0xec389807f052e 0x1ff4023403b8036 0x104417e80cd0e26 0x6c01d83030812) (w 0x14c04380430e1e 0x1c5a01dc0230e3e 0x3bc0c3870902fa 0x14fc02088f70316))) (q (q (w 0xec38e81610e26 0x1c3c02180870406 0x8e011871f00a6 0x1c3c01188530e35) (w 0x6c4ae80628047 0x194384403b80a6 0x6d4132403b8076 0x2bd4368823b0b6e)) (q (w 0x9455487090056 0xc5c01d871b007a 0x14c00d8023051e 0x16c03f87128077) (w 0x29e438b403d88fe 0x16cc51b87130b5e 0xf2c011803d0e36 0x226c38880ed0e3a)))))) (q (q (q (q (q (w 0x2c8a01dc03b0e16 0xa3c25184870a0a 0xec38f84eb0046 0x131c030403d8036) (w 0x1ea4020c7090e2e 0x129c0204047819a 0x11c0374041893e 0x13ac01e871b0082)) (q (w 0x8c147803b0e3e 0x37438440238036 0xee24d80cd0f52 0x108438987fd06e9) (w 0x218201ec4030836 0x1c54275828f0076 0x1c2201dc01b0046 0x266438b895d1486))) (q (q (w 0x1bc00d803b0e3e 0x1c3a01dc0230e2a 0x8c38a803b073a 0xbf4282858e8077) (w 0x13ac0a680cd0912 0x6c034804f0112 0xec38d80430e1e 0x1fc03c87128083)) (q (w 0x1c7c2dc804b0e22 0x1c54387839f0082 0x10601d871b0046 0xe2c215897d0269) (w 0x96421880568087 0xfc00a86f30132 0x1fc388889b0e16 0x14c2dc80430e26)))) (q (q (q (w 0x128c14780230e2a 0xaac154803b0e36 0x11fc00d82f50082 0x58420d801e802b) (w 0x7401e801e807f 0x13ac01f87130716 0xaac15480150e3e 0x1c5401d871b0082)) (q (w 0x6c17a847f0046 0x4aa00dc719002b 0x7e259810702ae 0xb42011c3e906b5) (w 0x1bca01dc3e507b6 0x14cc1ac403d8f0e 0x1061cb8358807f 0x25aa011c3950045))) (q (q (w 0x211c58e404387ae 0x12e3d88350808f 0x21da027c2a5024d 0x4c2029c543054a) (w 0x2a9c4844057843e 0x18e1518ba880b7 0x31a011c0930045 0xa414f4065865e)) (q (w 0x1a618c84468053 0x19b2027c543009d 0x12c4027406f8026 0x1b60368592809f) (w 0xc5c2c782ff0561 0xc5c2234079881e 0x1dc1a8407f881e 0x21e2db893a80ef))))) (q (q (q (q (w 0xa0a020c5250081 0x68c58b408985de 0x2abc3c2806d107e 0x1c72046c557082a) (w 0xf14038406780ce 0x1ac36840718676 0xac4012802b062a 0x1c24026826f1326)) (q (w 0x12ec14582a50e1e 0x13cc45b84970936 0x5438c824d0206 0x40a015c2590b0e) (w 0xfc41ae404d8972 0x89c1bb86db0316 0x1c7403e80990436 0xe143da81ef1026))) (q (q (w 0x1c4c09c834302e2 0x80c25d86c10e12 0x14f4081804d036e 0x226c38c824d0e16) (w 0x8ec2c38711002a 0x95c38682590de6 0x126c081801a80d7 0x1ac01587130002)) (q (w 0xb644ed402b8b0e 0x259a035c07b1046 0x26e3c2807b8346 0xba04ec0b10e25) (w 0xe4435f402f8b9a 0x2862b48158813f 0x12a031c38700c5 0x9a415e404b84de)))) (q (q (q (w 0x2962e682168147 0x1be1a8806f06a5 0x2db458a897712b5 0x2a619c82c5078a) (w 0xda41a8828b0145 0x2943e88403077a 0x3ea051c3390b9a 0x2960518001005e)) (q (w 0x2c54054846912b5 0x1ba054c001078a 0x100c22983bd12c6 0x155c5b38b3d00e6) (w 0xaac19c80010152 0xe7c052847f0662 0x1dd4255872a80df 0xa2c4c584508153))) (q (q (w 0x20a4280828905e2 0x1bc00684f30b6a 0xd2c017839f0152 0x424d83390016) (w 0x3605280a30662 0x1442017c02b0b41 0x2fc000406f8aba 0x1c3c00084af0e12)) (q (w 0x62440940a3801a 0x592052c2251632 0xbec4ab40a9922e 0x259c223887b0346) (w 0x12cc3db40b58f0a 0xbe44b340b98a86 0x80c05240bb85f6 0xcc04a8a22814b))))))) (q (q (q (q (q (q (w 0x2fe1238796812b 0xb2450c86091559 0x316287833b067a 0x2a1a04dc40b0135) (w 0x14bc02440c78b6a 0x32e285846e8193 0xf3c22382d90ae5 0x33e05887ee819b)) (q (w 0x2a205ec7330179 0xf2c49140a9828a 0xf343b040d18dc6 0x34606883d101af) (w 0x1ca06cc23303b5 0x2942039c40b16ce 0xd6a068c23301a2 0x36e1de857102e6))) (q (q (w 0x37622c83b708b5 0x36388800d0e25 0x95c05089cf05a1 0x230c38e40a18b9a) (w 0x295422c83bd0806 0xcc42e6816d0e3e 0x28600680a10722 0x28206ec0dd05a1)) (q (w 0x12e409540a18ffe 0x341c8805481bf 0x362e680a10ffe 0x3f403840558e1e) (w 0x20fc22580cd016a 0x6342ab84130f0a 0x752038c3cb1046 0x2861128b190312)))) (q (q (q (w 0x2f205ac9f50d99 0x2d422583cb07a2 0x1c2c3ff8707100a 0x25b437140b58b0e) (w 0x1c2c1e583d10e66 0x1b344a780d8817b 0x161c3838557144e 0x1e1402e87a481b3)) (q (w 0x24436681b500bb 0xe6405e844b01b2 0x1ffc2c38707016a 0x15438788d30e16) (w 0xf2c42b40b5810a 0x27438886f30db6 0xf44371409d815a 0x226c06840bd8796))) (q (q (w 0x1bf444f86e481a3 0x2f43d240d98466 0x36406886cd012a 0x2b4383821b0466) (w 0x1d9c04e40958b0e 0x1ffc05a80951346 0x256385870f0e3a 0x1c5204ec4d31045)) (q (w 0x1c7a04ac055012a 0x2560768095114a 0x235c334807d01b5 0x21d438540ad8272) (w 0xe4c29287d8816b 0x36609c814681a3 0x36606c83bd008d 0xd5206dc3110925))))) (q (q (q (q (w 0xd42071c8270a16 0x12072c3cb0672 0x12dc29b85510746 0x1425b8854800b) (w 0x38e13780e2800b 0x3d2002c5c90009 0x4bc08640e78246 0x3ae09c81b70152)) (q (w 0x73c02bc22500ad 0x20c045805681df 0x6dc07781f080af 0x2c436871c81df) (w 0x3ce119870a81e3 0x1e9207ac7670e15 0x111a038c3cb00e2 0x208a05dc0bb081e))) (q (q (w 0xf2c0358b5312aa 0x1ae20784070aae 0x111432786b500d9 0x24438540fb862e) (w 0x3d611380f48123 0x1c2a07ec1d70e15 0x1fe438541018a62 0x41651b870a8207)) (q (w 0x1c2a083c8fb0e15 0x2c7c38541098fc6 0x4364d1870a8217 0x1c2a001c0030e15) (w 0xfc38540398072 0x10e021870a807f 0x4463da805702d1 0x2ac11e82430c7d)))) (q (q (q (w 0x1e00385db0c0a 0x31a055c5cd1595 0x173454340c78856 0x344006871a822b) (w 0x3462128114801b 0xd8c1238b250e05 0x10b43c38702822b 0x45404c88590806)) (q (w 0x1dec195800d0e8e 0xe1c13d803f11e6 0x361a1809f0a26 0x3600680c70ef9) (w 0xfe4e680d105a1 0x9ec020800d0ef1 0x9ec0318343007e 0x162006c015007e))) (q (q (w 0x1c6201fc5cd0366 0x541a1838700a6 0x223a006c00d0076 0x1061c383310b9a) (w 0x1c72029c15b0eb5 0x4a418d40598016 0x9bc4a3804a813f 0x34610d80f4818f)) (q (w 0x238a00cc0190bbd 0x254c2ec896500f6 0x136c03f86ad0d62 0xfc44b8407b8ae2) (w 0x8240c6807a81eb 0x2d4c1e58823019a 0x3f203dc5570f0a 0xbac07340cd8436)))))) (q (q (q (q (q (w 0x12a073c2cd0112 0x2c389404b914e 0x2c09d80528017 0x106403b400b803a) (w 0x7cc05f850f0296 0x31c354405383de 0xac4004801880ef 0x35c3774009856e)) (q (w 0x39c07b4019817a 0x31e25680d8817f 0x1f3a034c40f00d1 0x115401b83bd136a) (w 0x17343c2840314b2 0x126c257805e806f 0x39e43486da81af 0x17343e780030436))) (q (q (w 0x86c07980e68007 0x1c3419e805281cf 0x1fec058887107ae 0xc0c03e86db0132) (w 0x164406181030182 0x98411d80370f0a 0xc3848b0301ce 0x7438e85cd0aae)) (q (w 0xe1c587110556 0x10ac01580870035 0xf201bc0b50e36 0x85c020870d0806) (w 0x1c7c001870f012a 0x1c7438d85cd006e 0x1c4c38a80b5003a 0x172408240038042)))) (q (q (q (w 0x2f4462807a803b 0x29c083870f0e3e 0x1c7a01bc07d0122 0x1d8a01ec1a900ba) (w 0xf41e586fb0f22 0xde01b89a70042 0x1e4403587fb12c1 0x1c3c38f87110216)) (q (w 0xde01b80210806 0x1c4201ec0cd0f49 0x1c7c01e80418796 0xde01b8385016e) (w 0x166405b85170f41 0x97c13380fd00a2 0x26428485770436 0x64c0ca891503da))) (q (q (w 0x23f402d403d8352 0x1c3c01e89190db6 0x42400c403d840a 0x4342b5803d077a) (w 0x6a00cc709006e 0x1c7a01bc019092e 0x31201ec6f30f22 0x24642e8809f00d2)) (q (w 0x41c38f86d10db6 0x269c020807d0122 0x8401b803d01f2 0x1c4c00c838d0066) (w 0x660018709040a 0x1c7a019c9270e31 0x4040b18049013a 0x1c4405e810b0e2e))))) (q (q (q (q (w 0x434010870f0e32 0x1c4c00c80e90066 0x6638480250006 0x11ec27080210505) (w 0x1aac45481010092 0x22f438c40258936 0x1c24252849b004a 0x1c3200cc7130032)) (q (w 0x1c4c00c80258ffe 0xce06f801a8033 0xb64462831712a5 0x33c38f4037888e) (w 0x1c4379403d8e1a 0x1c4c386803d0166 0x2ec062403d8006 0x23e4379404180e2))) (q (q (w 0x254c01b86d10822 0x1b6c3878043154e 0xd5c16e80410e3e 0x15dc0c6821b0676) (w 0x81441a83530a0e 0x2f403e803d0006 0x41c0018091014e 0x1c4201bc0330e12)) (q (w 0x42c01c403d93ee 0xcc01b803d0e1e 0x6600187130032 0x6600c80ed0e39) (w 0x2a9c36840379552 0x1fb408686db0e1e 0x6401b80310006 0x7438d80ed0e3a)))) (q (q (q (w 0x39402c40038e26 0x1c4425580008033 0x84388401d8e2e 0xde002801a8063) (w 0xe201ec04d0035 0x17a01cc0010956 0x1c6c00080390936 0xc60188003006e)) (q (w 0xe602c80bd0f3d 0x1f401c80f10dcd 0x28c01880a70122 0x3c437640398006) (w 0xc4048807d0072 0xe601881070006 0x143ae80f10dd5 0x24405380150072))) (q (q (w 0xe001803100fa 0x1aa2002c3650065 0x9bc071834d0096 0x1c24255808114ce) (w 0xe601b871a8063 0x322018c0310e1d 0x12443f980ff09f6 0xe2c2e68543117e)) (q (w 0x12c400d40418036 0x2aa020c0410087 0x43c143828507ca 0x27ca002c0050082) (w 0x10617282eb072a 0x2c3427d8a3d0035 0x10c0208331050a 0x12e0208331050a))))))))) (q (q (q (q (q (q (w 0x11643f980db0075 0x10c00d839508b6 0xa01dc04b0b9a 0x12ac02a870d01d6) (w 0x1b6c3848b030e36 0xaac547803f010a 0xec38b828509ce 0x10400287130016)) (q (w 0x1c4405180388017 0x1600287130016 0xa1a005c853050d 0x126c01a40338066) (w 0xaac3888001003a 0xcc005871b050e 0x12ec35487088003 0xbb4032821b005a))) (q (q (w 0x2e13485c3036a 0xb600d84bb00c1 0x1c7407b80d10db5 0x86c03e86d10016) (w 0x1c2458e8ac901a6 0x80c17582ef005a 0x1c6c38782850226 0x9401b80df036e)) (q (w 0x9a4389801b0042 0x438b80050e2a 0x34c07a86d08017 0x38410d870f050a) (w 0x1aa411386db0696 0x12ac10380050e2a 0x9a438b802d0e12 0x1c6c007871d0042)))) (q (q (q (w 0xce000800b006e 0xf40398b670119 0x135428580330556 0x1aa434f8471031a) (w 0x12ac09c800f0e3a 0xdc384871b040e 0x9a400a802d0042 0x438b80050e2a)) (q (w 0xb438440018016 0x25c06b870e8017 0x37a007c0390002 0x12bc38c870f0032) (w 0xdc38d800b094a 0x1c54134800f0e22 0x12400d400f800a 0x661e5878b09a6))) (q (q (w 0x4019c0670035 0x7c04480be806b 0x89c03e86db0036 0x40441d83570436) (w 0xd42b583cb0032 0x1438a82690e22 0x401b871b001e 0x1bc03a80088033)) (q (w 0xf0407d81c90592 0x134c4118b19079e 0x934064855700f2 0x118400a801b0042) (w 0x6404b870f04d2 0x3c00080050e2a 0x26c33c80288013 0x181c34282b70562))))) (q (q (q (q (w 0x2cdc1e783c101f6 0x28403c84d31046 0x32438480810aae 0x6c0168021049a) (w 0x3c1348009002a 0x6404b870f08c2 0x1c6c00287150002 0x60008033006e)) (q (w 0xe143868ae710cd 0x4e438d81670ffe 0x90438b8021006e 0x1c44384852b0002) (w 0xc2002c71d005a 0x6c016871b01be 0x90438b8003006e 0x1402c85c30002))) (q (q (w 0xb1c04640058e3a 0x3e05680d88013 0x23a00cc20101dd 0x2bdc368401f87a2) (w 0x4e410381a9036a 0xac13140218016 0x142db80c70436 0x1c4c1c2800b040e)) (q (w 0x1fc4b2806c8053 0x1b6c35e80230e2a 0x15c426a863f0c82 0x3c5258a6f044e) (w 0x155c05280a9018e 0x4e401080290e3e 0x2c10380050002 0x1c4c1c28025036e)))) (q (q (q (w 0x14bc021847a801f 0x400787170043 0x3540578440801f 0x243c24b87b90a86) (w 0x29bc03e871906b6 0x25c00687171592 0x81c000800f0e1e 0x940db83430016)) (q (w 0x1c3a006c713070a 0x12ac2578717012e 0x36005800d001f 0x4c125801f0e29) (w 0x75428781bb072a 0x2c7406c86a9008e 0x4e1a580050272 0x36200fc0010041))) (q (q (w 0x1c5c005800f040e 0x1b6c1138395003e 0x8600280010046 0x1f341f0802705a1) (w 0x24c00083990022 0x135403f880a8023 0x32c56a402391ae 0x2401189570ae2)) (q (w 0xba004c09b1472 0x16dc29e84f302be 0x4438780090e3e 0x89436d80150e32) (w 0x1c540098a4b044e 0x3c10380050042 0x1c5c09c800d06ca 0x26001800b003e)))))) (q (q (q (w 0x93425889971045 0x41e580150036 0x1c5c0048711000a 0x138427d80dc801b) (w 0x13c2e68479142a 0xe2c00d80b90962 0x3438a80a30e26 0x2438880010e2e)) (q (w 0x1c3c1378076801b 0x4002801b00c6 0x4e425582070e22 0x118400e87130006) (w 0x1a000c009001a 0x15c00c881b002e 0x1140c680250222 0x175c045808311ae))) (q (w 0x1c4c00087150796 0x11842558139003a 0x1c440028207001a 0xe400580030012) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h76 h80 h81 h92 h96 h120 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1877090 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1396,Z2381,Z3424⟩,⟨Z466,Z1755,Z2606,Z3661⟩,⟨Z729,(R u37 Z1971 37),(R u120 Z2906 120),Z3973⟩,⟨(R u21 Z1079 21),Z2251,Z3207,(R u21 Z1079 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1510,Z2402,Z3489⟩,⟨Z529,Z1797,Z2651,Z3757⟩,⟨(R Z775 u80 80),(R Z2034 u56 56),(R u121 Z2973 121),Z4018⟩,⟨(R u21 Z1143 21),(R u76 Z2268 76),Z3261,(R u21 Z1143 21)⟩⟩,⟨⟨Z308,Z1569,Z2432,Z3525⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z1870,(R u120 Z2685 120),Z3865⟩,⟨(R Z906 u17 17),(R u57 Z2080 57),(R u121 Z3038 121),Z4053⟩,⟨(R u57 Z1254 57),Z2332,(R u120 Z3304 120),(R u57 Z1254 57)⟩⟩,⟨⟨(R Z375 u136 136),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2541,Z3609⟩,⟨Z681,(R u37 Z1913 37),(R u120 Z2791 120),Z3949⟩,⟨Z995,Z2168,(R u57 Z3124 57),Z4122⟩,⟨(R (R Z1340 u82 82) u92 92),Z2362,Z3328,(R (R Z1340 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1449 21),Z2387,Z3430⟩,⟨Z478,(R (R Z1763 u66 66) u97 97),(R (R Z2616 u59 59) u179 179),Z3668⟩,⟨Z735,(R u101 Z1986 101),(R u57 Z2925 57),(R u81 Z3982 81)⟩,⟨(R u21 Z1083 21),Z2255,Z3225,(R u21 Z1083 21)⟩⟩,⟨⟨Z151,Z1520,Z2413,Z3496⟩,⟨(R Z533 u12 12),(R (R Z1814 u67 67) u97 97),Z2661,Z3773⟩,⟨Z792,Z2046,(R u121 Z2977 121),Z4027⟩,⟨Z1182,(R u37 Z2278 37),(R u120 Z3292 120),Z1182⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1573,(R (R Z2457 u44 44) u176 176),Z3551⟩,⟨Z621,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2689,Z3871⟩,⟨Z943,(R (R Z2112 u73 73) u97 97),Z3052,Z4062⟩,⟨Z1294,Z2340,(R u120 (R u96 Z3308 96) 120),Z1294⟩⟩,⟨⟨(R Z403 u80 80),Z1712,Z2553,Z3613⟩,⟨Z689,(R u101 Z1934 101),Z2806,Z3953⟩,⟨(R Z1013 u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3143 121),Z4133⟩,⟨Z1355,Z2368,Z3372,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1461 21),Z2391,Z3446⟩,⟨(R u76 Z497 76),Z1773,(R (R Z2642 u83 83) u113 113),Z3696⟩,⟨Z743,(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u81 Z3996 81)⟩,⟨(R Z1102 u150 150),Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1102 u150 150)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1526 u32 32),Z2418,Z3503⟩,⟨(R u76 Z548 76),(R (R Z1839 u44 44) u164 164),(R u120 Z2674 120),Z3816⟩,⟨(R (R Z803 u12 12) u32 32),(R u120 Z2054 120),(R u121 Z2981 121),Z4038⟩,⟨(R u96 Z1225 96),(R u37 Z2290 37),Z3296,(R u96 Z1225 96)⟩⟩,⟨⟨Z354,(R Z1577 u32 32),Z2482,Z3561⟩,⟨(R Z642 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2693,(R u81 Z3899 81)⟩,⟨Z954,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3103 u92 92),Z4106⟩,⟨(R (R Z1311 u58 58) u154 154),Z2345,Z3318,(R (R Z1311 u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z411 1),Z1727,(R (R Z2565 u58 58) u178 178),Z3639⟩,⟨Z703,(R u101 Z1939 101),(R (R Z2830 u53 53) u56 56),Z3960⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2213,Z3178,Z4140⟩,⟨(R (R Z1365 u59 59) u155 155),Z2373,Z3384,(R (R Z1365 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1470 u157 157),Z2398,Z3471⟩,⟨Z512,Z1785,(R (R Z2646 u83 83) u113 113),Z3749⟩,⟨Z766,Z2020,(R u121 Z2935 121),(R u81 Z4004 81)⟩,⟨(R u21 Z1133 21),(R u76 Z2264 76),Z3247,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1545,Z2425,Z3519⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1845,(R u120 Z2679 120),Z3823⟩,⟨Z898,(R u57 Z2067 57),(R u121 Z3028 121),Z4043⟩,⟨(R u57 Z1242 57),(R u101 Z2311 101),(R u96 Z3300 96),(R u57 Z1242 57)⟩⟩,⟨⟨Z364,(R u96 Z1589 96),(R Z2486 u80 80),Z3602⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u37 Z1908 37),(R (R Z2774 u53 53) u56 56),Z3940⟩,⟨(R Z962 u17 17),Z2164,(R u57 Z3111 57),Z4113⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2353,Z3323,(R (R (R Z1336 u82 82) u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1735 u33 33),(R (R Z2590 u82 82) u113 113),Z3645⟩,⟨Z724,(R u37 Z1960 37),(R u120 Z2886 120),Z3969⟩,⟨(R u21 Z1050 21),Z2220,(R (R Z3183 u58 58) u190 190),Z4151⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z2377,Z3415,(R (R (R Z1389 u83 83) u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1398,Z2382,Z3425⟩,⟨Z469,(R (R Z1760 u66 66) u97 97),Z2610,Z3663⟩,⟨Z730,(R u37 Z1972 37),(R u120 Z2911 120),Z3974⟩,⟨(R u21 Z1080 21),Z2252,Z3208,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1517,Z2406,Z3491⟩,⟨Z530,Z1799,Z2655,Z3765⟩,⟨Z779,(R Z2035 u56 56),(R u121 Z2974 121),Z4022⟩,⟨(R u21 Z1144 21),(R u76 Z2269 76),Z3262,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1570,Z2435,Z3545⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u37 Z1873 37),(R u120 Z2686 120),Z3866⟩,⟨(R Z908 u17 17),(R u121 Z2093 121),(R u121 Z3039 121),Z4056⟩,⟨(R Z1256 u17 17),Z2333,(R u120 (R u96 Z3305 96) 120),(R Z1256 u17 17)⟩⟩,⟨⟨(R Z376 u136 136),(R u96 (R Z1656 u80 80) 96),Z2547,Z3610⟩,⟨Z683,(R u37 Z1914 37),(R u120 Z2793 120),Z3950⟩,⟨Z1001,Z2169,(R Z3129 u53 53),Z4123⟩,⟨Z1341,Z2365,Z3351,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1452 21),Z2388,Z3441⟩,⟨Z479,Z1765,(R (R Z2618 u59 59) u179 179),Z3670⟩,⟨Z736,(R u101 Z1995 101),(R u57 Z2926 57),(R u81 Z3984 81)⟩,⟨(R u21 Z1084 21),(R u76 Z2256 76),Z3227,(R u21 Z1084 21)⟩⟩,⟨⟨Z160,(R Z1521 u32 32),Z2414,Z3498⟩,⟨(R Z534 u12 12),Z1818,Z2662,Z3774⟩,⟨(R (R Z798 u12 12) u32 32),Z2048,(R u121 Z2978 121),Z4032⟩,⟨Z1188,(R u37 Z2284 37),Z3293,Z1188⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),(R Z1574 u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3553⟩,⟨Z622,(R u101 Z1889 101),(R u120 Z2690 120),Z3872⟩,⟨Z944,Z2117,(R Z3100 u92 92),Z4063⟩,⟨Z1296,Z2341,(R u96 Z3309 96),Z1296⟩⟩,⟨⟨(R Z404 u80 80),Z1723,Z2560,Z3632⟩,⟨Z690,(R u101 Z1936 101),Z2823,Z3954⟩,⟨(R Z1014 u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158,Z4134⟩,⟨Z1358,Z2369,Z3375,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1462 21),Z2392,Z3449⟩,⟨(R u76 Z498 76),Z1774,(R (R Z2643 u83 83) u113 113),Z3742⟩,⟨Z744,(R u101 Z2000 101),(R u121 Z2930 121),(R u81 Z3998 81)⟩,⟨(R u21 Z1130 21),Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 Z185 76),(R u96 Z1538 96),Z2420,Z3505⟩,⟨Z557,(R (R Z1842 u44 44) u164 164),Z2676,Z3817⟩,⟨Z894,Z2055,(R u121 Z2982 121),Z4039⟩,⟨(R u120 (R u96 Z1226 96) 120),(R u37 Z2296 37),(R u96 Z3297 96),(R u120 (R u96 Z1226 96) 120)⟩⟩,⟨⟨Z359,(R Z1578 u32 32),(R Z2483 u80 80),Z3598⟩,⟨(R Z643 u5 5),Z1905,Z2753,Z3901⟩,⟨Z956,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3104 u92 92),Z4107⟩,⟨(R (R Z1312 u58 58) u154 154),Z2346,Z3319,(R (R Z1312 u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z414 1),Z1729,(R (R Z2567 u58 58) u178 178),Z3641⟩,⟨Z704,(R u101 Z1941 101),(R u120 Z2837 120),(R u81 Z3962 81)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2217,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4141⟩,⟨(R (R Z1366 u59 59) u155 155),Z2374,Z3385,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1500,Z2399,Z3473⟩,⟨Z524,(R Z1787 u33 33),Z2647,Z3752⟩,⟨(R Z771 u80 80),Z2026,(R u121 Z2937 121),(R u81 Z4012 81)⟩,⟨(R u21 Z1140 21),(R u76 Z2265 76),Z3258,(R u21 Z1140 21)⟩⟩,⟨⟨Z288,Z1553,Z2426,Z3521⟩,⟨(R (R u76 Z613 76) u80 80),Z1854,(R u120 Z2680 120),Z3824⟩,⟨Z899,(R u57 Z2070 57),(R u121 Z3029 121),Z4047⟩,⟨(R u57 Z1245 57),(R u101 Z2316 101),(R u120 Z3301 120),(R u57 Z1245 57)⟩⟩,⟨⟨Z370,Z1598,(R Z2487 u80 80),Z3603⟩,⟨Z671,(R u37 Z1910 37),(R (R Z2776 u53 53) u56 56),(R u81 Z3942 81)⟩,⟨Z989,Z2165,(R u57 Z3112 57),Z4114⟩,⟨(R (R Z1337 u89 89) u92 92),Z2356,Z3325,(R (R Z1337 u89 89) u92 92)⟩⟩,⟨⟨(R Z429 u137 137),Z1749,(R (R Z2591 u82 82) u113 113),Z3647⟩,⟨Z725,(R u37 Z1961 37),(R u120 Z2888 120),Z3970⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2221,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4152⟩,⟨(R (R Z1390 u89 89) u92 92),Z2378,Z3417,(R (R Z1390 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1403,Z2383,Z3427⟩,⟨Z476,(R (R Z1761 u66 66) u97 97),Z2613,Z3665⟩,⟨Z731,(R u37 Z1973 37),(R u57 Z2923 57),Z3979⟩,⟨(R u21 Z1081 21),(R u76 Z2253 76),Z3210,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,Z1518,Z2409,Z3493⟩,⟨Z531,Z1808,Z2656,Z3767⟩,⟨Z781,Z2042,(R u121 Z2975 121),Z4025⟩,⟨(R u21 Z1145 21),Z2270,Z3263,(R u21 Z1145 21)⟩⟩,⟨⟨(R Z326 u5 5),Z1571,Z2437,Z3547⟩,⟨Z618,(R u37 Z1875 37),Z2687,Z3868⟩,⟨Z941,(R u121 Z2096 121),(R u121 Z3040 121),Z4057⟩,⟨Z1288,Z2335,(R u96 Z3306 96),Z1288⟩⟩,⟨⟨(R Z377 u136 136),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2548,Z3611⟩,⟨Z684,(R u101 Z1932 101),Z2796,Z3951⟩,⟨(R Z1011 u148 148),Z2170,(R u121 Z3132 121),Z4131⟩,⟨Z1352,Z2366,Z3352,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1455 21),Z2389,Z3443⟩,⟨(R Z480 u12 12),Z1770,(R (R Z2619 u59 59) u179 179),Z3689⟩,⟨Z741,(R u101 Z1996 101),(R u57 Z2927 57),(R u81 Z3986 81)⟩,⟨(R u21 Z1085 21),(R u76 Z2258 76),Z3231,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1523 u32 32),Z2415,Z3500⟩,⟨(R u76 Z544 76),Z1819,Z2663,Z3810⟩,⟨(R (R Z800 u12 12) u32 32),(R u120 Z2051 120),(R u121 Z2979 121),Z4033⟩,⟨Z1194,(R u37 Z2285 37),(R u96 Z3294 96),Z1194⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R Z1575 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩,⟨Z634,(R u101 Z1891 101),(R u120 Z2691 120),Z3896⟩,⟨Z945,Z2124,(R Z3101 u92 92),Z4064⟩,⟨Z1305,Z2342,(R u120 (R u96 Z3310 96) 120),Z1305⟩⟩,⟨⟨(R Z405 u80 80),Z1724,(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨(R Z692 u142 142),(R u101 Z1937 101),Z2824,Z3958⟩,⟨(R Z1015 u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3166,Z4138⟩,⟨(R (R Z1363 u59 59) u155 155),Z2371,Z3376,(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1464 21),Z2394,Z3469⟩,⟨(R u76 Z501 76),Z1775,(R (R Z2644 u83 83) u113 113),Z3745⟩,⟨(R Z745 u143 143),Z2011,(R u121 Z2931 121),(R u81 Z4000 81)⟩,⟨(R u21 Z1131 21),(R u76 Z2262 76),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z187 76),(R u96 Z1539 96),Z2421,Z3506⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1843 u44 44) u164 164),Z2677,Z3820⟩,⟨Z896,(R u120 Z2057 120),(R u121 Z3026 121),Z4041⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z2299 u173 173),(R u120 Z3298 120),(R u120 (R u96 Z1228 96) 120)⟩⟩,⟨⟨Z360,(R u96 Z1585 96),(R Z2484 u80 80),Z3599⟩,⟨(R Z644 u5 5),(R u37 Z1906 37),Z2770,Z3916⟩,⟨(R Z957 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,Z4111⟩,⟨(R (R Z1314 u58 58) u154 154),Z2347,Z3321,(R (R Z1314 u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z415 1),Z1732,(R Z2588 u113 113),Z3642⟩,⟨(R Z718 u80 80),Z1958,(R u120 Z2838 120),Z3964⟩,⟨(R u21 Z1044 21),Z2218,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4146⟩,⟨(R (R Z1367 u59 59) u155 155),Z2375,Z3390,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1506,Z2400,Z3475⟩,⟨Z525,(R Z1788 u33 33),Z2649,Z3754⟩,⟨(R Z772 u80 80),Z2029,(R u121 Z2940 121),(R u81 Z4014 81)⟩,⟨(R u21 Z1141 21),Z2266,Z3259,(R u21 Z1141 21)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1565,Z2427,Z3522⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1865,Z2681,Z3825⟩,⟨Z901,(R u57 Z2074 57),(R u121 Z3036 121),Z4048⟩,⟨(R u57 Z1248 57),Z2329,Z3302,(R u57 Z1248 57)⟩⟩,⟨⟨Z373,(R (R Z1605 u87 87) u93 93),(R u57 Z2490 57),Z3604⟩,⟨Z677,(R u37 Z1911 37),(R (R Z2777 u53 53) u56 56),Z3944⟩,⟨Z990,Z2166,(R u57 Z3117 57),Z4117⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2358,Z3326,(R (R (R Z1338 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z459,Z1750,(R (R Z2592 u82 82) u113 113),Z3649⟩,⟨Z727,(R u37 Z1969 37),(R u120 Z2889 120),Z3971⟩,⟨(R u21 Z1077 21),Z2222,Z3205,Z4153⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2379,Z3418,(R (R (R Z1391 u83 83) u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1409,Z2385,Z3428⟩,⟨Z477,(R (R Z1762 u66 66) u97 97),(R (R Z2615 u59 59) u179 179),Z3666⟩,⟨Z734,(R u101 Z1985 101),(R u57 Z2924 57),Z3980⟩,⟨(R u21 Z1082 21),Z2254,Z3211,(R u21 Z1082 21)⟩⟩,⟨⟨Z147,Z1519,Z2411,Z3495⟩,⟨Z532,(R (R Z1813 u67 67) u97 97),Z2657,Z3769⟩,⟨Z786,(R u120 Z2045 120),(R u121 Z2976 121),Z4026⟩,⟨(R Z1154 u151 151),Z2276,Z3291,(R Z1154 u151 151)⟩⟩,⟨⟨Z335,Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3548⟩,⟨Z619,(R u37 Z1879 37),Z2688,Z3870⟩,⟨Z942,(R u121 Z2102 121),(R u121 Z3041 121),Z4058⟩,⟨Z1293,Z2336,(R u120 Z3307 120),Z1293⟩⟩,⟨⟨(R Z379 u136 136),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2551,Z3612⟩,⟨Z688,(R u101 Z1933 101),(R (R Z2804 u86 86) u117 117),Z3952⟩,⟨(R Z1012 u148 148),Z2188,(R u121 Z3137 121),Z4132⟩,⟨Z1353,Z2367,Z3353,Z1353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1456 21),Z2390,Z3445⟩,⟨(R Z481 u12 12),Z1771,(R Z2641 u113 113),Z3690⟩,⟨Z742,(R u101 Z1997 101),(R u57 Z2928 57),(R u81 Z3994 81)⟩,⟨(R u21 Z1086 21),(R u76 Z2259 76),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1086 21)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1524 u32 32),Z2416,Z3501⟩,⟨(R u76 Z545 76),Z1822,Z2667,Z3813⟩,⟨(R (R Z802 u12 12) u32 32),(R u120 Z2053 120),(R u121 Z2980 121),Z4034⟩,⟨(R (R Z1206 u32 32) u56 56),(R u37 Z2287 37),(R u120 Z3295 120),(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨Z353,(R Z1576 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩,⟨(R Z640 u5 5),(R u101 Z1895 101),(R u120 Z2692 120),Z3897⟩,⟨Z946,Z2135,(R Z3102 u92 92),Z4105⟩,⟨(R (R Z1310 u58 58) u154 154),Z2343,Z3317,(R (R Z1310 u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),Z1726,(R (R Z2563 u58 58) u178 178),Z3637⟩,⟨(R Z695 u142 142),(R u101 Z1938 101),(R (R Z2829 u53 53) u56 56),Z3959⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3168,Z4139⟩,⟨(R (R Z1364 u59 59) u155 155),Z2372,Z3380,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u21 Z1467 21),Z2395,Z3470⟩,⟨(R (R Z510 u66 66) u73 73),Z1782,(R Z2645 u83 83),Z3746⟩,⟨(R Z748 u143 143),Z2016,(R u121 Z2933 121),(R u81 Z4002 81)⟩,⟨(R u21 Z1132 21),Z2263,(R (R Z3237 u59 59) u191 191),(R u21 Z1132 21)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1542 96),Z2424,Z3517⟩,⟨(R u76 Z606 76),(R (R Z1844 u44 44) u164 164),(R u120 Z2678 120),Z3821⟩,⟨Z897,Z2064,(R u121 Z3027 121),Z4042⟩,⟨(R u57 Z1239 57),(R u101 Z2304 101),(R u120 (R u96 Z3299 96) 120),(R u57 Z1239 57)⟩⟩,⟨⟨Z363,(R u96 Z1586 96),(R Z2485 u80 80),Z3601⟩,⟨Z648,(R u37 Z1907 37),Z2771,Z3917⟩,⟨(R Z959 u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3106 57),Z4112⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2348,Z3322,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1734 u33 33),(R (R Z2589 u82 82) u113 113),Z3644⟩,⟨(R Z723 u80 80),(R u37 Z1959 37),(R u120 Z2840 120),Z3965⟩,⟨(R u21 Z1046 21),Z2219,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4147⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z2376,Z3412,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1507,Z2401,Z3488⟩,⟨Z528,(R Z1791 u33 33),Z2650,Z3756⟩,⟨(R Z773 u80 80),(R Z2032 u56 56),(R u121 (R (R Z2945 u89 89) u113 113) 121),(R u81 Z4016 81)⟩,⟨(R u21 Z1142 21),(R u76 Z2267 76),Z3260,(R u21 Z1142 21)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1566,Z2428,Z3524⟩,⟨(R (R u76 Z615 76) u92 92),Z1869,(R u120 Z2684 120),Z3854⟩,⟨Z903,(R u57 Z2076 57),(R u121 Z3037 121),Z4049⟩,⟨(R u57 Z1251 57),Z2330,(R u96 Z3303 96),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z374 u136 136),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3608⟩,⟨Z678,(R u37 Z1912 37),(R u120 Z2790 120),Z3945⟩,⟨Z992,Z2167,(R u57 Z3118 57),Z4121⟩,⟨(R (R Z1339 u82 82) u89 89),Z2361,Z3327,(R (R Z1339 u82 82) u89 89)⟩⟩,⟨⟨Z465,Z1752,Z2594,Z3651⟩,⟨Z728,(R u37 Z1970 37),(R u120 Z2898 120),Z3972⟩,⟨(R u21 Z1078 21),Z2250,Z3206,Z4167⟩,⟨(R (R Z1393 u83 83) u89 89),Z2380,Z3420,(R (R Z1393 u83 83) u89 89)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
