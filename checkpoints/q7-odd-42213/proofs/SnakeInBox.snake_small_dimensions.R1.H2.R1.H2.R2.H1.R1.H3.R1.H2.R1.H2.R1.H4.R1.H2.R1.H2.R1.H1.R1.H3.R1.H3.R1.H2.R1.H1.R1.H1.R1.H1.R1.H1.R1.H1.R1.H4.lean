import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2506273 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 62127843418185) (lf 3326231)) (node (lf 92919001391241) (lf 4026941476) (lf 6510321755) (lf 3244397)) (node (lf 118209782161559) (lf 106115691405495) (lf 130857387475110) (lf 123158187999296)) (node (lf 94569275629700) (lf 44535120437257) (lf 9445818464107210014896) (lf 94569275629700))) (node (node (lf 11074084997) (lf 7449600047) (lf 114912724066449) (lf 3309863)) (node (lf 2951695242168969052172) (lf 104465954168982) (lf 53332690034775) (lf 126453501706256)) (node (lf 88520954912905) (lf 35738289045536) (lf 132506789404841) (lf 131956831289446)) (node (lf 127005875314855) (lf 8560262142083443753096) (lf 8523833403) (lf 127005875314855))) (node (node (lf 10134560903) (lf 35737416605737) (lf 6174572564) (lf 3195205)) (node (lf 1946329107) (lf 12685107355) (lf 1144037465621479630) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 13758963909) (lf 69826572574823) (lf 8117414157133615890572)) (node (lf 468400752277372936) (lf 7315628109) (lf 140754603065566) (lf 468400752277372936))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 123709622395033) (lf 3293521)) (node (lf 85772108734596) (lf 105565801365676) (lf 129757942939812) (lf 2080894)) (node (lf 123705863938201) (lf 12027736550504854511622) (lf 131407143362735) (lf 123705863938201)) (node (lf 163831125229612) (lf 7449862223) (lf 3252619) (lf 163831125229612)))) (node (node (node (lf 1204357) (lf 12684992653) (lf 53331750363153) (lf 3211553)) (node (lf 7379454313395251101828) (lf 4026826772) (lf 6510321741) (lf 3244399)) (node (lf 18143619768341) (lf 140200686117039) (lf 62129454243881) (lf 117661166649416)) (node (lf 56628003282983) (lf 468418346611163144) (lf 9445818463007429755056) (lf 56628003282983))) (node (node (lf 13221601413) (lf 12819226791) (lf 123709085524113) (lf 3244331)) (node (lf 7674638256168252850312) (lf 106115288719513) (lf 69825498701903) (lf 1245208)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 15638012073) (lf 7969822190145161576596)) (node (lf 819750800968704134) (lf 181425459019852) (lf 8188166236) (lf 819750800968704134))) (node (node (lf 11208417415) (lf 35737416572945) (lf 51682885648406) (lf 3211591)) (node (lf 1946361877) (lf 4094124061) (lf 53332555735073) (lf 123155772080156)) (node (lf 35736342732817) (lf 1630279) (lf 69826572574767) (lf 35736342732817)) (node (lf 101716168335497) (lf 14832738501) (lf 140203706269886) (lf 101716168335497))) (node (node (lf 79791760533807327459983364) (lf 132503030800529) (lf 1794139) (lf 3342687)) (node (lf 30238247673863) (lf 69823350956091) (lf 61029808365639) (lf 123156577386536)) (node (lf 106113677861009) (lf 118210990497927) (lf 1144045712428351662) (lf 106113677861009)) (node (lf 12483674284) (lf 14027448519) (lf 3326211) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 1433647) (lf 101553901350691461298487312) (lf 3178789)) (node (lf 112710479126669) (lf 34088551858214) (lf 6510321693) (lf 3187075)) (node (lf 13745371906056) (lf 1144019321196298414) (lf 7584161833) (lf 139651399532616)) (node (lf 56628540203047) (lf 119310502125705) (lf 811091) (lf 56628540203047))) (node (node (lf 1105927) (lf 16040583343) (lf 745555) (lf 3178801)) (node (lf 3422740499) (lf 101717040758936) (lf 12913288357932669026382) (lf 109961363914776)) (node (lf 1270046982634954770) (lf 9445602264933595480224) (lf 7584194637) (lf 1270046982634954770)) (node (lf 26940786663461) (lf 14631420108) (lf 7248511036) (lf 26940786663461))) (node (node (lf 22541129293831) (lf 91880723694654925561987088) (lf 122060287959238) (lf 3342663)) (node (lf 1946329093) (lf 532541) (lf 53332488618016) (lf 1376296)) (node (lf 53330676293657) (lf 56630687899719) (lf 13503521126143398363182) (lf 53330676293657)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 141303419248833) (lf 8560118009301034123428))) (node (node (lf 92919001325703) (lf 483379) (lf 6376087635) (lf 3309923)) (node (lf 47832446984199) (lf 69823216705591) (lf 495453140528414758) (lf 109963377180726)) (node (lf 864779649611399312) (lf 963883583378350214) (lf 508967238281003088) (lf 864779649611399312)) (node (lf 7315267629) (lf 16040714439) (lf 3293449) (lf 7315267629)))) (node (node (node (lf 2483200005) (lf 4228243495) (lf 132506252353743) (lf 3326245)) (node (lf 113261375774854) (lf 105015777091751) (lf 123709890977949) (lf 100065222246416)) (node (lf 101715631349911) (lf 35738356162593) (lf 16175145191) (lf 139652339056726)) (node (lf 10847144912193109417990) (lf 7969930299079227113608) (lf 1040507) (lf 10847144912193109417990))) (node (node (lf 2617434119) (lf 26941189333009) (lf 6241689621) (lf 3309887)) (node (lf 84672462880915) (lf 4228341811) (lf 140202833862871) (lf 131951596797976)) (node (lf 119859250946194) (lf 5167980613) (lf 16175177901) (lf 119859250946194)) (node (lf 26940786647049) (lf 7315529805) (lf 69827176546398) (lf 26940786647049))) (node (node (lf 40134925950983) (lf 106114751783057) (lf 122060220711062) (lf 3293515)) (node (lf 86321931657349) (lf 499757) (lf 9445746397716005126304) (lf 1753174)) (node (lf 10625756967207516209176) (lf 56630151012359) (lf 132507192058031) (lf 10625756967207516209176)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 3187075) (lf 8560118009301034107016))) (node (node (lf 110510650499205) (lf 4094058533) (lf 14967087323) (lf 3228009)) (node (lf 100615582834835) (lf 11732696719620923932726) (lf 130857454854342) (lf 131953610063926)) (node (lf 1315075283132653572) (lf 44535120453701) (lf 508966138500743216) (lf 1315075283132653572)) (node (lf 4094009357) (lf 62127843434569) (lf 3211543) (lf 4094009357))))) (node (node (node (node (lf 155653) (lf 12684992677) (lf 44535388905489) (lf 3244315)) (node (lf 110511187435657) (lf 4026941460) (lf 6510321755) (lf 3309933)) (node (lf 118209782145171) (lf 140200686117051) (lf 1908841) (lf 126456722931776)) (node (lf 1368103) (lf 468418346611163204) (lf 8892402629997261095088) (lf 1368103))) (node (node (lf 13221568645) (lf 4058562945784431820814) (lf 132506252353741) (lf 3326247)) (node (lf 6493974569610265067656) (lf 101167352037526) (lf 69825498701915) (lf 131951059927056)) (node (lf 101715631349909) (lf 35738154827808) (lf 128108608430249) (lf 139653412798566)) (node (lf 127004935774343) (lf 647245) (lf 8255283293) (lf 127004935774343))) (node (node (lf 11208302727) (lf 26941055115281) (lf 1761367) (lf 3227973)) (node (lf 1946329107) (lf 1548349) (lf 1843297) (lf 105563585773596)) (node (lf 1318945) (lf 112713432342661) (lf 62129856897103) (lf 1318945)) (node (lf 468400752277356552) (lf 14027432133) (lf 140754603065534) (lf 468400752277356552))) (node (node (lf 40133852274697) (lf 132504104607917) (lf 123159866687688) (lf 3211615)) (node (lf 1237015) (lf 103916332482716) (lf 1892455) (lf 100066832859176)) (node (lf 106113677893777) (lf 118211393167559) (lf 1144046262788341966) (lf 106113677893777)) (node (lf 1433773) (lf 6375989263) (lf 3260675) (lf 1433773)))) (node (node (node (lf 1204359) (lf 15906349229) (lf 62127843385361) (lf 3244321)) (node (lf 9887797121271134789636) (lf 1499191) (lf 794717) (lf 3285391)) (node (lf 13745439023113) (lf 140200551866551) (lf 7047274569) (lf 123158724870216)) (node (lf 30239321546759) (lf 468418346611146760) (lf 1007715) (lf 30239321546759))) (node (node (lf 13221666949) (lf 11745419407) (lf 132506252353681) (lf 3260715)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 69825364451415) (lf 92369177608216)) (node (lf 7969822186296669536392) (lf 7121298999747529801888) (lf 132506789159081) (lf 7969822186296669536392)) (node (lf 1035923583082487942) (lf 1695949) (lf 8188166204) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 62126769446953) (lf 47834259308566) (lf 3227975)) (node (lf 1677893637) (lf 499771) (lf 53332622934096) (lf 126454307012636)) (node (lf 53328528777233) (lf 47834058006599) (lf 62129856700463) (lf 53328528777233)) (node (lf 101716705222821) (lf 13758931085) (lf 141304358904033) (lf 101716705222821))) (node (node (lf 79791760605864921497911300) (lf 132504104607889) (lf 6376104027) (lf 3162467)) (node (lf 47830433718279) (lf 35738356211759) (lf 56631493189671) (lf 126455112319016)) (node (lf 123705863905425) (lf 127007083520135) (lf 1974385) (lf 123705863905425)) (node (lf 1417261) (lf 16040730831) (lf 3350935) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 3288719399) (lf 123709085573321) (lf 3195173)) (node (lf 112711552868493) (lf 34088551858198) (lf 761933) (lf 3219847)) (node (lf 17593863946248) (lf 1581121) (lf 62129453998121) (lf 123159664394326)) (node (lf 56628540137479) (lf 128106595147913) (lf 811059) (lf 56628540137479))) (node (node (lf 1543577607) (lf 16040452239) (lf 679955) (lf 3211583)) (node (lf 5570224147) (lf 105565532782744) (lf 123710025195735) (lf 117657945423896)) (node (lf 1270064574820999186) (lf 9445602264933327044768) (lf 7584194605) (lf 1270064574820999186)) (node (lf 22542605918217) (lf 1679437) (lf 2089087) (lf 22542605918217))) (node (node (lf 40133315338247) (lf 91882494649641645491191848) (lf 999917878962077846) (lf 3162443)) (node (lf 237589) (lf 4362575917) (lf 9445746397716005191888) (lf 1490998)) (node (lf 53330676293649) (lf 47833655336967) (lf 13503584177088541343790) (lf 53330676293649)) (node (lf 8560081976655523119240) (lf 1695823) (lf 141304291786944) (lf 8560081976655523119240))) (node (node (lf 110511187370119) (lf 417811) (lf 8255168603) (lf 3342691)) (node (lf 10256632912558071889926) (lf 69823216672815) (lf 468430992672604198) (lf 117659958689846)) (node (lf 1351717) (lf 1035941177416278150) (lf 508967238281003056) (lf 1351717)) (node (lf 4094009381) (lf 16040714383) (lf 3178765) (lf 4094009381)))) (node (node (node (lf 4630683653) (lf 3154436111) (lf 123709085573265) (lf 3162407)) (node (lf 1187857) (lf 105015777091735) (lf 123709890863261) (lf 105562780467216)) (node (lf 119307817394327) (lf 35738221944865) (lf 15638257865) (lf 126458870415456)) (node (lf 100617059377319) (lf 8560226109437932765320) (lf 1007707) (lf 100617059377319))) (node (node (lf 4764917767) (lf 62125695688745) (lf 6174687300) (lf 3326271)) (node (lf 1220629) (lf 8254906427) (lf 140202833862863) (lf 139648178307096)) (node (lf 1286173) (lf 4899512325) (lf 132507057627309) (lf 1286173)) (node (lf 216195324652584968) (lf 6241755205) (lf 69827176546366) (lf 216195324652584968))) (node (node (lf 40133315338245) (lf 132504104607919) (lf 123709622509769) (lf 3342667)) (node (lf 85772108734610) (lf 499741) (lf 9445746397715736690848) (lf 1835104)) (node (lf 10625756967207516209168) (lf 56630687883271) (lf 140203907735759) (lf 10625756967207516209168)) (node (lf 385069) (lf 6375989319) (lf 3195139) (lf 385069))) (node (node (lf 92919001325701) (lf 4094058517) (lf 14967070875) (lf 3342697)) (node (lf 118207768879251) (lf 11732696719620923932718) (lf 130857454854310) (lf 139650191573046)) (node (lf 95119098552453) (lf 57729259987013) (lf 141303419363565) (lf 95119098552453)) (node (lf 7315365933) (lf 62128917192783) (lf 3227927) (lf 7315365933))))) (node (node (node (node (lf 141838207991812) (lf 11611185293) (lf 62128917192781) (lf 3277083)) (node (lf 110512261177481) (lf 3355738132) (lf 761947) (lf 3342701)) (node (lf 118209782145159) (lf 106115691372719) (lf 7584161895) (lf 131954281152576)) (node (lf 30239724216359) (lf 360328107062231048) (lf 9445818464107209818288) (lf 30239724216359))) (node (node (lf 10000375941) (lf 11879702695) (lf 123709085556881) (lf 3162411)) (node (lf 7674566190327676371080) (lf 104465886920854) (lf 53332690001999) (lf 139647641436176)) (node (lf 6789122479188201341064) (lf 106115691389105) (lf 16175145161) (lf 139654083887216)) (node (lf 127005875364007) (lf 745549) (lf 8255152189) (lf 127005875364007))) (node (node (lf 13355786375) (lf 62125695672361) (lf 52232641372183) (lf 3293509)) (node (lf 172051) (lf 4362575931) (lf 53332690051153) (lf 109961632350236)) (node (lf 18143888220177) (lf 13490495621) (lf 62129856897071) (lf 18143888220177)) (node (lf 97318121824421) (lf 14832771277) (lf 140754602934462) (lf 97318121824421))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 119311374549144) (lf 3293535)) (node (lf 30238247673875) (lf 1564735) (lf 61029942616135) (lf 105564391079976)) (node (lf 123705863938193) (lf 127007486189767) (lf 1080995317645164718) (lf 123705863938193)) (node (lf 1532077) (lf 7449731087) (lf 3293443) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 15906218125) (lf 62128917192721) (lf 3293473)) (node (lf 86321394720901) (lf 34638307680279) (lf 6510321693) (lf 3342703)) (node (lf 18143619768329) (lf 140200551833775) (lf 7047274537) (lf 126457259802696)) (node (lf 56628540153895) (lf 110514274869385) (lf 1007699) (lf 56628540153895))) (node (node (lf 13221798021) (lf 16040452263) (lf 8855378520966094717072) (lf 3309867)) (node (lf 1204243) (lf 106115288604825) (lf 69825364418639) (lf 100065759117336)) (node (lf 7969822190145161576584) (lf 9445602264933595545776) (lf 1080992019110232232) (lf 7969822190145161576584)) (node (lf 1035927981531652230) (lf 1794253) (lf 8188035132) (lf 1035927981531652230))) (node (node (lf 13356032135) (lf 62125695639569) (lf 51682885550102) (lf 3260743)) (node (lf 1677893637) (lf 4362575917) (lf 53332622934048) (lf 131951865233436)) (node (lf 35736342700049) (lf 56630151028807) (lf 69826438291535) (lf 35736342700049)) (node (lf 97318121808009) (lf 15906611405) (lf 141304358904001) (lf 97318121808009))) (node (node (lf 79791760605869319544422404) (lf 8855234388183685070992) (lf 6241869907) (lf 3195235)) (node (lf 47832447000599) (lf 69823350956087) (lf 61029808136231) (lf 139649252048936)) (node (lf 123708011454617) (lf 127008023109831) (lf 62129856946281) (lf 123708011454617)) (node (lf 3288703013) (lf 14027448463) (lf 3178761) (lf 3288703013)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 132505178595529) (lf 3227941)) (node (lf 112710479093893) (lf 30239925518358) (lf 761885) (lf 85771570872336)) (node (lf 17593863929864) (lf 35738356260913) (lf 7047028777) (lf 126458199326806)) (node (lf 10846928735012546469894) (lf 119310502109321) (lf 679987) (lf 10846928735012546469894))) (node (node (lf 2617319431) (lf 1450033) (lf 6107619411) (lf 3244351)) (node (lf 3025491222364862709779) (lf 4228358203) (lf 140202833862875) (lf 123155503644696)) (node (lf 120407060603027) (lf 9445602263833815416992) (lf 1639371844329504812) (lf 120407060603027)) (node (lf 57727112241189) (lf 5436448837) (lf 69827243532351) (lf 57727112241189))) (node (node (lf 22541666164743) (lf 91882494649641645491191824) (lf 122060287959190) (lf 3195211)) (node (lf 172037) (lf 4362575901) (lf 8302034753247350751392) (lf 1572928)) (node (lf 10625612834976674545680) (lf 56629748359175) (lf 140203907735783) (lf 10625612834976674545680)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 141303352131776) (lf 8560118005452542083208))) (node (node (lf 110512261111943) (lf 3959873587) (lf 6376087579) (lf 3178857)) (node (lf 10256777027746147745798) (lf 11732417495893935570990) (lf 495453140528185382) (lf 123157516910646)) (node (lf 3020234789) (lf 1035945575865442438) (lf 508967238280806448) (lf 3020234789)) (node (lf 3020201997) (lf 1712209) (lf 3244301) (lf 3020201997)))) (node (node (node (lf 4630814725) (lf 7449468967) (lf 123709085556937) (lf 3211559)) (node (lf 26940249612297) (lf 855785096552431766) (lf 121510666272924) (lf 109960827043856)) (node (lf 101715094462601) (lf 35738289143856) (lf 15638257833) (lf 131956428636256)) (node (lf 127005338443943) (lf 8560262138234951729288) (lf 1007675) (lf 127005338443943))) (node (node (lf 4765048839) (lf 62126769446959) (lf 6174687252) (lf 3350935)) (node (lf 1677893651) (lf 4501284810151336230938) (lf 140202699612375) (lf 1277980)) (node (lf 51131384569883) (lf 5167947781) (lf 131957301805228) (lf 51131384569883)) (node (lf 468400752277372964) (lf 7315497029) (lf 69827176415294) (lf 468400752277372964))) (node (node (lf 22541666164741) (lf 106114751766697) (lf 123709622509721) (lf 3178833)) (node (lf 83572884127876) (lf 106115557187741) (lf 9445746396616225063072) (lf 1884262)) (node (lf 88521223381137) (lf 12027664488512367419398) (lf 140203907735727) (lf 88521223381137)) (node (lf 483373) (lf 7449731143) (lf 3219847) (lf 483373))) (node (node (lf 110511187370117) (lf 3422855189) (lf 122060556427418) (lf 3178861)) (node (lf 100615582834823) (lf 11732696719620923899950) (lf 1071984270166769830) (lf 109964048269376)) (node (lf 11611218085) (lf 40136939708425) (lf 132507192074449) (lf 11611218085)) (node (lf 11879686309) (lf 53331750412305) (lf 3277079) (lf 11879686309))))) (node (node (node (node (lf 1106053) (lf 15906218149) (lf 62128917192777) (lf 3178785)) (node (lf 110512261243017) (lf 32988704571412) (lf 6241869853) (lf 3211631)) (node (lf 1253401) (lf 140200686117047) (lf 62129454243913) (lf 139650862661696)) (node (lf 25841275035655) (lf 468414498119122952) (lf 9445818464106941382832) (lf 25841275035655))) (node (node (lf 11074117765) (lf 16040468655) (lf 132506252353737) (lf 3195179)) (node (lf 7674638256168252850316) (lf 106115288719529) (lf 69825498701911) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 106115691389089) (lf 16175145129) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 745551) (lf 7315628093) (lf 127005875298439))) (node (node (lf 11208351879) (lf 62126769446957) (lf 51682885648454) (lf 3342661)) (node (lf 1946361877) (lf 4362575931) (lf 53332689952801) (lf 117658213859356)) (node (lf 35736342732825) (lf 112163609419908) (lf 69826572574799) (lf 35736342732825)) (node (lf 101716705222823) (lf 15906513101) (lf 1153061708313116862) (lf 101716705222823))) (node (node (lf 40134926082057) (lf 132504104607913) (lf 123159866572952) (lf 3318163)) (node (lf 47830433718291) (lf 35738356244535) (lf 57731273252903) (lf 109962437656616)) (node (lf 123708011454621) (lf 127008023060679) (lf 1144046262788145326) (lf 123708011454621)) (node (lf 1532079) (lf 4058707078566841466894) (lf 3318163) (lf 1532079)))) (node (node (node (lf 1089541) (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 3326241)) (node (lf 95117487743109) (lf 34638307581975) (lf 6510321741) (lf 3252619)) (node (lf 17593863946260) (lf 864796144299327662) (lf 7584161865) (lf 131954818023496)) (node (lf 56627600613383) (lf 119311039013063) (lf 1007667) (lf 56627600613383))) (node (node (lf 7231862348606289805445) (lf 12819226767) (lf 712787) (lf 3326251)) (node (lf 1543675923) (lf 105565532897448) (lf 12913153249393756520526) (lf 105563317338136)) (node (lf 7969822190145161560200) (lf 9445602264933595545760) (lf 1941613) (lf 7969822190145161560200)) (node (lf 1384489) (lf 1794255) (lf 67077457805372) (lf 1384489))) (node (node (lf 1122313) (lf 62126769446929) (lf 122609976533143) (lf 3293511)) (node (lf 204821) (lf 4362575901) (lf 53332622835744) (lf 139648446742556)) (node (lf 53328528744465) (lf 43435608825863) (lf 69826438291503) (lf 53328528744465)) (node (lf 101716168319113) (lf 15906480269) (lf 141304358772929) (lf 101716168319113))) (node (node (lf 110510650499207) (lf 450611) (lf 8255152219) (lf 3228003)) (node (lf 47832446984211) (lf 69823350956079) (lf 495453140528414790) (lf 105565330604086)) (node (lf 123708011454609) (lf 127008023044231) (lf 62129856946225) (lf 123708011454609)) (node (lf 4094042157) (lf 14966972615) (lf 3211529) (lf 4094042157)))) (node (node (node (lf 2483134469) (lf 7449485359) (lf 114912858284177) (lf 3309861)) (node (lf 918828891648401540) (lf 34088551759894) (lf 6241755165) (lf 1179664)) (node (lf 119307280507029) (lf 35738356260897) (lf 13282160193960348811304) (lf 131955757547606)) (node (lf 10847144907794660253702) (lf 8560262142083443769540) (lf 67076786634802) (lf 10847144907794660253702))) (node (node (lf 4764803079) (lf 35737416622121) (lf 5839151123) (lf 3277119)) (node (lf 10134659219) (lf 4094124083) (lf 123710025162959) (lf 126454038577176)) (node (lf 120409073885339) (lf 1613893) (lf 16175177933) (lf 120409073885339)) (node (lf 57727649128487) (lf 6241787981) (lf 69826438225983) (lf 57727649128487))) (node (node (lf 40133852209159) (lf 106114751783081) (lf 118761685827734) (lf 3244363)) (node (lf 86321931657363) (lf 4094009373) (lf 9445746397716005191840) (lf 1638472)) (node (lf 10625756950164750401552) (lf 56630687948871) (lf 132507192058063) (lf 10625756950164750401552)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 3162371) (lf 8560118009301034123400))) (node (node (lf 84122371432581) (lf 3691405331) (lf 4501428942933745877018) (lf 3211625)) (node (lf 10256777044238822162438) (lf 96114251527134608856891438) (lf 495452590436827174) (lf 126456051843126)) (node (lf 2751766533) (lf 1646665) (lf 508967238012370992) (lf 2751766533)) (node (lf 7315234853) (lf 53331750412361) (lf 3162391) (lf 7315234853)))) (node (node (node (lf 10000343173) (lf 4228243471) (lf 132505178579145) (lf 3227943)) (node (lf 2951695233922430500872) (lf 104465954168998) (lf 1826911) (lf 123154966773776)) (node (lf 119309428007063) (lf 35738289143840) (lf 132506789404873) (lf 139653010145376)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 8523833435) (lf 100616656707719))) (node (node (lf 9597689991) (lf 62125695688721) (lf 5503483924) (lf 3178821)) (node (lf 1677893651) (lf 12819341499) (lf 140202699579599) (lf 92369446043676)) (node (lf 8117288054694580748428) (lf 1459208065542299652) (lf 1957999) (lf 8117288054694580748428)) (node (lf 468396903785332744) (lf 5167947789) (lf 69826371108926) (lf 468396903785332744))) (node (node (lf 40133852209157) (lf 132503030833321) (lf 119311441666201) (lf 3211601)) (node (lf 85771907383428) (lf 106115557073053) (lf 23757373539) (lf 1966192)) (node (lf 106113677893785) (lf 12027736546106405347334) (lf 140203773452495) (lf 106113677893785)) (node (lf 483375) (lf 5302181903) (lf 3227907) (lf 483375))) (node (node (lf 110512261111941) (lf 4093943829) (lf 1810525) (lf 3195245)) (node (lf 118207768879239) (lf 11732696719070832541742) (lf 127558852591782) (lf 117660629778496)) (node (lf 11342749829) (lf 44535120453641) (lf 9445818464107210014928) (lf 11342749829)) (node (lf 12685025453) (lf 53331750395977) (lf 3293463) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1122393c5990b79 0x163421d4729885e 0xc240f4472b8b52 0x16342de43038606) (w 0x1cbe291839a8e5b 0xa0a04bc3cb012d 0x1cce1378731819e 0x43a39ac4bf08a1)) (q (w 0x6141484737819e 0x18a40bc81e105e6 0x177c2ec85e10c22 0x16ea39cc0050bae) (w 0xb0409c473b8a82 0xa4a09cc13f0282 0x1654224473d8b1e 0x1d0613782928e7f))) (q (q (w 0x114a3a1c42f0879 0x6b23a2c4b706c6 0x195214cc2290532 0x5b436d47478d26) (w 0x1d2e156812d0e93 0x1c4a3a6c5cf09ad 0x1c223a7c70b08be 0x1d3e3a7845d08c2)) (q (w 0x1ba6374874b0e01 0x4b4374816d0da9 0x1b9415586ee8dd3 0xaa415686e28e97) (w 0xa9c357474b8e96 0x1d463a586ad0d56 0x115a3a9c36709fd 0x16342dc475586ce)))) (q (q (q (w 0x1c023acc4470eaf 0x1c7a3adc6fd08c2 0x1b6a3aec71108c2 0x114a3afc6d708c2) (w 0xbb42de476186d2 0x1d960af86bc8ec7 0x17e407947678daa 0x1dae2fc80f48ed3)) (q (w 0x1afa3b6c25d03d1 0x1b423b7c6c3055a 0x86c1484771855a 0x109c26e421b843e) (w 0x1dd613782848ee7 0x19622f3c5e70bfd 0x7841d4862d0cce 0xf7c1f287588bff))) (q (q (w 0x1dde1b4800c8eb3 0x18ba3bcc2e50541 0xc82317c1e10bd6 0x1a3c2fd477b85ca) (w 0x1afc15586c08bf7 0xe741e1839e8efb 0x18062f586008eff 0x1c02185c30b03d1)) (q (w 0x1b6a3c0c16102be 0x10bc21f478382c2 0x1d8625987608f0b 0x10fa3c3c59f0b79) (w 0x18b40f047898b2a 0x1e2e0d082a28c5b 0xfbc23c83c90761 0x11f223cc4db09ba))))) (q (q (q (q (w 0x3ec0064135826a 0x3e4006478d81fe 0xb6c2d6478f81fa 0x49a3c9c4910f23) (w 0x23405147958106 0x1e662cc85ac8f2f 0x1e6e1fa85370b05 0x3643cec0d70019)) (q (w 0x1e8616887988f3f 0x323d1c0d9025d 0x1d1c34347a5816e 0x177a3d3c5510752) (w 0x1431487a98d1e 0x80410381d88f57 0x1ea432b47ad8a7a 0x1da23d4c3a9000a))) (q (q (w 0x177600285db0bba 0x111a3b4c26f0501 0x9bc14847af894e 0x8ae11580988f63) (w 0xcfa2f4c5eb0bd1 0x194c2f5c5d90c7e 0x10bc22347b38752 0x1ede2cc85a88f6b)) (q (w 0x10fa3dcc2ed0f61 0x34c21e47bb8b22 0xc0419747bd891a 0x1f0617287b08f7f) (w 0x1f0e06785950509 0x16b23e2c2c30661 0x101c26847c785a2 0x161c100857e8f93)))) (q (q (q (w 0x1f2e168831e8403 0x1f3628984070711 0x3b436947cf80ce 0x1f3e1a487ce8fa3) (w 0xa523e9c0ed0899 0x129c3e947d584de 0x1f5e29985aa8fa7 0x7023ecc407099d)) (q (w 0xb4439945138a26 0x17842ef80048fb7 0x17862ca843c8bbf 0x1f76297817309c1) (w 0x1f7e11482250659 0x112a3f0c5e10509 0x1f9621787e381da 0x16a23f3c62f0d19))) (q (q (w 0x19f429a47e9877a 0xea432985d90fd7 0x1fbe06787748fdb 0x1f823d5c7ab03c1) (w 0x163c14147f1819e 0x1f1c16880cf0fe7 0x1fde13782828feb 0x18a40f047f985a2)) (q (w 0x1fee2c982908c53 0x1ff621e858d0b51 0x16b232bc6570751 0x200621d87ff8b1a) (w 0xa12401c7890509 0x18440bc4805819e 0x142eb85d9100f 0x101c206869c9013)))))) (q (q (q (q (q (w 0x203616783229017 0x10ea407c58f0b79 0x175c00248118912 0x204e07485d98bb2) (w 0x175a40ac48d0879 0x13322ebc0050bd6 0x129c3da45eb891a 0x2066071844c902f)) (q (w 0x206e24580cf0e85 0xbd240ec0e90225 0x10bc225481f8c66 0x208e06581149043) (w 0x32412c4a7099d 0x163c2d6402d805a 0xb6c14148278506 0x9bc415c0c71053))) (q (q (w 0x1bbc0d086e4905b 0x20c60698282905f 0x16aa3f3c7e70aa1 0x198a419c53305b2) (w 0xb823a3c3a90e8e 0x21c09742c18582 0x20d60a9869685c3 0xdc241bc2490645)) (q (w 0x51c191483987de 0x20f624a87429077 0xf1c2c0483f81a6 0x19c28943c78b0e) (w 0x210603381c08a27 0x210e225859109dd 0x10f2422c40b0711 0x15042dc4847892a)))) (q (q (q (w 0xc0418281e89093 0x89c0ff826c9097 0x11420ffc333065e 0x40c22b426d8966) (w 0x213e081800c909b 0xc1c428c4b90b89 0xb7416f81e890a7 0x1906349864090ab)) (q (w 0xa8a42bc1670669 0x159a42cc04b009a 0x153c2ff485b87e2 0x8a40d5485d8a9a) (w 0x21860c684f490bf 0xa8c150885910bd 0x215242cc10108ae 0x217e1998335060a))) (q (q (w 0x96c0f488550f7d 0x13ba3dfc85f04c6 0x12542d648638b16 0x219e2cc85b890cb) (w 0x21a620c84b709b5 0x21ae259849909ad 0x4a2436c07d0f45 0xe2a00fc12d003e)) (q (w 0x69414f486f8816 0x21c618081e8834b 0x13e2439c307053d 0x173c42948758a7e) (w 0x1454286870c90ef 0x21ee217871490f3 0x219a43ec04509fd 0x1404296487f8a82))))) (q (q (q (q (w 0xccc11385c29103 0x17a400248838606 0x22161a8844a8bd3 0xe7a185c30d0615) (w 0x12e422a488786d6 0x60c172829c9113 0x22362a085729117 0xe7a447c53f0b91)) (q (w 0x13d2448c4270a3e 0xd2443a48938a82 0x2256069884690eb 0xb8e0f181e705c5) (w 0x224244bc5990b75 0x14c43d9489186d6 0x25e01480969133 0x1d12023c0470455))) (q (q (w 0x12b43ac422b88b6 0x17962f280048e8b 0x122edc5db0009 0x18940f040058bc6) (w 0x189631381e08bc7 0xea20f0c62b03c1 0x19541d446278ca6 0x194e32c83a88c57)) (q (w 0x137a1d4c65b0751 0x19cc26f46558cde 0x196e33684de8cb3 0x137a336c67109bd) (w 0x1a442fb44df8cd6 0x186e348861a8bef 0x189a2f1c6910bc5 0x1a4426f46278d22)))) (q (q (q (w 0x184e349861289bf 0x176a335c6930cfd 0x1a4c31245db8d26 0x18ae349862a8c4b) (w 0x185232dc6930cb5 0x1a3c30f46158d1e 0x190e34786428c3f 0x19e2325c68f0c95)) (q (w 0x1a3c32a466f8d1e 0x1936345864c8cab 0x782002c68b0009 0x199c2f841e18d16) (w 0x1836333860c8be3 0x193a322c6670c89 0x199c330464f8cce 0x199633386648cc3))) (q (q (w 0x194a2f2c6670bc9 0x18f431d46538cce 0x186631e86188c77 0x183a311c63d0c45) (w 0x1cc448460f8c7a 0x9cc13887aa8c7b 0xa2414181770ccf 0x109c1a283a08ce3)) (q (w 0x68427f46738a4a 0x14dc211857e8cf3 0x1a2e25d83b08cff 0xe7a347c30b0541) (w 0x1602348c4270a56 0x177a2c0c5210aaa 0x1124226843706a6 0x1d6612783208d27))))))) (q (q (q (q (q (q (w 0x224625d841909a5 0x226e287840b0af1 0x13ea44ec5550b85 0x227e29385550342) (w 0x21c2450c3090665 0xcd4197825904c2 0x228e29f85ba90e3 0x1ea2452c1510f91)) (q (w 0xe2a453c4330862 0x1e2414148a9880e 0x6240c787aa9157 0x98412c81e8915b) (w 0x22c607285de915f 0x1e1a459c2e50655 0x10141d447878946 0x92c19148b587f6))) (q (q (w 0x22e600285fc916f 0xef422048bb81ee 0x22fe13b8292917b 0x128c26648c181ca) (w 0x77c17e48c38902 0xc1c37041df85f2 0x165414942f98da6 0x23161b1873485fb)) (q (w 0xa52463c58f0521 0x1e405548c98316 0x101426848cb811a 0x22c607488b0919b) (w 0x1a5a467c5410ae1 0x122c26848d182c6 0x23560f0863691a7 0x236615a88d785f6)))) (q (q (q (w 0x213a46dc59d0b59 0x85c2dd484f820a 0x84c46388dd842a 0x178c31848c7842a) (w 0x197212ac25511bf 0x164c279465d8c4e 0x854109829691c3 0x239610a829091c7)) (q (w 0x236a473c1ef0b61 0xec27948e9858e 0x23b602e882291d7 0xa42475c03911d5) (w 0x15542c348ef85ca 0x23ce2d085bc91e3 0x15542e348f585d2 0x23e61b384f891ef))) (q (q (w 0xe2247dc5550a3e 0xf642dc48fd80ce 0xc7a47fc4a9099e 0x19c08a490185d2) (w 0x241602a881c9207 0x1752473c1f111cd 0x241e2e285c90aaa 0x114a484c5cd0661)) (q (w 0x242e0718349093e 0x16ea486c6890aa1 0xee4395490f8b42 0x7ec3f64911876a) (w 0x24562cd85ac9227 0x18b2480c2c71201 0xbfa48bc2370482 0x41422b49198c6e))))) (q (q (q (q (w 0x10c421d491b86d2 0x247e18185c4923b 0xc0c2e149218b9a 0x114a491c5cd04c6) (w 0x61c0e049258692 0x12a42518652924f 0x12a425186569253 0x24b629f85be9257)) (q (w 0x7a2497c48b0999 0x1162498c26304b6 0x24d607189338692 0x114a49bc3630761) (w 0x8c1cb493986ce 0x8c42b2493b873e 0xda40828452927b 0xcfc3228682927f))) (q (q (w 0x7ec00d89418a6a 0x6441484943887a 0x64c14a494585d6 0x18a42f288b1128f) (w 0x12f422849498c5a 0x172429f84f09297 0x16aa4a6c5ad0b16 0x178c3f5494f85a2)) (q (w 0x53c20484ce8fd7 0x254e080812892a3 0x150427a888b0b75 0x1554491488b8b32) (w 0x12dc02283729247 0x13824aac45508ae 0x10c43e49578a5e 0x21f629b85888087)))) (q (q (q (w 0x115a4acc10108a9 0x220c42a495b8202 0xd34277488385be 0x142c375495d8a86) (w 0x10409746e78dce 0x1240d5495f8252 0x258e2a385b892c3 0x259607380eb0bd1)) (q (w 0x259e32b83a90d26 0x151c1a5874507cd 0x25a630a865687cf 0x16224b5c2250355) (w 0x18c422496d884e 0xb4c4738322908b 0x25c621384da92df 0x11c421e497388b6))) (q (q (w 0x31c087447188d6 0x109c22d84d292eb 0x25e621584d892ef 0x157c4bdc36509f1) (w 0x25fe2aa85c092fb 0x135204ac0950271 0xec209cc4b70826 0xd9c1ce49818832)) (q (w 0x261630a81789307 0xfbe22a83ef08ad 0x13ba4c3c2490641 0x16643b149898a7e) (w 0x263613785969317 0x11524c7c16709b1 0x44a4c8c4510096 0x24f42e2499380c6)))))) (q (q (q (q (q (w 0x129c4c5493d8b82 0x265e05d8282932b 0x26661b581a309fd 0x1352414c26f1051) (w 0xd041cc499b883a 0x150444b499d883a 0x8ac3b083b0933f 0x268625c84d28ec3)) (q (w 0x1d824d1c07d0ce5 0x1cc07f8369133a 0x14f6106853c8ec3 0xc724cec04f024d) (w 0xb4c3eb49a585da 0x9bc17682928faf 0x93c2058576934f 0x26ae12585769353))) (q (q (w 0x115220ac4150b0d 0x109c1d049ad893e 0x26c6039812c935f 0xc1c14e49b381fa) (w 0x8c015812a936b 0x26de022895a8057 0x11844dcc0870259 0x81610281809377)) (q (w 0x1eaa4dec73f0529 0x251414a82e7015e 0x89c2b349bf8522 0x1db612b876c844f) (w 0x27061e0846b0751 0x270e17882f30bfd 0x1aa2283c50712b9 0x3542f4495d82a2)))) (q (q (q (w 0x122c40049c5818a 0x104c20e83b0938f 0x142c28787209393 0x3b439f82929397) (w 0x642f489c08e7f 0xa042d682830b56 0x199e33382829383 0x16b23c9c5990f25)) (q (w 0x742ee49cd85b2 0xa0c144826f04e6 0x117422949cf8872 0x147433c49d18202) (w 0x3c4464817893a7 0x18b431485e50c2a 0x275e0fb85b093ab 0x276611983f30ac9))) (q (q (w 0x275e16c89d70501 0xc1c2e78883065d 0xf422548838552 0xd7a4edc0f1052a) (w 0xcdc27049dd87aa 0x1d5e3ab844893bf 0x4b2030c0610229 0xef41c149b7936e)) (q (w 0x278e0b6833293c3 0x27962cc84a70b71 0x16aa4f3c48b0e85 0x51408a49e98a6a) (w 0x27ae1bc84ca828b 0x19e427d83f106e1 0x10562ad84148cf3 0x26f24f6c17f03b1))))) (q (q (q (q (w 0x11843b949ef81da 0xb8623082e08ee7 0x4a4092808708c5 0x233624488cc88c7) (w 0x165a4f8c087024d 0xfd426749f38b3e 0x27de1a4839c93eb 0x1d524fcc48b104d)) (q (w 0x117c3aa49fb81f6 0x5ac21584da93fb 0x280615487be93ff 0x27ea1e7c3cf0a79) (w 0x118431e453d88be 0x22462e588908c7b 0x268a09cc45b0271 0x117c3b049a388c2))) (q (q (w 0x220e0af88828ec3 0x3821f3c4ad07cd 0x244206dc0db0012 0xfe41f340e18926) (w 0x120424483a887cf 0x1b9e43c86e69223 0x17a44fdc6590b2d 0xd4c1a880ef051a)) (q (w 0xcec22384490e4e 0x280e217843b085e 0x1ca24bcc5cb12f1 0x19c0884a0581da) (w 0x109c2324a0781da 0xa42504c4d709b2 0x13c2505c2b5056e 0x85c10a87fb8ff6)))) (q (q (q (w 0x283e0768110941b 0x284625c845d13fd 0x1504225803909e9 0x194c2f4866d06a6) (w 0xf9e2c883e70752 0x1122509c5910879 0x67c0ea4a1581ce 0x1c06f4a1780e2)) (q (w 0xd5c3d4400b8016 0x18ac33184b09433 0xea4242843a9437 0x287e2f485d7143b) (w 0x288607782770529 0x288e24987e90875 0x52e34b814b0d79 0x289620684090e1d))) (q (q (w 0x1362513c4b908b1 0x15da514c4230936 0x258a515c213043a 0xb4c2d649638b1a) (w 0xa4401c80f4945b 0x11422940f58526 0xd9c13640418082 0x1cf639e85ba84db)) (q (w 0x17fa517c65106bd 0x1cc2518c4ab095a 0x106c1d8473184e2 0xedc266441b884a) (w 0x18840cb4425899e 0x146c47c4a338bca 0x28d61aa84f291f3 0x28de0d0851d09f5)))))))) (q (q (q (q (q (q (q (w 0x81e10381fd0b05 0x6522c1c5d90bd9 0x15da0cac6290c3e 0xb9c48b4a39880e) (w 0x215a51dc31f0646 0x101c3d9485790aa 0xa542c984f0947b 0x40c22a4a3f831a)) (q (w 0x5b422e84dc9483 0x83410581409487 0x3fc0208126841b 0xa0c00c88088083) (w 0x23c0514a458502 0x10b2523c077115e 0x29261f483730aaa 0x17fc44b821d0f61))) (q (q (w 0xb2c24984851386 0xf5c2b84a4b85b2 0x111a526c5470b72 0x1962527c4ad0696) (w 0x29461a88353138a 0x3ac00981ed0ccd 0x294e08781150512 0x1e5248cc1e11231)) (q (w 0x128432b479588be 0x85c2a84a55894a 0x1254069882694af 0x296e18585c894b3) (w 0x1ea2418c2cf1061 0x3b41494a5d8672 0x1141b84a5f84de 0x298e28c84fa94c3)))) (q (q (q (w 0x299632b864b06bd 0xa8a533c6550cad 0x129c5014a698202 0x2dc0974a038b32) (w 0x6343d84a6b825a 0x29be1a384e094db 0x17fa538c0cf0221 0x6340e04a738a66)) (q (w 0x29de165862c94eb 0x258614f89610541 0x28ba4efc17313bd 0xd2440c4a2f8bd2) (w 0x16543f14819854a 0x19542cb4a79852a 0x29f606c812494f7 0x254a53fc0ef0891))) (q (q (w 0x40409649538552 0x2a0e40782909503 0xbf607682fd0fc5 0x1fd2542c47f0875) (w 0x17a43284a878916 0x176c3b54a8986ba 0x15fe2e5857e8ed7 0x16a2034c58300d1)) (q (w 0xa422c1c59b090a 0x70a470c18d11c2 0x3142ee4a8b80ce 0x15162a285fe951b) (w 0x1142547c5990b55 0x33c45547cf8f9e 0x32c05e89489523 0x2a5645886289527))))) (q (q (q (q (w 0xa4254bc2710501 0x15342dc4a9984ea 0x121448e4a9b8952 0x2a7e13988ba953b) (w 0x134232ec65d0821 0x2a861ff838b0776 0x1352551c2e9121d 0x18340ad4aa588b6)) (q (w 0x2aa61658730954f 0x702555c42909a9 0x62c2ef4aad8432 0x11ac2d44aaf8c52) (w 0xb2c2d54ab18b36 0x7bc2ff4ab38b3a 0x2ade0258370956b 0x2ae62bb81f10ae1))) (q (q (w 0xaf255dc3370f09 0x12242684abd8266 0xdc01a8a78957f 0x189430e4a7981da) (w 0x16a41db85709583 0xf6c1c14ac38a62 0x2b040cb4ac587ae 0xbbc174862c9583)) (q (w 0x218e431873a958f 0x1382564c42f1445 0x16121c6c393071a 0x162c27843938856) (w 0x21262a088491597 0x18a2566c0f10bbd 0x8842784acf930a 0x63c51a4ad18432)))) (q (q (q (w 0x1ec40d88280946b 0x22e407a4ad3863a 0x2b560fd85789173 0x261a56bc45f1371) (w 0x16543de498782a6 0x117c4f84ad99062 0x2b760bc877495b7 0x44256fc0d50bbd)) (q (w 0x15da570c05501d6 0x70a571c3e107ae 0xf6c2254ae5803a 0x2ba61ad844a95cf) (w 0x2bae07085310af1 0xea419f846b1239 0xcfc50e4aed8c8e 0x11bc2cb4a1d8c8e))) (q (q (w 0x2bbe1ee886688df 0x2452578c4ad088e 0x84c0cc4af3890a 0xec20ccc1bf0386) (w 0x2bde24c8af58936 0x6fa57cc2e5112d 0x16744f44afb807a 0x189c2ff8afd8cfa)) (q (w 0x16742d54aff890a 0x23f41eb83a89603 0x111407389650bae 0x2c160b386da9607) (w 0xcfa583c2ed0b75 0xce41d44b09876a 0x541be85d69617 0x541be87b2961b)))))) (q (q (q (q (q (w 0x2c3e225811107b6 0x10fc1dd872908e2 0xa5a588c42f087a 0x12c4176873d09da) (w 0xf6c2ed8a2f0cc6 0x2c4e2c78a228e7b 0x259a58ac5a70511 0x39c2eb834b090a)) (q (w 0xeec223872901d6 0x259e217843d087e 0x70c36a831b0511 0x259c00a801d11da) (w 0x2c5e067842f087e 0x17fa4b3c0cf12cd 0xac258cc86707ba 0x2c6417c832b054a))) (q (q (w 0xa2413882c305b2 0x8d41098485100a 0x740df81c30306 0x10f421f81430776) (w 0x259c066805d11da 0x111c07180ed162e 0x23b6083842f0e52 0x11c45708b03161d)) (q (w 0x10bc21e843f0776 0x2b241d4496791da 0x2c0e25584ad0b32 0x6624b3c0cf12cd) (w 0x18941f0861d09de 0x6fc0e182130bfe 0x164c13881ef161f 0x11140e188050512)))) (q (q (q (w 0x283c08883bb003a 0x17421e843f08e2 0x23b44b38001019a 0x122c21e48ed885e) (w 0x23b647686d092cf 0x2c5e28f8427072d 0xec258cc6190cb1 0x24b427e4b1b896a)) (q (w 0x2c761638b00925b 0x2c7e19d834b0f51 0x17fa4dac2a91369 0x2b92590c3570312) (w 0xc1c1504ae5802a 0x69c27f4b238552 0x2c9e42582a0964b 0x2ca600880190385))) (q (q (w 0x1b7c2e587730dad 0x8e43144b2b82c2 0x2cbe47686a8965b 0x2cc60ba82cd0511) (w 0xa22599c0d51519 0xea259ac17503de 0x16fc2de83dd0b3e 0x2ce60f881c2966f)) (q (w 0x10bc223803b1519 0x27ca546c0d50e52 0x10bc19c8b1f14a2 0x14941cb49f3818a) (w 0x6621cbc461084e 0x1a21bec37d06a2 0xbc447940a18142 0x9bc0ba873891e7))))) (q (q (q (q (w 0x2c8430f81989677 0x16f20ccc1bf0c52 0x13e230fc5a1056a 0x175a590c5190aaa) (w 0x121458f4b3d86fa 0x2cfe1dd81770bae 0xeec2ed861d1679 0x111c01d843d087e)) (q (w 0x66259ec729085e 0x70c59a8213090a 0x9c459e8015037e 0x10fc1dd8b3f050a) (w 0x10bc223803b087a 0xd445334b358e52 0xd5c26f4b3d8696 0x2cf419f87b30c7e))) (q (q (w 0x2cfe1dd85a50b2e 0xa0c2178b41890a 0x10fc59a800304e6 0x2cd62178447087a) (w 0x1d740b682a90251 0x1aec383871f0df6 0x91411d86288ebb 0x124c2428656848b)) (q (w 0x90e1218b2c9687 0x90c1098069037d 0x2a5a034c5df0c52 0x2840e04a978596) (w 0x22b403481bc8143 0x2a325a2c2d9165b 0x11ba546cb3511da 0x10fc1dd8b1f0cda)))) (q (q (q (w 0xd44217826f087a 0x2d1e0c28628966b 0xeec2eb4b49837a 0x26fa5a5c43d087e) (w 0x9140de49bf831a 0x6140de4a0b9416 0x3540bb8774969b 0x10bc59a8b4a969f)) (q (w 0x2d2259acb4f0bca 0xa0416682c5122e 0x2c2c21d4b4984de 0x29442cb8b430b36) (w 0x17a41a5842f04de 0x3c459a8b4f0bbe 0xbac3144b0b81de 0x9242cb831d0576))) (q (q (w 0x28ec4df81570cda 0x9bc5a482d102ea 0x2d1c05049bf8c16 0xf7c2cb808b0b3a) (w 0x28bc4ee866d0746 0x17d42f486510bca 0xef42d845f58bbe 0x2d0c50f843b13bb)) (q (w 0x8543144a1f8bbe 0x165c0d8859d0f62 0x287c1ab866d0bea 0x10bc137817504fe) (w 0x6c606985e50bbe 0xb640348b2d0be9 0x5640d882810596 0x1794217826f137e))))))) (q (q (q (q (q (q (w 0x2c2c06985df0c16 0x3bc4768b4f166a 0xaec2cb406981e2 0x163c2d441b18522) (w 0x1ca403484468577 0x10ea034c42f151a 0x10bc223848b13d6 0xf541da8a1c86af)) (q (w 0x10ec26580d5138a 0xec1ab848b087a 0xd5e2178729088e 0x57c500406980d2) (w 0x27ae1c4833e8beb 0x287619c8353163d 0x2bea4b8c46112e1 0xcc0df4a3b806e))) (q (q (w 0x28ee51d844b0072 0x1b32546c1610d79 0x1c7438286f91106 0x15e257dc6b90e4a) (w 0x9c1024b0b877a 0x22d458583a8804f 0x2c2e45684f0840b 0x2d2596c5dd0895)) (q (w 0x8842a940b581de 0x19b40c68a6d09ea 0x11cc576859714a2 0x10bc13783a7074a) (w 0x16d44fd43a78d1a 0x2bb6571853493f7 0x8dc33e8b358752 0x2cc433885d90bd2)))) (q (q (q (w 0xa0c139828902ee 0x16448b8926968f 0x249e3d986530bfe 0x70433e82370bc5) (w 0x26ac01980390a6a 0xf6c1eb83e10896 0x9c42d58b47124e 0xa2414181770b1e)) (q (w 0x2cb2493c2d11662 0x10bc13985d7163e 0x12c442e84f4963f 0x17fc32a86630312) (w 0xe22596c6570c56 0x196419f84f50366 0x6cc1114b478c8e 0x62427a4b498372))) (q (q (w 0xe2419f863f09be 0x18ec31781df1692 0xf8c1f084ad168e 0x2cfc2cb8b2d07ae) (w 0xa0c0ba82cb0b4a 0x249c2458b1f050a 0x10fc238843d0926 0x8e4208463b885e)) (q (w 0x61c1c481c10476 0x17fc1a980590cbe 0x27a20c3c7b30c56 0x19143218683048a) (w 0xe41c481c1067e 0xf6c1eb844b0066 0x163c1388279030e 0x19b2208ca3b02ea))))) (q (q (q (q (w 0xe2427a833f0c8a 0xf5c1f080330072 0x2cfc0c385970896 0x104414182cb0b4a) (w 0x122c31d8a3b02ea 0x10fc238843d0926 0x6645874187885e 0x164c13882d90426)) (q (w 0xa1414481bf0386 0x61c0008177002a 0x10f421f84710926 0xdf42254187885e) (w 0x16bc1de85d70bba 0x187413d858f0872 0x10bc13e8a3b0bb6 0x2b9a0ccc0c501aa))) (q (q (w 0x28ec2ef8b430bba 0xdf606280d5085e 0x10bc13e81990876 0xef459a4199830e) (w 0x245c57989d70b62 0x104634282d111d2 0x287452884730b2d 0x31406a85dd0896)) (q (w 0x1e044b845af885e 0x1abc36187010dfa 0x197e2aa8a628c77 0x28ba493c3070b89) (w 0x112c13f82cb168a 0xcfc1d185dd143e 0x3544e286470b5e 0x61c2178199018a)))) (q (q (q (w 0x18ec17c85c48b5f 0x91429a85b093d3 0x137c34185970b3a 0xcfc31f86450c86) (w 0xe41c481c109ea 0xf5c1f0844b0066 0x10e406a8a1b07b6 0x10bc51d827f02ea)) (q (w 0x9fc3cc8af313ba 0x66421c85af1476 0x23b40348187085e 0x1a0c3e6853489bf) (w 0x1ecc329835300b2 0x129425085b1077a 0x28ec0ba827f09be 0x61c06a84390b5e))) (q (q (w 0x137e21788ed00d2 0x17f41ed80f30895 0x10bc4e280050752 0xe1a002c0c501aa) (w 0x2bfa079c35300b2 0x16be24982370496 0x16bc18e8ac70961 0x122c329862b0cc6)) (q (w 0xc7a2d7c49308d6 0x183431b815705fe 0x1a0217fc62d03c2 0x2c042cb85350caa) (w 0x92411b82ff0b3a 0xcc01c81c109ea 0xf84256844b1356 0x10bc2d783db07ae)))))) (q (q (q (q (q (w 0x224a17fc4930916 0x195429a818f06b6 0x12c42cc85970b56 0x194c31586830cc6) (w 0x11ac245842f1686 0x1734493418f8926 0x27a22d7c6f50e02 0x16be57d85af0b96)) (q (w 0x180c31481df1579 0x168c2cb86550c6a 0x13d42d785710476 0xcc01c875d0382) (w 0xf84256844b01c6 0xbfc0c783db07ae 0x5d413f800501e6 0x122c235849306fa))) (q (q (w 0x3140cc84df0876 0x127c47681870176 0x3ce217889500d2 0xf5c1f085e9168d) (w 0x165c2258b2d01de 0x5d416585a5167e 0x11c4141848b0926 0x2d3c21e843f0eea)) (q (w 0x61e217826f13b6 0x6143d882150141 0x9bc0ba808b13aa 0xa02045c5d90be6) (w 0x165c2ce808b0b4a 0x26fc0ac88610cb2 0xf5c1f183e10706 0x10e42498b4307b6)))) (q (q (q (w 0x17944e288950916 0x3142ec86070bbe 0x10bc13789db030e 0x9fc505408b969e) (w 0x165c32c8af3031a 0x177c2f28473074e 0x27145818b4f018a 0x10bc13789db030e)) (q (w 0x90c5a6862c8143 0x16c40aa827f0596 0xed41de84d113ae 0x19a413783a90962) (w 0x6e457685b082b3 0xe8c137828102ea 0x1ec410a81bc831f 0x9fc16c862d030a))) (q (q (w 0x19642cb859d031e 0xf8419f838910c2 0x5641d183db07ae 0x22c21d84110142) (w 0x191c3428b030c0e 0x27142ec85e50bbe 0x1a44768187018a 0x9bc4ed8b4f112a)) (q (w 0x1ae2034c0f3085e 0x185a045c6b51412 0x3bc45f40a18c8a 0x566008838a81e7) (w 0x14fc2c988ef0b8d 0x61e0c6886109e6 0x165a0c7c1830cbd 0x9d40d8419984ea))))) (q (q (q (q (w 0x6662ce81988363 0x90e0af816d0d91 0x4943ad80e31109 0xe243af42ff825e) (w 0xdf60928129009e 0x18b21d3c1570645 0x6bc034441185d6 0x137e01981c080d3)) (q (w 0x168e10e8219112d 0x1aec35c85cb0115 0x16be4e18a1a8117 0x10f22f9c63b0e09) (w 0x95c42a45fd819e 0x173c199832f04af 0x59c31dc2a7060e 0x190e13789da8c7f))) (q (q (w 0x14ac4d74663938a 0x233451e475d810e 0x2c1435e489389a2 0x23b606786a8917f) (w 0xc0a477c5390605 0x26fe197833504ba 0x1b424eac8ed0e85 0x14c1c449dd80d2)) (q (w 0x271450e815500a7 0x2bac10287b30c1e 0x27a606280d30036 0x190c504c9d71489) (w 0xccc16182f904de 0x31435e815f066a 0xab4034842f01a6 0x90e06982429417)))) (q (q (q (w 0x1b7c2e682671415 0x18a2505c9d513ba 0x177c5228a2b0596 0xbe413786430f62) (w 0x8d4473832b05ca 0xab4083806913d2 0x10ec00d88930286 0x55250fc0c5085e)) (q (w 0x17fc307823f847e 0x239c2ce83bd0752 0x224c4f485ad0b62 0x34c217843b0036) (w 0x131c0838a1f0586 0x128421d801b1126 0x27544ee842f094a 0x173c36d48939416))) (q (q (w 0xdf24f4c2ad137e 0xf6c1eb844b01c6 0x16c423983bd1436 0xb0c156843b0b5a) (w 0x224c121842f13d2 0x90e4ea89dd0176 0x149c0be853909c1 0x1d0c12186e086fb)) (q (w 0x182c11f86288487 0x90e12186d4847f 0xcca449c30b0b89 0x1db24eac3030eda) (w 0xcbe19a832f0602 0x198a3b6c0cf0d59 0x9bc5044663885e 0x27a61688643018a))))))))) (q (q (q (q (q (q (q (q (w 0x295414089d71309 0x16c42d683bd0b1e 0xb442d8498585a2 0x1d0c00d89849413) (w 0x1a4121842f0876 0x282e1de8a08930b 0x1bda50fc58f0501 0xf8427084ef0a3a)) (q (w 0xa040b98a1b07b6 0x16b4579858f0b16 0x1b8c50482d10a5e 0x10ec19b898500d2) (w 0x10f251dc42f0486 0x28ec4f4c42f13d2 0x10ec505824300d2 0x27c251dc42f0486))) (q (q (w 0x13ac0cb49f188c2 0xb14166862c947b 0x298e06786b494ab 0x13bc270851d0d6d) (w 0xa041ed83e102e6 0x28241688a1b0a5e 0x26143e3858f0b16 0x10bc121843b066e)) (q (w 0xe242eb4abd965e 0xf5c225810b01d6 0x2af405f8a1b07b6 0x10bc21d801b130a) (w 0x10bc21d8a0b0e86 0x86427a4a0b8486 0x282c23987c6957b 0x287c2d644738486)))) (q (q (q (w 0xcc32289ea9417 0xf5c0bc844b0c2e 0x286c4eb828107b6 0x16b457980050b1e) (w 0x41c50482d1077a 0x1d0c21d801b08e6 0x26141218069085e 0x1a42002ca3b0516)) (q (w 0x112a121c461010e 0x11843ae447386a6 0x1d7606786b88d23 0x261606780d30d4d) (w 0x112a4f5c8ed0879 0x47e071811f13ee 0x1af2239c0f108e5 0x57434b47838f06))) (q (q (w 0x38c41049f78d7a 0x122c2498a1a9477 0x1f941ed800508d6 0xb7416f89d495cf) (w 0x1b6a16ec5cf137e 0x2c4216fc0050916 0x271421f49bf81da 0x286c25883bb0cd2)) (q (w 0x59c36a49d588d6 0x2bb631d86d495d7 0x1af459782df15d6 0x8545294afb8da6) (w 0xc7c19186a911da 0x7dc4034a538286 0x163c00e85ab0bb2 0x39c54882830512))))) (q (q (q (q (w 0x39e03480cf01d6 0x2bec16888210d52 0x130c2358a1b07b6 0x1254002849305be) (w 0xb743774afb800a 0x1b9257fc6e30d82 0x1af235fc6bf1106 0x1e0c57f86bf15da)) (q (w 0x2bfa576c74b0986 0x1d2c26186c10f02 0x5b40b086c29603 0x2c3e4e98702960b) (w 0x10bc03d80d905fe 0xd4458742ff8986 0x1d6c4dc86fc961f 0xd2417f878f161e))) (q (q (w 0x1a457642ff8986 0x1bc23adc2df15f6 0x2ec21c89f1158a 0x1bc428d84e09373) (w 0x13bc1c4852f0dee 0x164c0b980330b56 0xa2419b89cf0b1e 0x38c4dc843f0506)) (q (w 0xf6c1eb83e10896 0x130c235842f1436 0xb7c57d8a8d020e 0x1424980690dc6) (w 0x27524dcc75b05a2 0x2b141c58383006e 0x27c456286d693ab 0x1b72576c0bb0872)))) (q (q (q (w 0xa0c2c9878b09de 0x38c36882ab15da 0x286c1ed83e10896 0x130c2358069085e) (w 0x26e416f8afb151a 0x1d6c16880050926 0x175a3adc005092a 0x2ec3ba843f003a)) (q (w 0x201a4dcc37713e2 0x273c3ba85d905b2 0xf5c4ea84390676 0x1b5c249846b1436) (w 0x112c07180ef1372 0x11ac0348a1b07b6 0x124c21786430986 0x1d6c57386a9160a))) (q (q (w 0x26e64ee82df000a 0xb4457182471489 0x110c529808a93ab 0xb44573847f093e) (w 0xf6c22580ef13aa 0x124c2358a1b1372 0x10bc321826f000a 0x1a416f84c30eb6)) (q (w 0x7d40f6809e8117 0x27c459586c494a7 0x2754045878313ba 0x38c07780bb158a) (w 0xb4422587f7139e 0x2b9c50d89b907b6 0x11ac23f80690926 0x190c16f84c3000a)))))) (q (q (q (q (q (w 0x22e3ad826f085e 0x202216fca3d0b2d 0x7409e82d7016a 0x34c3ba8283087e) (w 0x1d6c321826f0116 0x1b840028069085e 0x22e0718728800b 0x1a6a05aca050d51)) (q (w 0x50c0ae84cf081a 0x1d6e00e8b4a827b 0x2bfa1abc00506ad 0x4ec37a86ef02ce) (w 0x11de2cd84769373 0x2756213852b0b0d 0x1b6a4eec2d101cd 0x745a04a3d86ae))) (q (q (w 0xa0c21e843f088e 0x41c5994a8d8eea 0x7450e8b4a958b 0xa0c144843f04e6) (w 0xe9a573caf3085e 0x1b40fa81ed013e 0xf541ef834b148a 0x9bc4f482811686)) (q (w 0x177c2f78609158a 0x2b9c05780d50bb6 0x1a4217889505a2 0xa12057c03b020e) (w 0x1b020fac43f0eb6 0xbe415043a79372 0xe9e1d380e30daa 0xe9c36982a70da9)))) (q (q (q (w 0x1ca41ab8069112a 0x2d4597842f000a 0x2ccc57343a7800a 0xf7e01d82d113ba) (w 0x17be01d80cf1665 0x111a4dcc9d30db9 0xe9c394842f07be 0xe9e00280b5000a)) (q (w 0xf7e362863b0df9 0x274c38188830d95 0xf7c223834906a2 0x1d2c58086bf05c2) (w 0x2ec0028069085e 0x28f41d380d3160a 0x29442cd859687bf 0xd2c5a1843b143a))) (q (q (w 0x111c36889f10dae 0x190c39485df01c6 0x1a421783df04de 0x35406280bb000a) (w 0x28f41d380d3160a 0x10bc17f84468697 0x2c0435f874b0c76 0x97419942ff960a)) (q (w 0x1b0a1efc5cf060e 0x22c34783df05fe 0x1d2c5828b010d7e 0x28f4002883d00d2) (w 0x2a32045c34b074e 0x14217808b04de 0x5ac34a408b8696 0x2bc223416b82c2))))) (q (q (q (q (w 0x140458729085e 0xa22002c3a706ae 0x14370408b8eb6 0x2be10c8196800b) (w 0x165a17fc33b070d 0xa7a1a5c485167a 0xbcc16f43578342 0xb7e14982950b6a)) (q (w 0xae42cb84e90cd9 0x26ca15cc5990b72 0x441c343a788c2 0x29721efc33b087e) (w 0x10040ac463b8676 0xcf41af8551087e 0x18ac2ed864f0d1a 0x65c30e86210c46))) (q (q (w 0x167c1ee84ed043a 0x1d8c07785bf1506 0x111c01d806905da 0x5660028729085e) (w 0x65e05f80cd0bd1 0xe1a19ec5490b75 0xd4e1a9844b0066 0xd2a346c2e10dad)) (q (w 0x28da1a5c42f0b32 0x26e234ac9d310b6 0x1afe22588850692 0x10bc1a9843f1666) (w 0x23b421f4353820e 0xd4c369474b885e 0xaac34643538e96 0x2ec06987830d1b)))) (q (q (q (w 0xd4c253842f087e 0x1e0c0924353800a 0x1b6a3adc0bb01a6 0xd4e00284a706a6) (w 0x1d2a3b1cac7112d 0x1a436886d306a6 0x16ac0fb817886a7 0x1efa3a5c2d10512)) (q (w 0x1e2c36e48838ba2 0x220c36f888b110b 0x1b5435f80e3088a 0x1a4217833b0e96) (w 0x1e9235fc0050b32 0x1a344dd83a710da 0x1af435f86d70ebe 0xaac25384950f06))) (q (q (w 0xeec1d486190872 0xe9e00284ad0956 0xd4a346c8dd0639 0xf9c36f43a7874e) (w 0x2b2417088830dae 0x31406a85970daa 0xb443c186bd0176 0x1e6416d874304f6)) (q (w 0xaac002842f0b32 0x1425584a7074e 0xe9e00284a70db6 0xd2e50e82730695) (w 0x5e21d3c3a70da5 0x16ac14481f7003a 0x2af451843e785a2 0x2214165899f0a82))))))) (q (q (q (q (q (q (w 0x38c22280e71066 0x2bac4418b110dbe 0xe9c35486bd0daa 0xf9c564842f112a) (w 0x166458186190872 0x1b6c0348353000a 0xe9c4f58005094e 0xf9c36a40e7885e)) (q (w 0x1664581861900d2 0x39c1538353000a 0x10e43e386ae8d7f 0x39c15386bf019e) (w 0xe9c1a980050b32 0xd4e00e833e81cf 0x1a436880e70da5 0xe9e2ef8b4281cf))) (q (q (w 0x10fc21d80c501aa 0xae41f382f48d7f 0x18ac32986150c66 0x2b2421c84851686) (w 0xf7435f82210b32 0x10bc223803b10ce 0x31406a87aa8573 0x1e6421e89cd0c3e)) (q (w 0x219c01d82210572 0x16643938729088e 0x39c0028069085e 0xae6312881e81cf) (w 0xd2a17ac16113e1 0x166456486bf090a 0xec002842f149e 0xd2e394842f088e)))) (q (q (q (w 0xa0c1f3c1f302f1 0xa4c31189fa8d7f 0x10bc222835105be 0xedc1c1462384de) (w 0x17a431d83a90e87 0x188c22583df01de 0x39c217864300d2 0xf7e00284ad0956)) (q (w 0x193c2cb84eb06bd 0xa5414986210b6a 0xb7e256844505be 0x9bc2cc8a4b1381) (w 0x13ae4f886d6888b 0x16d605d80d30f06 0x743d446218986 0x188421f82850776))) (q (q (w 0xb7c22580e301de 0x1a425584ad07be 0x14217864304de 0x16d421f462181ce) (w 0xbcc59b45b58986 0x7cc2f485df0c52 0xa142f4c61f003a 0x16d421c83bb139e)) (q (w 0x1ca407180ef0696 0x9bc08386210f6a 0x39c002842f0c86 0x112c07784448b6b) (w 0x1a425683df05be 0x10bc321826f000a 0x16d405a82df81ce 0xeec2f440b581ce))))) (q (q (q (q (w 0x9bc21f82850506 0x1e0c156846287bf 0x7bc04f44458e02 0x294c14041f983f2) (w 0x133c314815503f2 0xf543a282f305e2 0x9bc2448911166e 0x298a0fcc60b0f6a)) (q (w 0x17b403681f9088a 0x35433185df0bb2 0xd2c1ef80bb01a6 0x56439480e301de) (w 0x2d416f8a050f6a 0x10bc32180690886 0x1205ac0e7000a 0x2d421e86631606))) (q (q (w 0x11120fcc0e7085e 0x2ec354878309d6 0xb7c58484ca85bf 0x56439489f301c6) (w 0x198c32381f90f6a 0x10ec21e80d301aa 0x9bc22180b50bfa 0x39c002842f0c86)) (q (w 0x217a002c0690da2 0x13ea034c32f04ae 0xf3c01740b590b6 0xe62073c4e1005f) (w 0x223a0acc41d0686 0x156427d41f9893e 0xb7e0b1832a84af 0x28ba197c48b1405)))) (q (q (q (w 0x129c393434b807a 0x11162988a7287bf 0x118e4368a6b0019 0x28ca244c21d0b75) (w 0x12b422344eb9456 0x1a60b380688b6b 0x17a629b834109c1 0x253a2fec2ef0d19)) (q (w 0x44230fc2d10fe6 0xfa41ba462180ae 0x13f2311c39d0742 0x157c1b8468d8a7e) (w 0x5fc1a284e08e8b 0xd14017874b8a52 0x269c369402f82fe 0x1e9600e88aa8ebf))) (q (q (w 0x1ca414a83db0695 0x1ea6137842f0896 0x1d6a3d0c48b0f41 0x8940d6475b809e) (w 0xbe03f802e835b 0x89624984850bfd 0x23623e3c2c31165 0x1034268481f8432)) (q (w 0x11e4348485b829e 0x161223cc4270486 0x1622442c55b0a72 0xa9c034488b883e) (w 0xb760b382dc80d3 0x22ce0af88550669 0x1eaa4d9c35b1431 0xd2434647ab8326)))))) (q (q (q (q (q (w 0x1a54118829c8d1b 0x1d624dcc1a1146e 0x14a44cc49bb82a6 0xa1416681789333) (w 0xb9c20849c18506 0x273e16181408823 0x10644eec4230761 0x22e04588aa93d3)) (q (w 0x20c24f5c0130511 0xc6c2bc49f384de 0x3c407781f493f7 0x286606986ce9407) (w 0x2ba250ec1771675 0x53c0304a3d81e2 0xa7c3ef896080c3 0x1b7c28886d08fbf))) (q (q (w 0x2d605a84fe94a3 0x1cca529c2731695 0x11f252ec7ef07ce 0x155c4bd4137826e) (w 0x25ee0c1868c88fb 0x29b2539c3fd099d 0x16431d4a8385da 0x1f3602c87cc951b)) (q (w 0x151255ec23d14a9 0x5d414045458a86 0x2b9e02c81c0958b 0x1162136c45b04d9) (w 0x4ec3b34ae9897a 0x17a629285e88ecf 0x284250bc2ab142d 0x147c23e4a118b96)))) (q (q (q (w 0x2236282888c88fb 0x220a53ac50d14e9 0x118423c488382ce 0x28360c88a0c88f3) (w 0x47a09ec13d0f01 0xdc586411d823a 0x1e060b48a46823f 0x4f2523c2db14b1)) (q (w 0x123435e413d82be 0x2bee1a083b095db 0x2ada57fc0630229 0x28dc4e9878b07e2) (w 0x2c060fd8572956f 0x6f2581c337072d 0x5dc1424b098a12 0x2c3e0c68294961b))) (q (q (w 0xa5a58fc0d30d95 0x33407687e30696 0x13da1a5c0f3085e 0x13de2ee803906b6) (w 0x32635b80c90d95 0x1776376850d0e45 0x123f9c3170fe5 0x12b41a54b2b94a2)) (q (w 0xd2e50280ed1622 0x13fa588c3491041 0x111a3d7c7af0692 0x8c434a4b2d89ca) (w 0x1a5606786b68463 0x1c32597c5050dbd 0xa12599c70f0a0a 0x15642c34b3584e6))))) (q (q (q (q (w 0xc7c55e83208ab3 0x15e259bcac7157b 0x19e259dc1f703da 0x91c56346798342) (w 0x14fc40c84fc967b 0x163439685b905ca 0x28da27ec4a70f5e 0x2cf419142318462)) (q (w 0x76c52a47af863e 0xa0a3d7cb370f5e 0x14fc280481984e2 0x140622687570692) (w 0x2b0259bc4371465 0x86453c81f3056a 0x297c14a8a0f0fee 0x29e6076826f0eea))) (q (q (w 0x2cda4bdc97b0ead 0x1cfc4de844905e6 0x7b4191473f81da 0x113259bc2cd0512) (w 0x2bac3614b3d807a 0x2d062878570967f 0x24325a2c24f0645 0x11343ab869307ba)) (q (w 0x1124110872c8d27 0x1cfa349c6930eae 0x1cb607689bd167a 0xc8c18f82e9122d) (w 0x4d609a83b08e7f 0x243601480230149 0x1122029c40b00a5 0x2cf62558435886a)))) (q (q (q (w 0x1ec253fc43714fd 0x325a3c2f3030a 0x3e43c54b4980f6 0x3c4464478b8556) (w 0x2d2e00b81789193 0xc3a587c26f161d 0x2cca187c1e303ca 0x104c26949cb9396)) (q (w 0x2d36100830a9667 0x18b223cc16d08f1 0x8dc1904b5185e2 0x6344244b5385de) (w 0x2d5607182a09093 0x2d5e2dc82210aa1 0x111c224803b14c9 0x2d6e28a86d696b3))) (q (q (w 0x5e2566c0ef1599 0x143c3884b5d8032 0x1be428786f096bf 0x2d8e28786d696c3) (w 0x2d9635b85050d71 0x1b325b3c50b0dad 0x1c925b4c6cb0a0a 0x2d8c36f4b5f96be)) (q (w 0x1b1428786cc96d7 0x1c8c285871096db 0x1adc28586b096df 0x1c14282870296e3) (w 0x27ae4f5811496e7 0x22325bac59315a1 0xd6c226488d83da 0x10dc50a40eb81d6)))))))) (q (q (q (q (q (q (q (w 0x28560b28aaa886f 0xbf442185b70899 0x4044fe484381da 0x12e422d845093fb) (w 0x2dde2e6889c9557 0x59426c4b79860e 0x2df62ab84f896f7 0x325bfc5d1131d)) (q (w 0x32c2ef4b819276 0x107c2b482069707 0x2aba5c2c1e30756 0x14bc4a74aaf830a) (w 0x2e261de8534970f 0x32c55788b10529 0x6a25c5c26f017a 0x2e3627d84f9009a))) (q (q (w 0xcc02f826f153d 0x2a7e08781150506 0x22e2ca82730115 0x1b545c7c14d0d2d) (w 0x2e4e25a89269723 0x2cca5cac36308a1 0x116c5ca4b33896e 0x14fc4404b95896e)) (q (w 0x29045c048818692 0x116c2098363127e 0xb5c0bc4b97896e 0x2e6e4c2810e9733) (w 0x2e7625485470b7d 0x13e62af836d09f1 0x171a2afc5331489 0x20e62e58b211072)))) (q (q (q (w 0x1a36433868d088d 0x28c616982c71461 0x2e7e4b788e90c51 0x136590804d0cbd) (w 0x2e2562c2d91589 0x238c19040b98206 0x2e86168831c91c7 0x5cc2c78b8709c1)) (q (w 0x2e1e16882890506 0x6840ea8a171691 0xa0250bc78b0556 0x6c43124b4985a2) (w 0x6c61ae88a70c92 0x1a1c14a82750c49 0x140d8855311d6 0xdc0588a888363))) (q (q (w 0x2b4453a82970522 0x136a2a9c18d141a 0xeec3a14a8988ba 0x1d1e3a384ae8e87) (w 0x22e24cdc49b1335 0x22e613780c501aa 0x2b6e0948adb055d 0x13d256fc0c515bd)) (q (w 0x10f25d1c19306aa 0x2e9e0628ba58866 0x2a262e784b91511 0x243a46fc8df04a1) (w 0x14c43954ba985e2 0x143c002472b8672 0x163c2d282829757 0xf3c4e785aa975b))))) (q (q (q (q (w 0x124c39549cf8a5e 0x2fc06685e48e57 0x14262848848975f 0x132a424c06714e1) (w 0x31c4134bb18916 0x5b43a64bb385b6 0x2ed62e5897e8e9b 0x219a5dbc42f0875)) (q (w 0x1e225dccae30a8e 0x176a3c4c83101a6 0x17841434831817a 0x54e0a98836850f) (w 0x2df22f0c3ff157d 0x96442a483786da 0x2afe1258b0884b3 0x44a584c24b1741))) (q (q (w 0x2e0a089c0570072 0x7c41914b7d817a 0x15c40e4b8383f6 0x31c16d8288903b) (w 0x2ef61658aae9777 0x2a2a5dfc26f1691 0xf5c2074bc18a2a 0x14d2207c4d1099a)) (q (w 0xb040a04bc38d0a 0x524191413f827e 0xaa44db414185aa 0xb0625984548293) (w 0x140c4dbc337170d 0x33c5e2c0050f0a 0x2c5e1b38b16978f 0x1d2c1d0841d0f59)))) (q (q (q (w 0x7b41444bc9868a 0x172c4784bcb83de 0x122c07084d0979b 0x14ee29d888a979f) (w 0x2561d6849b0129 0x262445c0d9024d 0xafc18842338466 0x7fe0ff85c2857f)) (q (w 0xcc2188c5470449 0x2bd426e4bd190aa 0x57c45088b297a7 0x22ce29f88669143) (w 0x96642f825910e1 0x217e4338875088d 0x6c243ac41f10f9 0x149443a41b18aa6))) (q (q (w 0x21d618082a48aa7 0x21f64a5899106e5 0x177a119c3f30465 0x25621f9c05f00ae) (w 0x1341b8499188be 0x17344bf4bd59642 0xfa61f4873492ff 0x218a39ac9570b61)) (q (w 0x23ac4a348638a82 0x10f400d87b2928f 0x8b427f49578876 0x158c2b383670a36) (w 0x158e19c8810845b 0x16f2408c519106d 0xdc1b0483796ae 0x132a1b0c3830716)))))) (q (q (q (q (q (w 0x115a5abc4a907ee 0x40c1514bd786de 0x9ac2e8839297b3 0x5a413580aa8727) (w 0x264e0a7899284d7 0x23da5edc8550655 0x8bc04c48f78b9a 0x261e1768986845f)) (q (w 0x58400480d90129 0xa41e583468013 0x25606588308053 0xf2e3eb858f1589) (w 0x208c06580130ee9 0x208e1b58b248faf 0x20ea418c36f1649 0x2f64006483b8496))) (q (q (w 0x2f7600286d8964b 0x2e225efcb91021d 0x9c1e84be18d0a 0x183c24a8156804f) (w 0x17fc1d48b83145a 0x10c4242847682af 0x1adc0d0868c87a3 0x140c223886709ca)) (q (w 0xc7223bc005085e 0xf842de44e583e2 0x14d433e8627112e 0x1214168859909ca) (w 0x13961688a8f0926 0x28b616885990b5a 0x15bc1f0846b0f4d 0xc742de85bb042e)))) (q (q (q (w 0x1e642cc894f0782 0x9240a0456f85a2 0x107e20f83a08283 0x16c410a83b90bfd) (w 0x25bc4748323063e 0x51606381448f4f 0x2dea4b7c59508e5 0x5944bc4b7b8856)) (q (w 0xbf4273829682cb 0x2bc14a42fd81da 0x26242e440af8526 0x7c42d549798b16) (w 0x2782169c2d3063a 0xc763a187b70772 0x1c9c3a1c22110cd 0x1e060f287809313))) (q (q (w 0x2a2223cc5d108f1 0x116c59949e182da 0x2c5e22d8b169513 0x2cd20a4c0fd0291) (w 0x13441c4b33817a 0x238e17588e29073 0x2f2256dc45f15b5 0x11841cf4b3580fe)) (q (w 0x142c37b4bc9810e 0x2aec1ce4be38de2 0x14281800d0096 0x29ac0978b350176) (w 0x140c04382ad025a 0x29440b68461000a 0x2c441cd42ad800a 0x1eb4323841d12ca))))) (q (q (q (q (w 0x3c03f874b067e 0xcdc1bb80050a06 0x44408f8820883b 0x1e14217843d0776) (w 0x1eb659786dc8e97 0x1f44528c2dd1372 0x37405680b70e96 0x10bc21e83bb083a)) (q (w 0xab406d80bb0f0a 0x9bc50140b7800a 0x10bc07189b90d5a 0x299206ec00516ca) (w 0x1ca41ed87b30002 0x121427180dd1042 0x10f41dd80b716ca 0x10bc00282dd0f0a))) (q (q (w 0xab406d80bb06ee 0x23641ed89c2816f 0xb641dd88210432 0x28840798a7f0b06) (w 0x14bc3fb843d01de 0x5cc19b84e103ea 0x9bc3ba878513b6 0x14281842f0ea2)) (q (w 0x3763e8874a81b7 0xddc3d980ef8006 0x2ec3c2843d0776 0x2ec07740f3885e) (w 0x20841ed872881df 0x3bc19f864712ca 0x10f41dd848501e6 0xa9c06d842f0f0a)))) (q (q (q (w 0xc4c0d780bb016e 0xf6c3d940b786ee 0x20843a587290006 0x10fc1dd83770fa2) (w 0x36e217843d090a 0x5cc2d289cf09c1 0x1ab40b387750fee 0x11fc41e80db0d4e)) (q (w 0x140c21f843d066e 0x10bc05b82ad000a 0xa7a05bc2ad11da 0x1a5406dc1a10462) (w 0x26143ae863f0a0a 0x38c52840ef854e 0x11c43d940f3854e 0x1d2c394800307b6))) (q (q (w 0xeec00280f31042 0x3ce217843f087a 0x3cc0fac89516d1 0x36a079c42f000a) (w 0x36e15381a110e6 0xddc06d80f316c9 0x1415680b701de 0x1dd40da8a78816f)) (q (w 0x14067826f052a 0x2dc59540db81da 0x3be1de85d6816f 0x34424a843b0b62) (w 0x1f7450540d185aa 0xb4419b84391412 0xf3c106813e81e7 0x25e04b813e841b))))))) (q (q (q (q (q (q (w 0x1722118c97d1635 0x344cc830f0aca 0x174c01781e3026a 0x104c21484d7012e) (w 0x10ec5e4877f08fe 0x1ca419b8349093e 0xaac071811d1042 0x140c21782e113e2)) (q (w 0x21c23080b7000a 0x2f145b9402f9656 0x3419b839d06d6 0x2ec06b80d90f0a) (w 0x2dc0028503005e 0xbe595808708c2 0xbc21781f50009 0x1df407187a8812f))) (q (q (w 0x31406a82e113e2 0x291c3618bc50176 0x2cac0d780b706ee 0xbe04b84e3005e) (w 0x1b340b582d11689 0x291c0b081430d86 0x1b52017c0b7005e 0x2dc01788ed178a)) (q (w 0x25e3318784805f 0x10ec22384ad1685 0x90c3488349066e 0x263205bc02f085e) (w 0x10bc05b86ad0b32 0x4d6256862a823b 0xec423b8ac908d2 0x285c4e983650b32)))) (q (q (q (w 0x19dc32d866f023a 0x138c2b581af0a2e 0x17a4002850306ee 0x8c45da416b805e) (w 0x2ed2118c6bb03eb 0x25c37d42ad896a 0xd9419b83b1055a 0x8c41218691142e)) (q (w 0x145c33d85e902d6 0x138c017856b035e 0x25e002850306ee 0x2dc37d8bbf0e0d) (w 0x2de01784790f16 0x47423b8ac90269 0x3209ac6bb0b32 0x208c08e416b8c7a))) (q (q (w 0xbc0b586bb001a 0x11da0b5c0050a06 0x1aec09a811d0956 0x197a05bc16b016e) (w 0x2dc08ecbcd038a 0x140c04b817302fe 0x19dc32d866f084e 0xbc2b581af0a2e)) (q (w 0x25e2718377000a 0x37205bc0db0df5 0x2b400640dd819e 0x25c0d181a101ba) (w 0x12b434640dd82fe 0x10bc06787e11686 0xd5a09ac0050a06 0x4d20b5c84b054e))))) (q (q (q (q (w 0x15ac0d785170cde 0x8c62718377000a 0x2dc5e3816b0e0d 0x5f408e80dd0462) (w 0x109c002850302e6 0x37604b84e3005e 0x1c1c13382a703a1 0x47644f81a1178e)) (q (w 0x140c08e81f5016d 0x17a404b84e3000a 0x18aa05bc02f01ba 0x16642348ac90b6a) (w 0x10bc1a483650762 0x215c0e4872e823b 0x1b0419b85d104ce 0x2f1c52387850dde))) (q (q (w 0x4740ce80cf084e 0x25c06e85e9016e 0x15ac0d785170cee 0x138c1bb8005005e) (w 0x138c0d780cf14f2 0x2b241a940dd812e 0x37409a85990f0a 0x19dc320866f019e)) (q (w 0xbc2b581af0a2e 0x25c2718377000a 0x38c1524097816e 0x37644b882105ca) (w 0x47651b83490a7e 0x2dc04b89d30342 0x2de29c896c812f 0x14fc27f834901b9)))) (q (q (q (w 0x376002850309f6 0x9e29b80270bd1 0x4d62e8816d12e1 0x130c2e888bf09b1) (w 0x2cfc4768bc482d7 0x134c26c84610393 0x7d6017842702d6 0x72626187830391)) (q (w 0x295c0718779112d 0x145c53281bb1042 0x1a1c000801d002a 0x189c31587b30cea) (w 0x8c62cc8ac9000a 0xbbc0dd805102ad 0x1abc2728a8f122e 0x9c44e2827b04fa))) (q (q (w 0xea42cc84c3019e 0x1e1428b85970ca6 0x195c11886750caa 0x135423082b30c4e) (w 0x11fc24a816b0392 0x127c25584ad12ae 0x60c2cc8ac910be 0x14281842f01ba)) (q (w 0xbc213856b06ee 0x1db206ec09709c6 0x165c26a846104de 0x2d0c24f86550392) (w 0xbc213837716b2 0x3742cc8ac909c6 0x1254242847f0f0a 0x217a0abc42f0876)))))) (q (q (q (q (q (w 0x72621780050a06 0x60c31781ef0375 0x2e3427d82b70422 0x8c6297857b151e) (w 0x225c1468ac70ddd 0x6040f582070a7e 0x2994410823109c2 0x540fa85170b2e)) (q (w 0x19540078001003a 0x1ecc23f84950cea 0x189c1d486570ca6 0x72424f84ab12ae) (w 0x142818157066e 0xbc213856b06ee 0x1664564809709c6 0x3762178af101ba))) (q (q (w 0x255c23f849502d5 0x55e217849f0956 0x2b2457880dd0392 0x109c1bb842f0b32) (w 0x1e0c26a40dd805e 0x24720b5c4c308c2 0x121457985831286 0x1b3a0e4c42f074a)) (q (w 0x286421e41f5912a 0x81c2aa857e840f 0x14dc013847f0936 0x10bc23e83b10682) (w 0xbc21380050a06 0x1b82013c0dd012e 0x3740178027055a 0x163c4ed8196804f)))) (q (q (q (w 0x124c5118669087a 0x20841ed8a1b0962 0x3b421784c3140a 0x1e0a04bc6bb0df6) (w 0x2ec093843b092a 0xdd419b804b0f0a 0x118404382430d22 0xbc21784430986)) (q (w 0x2b24578895681bb 0x8c628686dc840f 0xebc00280dd0da2 0x65a06ec0270d52) (w 0x1c0c1d489bf06b6 0xbb417e834a84f7 0x55c13d827d800a 0x28144108ac9095a))) (q (q (w 0x37436980ed0b32 0xbc21383770dc2 0xa52146c469004e 0x1c0c273827b1626) (w 0x20841ed842f000a 0x1d2a13dca0501da 0xd6c510873d019a 0x2084502800509ce)) (q (w 0x130c36e82a581da 0xace234802706ee 0x26fa15bc49916fd 0xacc13d82b7130a) (w 0x11a4013802f084e 0xace083828d096a 0xb562b588950be5 0x4d415b88950d4d))))) (q (q (q (q (w 0x342170c4b5084e 0x10bc42380c3147a 0x5840a086ca8187 0x11844ff89710d42) (w 0x2f12068c50d0d6e 0x1428b867b0cc6 0x1aa43c189708283 0x30c25a85cb0986)) (q (w 0xb8416a80d10282 0x10bc00284c30566 0x172c013856b06ee 0x1b4c14684b5005e) (w 0x50c54284d88187 0x143437241418642 0x138419b81410e06 0x25b411a825f03fa))) (q (q (w 0x1714172830b0a72 0x5062e58b93096a 0x5ae23f849502d5 0x55c146cbc70e05) (w 0x16645648af116b2 0x109c1bb842f0e46 0x3742348027005e 0x21745188afc8567)) (q (w 0x194c3b1854f0c4e 0xb865e386d485ab 0x374017842702ae 0xddc2cc8ac915e2) (w 0x2cb443340dd885e 0x10bc00280dd05fb 0x30c0a086e10566 0x109c0028503085e)))) (q (q (q (w 0xa7a061c027005e 0x2efc35740dd8616 0x2f1437741418fca 0xe6c1a481410eda) (w 0x142818267039a 0x5062f481730682 0xddc2e581c9012d 0x26fa04bc02f0ad6)) (q (w 0xec20e6c6fb019e 0x30c0e682b3882a 0xbc00285030aa6 0xc3c15986ba861f) (w 0xbc00285030aa6 0x1bba159c0970186 0x2d0c5cf427b84f6 0x145c0a6866f11c6))) (q (q (w 0x1f8c15283db0d42 0x10bc00280ed140a 0x1dec2e342a58392 0x1a642ad84bb029a) (w 0x73413d82a50762 0x72406180270986 0x1aa41bb802f0ad6 0x8d413382690282)) (q (w 0x25c01784270566 0xa5458989b2812f 0x26fc27380cd017e 0x10bc00281c91042) (w 0x1aac05fc6eb01da 0x15ac1bb80970dc6 0x1b8a04bc027005e 0x22cc4ea40bf817e)))))))))) (q (q (q (w 0xddc2e8826702ae 0x9f43694141884e 0x9c05f814104f6 0xddc017856b0392) (w 0x10bc57885991592 0xbb416982d4817f 0x1aac0a086af1316 0x2bc405f86ad0d6e)) (q (w 0x25c2cc81c91592 0xbc2b58377085e 0x36c37b4097804e 0x1404b850d0d6e) (w 0x9c36e4097804e 0x7f42f483b0817f 0x14e4100896d0ab6 0x140c44980db884e))) (q (q (w 0x5365e387068283 0x2f1c383806903e9 0x154c1d84069885e 0x1bb403486ba839b) (w 0x1405f850d012e 0x7140e5829e80d3 0x50434585e90aa6 0x1a406d830b0da2)) (w 0x25c061802f0a06 0x1a600280bf0a1a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,852055),(4,1013422626637553797),(5,10470203527),(15,7969822190145161576581),(19,127008694149207),(20,13423386765),(21,7969880750134456926341),(22,108312969494662),(23,131956496474199),(32,67103352950413652806238343),(33,127558852092039),(35,13825794191),(38,140203907670151),(41,4169432575156477370375),(48,436871705521192977),(52,9445746386166568960087),(69,324292161942224902),(74,216055712751622),(75,1013420429292011607),(80,2662693),(87,88859811125191751070040070),(90,9372026980913873535142),(91,77380144830938617283477677),(92,968374535534575763),(97,123709756612695),(100,1035913686403563541),(104,42540184495352216325381896542070579224),(110,1148519072331563174),(112,663629),(115,72544109348923648565641349),(117,463922444504342535),(119,4021714505176212094980),(121,127547979866133),(122,84023517582450822507331602),(137,328784215422476295),(142,69822808711137822923284567),(143,342312608973602825),(154,8892344075503443386521),(155,999920078253678749),(156,8302025743298712903840),(158,5940558740996196384832),(159,66498004403236016451911820),(162,15944596463624),(164,65289927228437014676447367),(165,85771571437601),(166,1144019866924802073),(169,436884902009708561),(171,40047557430222803996488060559017214024),(172,68010047270111171421732997),(178,77077913344508114605678737),(181,8302034746649273901149),(195,633902377325937933076073472041),(199,140203907670055),(202,17531416839961858464342022),(203,224851805773830),(204,53881573171255),(210,1040435979876753583),(214,1035927981732978822),(216,6328005190341644090209328497324901942636741608603609278496772),(228,61578758774856),(230,9445818453110080217264),(239,1432213955031851062),(240,220455974060076),(252,140200484135007),(255,5192928280497533648345992797618320),(256,9445818464106941382829),(258,1010193228048634083570570797104),(259,38387896192699111007993928),(262,72544293924466170686316692),(269,30239925592079),(274,418877650191630380),(275,1144046262788145329),(277,1013428127551529110),(278,9372026984761090752713),(279,113262516625542),(280,15435898921),(281,16040190086),(287,8032113996839893140672429026410520),(289,8892344063958369771673),(290,1783487578738401321),(298,33852284393686771224117264),(299,1085495069048692902),(300,77378373727311666556936337),(309,72845455346594921403482248),(310,1040455223679312073),(323,50581561704468),(326,1035933474257297433),(332,1035932930072174726),(342,1148550411634614491),(347,72846082666534104833990813),(348,2361467000100808409132),(349,7248511027),(351,1144019321397625006),(352,1013430327178879126),(362,21103766318005511871245392567568179244),(366,9408852893623251181725),(367,58337681405931764137042065),(368,12885614617),(369,12685009052),(378,68009493705635181274251412),(380,106115690905654),(382,4685945929314257789010),(383,468414498118631429),(385,140200686117036),(389,140200551833772),(392,38387564236875824477093932),(398,572014332448677958),(407,572010484829069367),(414,572024230469156911),(432,807168341448901064183173947460),(446,132504305901737),(454,1062960026334036105),(457,8892402629996791210129),(459,8892344063958369992857),(467,418877647506948100),(468,224306412503116),(483,9445818464106941358256),(485,62126769414185),(488,6308978714),(495,69825498636350),(499,1315084628981489668),(500,1148536666665394383),(503,118761685901462),(505,1787969185918369801),(519,831929559901807477600748306448),(520,1819489987813892140),(522,77380661380308926490812592),(525,123709689569425),(527,72846340893921841952358536),(530,53332622811168),(538,51683154124822),(539,51682885181459),(546,4169455102501000265774),(561,534850852282842395259876475014),(567,441403896880578610),(568,6376087572),(569,391858252457369607),(580,572024227046481959),(623,3837138962656239214599),(629,2292169807571370176393482675994628),(635,2231320101671669092205642664525828),(636,1148545463832207567),(638,70126220757660545743331415),(640,8523143429417253658646),(643,508963389319012425),(644,4685981958111276490793),(649,4169292949822187552793),(669,77380144830927622167199917),(670,1040449724912705683),(674,34156250045217882449068076),(681,1153054009516957872),(684,77380144830941916288123055),(687,34156176064564810985127942),(689,53331817504841),(695,69825834000446),(704,77380661380311127124476073),(705,884827),(721,8523210791),(727,237713202851774116047855476780),(747,2804229396311381688324),(748,213856219611140),(749,216055242866692),(750,1144040760464621673),(751,218254266122244),(752,53331481927712),(753,213858904293420),(754,222652312633348),(755,3318039),(756,132504910110884),(757,53332622442525),(759,39036286853141),(760,3318025),(762,9445818439364641005721),(763,3186967),(765,3252503),(766,572024227247915055),(767,3320765255823988736044),(768,3350807),(774,3318049),(775,3350817),(777,3219749),(778,3252517),(780,3350821),(781,3186983),(783,7248289812),(784,328776518169952263),(785,574473699433001609407595872390),(786,216057927548972),(787,213861052039244),(788,217707194990636),(790,222105241501740),(791,224854020571180),(797,3320765254175459262470),(800,3219781),(801,47834259185671),(802,3318085),(805,3252551),(806,3285319),(807,3318087),(809,222657145061452),(810,26643054691),(811,217709342736460),(812,27381252195),(814,33853465129440271045066768),(815,140203907670182),(816,3318097),(818,3318111),(819,2213816478618603274244),(821,3219821),(822,27112816739),(824,2213816478620012675078),(825,8892344072204908036229),(828,70126220897290829648175238),(831,9445818464106941522125),(838,70126220681077909386616914),(839,1148519072331563158),(840,8892344063958235553945),(841,314470623664994976676645617668),(863,10773123741020462415876),(883,126457260343401),(884,534845713204365852970920181800),(915,8523595838),(916,6308945942),(917,7583932489),(918,314467601055266492132563820548),(920,4027015193),(921,4026982425),(922,1044942876696084540),(923,2147688470),(924,2576009637332894140240437096529924),(925,572024230469492798),(927,14905541204448148529184),(928,4161200150),(929,69825297113135),(930,77077839584549018143350918),(931,3542202753600629358668),(932,106113677860960),(934,77077323035185857238147225),(935,977365238222078024),(936,833201119059836952),(937,1044962121573015718),(938,1040450275608436886),(939,572017632124526614),(940,508942496181780497),(941,6789090952337917386761),(943,100064081485846),(944,1013428127148482695),(946,106113677860892),(947,88521223381056),(948,4026982436),(949,3172948079714691497988),(950,100065759117333),(951,6825997952931338715164),(952,106115288473640),(953,77380144799410671112683673),(954,3691282452),(955,968384434159108228),(956,101167351906367),(959,8560262140434176327816),(960,7121222419309793493125),(961,88520954478620),(962,5839028244),(963,69825498669118),(964,4563935261),(966,118207768879236),(967,100615582834820),(968,8188035101),(969,8523620381),(970,64987179116064012466552977),(971,53198639728292136364343429),(972,8523579452),(973,8892402627796425637969),(974,707149264137011332),(975,86321931657350),(976,8523620417),(977,65288783381671362859958405),(978,32987832025093),(979,27808614629904193870594080),(981,255033179546521786635035754500),(982,16108011625),(983,1819524076029878304),(984,4161200166),(985,3320765255824928448516),(986,6308945990),(987,8523710556),(988,69823350890534),(989,6644334612),(990,6510231581),(991,77380144655275690619568285),(992,12818243622),(993,5570330649),(994,9445602264932790042685),(995,7121271971551084273725),(996,508960090381426720),(997,4362584096),(998,4169401049959085973511),(999,549710667369576943814858579993),(1001,4685909891719534927897),(1002,3691298838),(1003,30238717452293),(1004,508960090515644448),(1005,4362526745),(1007,633894820470041541673427067048),(1008,6174310420),(1011,33854018585804027250196524),(1012,67076383940677),(1013,4132561606655657492524),(1014,4132561614353581309996),(1015,3691282457),(1016,6174310425),(1017,553978492522602516),(1018,6174547993),(1019,4026982420),(1020,4362526740),(1021,4058752127206357917734),(1022,7248510996),(1023,6174695484),(1024,6174572604),(1025,4563697684),(1026,3355738137),(1027,1747420847360221188),(1028,1623493642813708484612),(1029,900799097895395409),(1030,35737349390365),(1031,69825297104947),(1032,132506655056079),(1033,14351814601070975533060),(1034,53331817111572),(1035,69825498636358),(1036,4027015188),(1037,6510272537),(1038,328793011515498503),(1039,4648867771589668995111),(1040,5839044630),(1042,572010484829126688),(1043,6174507028),(1044,3691225108),(1045,3355680793),(1046,3691225113),(1047,8523260544995784310824),(1048,1044962121572868231),(1049,8188207149),(1050,79171347292193),(1051,110621398517234025747955790),(1052,631422266597866355915419615422),(1053,4169256927622238281753),(1055,712733),(1056,3837251556495415623705),(1057,38387232159450402956697625),(1058,4169432575156477435921),(1060,40134926082070),(1061,106115691372716),(1062,972895730301067411),(1063,118209782145156),(1064,1153061707440644286),(1065,9445881507353758015671),(1066,106115557081245),(1067,77379554359465331444269213),(1068,69521204589656107308613785),(1069,508960090381033489),(1070,38387490413869084560539692),(1072,4058752127206894788649),(1073,4685981958661636407358),(1074,8187772957),(1075,8523726942),(1076,77380144799408473029337248),(1077,77379554476576516559077533),(1078,65289410679057909577621637),(1079,4169432575156343152648),(1080,77378373745326616365760657),(1081,1148524020201087142),(1082,869297544701984918),(1083,1148541614467588279),(1084,126457259827241),(1085,126458199326803),(1086,631418941461512557183219908808),(1087,69826572509278),(1088,72544146260428394725236807),(1089,8892344059559383851165),(1090,77380661380295732351074477),(1091,70126220906302428157116551),(1092,1148541614534877334),(1093,65287897924442826694787205),(1094,4685981960860659458085),(1095,140202632265839),(1096,9408924968811891458255),(1097,1153061707239055532),(1099,8523726910),(1100,34156176199688195116933124),(1101,508966136420106257),(1102,1153061708514517182),(1104,77380661164109754017226905),(1105,131400163344446),(1106,4169401060404647960601),(1107,373841655125557252),(1108,4169432588350818648072),(1109,4563894292),(1110,31131979875570177766735876),(1111,106115355779217),(1112,1787959290313760772),(1114,1837530776884428881),(1115,508942496047636512),(1116,3173119234093120397318),(1117,3173083187703512612868),(1118,59929558360084),(1119,106113677393948),(1120,34088551653395),(1121,69825498669088),(1122,1148536666665377993),(1123,69822679752751),(1124,391843407506776071),(1125,62871559003799854209179781),(1126,62128917159968),(1127,4685981960860727042128),(1128,106113677893648),(1129,6510215200),(1130,175375997321260),(1131,4648867771589467684908),(1132,4648867771589669011500),(1133,6174507067),(1134,69827176046639),(1135,19344953156848290564997136),(1136,3837386676580274069545),(1138,247725470584791078),(1139,6174416941),(1140,6174548027),(1141,468430992672219143),(1142,1245205),(1143,1148550412037005503),(1144,77380661380308928101482672),(1145,69825297080375),(1146,69825297129531),(1147,9408924972110560370878),(1148,130857387614409),(1149,1148550411634532553),(1150,3837283095438648746009),(1151,572024229395554336),(1152,69823350923296),(1153,328785314934104084),(1154,247720521641435143),(1155,9408879932265995960510),(1156,77077913200375332196450464),(1157,972895723387936791),(1158,7674732831760427630725),(1159,69826370846779),(1160,224306882388046),(1161,4132561614353581310013),(1162,6174761020),(1163,1819489987478298665),(1164,4648863265240792809516),(1165,972895730502393991),(1167,1153061707239137452),(1168,1148550411030372524),(1169,1148550411634352305),(1170,999917878961684551),(1171,1153061707239137463),(1172,1824027674583752780),(1173,1783495277937418316),(1174,70126220825214540153864254),(1175,6510329888),(1176,132504104681649),(1177,122060220317767),(1178,122060219670551),(1179,981902929958609095),(1180,8523395679932774949014),(1181,8560262142083443769477),(1182,9445881515601102094542),(1183,8191327264457543311495),(1184,33853944681730844303654916),(1186,463906499438460975),(1187,3837386691972967055367),(1188,2089231806845254059076751080964100),(1189,1148538315999994054),(1190,631416522428763731119649030182),(1191,8188166209),(1192,436900845800595473),(1193,65289927228437014676447380),(1194,69521536635570077278847113),(1196,999917878961954969),(1197,972895730301067417),(1198,83569393803297),(1199,7969822190145161560199),(1200,8486358059002946240680),(1201,572019281391935567),(1203,6510231572),(1204,161084493905996),(1205,1035925232349929606),(1206,77380144848956865694474416),(1207,391853303447052295),(1209,77380144799411771564171424),(1210,17594132406294),(1211,77380144799411771899830473),(1212,77077212210552893074104390),(1213,574473998380395573308752715798),(1215,1148550411634589889),(1216,1085491219885859020),(1217,70126220906306276448305288),(1218,10470227989),(1219,4685909879623900274705),(1220,8523595823),(1222,67076786634807),(1223,77379554490089513994952861),(1224,999917328266616985),(1225,436889297707253777),(1226,572010484829003831),(1227,9999712306),(1229,68010268680581851062206621),(1230,7969714099905612644361),(1231,69826572509246),(1232,77380661308244735987212496),(1233,1085491218744549509),(1234,571992890830938160),(1235,69823350890518),(1236,4169459613796873543697),(1237,4169459613797343305769),(1238,118761685434463),(1239,72846340934460285912645768),(1240,65289410679057909309161607),(1241,31133160660864922755940356),(1242,9408708772936409096342),(1243,127547979866132),(1245,508960088569397265),(1246,423386197419933718),(1247,47832447000596),(1248,10773191300512632438788),(1249,38386715538020300621275180),(1250,27447697414),(1251,6510116924),(1252,123709689569481),(1253,131956832010345),(1254,8188035117),(1256,8302034750497363517593),(1257,127006882062505),(1259,6174425133),(1260,131957436235919),(1261,391858251249369095),(1262,1085491219885859022),(1263,129757941899301),(1264,9408852905719489896601),(1265,77379554359468630516039833),(1266,69826371133527),(1267,6510272532),(1268,132506252427473),(1269,270233571506159621),(1270,8560118009301033877637),(1271,423386197419933721),(1273,4362526749),(1274,114905475432480),(1275,88520953921552),(1276,6510051348),(1277,34156139369251541522817057),(1278,1040449724912951449),(1280,77380144655275139320225945),(1283,3210062261837581459476),(1284,7248511041),(1285,6174507044),(1286,468430989786751023),(1287,391843405828882440),(1288,9408924968811555397777),(1289,6644531220),(1290,68010268698602296885616785),(1292,139648446742549),(1294,38385534842797548581830662),(1295,8254881828),(1296,47832447107091),(1297,8187953229),(1298,1080973868241920017),(1299,1148541614467629206),(1300,77380144799411770892746909),(1301,508963937866604583),(1302,69826505089086),(1303,30830486416546749686530052),(1305,30829305680793252013326340),(1306,3837386691974174941191),(1307,130857387352233),(1308,4169459613798484222000),(1309,10134151238),(1311,4058752127205888040982),(1312,999917878961954963),(1313,77379554481079565961142425),(1314,2213834493018455031814),(1315,29),(1316,631421661064923781390836826246),(1317,572008285201735735),(1318,4686022496006420889679),(1319,572004986935435337),(1321,3025590315300425875460),(1322,222105711386670),(1324,491549),(1325,1148548761762848940),(1326,1315081330446508036),(1327,47832917008409),(1328,963883583378350217),(1329,123155503644693),(1331,459421593857802316),(1332,968375087236694169),(1333,7969822190145161552008),(1334,56629010030633),(1335,8707908150068067467396),(1336,1677901832),(1337,436900846203306001),(1338,463901001410486280),(1339,222105442828332),(1340,3763527634443584086036),(1341,1787996129121157170),(1342,55616491367525793297137797),(1344,65289927187904618030112904),(1345,572013781887410217),(1347,6510092313),(1348,9445746396616157946057),(1349,3837251556495415607321),(1350,27203708962205363821756425),(1351,8523710524),(1352,4563894297),(1353,255033179546539802133392465941),(1354,17531453733450004876681220),(1355,483364),(1356,34088820334630),(1357,572024229798355023),(1358,745540),(1359,3173168776438337445908),(1360,3837359658831538552840),(1361,69826370871355),(1362,68010268698601747599925408),(1363,14942295080455551287312),(1364,483353),(1365,1148541614467653830),(1366,3837206520499544596488),(1367,17531453724441157293981700),(1368,7248535643),(1369,884795),(1370,27203708975711765798461486),(1371,8523359642337582440617),(1372,508967238012370989),(1374,1819516376227233824),(1375,4169428067156857503780),(1376,30829748429675369062522886),(1377,549501284328996941),(1378,3355811881),(1380,8187994189),(1381,554003234286264358),(1382,1787976884513071108),(1383,2140029502325107499012),(1384,468430992672546863),(1385,2398355985748178911273),(1386,4169432579004164341805),(1387,64987179224159200287596694),(1388,6510092317),(1389,532374972499518620730500759700),(1390,10773146261217823850500),(1391,26642391046),(1392,391835709247488007),(1393,508963938873499696),(1394,468412297619251205),(1395,3837251556495415623687),(1396,1148538315932745878),(1397,123705863938112),(1398,10469777501),(1399,69825297244231),(1400,69824827506767),(1401,745532),(1402,1013431426824650909),(1403,123709890871453),(1404,12818833518),(1405,119860593500357),(1407,328780366661976081),(1408,4169459613796068098093),(1409,8892344063958369640517),(1410,1013398437112578076),(1411,572024230267854903),(1412,62126769553449),(1413,2231322579063310783879495375011844),(1414,27490542321669),(1415,56628540153878),(1418,59929625133076),(1419,8892371098751414640836),(1420,19663732835),(1422,7248289851),(1423,126454307012629),(1424,140203907670214),(1425,1148524020133732502),(1426,7932928714642998476932),(1427,869295895434592406),(1428,468400752277233669),(1432,35737148137492),(1433,2416123923),(1435,35737148063764),(1436,4021858607171692167176),(1437,508963937866588197),(1438,69825095983126),(1439,1013415480079679516),(1440,508967238280806473),(1441,26575872078),(1443,69822679736361),(1444,4362485796),(1445,1315075283132653581),(1446,633902378027517761154866208951),(1447,3691323397),(1448,14905541203348301398060),(1449,571992889958408224),(1450,104465954168855),(1451,572010485164662857),(1452,252568181091784311385539313736),(1453,13422633001),(1454,1315075283132653589),(1455,1144046260170244201),(1456,1080973873946370102),(1457,13422698601),(1458,1080990364607520792),(1459,13422633063),(1460,1080990364875956252),(1461,16107765865),(1462,1080973872201539612),(1463,1144040762612105321),(1464,1035937875659399192),(1466,468430990323638319),(1467,1148550411634352318),(1468,1148550411634352311),(1469,77380144799411771899355281),(1470,218254736007174),(1472,70125667467947571359662214),(1473,59927746158624),(1474,628946386297930151885490462885),(1475,127556502691860),(1476,1639371844329447468),(1477,119988027666786667410432021),(1478,8781695141205104771240),(1479,79169199546393),(1480,105562780213273),(1481,9445881507354026451127),(1482,123709488226505),(1483,8560302678328783478967),(1484,10773173280616363565060),(1485,702645106901196822),(1486,572019281593229374),(1488,4362584112),(1489,4058752127207096115207),(1490,6174179347),(1491,753683),(1492,69826370822199),(1493,7584014409),(1494,8255152148),(1495,222652782518278),(1496,6510329936),(1497,6174253081),(1498,1148550411634614494),(1499,6174728260),(1500,572019282062991408),(1501,2416156697),(1502,18438148089152129175011332),(1503,4362526756),(1504,328789163828871193),(1505,1837530227933806636),(1506,5839003668),(1509,3288702996),(1511,6510190624),(1512,77378373754329416970010781),(1513,633893310235221331659340382365),(1514,9408924972110023606472),(1515,1040450275608019079),(1516,968375087236694163),(1517,58337681387912967446855837),(1518,1753192),(1519,864770294970236948),(1520,1837530227933749292),(1521,1035937877672665142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506273,get4 s2506273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174405fc14d0d75 0x1a601780690b96 0x2d24410859309ed 0x35406281f706b6) (w 0x2f144a785b7138a 0xb8435782d5145a 0x2bc414582fd0752 0xbc2b581c91592)) (q (w 0x10bc002809706ee 0x1ada04bc0690b32 0x25e0138097051a 0x25c0ab82fd16b1) (w 0x16640e48ac915e2 0xddc217800500d2 0x1a601784270ad6 0x111c21d83491605))) (q (q (w 0x4d43b9849f08fe 0x25e21785d102da 0x10ec1d8847f1121 0xe5c2ee83370682) (w 0x111c17e83490486 0x30c013802f085e 0x36e002806908c2 0x1a4017842702d5)) (q (w 0x1a443684135893e 0x36c09a843b066e 0x1434034802f085e 0xbd458f40db800a) (w 0x20843c280e30176 0x90c3488349066e 0x36c0348027005e 0x17742cc82068283)))) (q (q (q (w 0x127c09a80d10b96 0x1a4083842f000a 0x9c06d81410dd6 0xddc017856b0392) (w 0x124c1e98b5881a3 0xcdc1a0843b0762 0x3442238349072e 0x15ac1bb842f0392)) (q (w 0x36c03480c3005e 0x30c04b87028187 0xbc013806901b6 0xab44f48200804f) (w 0xbe2e585030aaa 0x74c0ec82990b89 0x1c1d88023096a 0x162420c8423068e))) (q (q (w 0x97c29c837d02fa 0x172c281802f0dce 0xbe2aa88388047 0xc2c0178b670db9) (w 0x1401380230886 0x9c5b38004805f 0x110c25d8bd50dba 0x172c2e04069804e)) (q (w 0x142c365409780d2 0x1441f80c38d8a 0x34424c813681a3 0x1a45da855b0762) (w 0x8c04b855d03d2 0x342011c005004e 0x1364269846502c2 0x8c2e584230886))))) (q (q (q (q (w 0x25e0138069176a 0x13840b980d30ee9 0x25c24d83c90186 0x2ed45f180230a6e) (w 0x14281802f00d2 0x173c4c74023804e 0x1a601386d6805f 0x1a428780230dbd)) (q (w 0x143c36f4023800a 0x25e533859680d3 0x274a068cb6b0009 0x27143c240db823a) (w 0x36c37883a90c76 0x1a345648af10956 0x163c0028503085e 0x4760d1803104e6))) (q (q (w 0x2adc15382ab017d 0x194a05fc4430df6 0x293c34681358956 0x166456485970cda) (w 0x2fc08e80db0de2 0x138c0028503085e 0x2bc409a40bf8346 0x2b242cb866d0d1a)) (q (w 0x14281842f0b32 0x2fc13781a309c6 0x8c37080270046 0x9c5ad8004817f) (w 0x14d205fc0bf0da2 0xe9c34287b7139a 0x166406a80c5138a 0x25c058863a81b7)))) (q (q (q (w 0x10f41bd84851042 0x14564842f0f0a 0x110c33c86d28163 0x2fc01380050a06) (w 0x11cc00285150da2 0x2fe01386d7085e 0x10bc57885990161 0x8e01186e08163)) (q (w 0x138c2b580db0161 0x1664564842f15e2 0x36e176856e8163 0x9c06880bf0161) (w 0x1b7401386d70046 0x9c36b80050a16 0x2a3c0fb87688047 0x122c2d6402785b2))) (q (q (w 0x20441368afa8163 0x11ac2d640bf962e 0x159452d411d8b36 0x1bfa09ac1e503ce) (w 0x23940de41378046 0x53607f800c8283 0x1d1a0abc51b0ea5 0xf6c577416b88e2)) (q (w 0xf641eb8866838b 0x86411084f48397 0x79e03e888a83cb 0x24e20f4c4ed0ead) (w 0xed43d941f588be 0x1604477889c8403 0x7fa103c2670b9a 0x173447841ff860e)))))) (q (q (q (q (q (w 0x9a628c8b8c8487 0x10f421884330c75 0x117c4d8427b8882 0x3ec444427d81fe) (w 0x124c32e428d88ba 0x129c4c44299890a 0x132c0fc8576854b 0x117c13e846283f3)) (q (w 0xb4e1c081c08567 0x2eda16ac48b0f91 0x18bc5f042e18916 0xea429a858285eb) (w 0x145447e430b8d0a 0xdb425b89d0861f 0x172c33f83b0868f 0x13421a5c555055a))) (q (q (w 0x85c27a43538f4e 0x79419083578426 0x132c1dc85a88643 0x1fc4f6435b891e) (w 0xb7412c81fe86cb 0x24d427941ff8b9e 0x9662ca8591052a 0x111216ec2eb0bc5)) (q (w 0x60c0ab436b8946 0x96012800c86f7 0x18821bec05f0715 0x14fc57c439781d2) (w 0x14c44fd85aa8737 0xebc49e43b58802 0x15dc0f888de8773 0x229c21f43cf8ae2)))) (q (q (q (w 0x5060c281408827 0x9a220ec0d31051 0xeec3f442698aaa 0x9d417882bc8853) (w 0x25bc46444618b42 0x119621485fe88c7 0xf842ff833d0fd9 0x2d62235c7270b76)) (q (w 0xee2239c4a715e2 0x33c4fc4477897a 0x11f65c4844088f3 0x6fa24ac85d0fcd) (w 0x3a450e87750216 0x1ec458782f101ca 0x2834111410b831a 0xbcc10d854f0322))) (q (q (w 0x12c63eb88b08957 0x153c0c888c70445 0x236a111c2f30436 0xef44a044b78596) (w 0x10ec4eb85b10977 0x2c4413858d01aa 0x175a26cc26f0916 0x10cc1de801d0062)) (q (w 0x259c3fe8441001a 0x2ec06b80d90eea 0x744a044e58916 0x139e3ba87fd0882) (w 0x1d0414a82190f55 0x12f422a44f784de 0x3429e88588a2f 0x117c13e8ad7003e))))) (q (q (q (q (w 0x10a44a0427d8202 0x16a43f0844102ee 0x122c2ca858d13ae 0x14ac1b2455d92ce) (w 0x224a1b2c2a704ce 0xb8c4b045658972 0x147c1b3893a8af7 0x2e5c2b485868aff)) (q (w 0x12745444581884e 0x1f7a2c1c3ab075e 0x109c2bf88830af6 0x15ee2e8845b06ca) (w 0x24c42c0c5250b01 0x21dc2bd8301060a 0x109c22d857f0ba2 0xec41e685848603))) (q (q (w 0x8ac16084dd0ad2 0xa6c1828325064e 0x109c22d857f0ba2 0xc9616d8a8e8537) (w 0x116c2bf85d10b01 0x21a45e94327884e 0xf362e8816710d6 0x25d416d87990d75)) (q (w 0x15a45cd86a68ad3 0x15ee29787fc8ad3 0xec416080e30ad1 0xf342e8847f0aa6) (w 0x15a60a1842708b6 0x15a44bb84b30399 0xf3417183310552 0x1744193842708b6)))) (q (q (q (w 0x1aea0e6c3010536 0xb6c35e429b94e2 0x564027829b0f32 0x11fc071844f0762) (w 0x136c26e88750966 0x734194893112d6 0xaa42bf8365000e 0x116c1e685830602)) (q (w 0x154a0acc5d1084e 0x2e4c2b283b104c6 0x116c1e6858302b2 0x14ea0acc4270ba2) (w 0x8c38c41cd84c6 0xc9e01186d88603 0x277a0acc6df02b2 0x8c36343298a5e))) (q (q (w 0xf3616083b086cb 0x149422d8b97109e 0x113e0ac86df064e 0x14ac0e6884f164d) (w 0x17a2259c5d1054e 0x174429281cd0302 0x8c38a44b38966 0x113c25983268a77)) (q (w 0x56636b86df02b2 0xa22227c1c50fcd 0xb6454784b383ee 0x1576067855c8ad3) (w 0x15fe39387c70f31 0x1c9a2c0c93708b1 0xb1439845838572 0x2d4c52a873e8b4b))))))) (q (q (q (q (q (q (w 0xa0c05e8a448b6b 0x3ce07988008b8f 0x1b022eec9290f5d 0x59c0ff45f390ae) (w 0x188607180ae83ff 0x209a21ac4a10869 0x3ce24582d101e6 0xa14250c0391171)) (q (w 0x9bc17689a70f72 0xa4c25082908c57 0x38c22c44a184de 0x3ec22a463b934e) (w 0x18fe1378ad28c7b 0x135a0a6c14d08a9 0x135e3618b0515ee 0xa04323c2d91779))) (q (q (w 0x53631e814c8cb7 0x70a021c043110d 0x289435141c3849a 0x11162a384448cbb) (w 0x60c56082110169 0x196c14a466389c6 0x2e2c503465b84de 0x3b414a81850c52)) (q (w 0x6161378ac504de 0x15cc2bc83b70a89 0x136c0b0849c876f 0x134e1d783ab09a6) (w 0x2afa2bcc0e30e81 0xb9c16e466d831a 0x231425c893c85bb 0x3044ed8a448cdf)))) (q (q (q (w 0x275c2d687f70b1a 0x132a060c26f05b6 0x302252c3fb094a 0x14e449040c18922) (w 0x19de16187328ceb 0x19e602f80cb0221 0xc7405889130f6d 0x12a425185990916)) (q (w 0x18bc5e18ab0863b 0x1ae2f8806a8cf7 0x21f22f8c2d1104d 0x15da33fc3af097a) (w 0x171a345c54911ba 0x20cc16585c784e2 0x142c421468d8b32 0x31c59b469186a2))) (q (q (w 0x7b450f4695828e 0xb345c18323129e 0x10a4200838a8d47 0xfa61f489e08803) (w 0x5400987c3087d 0x1aae22e867e802b 0xe7a0e1c5110385 0x2c4af46c78a4a)) (q (w 0x1c9c1f087468017 0x442366c5990b76 0x1e9414446e39162 0x220427046e581aa) (w 0x14bc2bb83890306 0x102c0e0833702e6 0x19443781c31136 0x143c1bb856b049a))))) (q (q (q (q (w 0x5d41444065835e 0x1edc4e687ec8387 0x5160318144849b 0x9bc14a8b471529) (w 0x1bae1788a1c8dcf 0x14dc2c483c309c1 0x14de0658b0c8787 0x5d43d882f10dcd)) (q (w 0x237455a46e782ee 0x29342b98ab1056a 0x2b0c4338897151e 0x5dc58546ed8b32) (w 0x9b41dc472f8a8a 0x12e426d89731392 0xee61b3845084db 0x1cf65578ae70bc9))) (q (q (w 0x59625a849902c9 0x11364de897b0899 0x170225ac9c3112d 0xe54228473f897a) (w 0x8b447c438d871a 0x114616d8864872b 0x122c220842909cd 0x22f4273474b8b32)) (q (w 0x251c3b544e78ffa 0xa562ca8433052a 0x1d323a9c1751671 0xf1625c89e1078a) (w 0x1cc22f80ff024d 0x1d5e1e085348e9b 0x1d7616885ad129e 0xcb23b1c8ff0bfd)))) (q (q (q (w 0xdaa12dc5cd04b6 0xb74403436b8d16 0x35425087690ef7 0xa562c882948efb) (w 0x87610e82210f61 0x16b44eb859d159d 0x7743ab8ab28f0b 0x1e2e2c785aa8eaf)) (q (w 0x124616d8491104d 0x1cb23d2c7b70dc1 0x3b44f787d303d2 0x5e20f4c0cb094e) (w 0x24043b1472d92d2 0xc8c247848303e2 0x1e644a781510bfa 0x1e1a0f8c59905a2))) (q (q (w 0x1fb42f189290e86 0x14d45ab867d0d06 0x15ca341c1fb0b4e 0xb34123828103ee) (w 0x65601e8194848f 0x1a0a162c2c51031 0x122c3db835b056a 0x1a0e2cc87270162)) (q (w 0x1d0e2ff82251229 0xb4406789b71521 0x2a3c29987428ec7 0x204428c834a8f4f) (w 0x1ea62038bb08697 0x2d020f6c1ed0ed1 0xfe42b847ab880e 0x1f1e22e89588f87)))))) (q (q (q (q (q (w 0x1f260678b150fe1 0x2b2a3e8c0cf0941 0x1f762a0868b1456 0x10cc00885e514ed) (w 0xce41ff8a230716 0xd540fd827b0fda 0x122c058831d0f6e 0x166428584a30952)) (q (w 0x1f7e01d87d483f7 0x1f8e46e82131595 0x225a3f2c03104f5 0x40c22c47e98a9e) (w 0x10c419c89689043 0x10f4220801d02f2 0x1d02411c0cf0fe2 0x1df241cc7b10072))) (q (q (w 0xb442f8826f13ae 0x132c11e8ae28efb 0x189c34283f70a6a 0x5e430886190bc6) (w 0x282c2b18a090a06 0x16342cd859d01e6 0x17c406a82d10162 0x166e2c789d68ac7)) (q (w 0x158e16880b10ac6 0x2b9a41ecadf04f5 0x1cf4316483f8a2a 0x210e17582e70e7b) (w 0x122617984890f61 0xeb61d783ad0859 0x2852423ca370da1 0x10e440c485788b6)))) (q (q (q (w 0x13ba163c2c711d2 0x162c5658adf007a 0x23a42d688270c52 0x122c3fe485985a2) (w 0xb74372880690bb 0xb7613782d11692 0x2ba403c0e51025 0x201c3ea8a71006a)) (q (w 0x2be52e86110c36 0x186e179802716a1 0x1d1627d874509fd 0x260a409c0f30e0d) (w 0x8c379485f868a 0x117426b48658dea 0x21f61b38aaa90eb 0x2dac36f853f048d))) (q (q (w 0xa4c17282dd0b92 0x2ba16ec26f06ee 0x11fc3c8488184de 0x161645185848f23) (w 0x1b720ecc1d90da1 0x32443c00d0a7a 0x202c32e488b8a7a 0x1bc420386f88cbb)) (q (w 0x19740b481250202 0x224e28880049017 0x1244ac50d0009 0x2dbc002489b8a0a) (w 0x1c603886d0913f 0x262228c59908a1 0x9843c080ab07da 0x1de03b816903c6))))) (q (q (q (q (w 0x8bc04c82e30655 0x26605180ab07da 0x5a624d84231485 0xec20eac1d50da1) (w 0x1cfc4088519078e 0x8be49185cd0aaa 0xc24183820704d1 0x81e2e685550b86)) (q (w 0xec2134c2b5121d 0x98c10742b58efe 0xfa622e83e8841f 0x199a1f0c3e10fcd) (w 0xcc18f8695042a 0xb3c08a810f0646 0x14c44674323818e 0x108e4ae86da87db))) (q (q (w 0x20d436d45c38202 0x1dfe23884ae8d2b 0x208c13d88eb1091 0x209c50981f30a0e) (w 0x1f9e28780cf0fe2 0x9ec1f988eb0221 0x141c21983390cae 0x284c21e844108e2)) (q (w 0x20e413d48a38a1e 0x172c4d044a18942 0x14ae29586d09167 0x9b21dcc4bf0771) (w 0x11741e2426d88b6 0x96e184825a878b 0x1da2b2c5cb0ac9 0x85c3f14007800e)))) (q (q (q (w 0x11162a4844480ef 0x17f214cc48b0531 0x33400a45fd8b32 0x33606788b8802b) (w 0x1b4212ec25d0da1 0x5ec368425f84be 0x99613286d082f7 0x1b42133c2670da1)) (q (w 0x147436845278a4e 0x14a629486d08a3b 0x1b42290c5210da1 0xa9c36845238a46) (w 0x71e0e386d0854f 0x1b42040c0810da1 0x21c3684085810a 0x1ee03d86d0810f))) (q (q (w 0x1b4203ac0750da1 0x66c36842ab8556 0x6760ce86d08337 0x1b420d1c1a30da1) (w 0x5f436841a18342 0x5fe0bf86d082fb 0x1b4203fc07f0da1 0x67c36841cf839e)) (q (w 0x7460e886d0833f 0x1b420ebc1d70da1 0x6bc0d441d383a6 0x6ae0d781aa8353) (w 0x14b20c0c1af0301 0x6bc044452d835e 0xac60d782b08113 0x2a3a0d7c1af055d)))))))) (q (q (q (q (q (q (q (w 0x75a157c2d90ea6 0x68427f46d184ce 0x117c043839c8ea7 0x153c56885ba8fc7) (w 0x22f60cf800c9173 0x2316043852b0739 0x486090812303b1 0x48e0af884b17b5)) (q (w 0xe22463c7711141 0x8a40d448cf8812 0x236e0cd88548353 0xd4a46fc5690571) (w 0x47626883d7023a 0xf41a886791465 0x444009828486a3 0x5f40e943538196))) (q (q (w 0x73c59243d784be 0xa9c36840218042 0x1b462ca8a52839f 0x238e21f83bb067d) (w 0x2396155808703a9 0xbfa477c2ab14d1 0x27ac19142ff802a 0x51e0a380c7059e)) (q (w 0xc8e5d78ba50bc9 0x12a4262868b0bfd 0x2822247c599091e 0xda44ad48f18916) (w 0x40409588fd8f3e 0x2406155808708be 0x243e0bf834501cd 0x244e043852b073d)))) (q (q (q (w 0x21ce0d082a710e5 0xa9c1b8804b0541 0x1f0a48ac7531096 0xfc05347c38a86) (w 0x38c151403f8156 0xa0a280c1a10a02 0xb2c1388a9716ba 0x742138c6130c4a)) (q (w 0x5243ce491d82fe 0xaa40af8953003e 0x41414e479d8202 0x10c5c04105833e) (w 0x23e428d822d07d6 0xd141ce404386ce 0xdc01d8110845b 0xa761bd871a806f))) (q (q (w 0x2f64150830d0355 0x21c039800d0a7a 0xc36080812b00fa 0xad61dc894b0569) (w 0xc7a1bdc2cf14b1 0x67c4da431f8ef2 0x404591439d81fa 0xb6c3fb86f50773)) (q (w 0x10a1f5c6c901a6 0x2e140c047798a7a 0xd04292841e8303 0xa8411481aa8683) (w 0x1e7a114c10317b2 0xa86094812d00e2 0x6b60ec81ad03a9 0x1a20fc7c30cad))))) (q (q (q (q (w 0x6c3ba4007811e 0xb2c40c408f803a 0x112c1ed84488caf 0x3e607c8b2287b7) (w 0x90448b84111531 0x20661e087ea8893 0x245e0d0851d09fd 0x3aa177c2ef0fd1)) (q (w 0x8bc38d40eb894e 0x8be38e871f0e02 0x37459380490355 0xcb412d826704c6) (w 0x2ba2024c2a7060e 0x2ba20d5c517071e 0x12f44c8810106e6 0xec425e867484b7))) (q (q (w 0xc1c1538104865b 0xe3e19d880886e7 0x192427983a306b9 0x176c2c888ad0bae) (w 0x5dc3de8441174a 0x209c16b82c90fc2 0x73a164c50d01a6 0x1d603a852b033e)) (q (w 0x1a3a0cfc19b053d 0x67412b411b8236 0x6343fd419d8a42 0xa7e1248a7484af) (w 0x10f413d859111d5 0xb5e28580670222 0x1aac459889113b9 0x97c2c443a388ba)))) (q (q (q (w 0x134a2c4c5270a72 0xb5c41144d38832 0xb643618af707a6 0x11fc067882705b6) (w 0x268c3b0800c8ceb 0x115408c81ac8fd3 0xb41a1849d04b6 0x21c1b48777135e)) (q (w 0x116c25c852b1226 0x6b60b0828d084e 0x126c24c89371555 0xf141d8434392ee) (w 0x1c48f447788ee 0x27841e2814d085a 0x1e25c83e908ba 0xcd2216c3e908ed))) (q (q (w 0x278a19ac77102da 0x59c51444778ee2 0xfa435583b08933 0x15f402283d687d3) (w 0xadc39f8ae91492 0x83a022c4b902ca 0xcdc01488ab0586 0x149c0be853909c2)) (q (w 0xf141f441658eda 0xade20c8884841f 0xa5c1a480e3144d 0xf5e25c818d030e) (w 0x26020b3c16717a1 0x14841338243078e 0xec2121c555055a 0x5a41d843c38786)))))) (q (q (q (q (q (w 0x5a60b6886910d6 0x12e449081cd0659 0x14ac133841512da 0x2de29280b6839b) (w 0x2034082879f0d91 0x1a543ac824f05ca 0x32082c2ab0d3e 0x22f2038c07100f6)) (q (w 0x158a0bdc2a302f6 0xb5436f424f8916 0x93c36b42d58dae 0x1bca127c6db0daa) (w 0x7bc56a432d800a 0x106617287d0878f 0x41c24ec48b0ef9 0xb942e245638886))) (q (q (w 0x122c08e84cc8afb 0x1854340411d85a2 0x140c079468182f2 0x1a7e211811c8d2b) (w 0x1dea236c46d08dd 0x233a237c7cb0d46 0x18c24f80e3124a 0x251a351c9511326)) (q (w 0xca4220473f8b16 0x1d663f8832990ba 0x2efa3bec48b019e 0xce43f5446f88de) (w 0x1fee1558a808f97 0x1c422e81610da6 0x1f1c3604809851a 0x202652388090972)))) (q (q (q (w 0x50c09380e305b9 0x20243fc80bb08de 0x12e4146845d00e2 0x93c19382d10dca) (w 0xf4c1d387849013 0x1d041d882190326 0x3407180090faa 0x2ec0628041024e)) (q (w 0x117437287690fee 0x2222020c26f00e2 0x2b7c56e43a788ba 0x3c2f186290c22) (w 0x1d0400682190326 0xe9c07180ff0faa 0x2c1402082d90596 0x1f1c377841d0d86))) (q (q (w 0x1c0c25c828d0d56 0x64e1278809026e 0x189c34285070eb9 0x164c0bc86110c32) (w 0xa0c144849303ee 0x33c3fa861f175a 0xb4457986e50d52 0x8f42a58576874f)) (q (w 0x184431385e307f2 0x187c14481f702f2 0x1adc39580cf0b4a 0xe9c1688af30e42) (w 0x272c0c982d10dca 0x20cc283872c847b 0xa0c144858f0b26 0xe9e39586e515e6))))) (q (q (q (q (w 0x284a17bc8d505ed 0x141e28387c30b4e 0xd5c1bc87bb09e1 0x15141db85710426) (w 0x208c24285a7044a 0x195c1d382d90a0e 0x1c1435780cf0e56 0x272c0c9823d0e06)) (q (w 0x1fec02086f08327 0xa34355816100e2 0x1c2425c84c30e9e 0x1c3452386c50046) (w 0xd64277404185a2 0x164c0458545047b 0xa2424981f71132 0x1fd4548861f0506))) (q (q (w 0x10435880cf0b4a 0xb44579870f0dca 0x1512020c70d1396 0x1bf2045c8590a62) (w 0x10612781930082 0x1f1a0c9c4ed12f1 0x134c57a43598972 0x172c22e86ab0746)) (q (w 0x149c5c343798972 0x1ab43b68a91066e 0x10412786c106f2 0x1d721bcca4705a2) (w 0xa245d683a38d02 0xb4437280cf0fea 0x15940f587c70d52 0x93c25c80410ad6)))) (q (q (q (w 0x1fdc20c8850876f 0x1042e583b706f2 0x1b6412782d10046 0x1702020c24f0046) (w 0x2bfa127c3b10ab6 0x1b0c5bd869b1722 0xde652380cf0cea 0x29f2020c0410da9)) (q (w 0x3e4080800d00e2 0x1b4c0af877106e6 0x107a1b9ca470d7a 0x1fdc0628adf0abe) (w 0x2c21dbc26f15e6 0xede13783b70e7e 0x1066195823503f1 0xb943e885070941))) (q (q (w 0x101c1db82c30832 0x1b7c39584430916 0x1dc408387650db6 0x1b741b989cb148e) (w 0x1ea21b9c0410dae 0xede476848b1146 0x1aa436d86d70dbe 0x1af21b9c3730dba)) (q (w 0x1dc44508419948e 0x1041b985cd04ce 0x1240cf8854883f 0x1d4435686a7060e) (w 0x1efa0cfc5cd0626 0x1af435182a711a2 0x142c523819f0da6 0xb0c23c419f8b9a))))))) (q (q (q (q (q (q (w 0x67c37b86b70092 0x149c1e1419f8b9a 0x1fbc411817307a6 0x99c13789d70d52) (w 0x67c24585cd0cfe 0x1041b9841f08ce 0x1a9a0cfc6db0dae 0xc4c3a886ad03fe)) (q (w 0x15141fa857086e7 0x11fc24285a7005e 0xe9c16c85071046 0x291c37c86c10e56) (w 0x173c49380cf0cae 0xa9c0ff402f8972 0xdcc01786f70d96 0x173c21689cb148e))) (q (q (w 0x16e02d886e805f 0x64428382251045 0xb943d886df0dba 0x33c16c82cb0b8a) (w 0xbc2e786a90e66 0x173c21689cb0972 0xbe36b8041033e 0x24842e7885302c9)) (q (w 0x67c107802f0972 0x11412741658082 0x1d043d880e30306 0x1a9c24c816705ca) (w 0x78c13385cf083a 0x11610784b91242 0x3c293853914dd 0x1af40c884991292)))) (q (q (q (w 0xb9446087b10dba 0x5cc20e86570b8a 0x9bc02280cf0fde 0x24840f585cf02ca) (w 0x1040cf802f0972 0x8d44478a38805f 0x443ba40458656 0x4604788a90026)) (q (w 0x2f720b2c15f0f45 0x7620c8c02f1396 0xa1c07c817300e2 0x34c06082db17c6) (w 0x1dc4463848b0186 0x140c2e682670db6 0x142c385419f800a 0x2dc406789e70e36))) (q (q (w 0x64436c8005033e 0xbc193802f0082 0x3424f893e805f 0x117c06b80d9027a) (w 0x17ac24f89908083 0x1c0438280410d86 0x23f418640418286 0x2b6435e845f0556)) (q (w 0x574082413d805e 0x576167831e820b 0x4f438e81050d92 0xaac18681010082) (w 0x117c04387fb0286 0x5f40904041805e 0x1a3c020852b04be 0xaac08087fb061a))))) (q (q (q (q (w 0xbc22f80870da6 0xacc0a1811c8083 0x110c24e41058daa 0x1b542b18040827b) (w 0x275c27340418db6 0xf543d9419184de 0x246418a83210aee 0x26ec0358abc833f)) (q (w 0x10fc2408545033e 0x9cc2198ba50506 0x233400a80331176 0x169439b8115166e) (w 0x1b7435488ed0dbe 0x110c1bb85b30846 0x1b6c020802f0daa 0x67e3be86ae80d7))) (q (q (w 0x1ac36d852b0d3e 0x67a035c041005e 0x1ac36d85030d2a 0x9bc4e0406b8082) (w 0x1f5c08788070c22 0x1aa40cfc151019e 0x12c408741ff8daa 0x1ac0ff86da841f)) (q (w 0x36448740418082 0x1d84294800d00d7 0x291c1ac80870d82 0x96c36041ff851a) (w 0xda41b18789126e 0x244c19b83c902c2 0x172c4d7897709b6 0x12e40ff84270a56)))) (q (q (q (w 0x91a0ffc08708b6 0x13dc36f88330326 0x1d043ea82e505ce 0x11bc0a18adb01c6) (w 0x320c9c26f0516 0x5843a68529121e 0x31406a8193163e 0x21c25c87f90176)) (q (w 0x136a0c9c1ff051a 0x64c21385cb0f06 0x12e426181ff13e6 0x1ac5b4419388b6) (w 0x21c3b08a47001a 0x6b2035c503051a 0x25dc26d891306c6 0x64c03584270b96))) (q (q (w 0xbc020845b0972 0xd1405d8b8680d7 0x34294807f121e 0x1fe356893f1482) (w 0x28619f80a102f1 0xa24455849303ee 0xb443fa861f0dca 0xddc03f8193819e)) (q (w 0x1aa203fc45b0972 0x1fe03f81ad8fb6 0x2e5c5238af70d4d 0x14ac1bb81930d5a) (w 0x6b425c85cb12ee 0xbc020806b00fe 0x1ae5ca8af68083 0x2f7a020c0410da9)))))) (q (q (q (q (q (w 0x4e41d882c101c6 0x12e422d899b142a 0x4e61bd86c080ff 0x7fe32b87eb0c3d) (w 0x1c6a123c0f30e39 0x140c123850501e6 0x3cc36d424797ba 0x10401782470a56)) (q (w 0x10636a8041064e 0x195c1418b751231 0x12e42e58342848f 0x200419b8734849f) (w 0x5943c682a084b7 0x117c3b8808702be 0xd1431e877684bf 0xfd424f83a1073e))) (q (q (w 0x117c24584d1099a 0xace01780870a52 0x29ac13280250131 0x50c0a5800b025e) (w 0x117c12f83eb0566 0xbc0208771010e 0x2e36f889b0db2 0x97c58f84910d95)) (q (w 0x1eb400240258e36 0xbc00580250e2a 0x10b436c400b8082 0x10400585cf0046) (w 0x9624587588017 0x1fba04cc76d0d5a 0x122c35480cf0652 0xbc00585290132)))) (q (q (q (w 0x74220400b8db6 0x122c06788810fe2 0x97e52386c88297 0xace38d889b0e25) (w 0x8c36c845b0cdd 0x104017800b0b9e 0x5ec12e81208017 0x40413e830d0d1e)) (q (w 0x48615380f908be 0x13840c1817d01b9 0x16a42a2852f09e2 0x16342c884310852) (w 0x259c16582d9066e 0x5ee24589f90882 0x162c2eb85430479 0x16c42d685311132))) (q (q (w 0x8f624589c715e6 0x5ea16fc26505bd 0x1a82186c0cf054e 0x11e442d82c305be) (w 0x1b7c354830d0916 0x75a186c2a7060e 0x99404282df11b6 0xc3436d4085854e)) (q (w 0x1f8216fc5290242 0x261412f848b0652 0x2c294812105be 0x216a12fc02f0082) (w 0xc1c04286a10916 0x4845b286df0a0a 0x291c5b440858a52 0x97c282871b010a))))) (q (q (q (q (w 0x2c01780410dbe 0x216005804110ee 0x3448780bb02f5 0xa9c04380f9073a) (w 0x10436f82b30016 0x14a404280050e2a 0x33c0bd4121805e 0xa9c29481210d66)) (q (w 0x10436f82b30016 0x2140028715005e 0x45c12e868e8243 0xd1448781d90c46) (w 0x3e41ce800d02fe 0x2d9208bc2a7010e 0x141438a81171036 0x1b7c15981210a06))) (q (q (w 0x214005802f0082 0x43a005c085064e 0xb64567408596aa 0x45e3fb87750cae) (w 0x14e40ec838d09c1 0xec425e892102fa 0x14ac13384150aa6 0x15e40d541218b9a)) (q (w 0x24842e2858905ca 0x10542a983b1097a 0x5ee2e6852b04ce 0x291c35488c70d79) (w 0x10400585cd04ce 0x1bd4083809884bb 0x2c017852b02f6 0x21920bdc25d0082)))) (q (q (q (w 0x5ec36c881b137e 0x4820bdc25d019e 0x46c4624121854e 0x3e40ec802d0406) (w 0xccc03a852b010e 0xa9c13385cd060e 0xfd42c48920805b 0x173449788d3093e)) (q (w 0x4841ba802d0d6a 0xbc03a852b082a 0xc1c19981430092 0xa9c00582670b9a) (w 0x212016c04102f6 0xccc0a1802d019e 0x99c0bd8307054e 0xb6020800b0b9a))) (q (q (w 0xbc01681cd064d 0x2e020800b0b9a 0x13ec27f836f0465 0x3cc36a402d808e) (w 0xbe36d800b0a3a 0x23ba020cb610659 0x1d635480498342 0x1382042c51d0ec5)) (q (w 0x1a641fa852f121a 0x8d44d485770ae6 0x7540e9853f0232 0x4660bf851d09f6) (w 0xeb40e380290145 0x135409780e70762 0x58457b80d90012 0x1c408c8a470d82))))))))) (q (q (q (q (q (q (q (q (w 0x5fc444802d051a 0x13e422e84b9029a 0x38c16e800b0a3a 0xb625c845d1112) (w 0x1ab2051c8391489 0xb436b40e7835a 0x1b7c5b1802f01ce 0xb636a800b010a)) (q (w 0x4fc0f5877b0145 0x11fc10684e10052 0x265c12d80c502c2 0x1fe435981730dca) (w 0x14743b18bbf05a2 0xd9413780230016 0xbc020813713e6 0x21403a4029805a))) (q (q (w 0xb636a80290016 0xa8c15587630d65 0x147427f87450096 0x4dc011800b0342) (w 0xa60178029005a 0x148c3f183451115 0xb60ab81a306ce 0xb40c980f30d69)) (q (w 0xad2020c52306ee 0xd9c291808708be 0x1abc291877c8097 0xa402087010096) (w 0x148c07940418016 0x1d601486db0016 0x21606280d501dd 0x23940eb81fd01b9)))) (q (q (q (w 0x68429180870556 0x55411f809e8147 0x10141df806d0436 0xb2c036c62d119a) (w 0x17942eb860b0bda 0x31456f85d9148a 0x10ec4eb808f13ce 0x1bbc13780c10c86)) (q (w 0x10bc1bb86af0146 0x1c0437f877d0916 0x148c02080750e0a 0xc9a020c00b0052) (w 0xa4020800b10fa 0xbc1a583268053 0x1b4a014c00b0052 0xbe014800b10e6))) (q (q (w 0x106008840709d5 0x1f443c2821503f1 0x11416189f90ed2 0x127c008826f0886) (w 0x101c26881430f52 0x102022c48b0a1e 0x1ec441c80cd174a 0x1dc435440418a1e)) (q (w 0x220402082e5008a 0x2c271850f0022 0x1b7c24584430052 0x10636d86d7005e) (w 0xa429188730131 0x2ba022c00b0096 0x23b43548441011e 0x11424584e304de))))) (q (q (q (q (w 0x1b6c00580410096 0x11606886d88083 0x3145178a3b0249 0x129404787650176) (w 0x10bc4ed82e113ce 0xddc04386df0db2 0x1dc436d848b008a 0x1aca03aca4704de)) (q (w 0x17b403640998296 0x17642f285d70332 0x31428786590c16 0x1ae44e28adf011e) (w 0x206c4ed82e113ce 0x275c04c8005085e 0x1b6523826f0916 0x1ad45318a790e25))) (q (q (w 0x104017807500da 0xa4189800b09c6 0x1b6067885c8083 0xa400582070081) (w 0x90c02580068083 0x2ba025c6a90b9e 0x38c22c834905fe 0x1b5c2e282e50e82)) (q (w 0x12e4017826f0096 0xc9c43e84e30b9e 0xbe00580290082 0x12e35c850f0d61) (w 0x90c43e8b6b005d 0xa402085cf064e 0x2ec3ca40298016 0x1aa40a185c3106a)))) (q (q (q (w 0x122c543811d0be2 0x3cc296802f8da6 0x1c5456889188083 0x1d628888931612) (w 0x1d439088950e2d 0x16b40ba858b0b3a 0x10424582d11416 0x10636d80290b66)) (q (w 0x18a408288b10d51 0xb9c0ba8177009e 0x29b4587866d14ea 0x9bc36e86bd128a) (w 0x27cc189828b035e 0x14b4014824b0082 0x29b203ac02901e6 0x23a404540a38afa))) (q (q (w 0x2b1457988f1128a 0x1d438a848b05a2 0x10413785111126 0x1f2c26c40758052) (w 0x2b1447882e71002 0x2514536848b05a2 0x10413780750e42 0x1d6c53140758052)) (q (w 0x92c3fc80e314ea 0x1d438d871d161e 0xc4c020828b035e 0x277c22040418052) (w 0xd543e64075850a 0x2be02086d48117 0x6ac57483910151 0x1e43cb40a98a2e)))))) (q (q (q (q (q (w 0x22bc4ec80a9109e 0x58c18381350b92 0x2944ec85c88153 0xe4452040cd860e) (w 0x1e4037800d1042 0x24421080cc80df 0x2460b180a90762 0x2a61d783ab0b01)) (q (w 0x29413089d914b5 0x2a4427808d1196 0x58c0378091082e 0x127c3d486d680df) (w 0x2961dc86d28123 0x29436b83b70d51 0x1e7435e40a5815e 0x2a622f86d3148e))) (q (q (w 0x14c42c884310e5d 0x259c3f08ba50a66 0x122c3b6885d0cae 0x1bc34b40cd8a22) (w 0x23b452380610d7a 0x18601480a90d52 0x5dc21883fb1131 0x1fc44b384410996)) (q (w 0x1aa4476848b00da 0x2a40668061093e 0x2bc01480a506ee 0x1b7401488930db2) (w 0x236413f814080c3 0x122c562894d12ce 0x16cc048806f84b2 0x29b4172818d04de)))) (q (q (q (w 0x1e5434b40a58a22 0x132c35e840d09ca 0x291c3b28455093e 0x2941bb845f0916) (w 0x1152052cb0f01c6 0x1ba054c09108ce 0xb940c6826f0b66 0x175c220406f94da)) (q (w 0xecc29b80e501d2 0xec435488ed0916 0xddc03784bf097a 0x38c36a80a50152) (w 0xa42888041161e 0x1be36e806104de 0x2c3c04580110ed5 0x5dc14a40118a22))) (q (q (w 0x22e0c6877512ce 0x8f401d81e511b1 0x4404580d50ed6 0x29b41378ac51126) (w 0x14442458ba7161e 0x110429885d68023 0x1b43f3853701d2 0x2c3c5d38011019e)) (q (w 0x9bc03787150916 0xa42d9889300c2 0x4636d86df0082 0x4425c87c70da5) (w 0x2c2447682468083 0x1b542d982d10796 0x10602080290a1a 0x1b4c02088770021))))) (q (q (q (q (w 0x11740d686d48083 0x28c07185cf08aa 0x4425c8041161e 0x38c22a40418052) (w 0x1b7402086de80c3 0x10419380108083 0x2c242ea857c8023 0xee436a40418626)) (q (w 0xbc048406f8082 0x22e56f8666805f 0xfe402c834f0711 0xbe01786da80b3) (w 0x32051c9fd0df9 0x69c023865d0f02 0x3e44da8b2704fa 0x13340a180a30552))) (q (q (w 0x40424587a90996 0x28c59187008147 0x1bc24f84bf005e 0xa400886d30202) (w 0x1be0d98774805f 0x271a020c0410051 0x210c32286db067e 0x2c2406280d50822)) (q (w 0xecc3fc8ac505a2 0x10425f84bd0762 0x9bc01485110496 0x16740584041805e) (w 0x137a052c2cb0147 0x1f5446b876b0476 0x2e9c0528aaf0f62 0x110c2d98ac50916)))) (q (q (q (w 0x10413781070a22 0xbe014802f169e 0x2e9c2ef84b70c51 0xbe01786da8083) (w 0x119c04887cf0dad 0x14bc13c80750a36 0x23b423c806d0fe2 0xbc008848b0d52)) (q (w 0x394323402f8052 0x1b6a03ac8490a26 0x1a017c6df005e 0x1e2e7816d04da) (w 0x145c1d880090831 0x2622e83470202 0xb9c175873d0dad 0x1fdc31f886d018a))) (q (q (w 0xb441e587830d7a 0x1b4c36a837b0496 0x3c0038009035e 0x130c008845d029a) (w 0xa4288802f0972 0x86428986d6800f 0x1cc423f891910ae 0x1aa435e8b8f0fea)) (q (w 0x291c1e58b09116e 0x12e42d9824b05a2 0x173c49340098052 0x12e400486d30daa) (w 0x1f52004c007005e 0x104455785e509be 0x2c2437280c505ce 0x2b1412582d10ff2))))))) (q (q (q (q (q (q (w 0xa4288800904de 0x1d44588244801f 0x1ac03f40119092 0x14dc32b80110dfa) (w 0x1b0c59f80cf0e66 0x1ae523826f0d5e 0x1ccc29b86570021 0x9b435488ed0dae)) (q (w 0x3c03585cf117e 0x1c004826f148e 0x1b7c01784c30052 0x1b7c01488930db2) (w 0x28fc172888e800f 0x12e4004c18d052e 0x3e25c845501c6 0x2628680610011))) (q (q (w 0xbe4828baf1205 0x9d4084822505ad 0x2384148829707ba 0x1124017831904ae) (w 0x63442082370482 0x116c007402f8a1a 0x10cc2cb400f8a1a 0xf744d5406184ee)) (q (w 0x1ae03383f90712 0x5dc06a8ae51005 0x86441f85d880eb 0x2e2425d89190cfa) (w 0x282c16388f102ea 0x35406287ff0876 0x1fe168848b104e 0x2464eb84bb11e1)))) (q (q (q (w 0x1c2b585b300fd 0x1bda03fc6db0052 0xa2054c6f111f6 0x2b4417b40af8462) (w 0x16b4505858b02ea 0x164413f89668163 0xbdc4568ad1037a 0x1d405280b105b2)) (q (w 0x17d2058c48b174e 0x1c0c35b86cb0b9a 0x2de447d86fc819b 0x3765bc86d481a3) (w 0x39636980cd0da6 0x1b406782d908f9 0x15ac05880e508f2 0x18cc335848b000e))) (q (q (w 0x291c2d9807f03be 0x34436e40b18052 0x2c4286851501a3 0x1fc00380290da6) (w 0x9fc40f81ba8163 0x5542d88ac500a2 0x2b245e783bd0b1e 0xb8406a8adf067e)) (q (w 0x122c523881b13ce 0x190430680050a2a 0x77c31986390c6a 0xa42d980b10db2) (w 0xbd203fc6db00fe 0x9bc47889c7158a 0x2e242d840b185a2 0x2c2072c48b138e))))) (q (q (q (q (w 0xb9c01480070ad6 0x642073c07f05d6 0xcc3b580cf00ce 0x642074cba7169e) (w 0x6ec28a84d904fe 0x2abc3ea80e90382 0x9bc0528ba7158a 0x2172074c48b169e)) (q (w 0x1102077c48b08fa 0x12ea07ccae51652 0x27e44e385b10036 0x110c07441058916) (w 0x1fc01480070ad6 0x1b744bf890681d3 0x175c07084cb093e 0x12ec51082bb1192))) (q (q (w 0x15ac2d98105103e 0x143424582e5000e 0xb8400d80050a2a 0x232208cc02913ce) (w 0x112c564835f0b1e 0x1934566833f07b6 0x18cc31b86350c82 0x4640ee81db05f6)) (q (w 0xb8428685150036 0x1b64002842f13ce 0xa42d980e701d2 0x20642d5401b80fe) (w 0x6c36d407f8b5a 0x39e2e588508037 0x1c00d80e985ca 0x6e193801a8233)))) (q (q (q (w 0x6a08dc5cb1139 0x3a436c401b8232 0x1a074c023000e 0x46c29d411981ce) (w 0x1c014850d0232 0x39e07386d88237 0x13ca08ec01b1741 0x16342c88429023e)) (q (w 0x253413f843d0882 0x29445681bd0382 0x4862458ba700ea 0x1b7209ac11d0da9) (w 0x1c47b80290242 0x12ea090c1350db6 0x11043fe88ad05a6 0x28044768075014a))) (q (q (w 0x15ac36986bd0dba 0x2e9c52380070b9a 0xa426681430996 0x173444e849f0916) (w 0x48409a86db000e 0x486447825680eb 0x1ec40528ba7155d 0x122c07c81358916)) (q (w 0x15ac2d98121045e 0x1d408e8029000e 0x4d411741218036 0x6c209bcb4f14da) (w 0x23841ec84e906fe 0x1453a818d04ae 0x1b745bb86d4827f 0x122c07c84cb027e)))))) (q (q (q (q (q (w 0x6c003856b0b66 0xec41d9849f0052 0x48436d84bd097e 0x1b5203ac075023a) (w 0x2e8407cc5b305f2 0x1d603a81218036 0x13632f804d0351 0x1c2b585b3026d)) (q (w 0x47403a80290036 0x282a03ac0050db2 0xa40ba848b05b2 0x2b1203ac0750db6) (w 0xf1443a413784de 0xde437e413f8972 0x39a0a0c6c3049e 0x1c03a80e7800a))) (q (q (w 0x135c13683e8829b 0x1174269813f160a 0x1aba09fc4b90b96 0x12e42e587030282) (w 0x98c15885f28283 0x50418383030612 0xa400385cb027e 0x4fe0038a470696)) (q (w 0x1a090c1210299 0xa2c02640e781ce 0xa41eb80e70dba 0x1436c801b0242) (w 0x1d600380750b96 0x2a2073c0290462 0x1454286800701a2 0x206c06640a98052)))) (q (q (q (w 0x143438d86f7148e 0x1c05486d90052 0x4865bb86ee81a3 0xd24223849f120d) (w 0x10bc0908b791642 0x37606e804c8243 0x2a436c80290242 0x474054c0d1000e)) (q (w 0x288c3f5411d80ea 0x63c3d841218576 0x1c073811d0036 0x5c403c86728037) (w 0x24fc52087e9001a 0x93c22d826d02b2 0x14ec43c86f70972 0xa428a850d0ad6))) (q (q (w 0x6c03a80070b96 0x1c244e48b4c80f3 0x15541a582ad009a 0xa428a850300f2) (w 0x8c08d80070b96 0x39a03cc01b00ea 0x46c03c828b009a 0x1c01480750036)) (q (w 0x6e41a683868037 0xb1c54b83c10fda 0x2bcc1208b1d11d2 0x162c51a404d85a2) (w 0x134314807f0116 0xb443728241046e 0x103c1fb830a809b 0x39418d8bcf09a2))))) (q (q (q (q (w 0x178c31786610cfa 0x1d624588e90c5a 0x15ac11b82410db6 0x6c0148249000e) (w 0x22b402881be80f3 0x35413f8adf019a 0x19f407780e5019e 0x15ac31485e304aa)) (q (w 0x239c5d38a47000e 0x122c01484b70036 0x16b456580cc80a3 0x6fa045c48b08f2) (w 0x288c21d827f023e 0x2b2c1ab859112ce 0x84c2458ba709e2 0x58c48440cd842e))) (q (q (w 0x33435086cb0e06 0x85c11c808b0586 0x1c36980510426 0xa4523801b046a) (w 0x14636d807901f2 0x92411b824100e9 0x1434068871b00eb 0x1c2b5802900a2)) (q (w 0x2c446b40518036 0x2d3c0528135042a 0x6a03cc48b11ce 0xa4003856b00ea) (w 0x165413a81208117 0x236405140b18b1e 0x2834058829111ae 0x1b7424588e7031a)))) (q (q (q (w 0x1c2b585b30116 0x14436d80290036 0x1e6c1d84051815e 0x22e24f84bd0996) (w 0x22c3698b79120d 0x155424585191022 0x1c00d823500a2 0x6c03a86d901ba)) (q (w 0x144002856b0052 0x16cc03c4051800e 0x15ac014801b00a2 0x18a2028c6db000e) (w 0x1a5402840798dc6 0x2362045c0510152 0x1d408287b1042a 0x16cc245808b11ce))) (q (q (w 0x6dc28a80070ad6 0x1b6c014801b00a2 0x13412786f080a3 0x1c2b586f70272) (w 0x1d601480510036 0x1b14045caf716f5 0x6c11a869d056e 0x14425c80070b96)) (q (w 0x1a8404586ca8147 0x15ac15b80a3009a 0x92400385cb046a 0xa402884b90036) (w 0x1d42b280b7148e 0x1c2e5801b046a 0xd2c028404d80a2 0x1592026c04d000e)))))))) (q (q (q (q (q (q (w 0xd2c37b870d016e 0xa4026850d0a2a 0x1442e5801b046a 0x24350404d800e) (w 0xa40038a1108ba 0x8944a640098972 0xb941738315069a 0x1adc0c683d7030e)) (q (w 0x1d625c8241046e 0x172c03a802f0db9 0x9240268009000e 0xbe028801b0052) (w 0x1d635b800f0d61 0x1b2a045c02f0dad 0x51c045824f001e 0x1c004802f00ea))) (q (q (w 0x144026801b0492 0x144003834b0052 0x32423f857a8013 0x2844127897712da) (w 0x14541a586a10e1a 0x12e400485030a1a 0x14400385cb046a 0xc9c00d80290492)) (q (w 0x4fc08c400980a2 0x14400480230db2 0x172c07483d6801f 0x14401180070db2) (w 0x3e00786dd0052 0x1b62017c0b71241 0x14401180070696 0x21e40178702809b)))) (q (q (q (w 0x12e4026800f0a1a 0x8c2e580090db2 0xa400d823500a2 0x22c43ea4007800e) (w 0x3e00386e08013 0x1c41c483491041 0xf9c599401b809e 0x54495861507e6)) (q (w 0xfdc1c084128053 0xa454f402f899e 0x13657684d08053 0x14659b81790fc1) (w 0x1d615581010249 0x1b4a045c2ed0941 0x1a5a051c9f700ea 0x22c05180a98102))) (q (q (w 0x4ec22180510176 0x20f400086150812 0x131425485e11256 0x1634126405191a6) (w 0x22e254856b087a 0x1a5c3c6808d04d5 0x2a409d89f7024a 0x1b543b8808b0176)) (q (w 0xfd42f088c300a2 0x1aa44698409098a 0xa62028c00f05aa 0x133c266840907ee) (w 0xb542b580510117 0x1784221802880a3 0x3c01780cf022a 0x178408a805f00ae))))) (q (q (q (q (w 0xa636b8051019e 0x34c3f08b99104d 0x1e4c35e402f8d7a 0x12a42cc824c80a3) (w 0x401740a38946 0x185c02684c5107a 0x12a42f086531256 0x22c014800f0946)) (q (w 0xa636b82d50ad6 0xbe05d87e50f3d 0x136092808d0f19 0x1d2045c7a1001d) (w 0x127c26386d30036 0x204405401b8286 0x15fa03ac65d0e0a 0x101c03a86d504ce))) (q (q (w 0x1d44017801b0996 0x6e0078b570286 0x270c04e83391151 0xbcc55c8577079e) (w 0x12842db86df05e2 0x2d5c22184c70946 0x1dc402680aa80eb 0x1974382808104ca)) (q (w 0x1d426583f5080e 0x2d5c017801b0286 0x193c1b0402f801e 0x28c30d81fb0672) (w 0x131c25082f316ae 0x1362b58b570886 0x12840aa860d0c35 0xbc02684cb0812)))) (q (q (q (w 0x3c5ab813b0886 0x22c014848b0036 0x176a00dc6d70d52 0x1f442fc8441011e) (w 0x2e9c137883901ea 0x209c0f988228053 0x1b842458b570fe2 0x6e00d80cf000e)) (q (w 0x122c5d3838f0881 0x6e00d86d6805f 0x1b3a026c17d03b1 0x16fa03ac007148e) (w 0x1d2040c5b90fe6 0x1b7200dc01b00a2 0x1b5c28586d30092 0x74203ac6a90036))) (q (q (w 0x140c01240218042 0x9603a80cf0036 0x99c0e788310041 0x4f40124021854e) (w 0xa203ac025033e 0x67442a832b05ca 0x57c3b882670916 0x2dbc38386bb16be)) (q (w 0x1b52045c0070886 0x1dc4195408d80ea 0xb0c17286a902be 0x99c24587990052) (w 0x110c045808d16d6 0x1d603a80250036 0x1c44017c397005d 0x9bc40281f3019e)))))) (q (q (q (q (q (w 0x122c220408b8e66 0x2202046c0cf011e 0x1d2a04ec9cb09c6 0x7cc06788810a16) (w 0x15ac399826f100a 0x1d4045808d013a 0x1d6012801b000e 0x30a045ca4716d9)) (q (w 0x99c195408d948e 0x1d9416182e50ede 0x1e6401486a70d86 0x3c3d0848b0f26) (w 0x9403a808b0886 0x234271814b0036 0x6e00d802500ea 0x1664203836b0f51))) (q (q (w 0x2943db8b570dbe 0x1b5c014c48b004b 0x183c1d44075801e 0x38c42486a88117) (w 0xe0c5468388811b 0x128c24f8b571266 0x2741ff80a2813b 0x40400780750ad6)) (q (w 0x6c2458ba70da6 0x3c03a856b0d06 0x127c0468454813b 0x3c04e84670d06) (w 0x1d42b5801b0986 0x2b6435e40758dae 0x96012800e811b 0xc7402086470fbd)))) (q (q (q (w 0x2d3c3cc80270d06 0x15ac0078b47174e 0x1d400d848b004a 0x23ac07b40258dae) (w 0x27619d83a280eb 0x10a051cae30e8d 0x1d72021c367109a 0x122c38040a99662)) (q (w 0x2be16c81c28157 0xdb400682271239 0x1d4c4188bd909f6 0xcec1be40b18342) (w 0x2c628e80b0816f 0xc42061c34d095d 0xa9c44140c98a92 0x4a403d878c819b))) (q (q (w 0x17440b4407b825e 0xb6431440d188ba 0x8ac1e640dd8596 0x8cc1c940e588b6) (w 0x824105803f014e 0x5bc43883331096 0x13201fc5d10856 0xaa413e404d8a52)) (q (w 0x17a403e818081cf 0x702074c5250682 0xfb203bc18900ee 0x3be2518929116a) (w 0x13ec0f185611229 0x3e628e81a1016a 0x148c05a83050349 0x15640b340b58342))))) (q (q (q (q (w 0x7dc04e41058ba2 0xb4430f88ab0512 0x4661558500813b 0x46e15581a10545) (w 0x35416880911001 0x2092048c48b0be2 0x26ca08ec40702a2 0x3b43e98353086a)) (q (w 0x47e253843704de 0x272090c81b0e3d 0xba43f5409d819e 0x4d62fe8670825f) (w 0x29e2054c5990151 0x2b04004413983d2 0x4e404c40098c52 0x1c6204cc3770036))) (q (q (w 0xddc00d80990242 0x9435940998db6 0x26402586b5000a 0x22c4301404b86ee) (w 0xaf425187410266 0x642d088f305e2 0xa0c05e80c70ed2 0x6c36c409984de)) (q (w 0x28e2090c3770d22 0x4ce285821d141a 0x2232090c1210dc1 0x6405e894903ee) (w 0x6613787690506 0x21fc37685a71145 0x12ac2a08ba90032 0x18a45be826f0a16)))) (q (q (q (w 0x142c5d1826f0956 0x2c0209ec5411752 0x2ea400c813d03de 0x1c7438f85410956) (w 0x12c285826f0242 0x18bc077887e8033 0x4cc55c8ba90c5a 0x1ad435d84070a82)) (q (w 0x12c28580190d72 0xe2401b80f68033 0x203c1f984a70222 0x17ec203828304e6) (w 0x53c12882048097 0x2f41f98aa11152 0x1e1c5ce86530096 0x18bc2f182b90c62))) (q (q (w 0x1cc4025c6290c5a 0x151c25485b881df 0x3bc2cc868a8243 0x163c41940ef880e) (w 0x101c0778b3b0502 0x15c01b838881df 0xf7c23283608267 0x37415c864b0f0e)) (w 0x15242a385990596 0x4fe20380ef078e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,852055),(3,255),(4,2068949397241454805690815875170308),(5,17114644520),(7,126),(8,279796514025467925119914680324),(10,1677795333),(12,76775644991574217492717608),(13,118210922553384),(15,7969822190145161576581),(16,596757225156455083082362699816),(17,1843287),(18,118210922610785),(19,8523276333),(20,1080933736537399369),(21,7969880750134456926341),(22,1040449724912705576),(23,240182432546911768797239255060),(27,39034340671495),(31,72846082535910472508899473),(32,414356457438363652),(33,76775645023134608787054775),(34,16107880648),(35,13825794191),(36,1040449723704746024),(37,11601929379991341902782913561118525828161486520345),(38,7416419876731310112808),(40,10470023265),(41,4169432575156477370375),(44,4169432578455213776903),(45,4169432575156343152645),(48,67076786413587),(50,62127306252305),(52,16106987593),(53,34155991682705112871280665),(54,7248551961),(55,247720522111156233),(56,84122438541352),(58,688326097714452092432729432082),(59,4685941425711475925000),(60,143617668984422439949571260420),(61,65289927187891973176590376),(63,4501509990132637614124),(64,4685968442362645717012),(66,490931946432667654),(67,110511187370024),(68,7379346223155702169641),(69,158885470650444),(70,10469777473),(71,4630962181),(72,504456489411813426),(74,216055712751622),(75,36876001039406278252265522),(76,4685909876875389755417),(78,4501509997279932907545),(80,22972247214597134723883012),(81,279805884492008676086373777456),(82,794683),(84,13429801704390243196948),(85,123158187974720),(87,3020234772),(88,76775645023134056950718504),(90,628946084029451149093373403176),(91,468418346610794501),(92,968374535534575763),(95,1085494518890553545),(96,436896996302061597),(97,866589160881824022731264958535),(100,4685981962509255917612),(102,8892344059559316529192),(104,8892344071654615523481),(109,69825834000439),(110,26575609902),(112,663629),(114,1013428127350202518),(115,7933005281335362977945),(116,628946386224080125195868905513),(117,4685936918815997894663),(119,21103786602891599437103493184569540633),(121,15570051137),(122,84023517582450822507331602),(124,628946084029509699737423896616),(130,4888635188482049043051683008348317),(133,4685941425712012795929),(137,328784215422476295),(139,247723270957334532),(140,69822218280196380820168744),(141,1040432129505411112),(142,38387564173822132165812249),(143,38387195238940658176024601),(144,572024230469443663),(145,477900472504160119234267160729),(151,314470623923168316819987873836),(153,3837283095435628675079),(154,38385793119734228188299270),(155,3691356201),(156,38387158345452509347512345),(158,38387564200836032140509209),(159,172882219992882189740793240326693024235545),(162,40134120775697),(164,65289927228437014676447367),(169,436884902009708561),(172,1013416031312281672),(174,6789226060324658216989),(178,65289115531151080688779397),(181,3542202751401069215764),(194,3210062263487788556313),(200,504453740632662036),(202,21460573363691889757585447),(203,224851805773830),(205,100617059360808),(206,132506654728232),(208,127005875298344),(215,105565532897321),(226,8523472967),(228,61578758774856),(229,8523489359),(231,72846340790326953545629736),(232,8560118009300832780328),(236,8560118009300698333224),(240,220455974060076),(242,468430990793498671),(243,65289410570969868984828037),(246,32989040222253),(248,69825498456089),(250,8523395679382079217814),(255,4132412981819834990612),(256,3320778767723322187780),(263,1787959290783539220),(273,572013781216280623),(274,418877650191630380),(276,69521167556555819269013545),(278,8560262138234951237765),(280,15435898921),(298,33852284393686771224117264),(307,132504104607784),(308,69826370838587),(312,216057122226216),(317,414374051570679814),(323,50581561704468),(330,257522661184427983566501249028),(333,1143997876691714056),(334,8265109729449528262695),(335,3800322043399268081672),(336,65288783381671362860073000),(338,69825498636335),(339,106115288719400),(341,101717107744808),(343,572014330300932104),(348,2361467000100808409132),(351,1144019321397625006),(352,1013430327178879126),(354,4362559508),(356,255044967938502250102387875846),(368,6510272580),(369,12685009052),(375,69825901109295),(382,4685945929314257789010),(384,139653077975166),(391,360328107062009881),(399,6789226060324658446368),(401,1824008428297699332),(402,8523710493),(407,572010484829069367),(410,77379554359467530467352616),(414,572024230469156911),(424,1764750396223561571183422513266706),(425,27489468596229),(429,67076719624269),(432,807168341448901064183173947460),(458,9372026980363044241609),(459,328793011045695495),(461,16040583295),(468,224306412503116),(474,36876406930823545530884129),(483,508963937866719277),(488,6308978714),(496,33854018585813373099032620),(503,118761685901462),(505,1787969185918369801),(512,4501514517922796085256),(524,156),(525,123709689569425),(530,53332622811168),(532,8187912261),(539,51682885181459),(546,4685981962510329921594),(550,70126220505419381507285014),(551,314470623997072390003337052204),(552,1040413),(560,571990141984759834),(561,391853303446970375),(565,314473646237780409834954768428),(566,53882311630898),(568,6376087572),(569,314467601165960484968708276296),(571,77379554359468629978980392),(580,69827176095791),(583,2576145825548291046007184241934380),(584,6509797396),(586,2576143351783574328584661903982636),(597,4685941425712012869679),(601,59927410614292),(602,38387453461827544915828780),(603,753723),(605,4132561604457372418052),(638,70126220757660545743331415),(640,69822255308792517060386856),(644,4685981958111276490793),(649,4169292949822187552793),(654,15638257704),(656,132506789404712),(657,128108608430120),(661,132506789158952),(667,27490542362629),(670,1040449724912705683),(686,504456489411616793),(692,8523194388),(695,69825834000446),(705,38386863048912599305797676),(706,633898146602546530435076145214),(717,8255143981),(721,8523210791),(727,237713202851774116047855476780),(730,1819524072808456224),(739,2213875025415101423622),(748,213856219611140),(749,216055242866692),(750,38387564173826530413649952),(751,218254266122244),(752,53331481927712),(753,213858904293420),(754,222652312633348),(755,3318039),(757,53332622442525),(759,39036286853141),(760,6174547988),(763,3186967),(765,3252503),(766,69823350931503),(767,3320765255823988736044),(768,3350807),(774,3318049),(777,3219749),(778,3252517),(780,3350821),(781,222109872152631),(784,88861619117782906542817286),(786,216057927548972),(788,217707194990636),(789,4685860340027999158296),(790,222105241501740),(791,224854020571180),(797,8191322751507100082231),(801,47834259185671),(802,3318085),(805,3252551),(807,3318087),(809,222657145061452),(810,26643054691),(811,483348),(813,2029326515485458710532),(817,5152326320672601464858069680054278),(818,3318111),(824,2213816478620012675078),(827,12684025881),(828,40133852315653),(829,33853428240452973131841580),(837,4686022496006152257583),(838,4685981933918396555270),(841,314470623664994976676645617668),(842,7047225409),(863,10773123741020462415876),(867,8892303535410215698568),(870,4685905389770248912958),(872,324287212059410436),(882,491525),(883,4685720715244270297113),(884,534845713204365852970920181800),(885,38385719310238285677346822),(915,8523595838),(916,6308945942),(917,7583932489),(920,4027015193),(921,4026982425),(924,2576009637332894140240437096529924),(925,572024230469492798),(929,2878034382059611734060),(931,3542202753600629358668),(932,106113677860960),(938,1040450275608436886),(939,200118633209915),(943,100064081485846),(945,15569788953),(946,106113677860892),(947,88521223381056),(952,106115288473640),(953,77380144799410671112683673),(954,3691282452),(955,968384434159108228),(956,76775645023134608787054745),(959,12913153249393488019476),(961,88520954478620),(963,69825498669118),(965,7248248883),(967,100615582834820),(968,14832058397),(969,8523620381),(972,8523579452),(974,7969961819877565243545),(976,8523620417),(978,17046536284),(979,38387564088247691059347502),(981,508967238280945737),(983,1819524076029878304),(985,3320765255824928448516),(986,6308945990),(987,8523710556),(988,69823350890534),(990,6510231581),(992,12818243622),(994,9445602264932790042685),(996,7315161113),(1000,47283161194517),(1002,3691298838),(1003,30238717452293),(1004,508960090515644448),(1006,4685981958661636489263),(1013,4132561606655657492524),(1015,3691282457),(1016,6174310425),(1019,4026982420),(1020,4362526740),(1021,65289927183388373549121576),(1026,3355738137),(1033,1144041861586862177),(1034,53331817111572),(1035,69825498636358),(1038,328793011515498503),(1044,3691225108),(1045,3355680793),(1046,3691225113),(1047,8523260544995784310824),(1049,8188207149),(1051,110621398517234025747955790),(1052,4161200135),(1053,4169256927622238281753),(1058,4169432575156477435921),(1059,130857387352104),(1062,972895730301067411),(1071,70126220906306276447813765),(1072,4058752127206894788649),(1073,4685981958661636407358),(1075,8523726942),(1084,126457259827241),(1085,126458199326803),(1087,69826572509278),(1088,459397401246113796),(1091,7933005259341841858662),(1093,8523364146484884848772),(1097,7584014377),(1099,8523726910),(1101,7584145495),(1103,1144040762612105303),(1106,4169401060404647960601),(1107,373841655125557252),(1112,1787959290313760772),(1116,4686022491058282971183),(1117,3173083187703512612868),(1119,106113677393948),(1121,69825498669088),(1128,106113677893648),(1134,69827176046639),(1135,38385756239764577105330196),(1137,11953909039613943644164),(1141,468430992672219143),(1145,69825297080375),(1146,69825297129531),(1148,130857387614409),(1151,572024229395554336),(1152,7933005275836059951144),(1153,328785314934104084),(1157,972895723387936791),(1160,224306882388046),(1163,127006882062376),(1164,4648863265240792809516),(1165,972895730502393991),(1172,1824027674583752780),(1173,1783495277937418316),(1174,70126220825214540153864254),(1175,6510329888),(1187,3837386691972967055367),(1188,2089231806845254059076751080964100),(1191,8188166209),(1194,69521536635570077278847113),(1196,999917878961954969),(1201,572019281391935567),(1203,6510231572),(1209,77380144799411771564171424),(1218,10470227989),(1219,4685909879623900274705),(1222,67076786634807),(1226,572010484829003831),(1230,7969714099905612644361),(1231,69826572509246),(1233,1085491218744549509),(1234,571992890830938160),(1238,118761685434463),(1249,38386715538020300621275180),(1252,123709689569481),(1253,131956832010345),(1254,8188035117),(1266,69826371133527),(1267,6510272532),(1268,132506252427473),(1274,114905475432480),(1275,88520953921552),(1283,3210062261837581459476),(1287,391843405828882440),(1292,139648446742549),(1301,508963937866604583),(1303,30830486416546749686530052),(1305,30829305680793252013326340),(1315,29),(1317,572008285201735735),(1322,222105711386670),(1327,47832917008409),(1328,963883583378350217),(1334,56629010030633),(1337,436900846203306001),(1340,3763527634443584086036),(1341,1787996129121157170),(1345,572013781887410217),(1349,3837251556495415607321),(1351,8523710524),(1353,255033179546539802133392465941),(1357,572024229798355023),(1358,745540),(1359,3173168776438337445908),(1361,69826370871355),(1362,68010268698601747599925408),(1363,14942295080455551287312),(1364,483353),(1366,3837206520499544596488),(1368,7248535643),(1369,884795),(1372,508967238012370989),(1376,30829748429675369062522886),(1377,549501284328996941),(1380,8187994189),(1383,2140029502325107499012),(1384,468430992672546863),(1388,6510092317),(1389,532374972499518620730500759700),(1392,391835709247488007),(1393,508963938873499696),(1397,123705863938112),(1401,745532),(1403,123709890871453),(1411,572024230267854903),(1412,62126769553449),(1415,56628540153878),(1420,19663732835),(1427,869295895434592406),(1432,35737148137492),(1433,2416123923),(1438,69825095983126),(1441,26575872078),(1443,69822679736361),(1445,1315075283132653581),(1447,3691323397),(1449,571992889958408224),(1453,13422633001),(1455,1144046260170244201),(1456,1080973873946370102),(1483,8560302678328783478967),(1491,753683),(1492,69826370822199),(1493,7584014409),(1494,8255152148),(1497,6174253081),(1500,572019282062991408),(1501,2416156697),(1504,328789163828871193),(1509,3288702996),(1515,1040450275608019079),(1516,968375087236694163),(1521,1035937877672665142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x166444b868b0571 0x3bc1e3813f04d2 0x3be00c86df080e 0x2c607c82a70161) (w 0x143c4e58b610e0a 0x3be00c80ef06ee 0x12a432783bb06c1 0x4743ec87af0bba)) (q (w 0x1b7c0a88407114a 0x1a637080ef00d2 0x3be1aa80570711 0x2ae43ee85c70095) (w 0x142c20380ef0a82 0x9a415c899e8097 0x15043ee8ab90096 0x12e36f850b080e))) (q (q (w 0x1f643d583c10bb9 0x1b7c0a88541114a 0x6403486e10096 0xa200cc6a90db6) (w 0x1b6c37080190a2a 0xae411d8aac8033 0x195c41d848708d6 0xb6c4168bb3064a)) (q (w 0x16642008833018e 0xcf2014c51500ce 0x1e9a025c23b155a 0x18240ad806b05a2) (w 0x20cc06786570c4a 0x166402580290802 0x240a014c51500ce 0x1c00c404b819e)))) (q (q (q (w 0xc07b86788033 0x1224346800880d3 0x1664419881d0fae 0x3e605886fa80d7) (w 0x1834047805b02b5 0x195c1cb862d0012 0x1224013882d0a1e 0x14c553411d8b32)) (q (w 0xa4c519861b007a 0x32c05e81090faa 0x143c2cc8489023a 0x28a01ec82d04de) (w 0x111415c886711ba 0x195c29884870d9a 0x166406383251766 0xf606d803c80a7))) (q (q (w 0x10cc0bc8b190b2d 0x17c45d82731666 0x33c087811500ae 0x1ae03585991066) (w 0x22043b180f90da9 0x33c08a805f0a3a 0x17e1bb806b0e46 0x4cc0e282250081)) (q (w 0x102c42280b70d16 0x195c2cc88330a1e 0x5ac433406b819e 0x9c446e85491772) (w 0x1cac035815b0c12 0x1664419850f019e 0x20cc01e850f00a6 0x64261805f0b32))))) (q (q (q (q (w 0xba45dc8742807b 0x15bc1da85fd0632 0x1664419803d05a2 0x22a01ec05f0a1e) (w 0x2dc54e815b07f2 0x1bec440808f00b6 0x14743b187070162 0xf4391872b148e)) (q (w 0x143c261837700be 0x195c03c403d8032 0x196c0c586ea80b7 0x2f408487d50526) (w 0x17e137853700b6 0x130c014c06b0051 0x44399406b8032 0x460678657169e))) (q (q (w 0x24643068b0902b5 0x9cc53d40798c5a 0x22ec5a188a7175a 0x28ac01c83f904f6) (w 0x8ec5e0851302ee 0x1cac287806500f2 0x33c32b80af148e 0x12c035829b0022)) (q (w 0xf403380190986 0x1cc456782888023 0x218c2cf80c28073 0xf62a082ed160e) (w 0x196277819509e1 0x162c14183170e75 0x20401e80650b26 0x2a8c31686650a1e)))) (q (q (q (w 0x79201ec0cf0a82 0x4f415c87dd06fe 0x195c08a8a9f05a2 0x1664419899f0a1e) (w 0x1a40bc4065819e 0x181c30985f700d3 0xd540ad82850c12 0x2b440f2840b0b26)) (q (w 0x4f415c80530fba 0x1942cc8833133e 0xf2035c6570a1e 0x1942cc883305de) (w 0xf4067806a807b 0x4400c84c30dc2 0x1b84014804a8023 0x1c00c84c30022))) (q (q (w 0x15a40f282b88023 0x4200cc657133e 0x51435040119756 0x1e2c14140298d96) (w 0x4600886de807b 0x225a025cb4700bd 0x17e15c872707c2 0x10a40ad84030709)) (q (w 0x12dc342875680cb 0x281c2318185032e 0x4600886a880d7 0x3d421880591385) (w 0x195403085970e72 0x1dd432b80dd0bf6 0x9bc2cc88330fee 0x1865a7872b168e)))))) (q (q (q (q (q (w 0x20cc3d380590ce1 0x1e632b872b0b32 0x18e031814f0229 0x82040c0070df5) (w 0x1b54010c1a10a42 0x28e33c86928117 0x20dc2a884a30969 0x2c62cc85e111fe)) (q (w 0x1a1c3448095041d 0x122401380b1103a 0xbc3f740958b32 0x1b4c36d8027019e) (w 0x1b7404586d8805f 0x4401786db03e2 0xabc0258094805f 0x15ac369851500ce))) (q (q (w 0x12e36d802f0022 0x166446e85a30381 0x7c4052805e8117 0x1454033808b055e) (w 0x296554805e812b 0x1454033808b055e 0x25436d40b18ad6 0x12c008856b0516)) (q (w 0x2b043e0402f805e 0x195c1cb804b8662 0x12a04ac0cf0cee 0x22fc32b83970586) (w 0x261439985d104ce 0x20b426180110d86 0x12e2cc8489004e 0x9c2e882670129)))) (q (q (q (w 0x2bac36a85990912 0x4401780db0096 0x161c1cd81048097 0x12c36940958ba2) (w 0x8401f80288097 0x1b5413380cd054e 0x12c01780110db2 0x12e2cc809c805f)) (q (w 0x44017809d8ad6 0x14dc067805a805f 0xabc2b580a504de 0x19c28a80110116) (w 0xf0409740a5805e 0xb444a7856f0f32 0x1664008856b014a 0x1454033808b055e))) (q (q (w 0x15c032402f805e 0xd4425685af0c1a 0x28c30d85e50226 0x32c05e8b3d0faa) (w 0x9c0768a5f0912 0x166409c882d14f2 0xbc008856b0da6 0x15a432b805e80af)) (q (w 0x1b74253850080bf 0x148427e40658db6 0xa2c3818701105e 0x28c15380648147) (w 0x19602b8011005e 0x7440b98bbb0d79 0xfc01485210342 0x1b5413380cd054e))))) (q (q (q (q (w 0xa6008805700ca 0xfe2b5806b0161 0xa202bc5150009 0xa6008802f007e) (w 0xbc01480570139 0x1c38340298022 0xa6014800e805f 0x26201fc0070e3d)) (q (w 0x9bc54940578596 0x19433c811680cb 0x9bc28584ab004e 0x13243f587b680d7) (w 0x434047838b07fe 0x194107806b1162 0x9bc28584ab0c52 0x11b202bc057004e))) (q (q (w 0x2ac43db886709d2 0xd3420186530fd6 0x56c04783870716 0x183410788b1021a) (w 0x195c316862900d6 0x9c137850b0956 0x15c0678065905a 0x1ae468805080af)) (q (w 0x24a41ff80ef00d1 0xae42f386150e4e 0x195c285862d0c52 0x1d408840698ad2) (w 0x18b431485e707e6 0x2ccc14285931172 0xa9c36940758a16 0xb9414182c30656)))) (q (q (q (w 0x153c45c88970b26 0x142c035807500d2 0x15ac02b82670b32 0x15a432b80630022) (w 0x15e36d80cf0052 0x23cc1e084750d99 0x2acc25b82f108c2 0x32c05e89490596)) (q (w 0x9bc255802700ca 0x196261850b0ad6 0x2ac429789e90b09 0x19942a684af08d2) (w 0xae431688970e4e 0x1f12034c4c30b32 0x164c4158283117e 0x153c44b82e515a2))) (q (q (w 0x195c2e884c300d2 0x194133850b0ad2 0xa40088057019e 0x19942a6877e80af) (w 0xae431688970e4e 0x3c02b86d480cb 0x3c008856b0096 0xb64259803c8097)) (q (w 0x12c2858004807b 0x13b444b404b8052 0x2bc12a82b90382 0x19c03b810b0cae) (w 0x240c0a880630a16 0x5d45e58a8a80af 0x131c32b858280c7 0x240c0a88057061e))))))) (q (q (q (q (q (q (w 0x19c03b810b00c6 0x164c47540578a16 0x19ea034c6710506 0x19942a684af074a) (w 0x18b415c85bd0b76 0x1a416882cb0b32 0x444085807700ae 0x3c285806300ce)) (q (w 0x12c01480110ad6 0xa42858005019e 0xbb43e840118d52 0xb340f689a48053) (w 0xa601487f88097 0x1bca02bc103164d 0x18e37886f711f2 0x3dc0884067908e))) (q (q (w 0x5e413980010026 0x1a606382890506 0x18e03188470db9 0x1ae00180f706a5) (w 0x1d637e80210de1 0x8638080210de9 0x29542ff892914e5 0x60c24f892c8133)) (q (w 0x27617687b90c76 0x3b43ea806f141d 0x1b4435f880480df 0x2cc47140a3819e) (w 0x185c2ec86450646 0xcc06780a30c22 0x33c0878115002a 0x22c401a87d48067)))) (q (q (q (w 0x37432b800900b6 0x123c3db40098fee 0x225c3938787088a 0x12ec2548962806b) (w 0x1104214801d0f66 0x122c03687c90862 0x1664008856912ce 0x195c46f401d819e)) (q (w 0x28e003871080db 0x3a052c0070d9d 0x120c3cc401d803a 0x65c2ef83a901ba) (w 0xd6c08f806d0196 0x129c0f884370e4e 0x16640758a9b054a 0x2c62cd89cc815f))) (q (q (w 0x22029c82d00a5 0x2601e85990912 0x18a05bc0110065 0x1d1c10883d30ace) (w 0x121c44b886700da 0x2a3c3cc856d0a62 0x16cc16d882d00a6 0x14e2b5800f007a)) (q (w 0x1b5c36e83950db1 0x23c2208a4b07a6 0x3c2d987f70012 0x2d2c3e440638ad6) (w 0x12bc0e58575013e 0x56c433821f08e2 0x182c46e8549067a 0x17ec30986250cd2))))) (q (q (q (q (w 0x44407b85f90c02 0x16640018001002a 0x19a001c657007a 0x1b41e982110ace) (w 0x124c44b88670e8e 0xf42d984850192 0x15ac36e800f0cae 0x110429880a0802b)) (q (w 0xc00a87b70fe2 0x3c01e805300c6 0xe05b8011003a 0x1a142fb861900d1) (w 0x1c3200ac5350cfa 0x2a92029c70900ea 0x127c0298021084e 0x121c366822110ce))) (q (q (w 0x1e6402f83c108fe 0x3c16d882d151e 0x18e36c86df0dba 0x27c1f183e510cd) (w 0x94c0c88a4b0396 0x5c306863102b6 0x2431685e30026 0x16643fb87750912)) (q (w 0x18c0078657007a 0x99c04a40098286 0x14c01084270daa 0x18c29080090d7a) (w 0xc36f86dd0db2 0x7400780b70286 0xd72001c0cf0022 0x193c14784f5038a)))) (q (q (q (w 0x45c30d800106a6 0x5e2000c26f0446 0xa14309860100d6 0xd742c986490ca2) (w 0x1b40e2803715a2 0x267c01e80010032 0x600785050a82 0x1e6454784970029)) (q (w 0x2601e82db1052 0x1b5413385d10661 0x1b340a182e50db6 0xb0c2428493041e) (w 0x88c39981910c52 0x1b7c32b803d04de 0x2e5c57b40138002 0x13542e886c30dde))) (q (q (w 0x14ac213845b12e6 0xcc0a186db0dae 0x1942a78867093e 0xf432b80090026) (w 0x3c00086df0db2 0xc008801d019e 0x1bf40ac86f08003 0x1b540ac86d28007)) (q (w 0x4e01186da8013 0x2001c0030e15 0xe2000c01d0026 0xb44372803d0bfa) (w 0x60078001019e 0x894288824b1771 0xf416285fd03fe 0xb4406785f10926)))))) (q (q (q (q (q (w 0x260088008802b 0x2b0c0b5823b15c5 0x16642a0887f00ca 0x5e2888657007a) (w 0x116c2d980430db9 0x2400b86d30ad6 0x33c00a86d90986 0x6cc37340098002)) (q (w 0x122400bc7ef00b6 0x33c01e8009169e 0x12ba004c0010b32 0x225c33284710a8e) (w 0x7615c862d0e4e 0x2ee44338ac302d5 0x144400e823b0a92 0x195c01e85990006))) (q (q (w 0x2d3c5a380168007 0xc00bc0cf007a 0x130c00480cf002a 0x25a001c0010022) (w 0xd7413980b30032 0x131c32585df021e 0x219c56184a31256 0x1524345805d00aa)) (q (w 0xf401a82b90116 0x166409085110cae 0x1b6c0f8855d019e 0x5c00180110002) (w 0xb4409a40038002 0x465708009807a 0x17a00ac0230005 0x4436d82a5015e)))) (q (q (q (w 0x5444980cf00de 0x600780010006 0xf440aa83fd0929 0x24a426684cb10ce) (w 0xe2f186070c5a 0xbf2000c0010d51 0x2182008c005085e 0x562848b0f1216)) (q (w 0x1e3c07e89a306e1 0xfc436d87170236 0x442389170092 0x11dc15f8334802f) (w 0x1b5200cc2670ba2 0x1c0ce801901b6 0x14fc5d4401d8002 0x20e40c1866309f6))) (q (q (w 0x86176804b0f72 0x3fc03881650019 0x1b4a019c2a101f6 0xd6000804901b6) (w 0x174400c82e30669 0x12400380d104ce 0x12400040198002 0xce3b88032806f)) (q (w 0x76382801d0ddd 0xd400e80190dbd 0x1b7437086d9002e 0xdc3694017800e) (w 0x6628e80070042 0x1af400ec0330001 0x1b540b684510043 0x15ac00c800108ba))))) (q (q (q (q (w 0x3c36e86d9002e 0x7200bc0130db6 0xcbc37e401982be 0x1b640038813132a) (w 0x7628e84e3002e 0x9bc00380910e0d 0x72456484728067 0x166406d86ff085e)) (q (w 0x1c40940338066 0x190c06a8a2e806b 0x10bc40b89e7174e 0x36c09080ab0dfe) (w 0x130c01980350b32 0x5c00e83770a46 0xb400d401d89c6 0x5c000801d005b))) (q (q (w 0x113c3da401d89c6 0x5c25389e511e6 0xce2cc8489004e 0x15ac00784e30db2) (w 0x18743104035808a 0x2ec06a85db024a 0x3043218ba70eca 0x1c64217848b13ce)) (q (w 0x743b8826f000e 0xd404384e3002e 0x354020401d8002 0x113407889e70916) (w 0x9c01a8523094e 0x138c00b85990912 0x401686d9003a 0x1200ec4e3002e)))) (q (q (q (w 0x1c38387190d2a 0x4643d086ee804f 0x5c253801d0002 0x138c00b802709c6) (w 0x155c53040278db2 0x2d7c48b8847039e 0x2d201ac5030342 0x140c01a8087039e)) (q (w 0x1c6437d80050342 0x9c3b8801d000e 0x17bc39440278002 0xd640b84a713ce) (w 0x9c00e84e3002e 0x138c00b802d0db2 0xbf401940178002 0x144e58be30ad6))) (q (q (w 0x4c00b84a7085e 0x7600b800b113e 0x9e00b800b0dc1 0x190c21d80850f6d) (w 0x1bdc43d848b13ce 0x9c00e8377002e 0x742538010803b 0xa1a008c013004e)) (q (w 0x5cc50c86cf05b6 0x66c02681d90246 0x3cc38381cf04ce 0x21c28187250916) (w 0x227c002889b0db6 0x5c00583010e46 0x2e00080110556 0x2c008828b0069)))))))) (q (q (q (q (q (q (w 0x1b4a005c6d90026 0x1b5400584430052 0x2b6c0004011801e 0x117c3b280208027) (w 0x200ec00b0002 0x6635e800b0032 0x2c3c9801d0035 0x1b6a00ec00f0022)) (q (w 0x2ec03d402188ba 0x1dc400580191052 0x401080010e92 0x1b4c008801d0016) (w 0x4044d685ea8023 0x117c04387fb0286 0x1af400580110002 0x1e0c0ae86e88033))) (q (q (w 0x1fec0a189010032 0x404155845f010e 0x6600580010022 0x255200dc01b0015) (w 0x40088101002e 0x50c18f40178016 0x4408082ab0ff6 0x1b6a00ec00b0002)) (q (w 0x72013c0190036 0x1fec3748783059e 0x4041558027002e 0x6c00580010022) (w 0x6400d80210032 0x1b2a005c00b0002 0x2c36086c31506 0x133c1fa86c68023)))) (q (q (q (w 0x3643bb8453093e 0x4b40a1812b01ae 0x5e00581af0002 0x12a4377808f0401) (w 0x2b6446184d10882 0x5c008848d0bd6 0x2ec096814306ee 0x400581af0256)) (q (w 0x114c24f892e8033 0x4ac06b80d90eee 0x6bc000812d0286 0x23c3d9401b8016) (w 0x12a43778705080a 0x2b6446184d10882 0x6c008848d0bd6 0x4b40a183770032))) (q (q (w 0x2c0d7812b0176 0x1de200cc00f0002 0x5e0008007002e 0x37c01589f50731) (w 0x4b40a1812b002e 0xd9c29e800b035e 0x6400081f5093e 0x3c3af86d4802f)) (q (w 0x1a5a00bc01701c6 0x1d9c00586d3130e 0x407d80d70026 0x16444a382c88027) (w 0x123438186ef0b2a 0x440698ad9102a 0xddc00584430026 0x1cc006853d0106))))) (q (q (q (q (w 0x46000801700fa 0x204017829f0d49 0x3429e80110e46 0x13c041807d00e6) (w 0x2c0038001002e 0x1ee4541829c8023 0x4437a803f0e02 0x1c02008c0250016)) (q (w 0x110c37a803f0052 0x5e22f80248027 0x4600080130022 0x54c21282cd0131) (w 0x4e0058b530d2e 0x4c04d8ad913ed 0x3403e81270286 0x23d4234847b0172))) (q (q (w 0x25641f7849f0982 0x246c0008101000e 0x1ddc22b40138022 0x23400080d701b2) (w 0x4400081010026 0x3c36d80250daa 0x4400b80008023 0x8945dc807e8023)) (q (w 0xf0436682e90632 0x16645798a8f0f32 0x4436d40138bfa 0x38c3af800e8023) (w 0x117400581af0252 0x5e000801102c2 0x2c00080e90ba5 0x126c00684dd0a7a)))) (q (q (q (w 0x39403981e71392 0x117409382c1000e 0x5c000810102c2 0x1e405440198022) (w 0x17f42f1867d0dae 0x6e00582c51662 0xe1c2da81c50ca5 0xabc1e084390026)) (q (w 0x1b5c5798a8f0f32 0x6c02784430986 0x49c00c800b05a2 0x40b0845d0202) (w 0x460078011002e 0xc405d80090015 0x4406b80d9001a 0x1b5420c800f0002))) (q (q (w 0x1bc41b7809c8013 0x422f88790146 0x4600585150a06 0x4e07f836908ad) (w 0x2f5c43c40178002 0x407f800b002e 0x217c36e40118022 0x24005850d0a06)) (q (w 0x2c00485150dae 0x403e8886802f 0x145436b800b0a1a 0x1f444540198016) (w 0x5c44586d68037 0x143428a80190dba 0x4004800b0022 0x5e118800a8023)))))) (q (q (q (q (q (w 0x1bc431581b50f71 0x41c008845f0146 0x2428a84430002 0x1d5400b40118016) (w 0x2c5ad80010202 0x1b5a008c0110012 0x1454000801108be 0x2636a800b0012)) (q (w 0x4a008c0ff08ad 0xa009c00108be 0x16dc48884cb01c2 0x162c43081311536) (w 0x18bc4a3803b0c0a 0xbc40ba86eb03c2 0x2c3c0c68a6d037e 0xc4c000810704de))) (q (q (w 0x2c03b856b0012 0xc06b899c8007 0x38c0f3800d015a 0x4ec0af86d3161e) (w 0x4005845f0012 0x2d3c14a87bc8007 0x4083818d0d7a 0x110c00186d30016)) (q (w 0x150400a800a8007 0xc36f86d3002b 0x1b74007800108be 0x42001c6db0026) (w 0x8b2008c36708be 0x14f400683670a3e 0x422f80110036 0x4003845f0ef2)))) (q (q (q (w 0x1e4435e40038006 0x5b406885d10ee6 0x4e00080090006 0x1b7c22f80150db9) (w 0x1b4c00085990026 0x2fc3bc4013801e 0x4c000800708be 0x14436d40038006)) (q (w 0x4004845f0f3a 0x5b407340138006 0x124200bc0090002 0x4c38f80a501a6) (w 0x2422f879d000e 0xe00180170002 0x8b2009c00b0462 0xd9c008800d0036))) (q (q (w 0x422f80130a7a 0x94001c0030a06 0x1b6c06884188023 0x4e00480010022) (w 0x4c36e80150dbd 0x5600886da8027 0x3c000801308ba 0x34435e40138da6)) (q (w 0x1b6c0048a470dbe 0x270a008c0010022 0x195402c898d0862 0xbc430d86290bca) (w 0x1cac03087d1018a 0x110c00081070dae 0x4dc00984e30006 0x2c5a38b4f0022))))) (q (q (w 0x3e369800f0b32 0x11c1d88093014d 0x15c5ec836d04c2 0x3420d884d0452) (w 0x7c09681490112 0x540b6845d0582 0x2415480030016 0x6000800f0202)) (q (w 0x428a80030dad 0x14000c6d90016 0x35425d87a48007 0x122c4f382e10162) (w 0xc28885150002 0x2001c0070016 0x186db0046 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h79 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u26 := (R (R (R Z3964 u15 15) u79 79) u90 90)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have u62 := (R (R (R Z3979 u15 15) u79 79) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506273 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),Z2023,Z3430⟩,⟨Z184,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u42 Z2330 42),Z3813⟩,⟨Z548,Z1580,(R (R Z2646 u113 113) u123 123),Z4070⟩,⟨(R (R Z930 u81 81) u90 90),Z1831,Z2907,(R (R Z930 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),Z2050,Z3505⟩,⟨(R Z377 u136 136),(R (R Z1390 u89 89) u123 123),Z2383,Z3911⟩,⟨Z602,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2680,Z4150⟩,⟨Z971,Z1870,(R u57 Z3118 57),Z971⟩⟩,⟨⟨(R u65 Z116 65),Z1193,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3633⟩,⟨(R u26 Z465 26),(R u85 Z1481 85),(R Z2432 u79 79),Z3945⟩,⟨Z723,(R u114 Z1750 114),Z2811,Z723⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),(R (R Z3258 u123 123) u125 125),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z158,Z1222,Z2267,Z3694⟩,⟨(R (R Z511 u90 90) u106 106),(R (R Z1548 u90 90) u126 126),(R u114 (R Z2590 u113 113) 114),(R (R Z3980 u15 15) u79 79)⟩,⟨Z816,(R Z1791 u33 33),Z2851,Z816⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),Z3322,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1110 85),Z2029,Z3470⟩,⟨Z190,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u42 Z2340 42),Z3821⟩,⟨Z566,Z1588,Z2654,Z4104⟩,⟨Z943,(R (R Z1843 u44 44) u164 164),Z2911,Z943⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2055,Z3521⟩,⟨Z404,Z1426,Z2390,(R (R Z3919 u15 15) u79 79)⟩,⟨Z614,Z1649,(R u114 Z2689 114),Z614⟩,⟨(R Z983 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3644⟩,⟨(R u42 Z472 42),(R u26 Z1506 26),Z2450,Z3952⟩,⟨Z791,Z1765,Z2815,Z791⟩,⟨Z1023,(R u101 Z1936 101),(R (R Z3263 u123 123) u125 125),Z1023⟩⟩,⟨⟨Z163,Z1227,Z2276,Z3757⟩,⟨Z520,Z1557,Z2606,Z4025⟩,⟨Z820,Z1800,(R Z2858 u117 117),Z820⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),Z3327,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1129,Z2035,Z3488⟩,⟨Z288,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3866⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1605 u79 79),(R u60 Z2665 60),Z4113⟩,⟨Z954,Z1853,(R u57 Z2926 57),Z954⟩⟩,⟨⟨Z88,(R u85 Z1170 85),(R u57 (R u42 Z2070 42) 57),Z3545⟩,⟨(R u1 Z420 1),(R (R Z1444 u90 90) u124 124),(R Z2406 u15 15),Z3928⟩,⟨(R (R Z639 u5 5) u15 15),Z1656,(R u62 Z2767 62),(R (R Z639 u5 5) u15 15)⟩,⟨Z990,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z990⟩⟩,⟨⟨Z147,Z1203,(R (R Z2217 u105 105) u123 123),Z3651⟩,⟨(R u42 Z477 42),(R u62 (R u26 Z1513 26) 62),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3963 u15 15) u79 79)⟩,⟨Z796,Z1773,(R Z2829 u53 53),Z796⟩,⟨Z1037,Z1957,Z3310,Z1037⟩⟩,⟨⟨Z175,(R u57 (R u26 Z1242 26) 57),(R u37 Z2287 37),Z3773⟩,⟨Z532,Z1566,(R (R Z2616 u59 59) u179 179),Z4053⟩,⟨(R Z824 u79 79),(R Z1813 u97 97),(R (R Z2880 u64 64) u184 184),(R Z824 u79 79)⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),Z3357,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1140 21),Z2045,Z3496⟩,⟨(R (R Z352 u69 69) u79 79),Z1372,Z2359,Z3902⟩,⟨Z597,Z1614,(R u114 Z2674 114),Z4132⟩,⟨(R Z962 u17 17),Z1866,(R u62 (R u57 Z3106 57) 62),(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z102 1),Z1188,(R u42 Z2135 42),Z3611⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1458 21),Z2414,Z3936⟩,⟨(R (R Z670 u69 69) u79 79),(R u42 Z1723 42),(R u114 Z2792 114),(R (R Z670 u69 69) u79 79)⟩,⟨Z1001,(R u37 Z1908 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1001⟩⟩,⟨⟨Z151,Z1216,(R (R Z2222 u105 105) u123 123),Z3668⟩,⟨Z496,(R u62 (R u26 Z1518 26) 62),Z2485,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z800 u15 15),Z1784,Z2839,(R Z800 u15 15)⟩,⟨Z1041,(R u37 Z1961 37),Z3318,Z1041⟩⟩,⟨⟨Z180,(R u26 Z1293 26),(R u101 Z2304 101),Z3795⟩,⟨Z541,(R Z1576 u15 15),(R (R Z2641 u113 113) u123 123),Z4061⟩,⟨(R (R Z906 u17 17) u50 50),Z1819,(R (R Z2885 u64 64) u184 184),(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1084 21),Z2017,Z3424,(R u21 Z1084 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1107 85),Z2024,Z3445⟩,⟨Z185,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3816⟩,⟨Z554,Z1583,Z2647,Z4072⟩,⟨Z936,(R (R Z1839 u44 44) u164 164),Z2908,Z936⟩⟩,⟨⟨(R u65 Z65 65),(R Z1154 u151 151),Z2051,Z3506⟩,⟨Z400,(R (R Z1391 u89 89) u123 123),Z2385,Z3914⟩,⟨Z603,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2683,Z4153⟩,⟨Z972,(R u37 Z1873 37),(R u62 Z3166 62),Z972⟩⟩,⟨⟨(R u65 Z117 65),Z1194,Z2170,Z3635⟩,⟨(R u42 Z466 42),Z1500,Z2435,Z3946⟩,⟨Z777,Z1751,Z2812,Z777⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z159,Z1223,(R (R Z2270 u106 106) u124 124),Z3752⟩,⟨Z512,(R (R Z1551 u90 90) u126 126),Z2594,Z4018⟩,⟨Z817,Z1796,(R Z2853 u117 117),Z817⟩,⟨(R u85 Z1060 85),(R u37 Z1973 37),Z3323,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1111 85),Z2030,Z3471⟩,⟨(R Z272 u5 5),Z1341,(R u62 (R u42 Z2341 42) 62),Z3823⟩,⟨Z567,Z1592,(R u60 Z2655 60),Z4105⟩,⟨Z944,(R (R Z1844 u44 44) u164 164),(R u57 Z2923 57),Z944⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),Z2057,Z3522⟩,⟨Z405,Z1428,Z2394,Z3922⟩,⟨Z615,Z1653,Z2692,Z615⟩,⟨(R Z985 u81 81),(R u101 Z1889 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1200,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3645⟩,⟨(R u26 Z473 26),(R u62 (R u26 Z1507 26) 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3954⟩,⟨Z792,Z1770,Z2816,Z792⟩,⟨Z1026,(R u101 Z1938 101),Z3298,Z1026⟩⟩,⟨⟨Z164,Z1228,(R u37 Z2278 37),Z3765⟩,⟨Z521,Z1558,Z2610,Z4027⟩,⟨Z821,Z1801,Z2859,Z821⟩,⟨Z1076,(R u101 Z1987 101),Z3328,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1130 21),Z2042,Z3489⟩,⟨Z289,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 (R u42 Z2346 42) 62),Z3868⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1606,Z2666,Z4124⟩,⟨Z956,Z1854,(R u57 Z2927 57),Z956⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),(R u57 (R u42 Z2074 42) 57),Z3608⟩,⟨(R u1 Z421 1),(R (R Z1446 u90 90) u124 124),Z2409,Z3930⟩,⟨(R (R Z640 u5 5) u15 15),Z1657,(R u62 Z2768 62),(R (R Z640 u5 5) u15 15)⟩,⟨Z992,Z1905,Z3211,Z992⟩⟩,⟨⟨Z148,Z1204,(R Z2218 u105 105),Z3661⟩,⟨(R u42 (R u26 Z478 26) 42),(R u62 Z1515 62),Z2482,(R (R Z3965 u15 15) u79 79)⟩,⟨Z797,Z1774,(R Z2830 u53 53),Z797⟩,⟨Z1038,Z1958,(R (R Z3312 u124 124) u126 126),Z1038⟩⟩,⟨⟨Z176,(R u57 (R u26 Z1245 26) 57),(R u37 Z2290 37),Z3774⟩,⟨(R Z533 u15 15),Z1571,(R (R Z2618 u59 59) u179 179),Z4055⟩,⟨Z883,(R Z1814 u97 97),(R (R Z2881 u64 64) u184 184),Z883⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),Z3372,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1141 21),Z2046,Z3498⟩,⟨Z353,Z1373,Z2370,Z3903⟩,⟨Z598,Z1620,(R u114 Z2676 114),Z4134⟩,⟨Z967,Z1867,(R u62 (R u57 Z3111 57) 62),Z967⟩⟩,⟨⟨(R u1 Z103 1),Z1189,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3612⟩,⟨Z459,(R u21 Z1462 21),Z2416,Z3939⟩,⟨Z671,(R u42 Z1727 42),Z2795,Z671⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1910 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z154,Z1217,Z2254,Z3670⟩,⟨(R (R Z508 u90 90) u106 106),(R u62 (R u26 Z1519 26) 62),Z2486,(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z801 u15 15),Z1785,Z2840,(R Z801 u15 15)⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),Z3319,(R u21 Z1044 21)⟩⟩,⟨⟨Z181,(R u26 Z1294 26),(R u101 Z2317 101),Z3800⟩,⟨Z542,(R Z1577 u15 15),(R (R Z2642 u113 113) u123 123),Z4064⟩,⟨Z921,Z1821,Z2887,Z921⟩,⟨(R u21 Z1085 21),Z2019,Z3425,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1108 85),Z2025,Z3446⟩,⟨Z186,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u62 (R u42 Z2335 42) 62),Z3817⟩,⟨Z558,Z1584,(R u60 Z2652 60),Z4075⟩,⟨Z941,(R (R Z1840 u44 44) u164 164),Z2909,Z941⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1156 85),Z2052,Z3517⟩,⟨Z401,(R (R Z1393 u89 89) u123 123),Z2387,Z3917⟩,⟨Z612,Z1637,(R u114 Z2685 114),Z4164⟩,⟨Z980,(R u37 Z1875 37),(R u62 Z3168 62),Z980⟩⟩,⟨⟨(R u65 Z118 65),Z1195,Z2188,Z3639⟩,⟨(R u42 (R u26 Z469 26) 42),(R u26 Z1501 26),Z2437,Z3949⟩,⟨Z788,(R u114 Z1754 114),Z2813,Z788⟩,⟨Z1016,(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),Z1016⟩⟩,⟨⟨Z160,Z1225,(R (R Z2273 u106 106) u124 124),Z3755⟩,⟨Z515,Z1553,Z2600,Z4019⟩,⟨Z818,Z1797,(R Z2855 u117 117),Z818⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),Z3325,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1112 85),Z2031,Z3473⟩,⟨Z284,Z1353,(R u42 Z2342 42),Z3825⟩,⟨Z570,Z1597,(R u60 Z2656 60),Z4107⟩,⟨Z945,Z1848,(R u57 Z2924 57),Z945⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),Z2060,Z3524⟩,⟨Z406,Z1437,Z2399,Z3924⟩,⟨Z616,Z1654,(R Z2698 u124 124),Z616⟩,⟨(R Z988 u81 81),(R u101 Z1891 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1201,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3647⟩,⟨(R u42 Z474 42),(R u26 Z1511 26),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3957⟩,⟨Z794,Z1771,Z2823,Z794⟩,⟨Z1027,(R u101 Z1939 101),Z3299,Z1027⟩⟩,⟨⟨Z165,Z1231,(R u37 Z2281 37),Z3767⟩,⟨Z522,Z1560,Z2613,Z4033⟩,⟨Z822,Z1808,Z2860,Z822⟩,⟨(R u21 Z1077 21),(R u101 Z1988 101),Z3351,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1131 21),Z2043,Z3491⟩,⟨Z291,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 (R u42 Z2348 42) 62),Z3896⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1608,(R u60 Z2667 60),Z4126⟩,⟨(R Z957 u17 17),Z1859,(R u57 Z2928 57),(R Z957 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),Z1182,(R u57 Z2076 57),Z3609⟩,⟨(R Z429 u137 137),(R u21 Z1449 21),Z2411,Z3931⟩,⟨Z651,Z1658,(R (R Z2776 u50 50) u53 53),Z651⟩,⟨Z993,(R u37 Z1906 37),Z3227,Z993⟩⟩,⟨⟨Z149,Z1206,(R (R Z2219 u105 105) u123 123),Z3663⟩,⟨(R u42 (R u26 Z479 26) 42),(R u62 Z1516 62),Z2483,(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z798 u15 15),Z1775,Z2837,(R Z798 u15 15)⟩,⟨Z1039,(R u37 Z1959 37),(R (R Z3316 u124 124) u126 126),Z1039⟩⟩,⟨⟨Z177,(R u57 Z1248 57),(R u37 Z2291 37),Z3793⟩,⟨(R Z534 u15 15),(R Z1574 u15 15),(R (R Z2619 u59 59) u179 179),Z4056⟩,⟨(R u26 Z894 26),(R Z1817 u97 97),(R (R Z2883 u64 64) u184 184),(R u26 Z894 26)⟩,⟨(R u21 Z1082 21),Z2011,Z3375,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1142 21),Z2048,Z3500⟩,⟨Z370,(R Z1388 u89 89),(R (R Z2380 u106 106) u126 126),Z3906⟩,⟨Z599,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2677 114),Z4137⟩,⟨Z969,Z1868,(R u62 (R u57 Z3112 57) 62),Z969⟩⟩,⟨⟨(R u1 Z104 1),Z1191,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3613⟩,⟨(R u26 Z462 26),(R Z1470 u157 157),Z2420,(R (R Z3940 u15 15) u79 79)⟩,⟨Z681,(R u42 Z1730 42),(R (R Z2803 u117 117) u126 126),Z681⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1911 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z155,Z1219,Z2256,Z3689⟩,⟨(R (R Z509 u90 90) u106 106),Z1529,Z2487,(R (R Z3974 u15 15) u79 79)⟩,⟨Z814,(R Z1787 u33 33),Z2841,Z814⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),Z3320,(R u21 Z1046 21)⟩⟩,⟨⟨Z182,(R u26 Z1296 26),(R (R Z2325 u105 105) u125 125),Z3810⟩,⟨Z546,(R Z1578 u15 15),(R Z2643 u113 113),Z4067⟩,⟨(R u114 Z922 114),Z1822,Z2891,(R u114 Z922 114)⟩,⟨(R u85 Z1103 85),Z2020,Z3427,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2028,Z3469⟩,⟨Z187,(R (R (R u26 Z1313 26) u58 58) u154 154),(R u62 Z2339 62),Z3820⟩,⟨Z565,Z1586,Z2653,Z4078⟩,⟨Z942,(R (R Z1842 u44 44) u164 164),Z2910,Z942⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2054,Z3519⟩,⟨Z403,Z1425,Z2388,Z3918⟩,⟨Z613,Z1638,(R u114 Z2686 114),Z613⟩,⟨Z982,(R u37 Z1879 37),(R u62 Z3178 62),Z982⟩⟩,⟨⟨(R u65 Z126 65),Z1197,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3641⟩,⟨(R u26 Z471 26),(R u62 Z1504 62),Z2444,Z3951⟩,⟨Z789,(R (R Z1760 u97 97) u106 106),Z2814,Z789⟩,⟨Z1020,(R u101 Z1934 101),(R Z3261 u125 125),Z1020⟩⟩,⟨⟨Z161,Z1226,(R (R Z2275 u106 106) u124 124),Z3756⟩,⟨Z516,Z1554,Z2604,Z4022⟩,⟨Z819,Z1799,(R Z2856 u117 117),Z819⟩,⟨(R u85 Z1066 85),(R Z1983 u167 167),Z3326,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨Z35,Z1128,Z2034,Z3475⟩,⟨Z285,Z1358,(R u62 Z2343 62),Z3854⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1600 u79 79),(R u60 Z2664 60),Z4110⟩,⟨Z946,Z1849,(R u57 Z2925 57),Z946⟩⟩,⟨⟨Z87,(R u85 Z1169 85),(R u57 (R u42 Z2067 42) 57),Z3525⟩,⟨(R u1 Z408 1),(R (R Z1442 u90 90) u124 124),(R Z2404 u15 15),Z3925⟩,⟨Z617,Z1655,Z2753,Z617⟩,⟨Z989,(R u101 Z1895 101),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z989⟩⟩,⟨⟨Z141,Z1202,Z2214,Z3649⟩,⟨(R u42 (R u26 Z475 26) 42),(R u26 Z1512 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3960⟩,⟨Z795,Z1772,Z2824,Z795⟩,⟨Z1029,(R u101 Z1941 101),Z3300,Z1029⟩⟩,⟨⟨Z174,(R u57 (R u26 Z1239 26) 57),(R u37 Z2284 37),Z3769⟩,⟨Z528,Z1562,(R (R Z2615 u59 59) u179 179),Z4050⟩,⟨Z823,Z1811,Z2863,Z823⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),Z3352,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1133 21),Z2044,Z3495⟩,⟨(R Z296 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2349 62),(R (R Z3897 u15 15) u79 79)⟩,⟨Z595,Z1609,(R Z2670 u50 50),Z4129⟩,⟨(R Z959 u17 17),Z1865,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z92 1),Z1187,(R u57 Z2080 57),Z3610⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),Z2413,Z3933⟩,⟨Z654,Z1712,(R u114 Z2791 114),Z654⟩,⟨Z996,(R u37 Z1907 37),Z3231,Z996⟩⟩,⟨⟨Z150,Z1213,(R (R Z2220 u105 105) u123 123),Z3665⟩,⟨Z486,(R u26 Z1517 26),Z2484,(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z799 u15 15),Z1782,Z2838,(R Z799 u15 15)⟩,⟨Z1040,(R u37 Z1960 37),Z3317,Z1040⟩⟩,⟨⟨Z178,(R u57 Z1251 57),(R Z2299 u173 173),Z3794⟩,⟨(R Z538 u15 15),Z1575,(R (R Z2620 u59 59) u179 179),Z4058⟩,⟨(R u26 Z897 26),Z1818,(R (R Z2884 u64 64) u184 184),(R u26 Z897 26)⟩,⟨(R u21 Z1083 21),Z2016,Z3422,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1143 21),Z2049,Z3501⟩,⟨(R Z376 u136 136),(R (R Z1389 u89 89) u123 123),Z2382,Z3909⟩,⟨Z601,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2679,Z4140⟩,⟨Z970,Z1869,(R u57 Z3117 57),Z970⟩⟩,⟨⟨(R u65 Z115 65),Z1192,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3632⟩,⟨(R u42 Z463 42),(R u85 Z1475 85),Z2425,Z3943⟩,⟨Z719,(R (R Z1735 u33 33) u50 50),Z2806,Z719⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1912 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z156,Z1221,Z2258,Z3690⟩,⟨(R (R Z510 u90 90) u106 106),Z1540,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z3977 u15 15) u79 79)⟩,⟨Z815,(R Z1788 u33 33),Z2849,Z815⟩,⟨(R u21 Z1050 21),(R u37 Z1971 37),Z3321,(R u21 Z1050 21)⟩⟩,⟨⟨Z183,(R u26 Z1305 26),Z2329,Z3811⟩,⟨Z547,(R Z1579 u15 15),(R (R Z2644 u113 113) u123 123),Z4069⟩,⟨(R u114 Z925 114),Z1825,Z2906,(R u114 Z925 114)⟩,⟨(R u85 Z1104 85),Z2022,Z3428,(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
