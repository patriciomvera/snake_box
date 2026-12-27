import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2635110 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16845856923) (lf 66527500755045) (lf 123155772080156)) (node (lf 14161191059) (lf 1630279) (lf 13577312605488510795824) (lf 13087719478)) (node (lf 53330676293661) (lf 16040714383) (lf 9408965512754617893054) (lf 139653278580836)) (node (lf 12819243183) (lf 1826911) (lf 3424585) (lf 12819243183))) (node (node (lf 13221568645) (lf 103915996946589) (lf 128108608430249) (lf 12080021539)) (node (lf 99516339626131) (lf 127007486173319) (lf 1859763) (lf 123158187999296)) (node (lf 125905692598437) (lf 123709085556937) (lf 3252619) (lf 125905692598437)) (node (lf 132503030849705) (lf 140202699612375) (lf 3408225) (lf 132503030849705))) (node (node (lf 13355901063) (lf 140200686117047) (lf 1941613) (lf 12080971828)) (node (lf 118208171532423) (lf 7969930299079227113608) (lf 16577781975) (lf 16643981379)) (node (lf 127005875298439) (lf 188022327394326) (lf 3490073) (lf 127005875298439)) (node (lf 1387141674136010772) (lf 15101206689) (lf 3424633) (lf 1387141674136010772))) (node (node (lf 112710479126669) (lf 581699) (lf 132507191861423) (lf 100067638165556)) (node (lf 86441664369572614550765582) (lf 1679557) (lf 2105581) (lf 16107044948)) (node (lf 7315365933) (lf 123159866687688) (lf 3408183) (lf 7315365933)) (node (lf 9076653868811560468630) (lf 1612349146718330950) (lf 98965710602256) (lf 9076653868811560468630)))) (node (node (node (lf 1597573) (lf 35738222026781) (lf 66527500755017) (lf 11275583518)) (node (lf 7748434236364146507923) (lf 56630687883271) (lf 9445818464107210014896) (lf 123157516910646)) (node (lf 53330676293649) (lf 53331750395977) (lf 17249067201) (lf 16643981419)) (node (lf 11745419407) (lf 69825498701911) (lf 3244363) (lf 11745419407))) (node (node (lf 13221666949) (lf 7084401006900703232156) (lf 136904835899593) (lf 548899)) (node (lf 1237015) (lf 1646665) (lf 991317) (lf 131954281152576)) (node (lf 125906229436549) (lf 132506252353737) (lf 3350935) (lf 125906229436549)) (node (lf 132503030833321) (lf 122609976598687) (lf 3514795) (lf 132503030833321))) (node (node (lf 1140924421) (lf 140200551866527) (lf 16175177933) (lf 1597608)) (node (lf 153933775552532) (lf 8560262142083443753096) (lf 25233924200) (lf 126457259802696)) (node (lf 11879653543) (lf 122610110881991) (lf 3227943) (lf 11879653543)) (node (lf 846776247694688404) (lf 8634112179769926238370) (lf 3539321) (lf 846776247694688404))) (node (node (lf 96217938927759) (lf 1859779) (lf 140203773255855) (lf 109963242962996)) (node (lf 7010483411371519295630) (lf 1679501) (lf 140754267504828) (lf 125358687682646)) (node (lf 15906250925) (lf 1827035) (lf 3244349) (lf 15906250925)) (node (lf 16711606441) (lf 131407277777095) (lf 109960827043856) (lf 16711606441)))) (node (node (node (lf 1335443) (lf 11658617006051033448476) (lf 132506789404901) (lf 13087522846)) (node (lf 5704425491) (lf 118211393167559) (lf 2056439) (lf 15772074038)) (node (lf 864779649745649808) (lf 62127843385361) (lf 17249018081) (lf 136355548954736)) (node (lf 1450033) (lf 69825364418591) (lf 3391829) (lf 1450033))) (node (node (lf 4764852231) (lf 35738356211743) (lf 136905372803241) (lf 14362632278)) (node (lf 5838725143) (lf 57729259970569) (lf 696373) (lf 688195)) (node (lf 56628540203047) (lf 14698569875) (lf 3547567) (lf 56628540203047)) (node (lf 12282405043) (lf 8265145767599913156766) (lf 3285391) (lf 12282405043))) (node (node (lf 110512261111943) (lf 7084410014100092207262) (lf 1957999) (lf 15033761888)) (node (lf 87421711769747) (lf 1695939) (lf 2056411) (lf 136352864600136)) (node (lf 10994736881380318609442) (lf 9076798002144061571222) (lf 3244331) (lf 10994736881380318609442)) (node (lf 170428463505430) (lf 1062977070778040484) (lf 3383707) (lf 170428463505430))) (node (node (lf 26939175854089) (lf 55531042054213) (lf 9372026984762365821102) (lf 125356405981236)) (node (lf 8191210140077751713934) (lf 6375989319) (lf 210015244501054) (lf 139652339056726)) (node (lf 15906349229) (lf 14967070875) (lf 3408193) (lf 15906349229)) (node (lf 16711688361) (lf 9076870068535266394310) (lf 86871887822876) (lf 16711688361)))) (node (node (node (lf 1409359877) (lf 12685107357) (lf 136905372803303) (lf 136350046027806)) (node (lf 3556941829) (lf 118210990497927) (lf 2056419) (lf 13087801408)) (node (lf 1368227) (lf 114912858284177) (lf 141303956250849) (lf 1368227)) (node (lf 62126769446957) (lf 123710025162911) (lf 3490135) (lf 62126769446957))) (node (node (lf 10134560903) (lf 69823216672815) (lf 1941739) (lf 16107462768)) (node (lf 47832447049751) (lf 119310502125765) (lf 16712130743) (lf 15302418532)) (node (lf 127005338443943) (lf 1761367) (lf 3375385) (lf 127005338443943)) (node (lf 12550824083) (lf 193520556703776) (lf 3506545) (lf 12550824083))) (node (node (lf 900812293645844612) (lf 1441187619047702560) (lf 132507192058063) (lf 1925288)) (node (lf 1286173) (lf 14027432133) (lf 16846119099) (lf 15301640276)) (node (lf 1925295) (lf 123709622509769) (lf 3244337) (lf 1925295)) (node (lf 12282388631) (lf 1892455) (lf 3539327) (lf 12282388631))) (node (node (lf 7674638256168252850316) (lf 125907571875973) (lf 62129856716849) (lf 131953475846196)) (node (lf 6509830175) (lf 16040730831) (lf 9445881521099734106302) (lf 139653010145376)) (node (lf 4228259887) (lf 1843405) (lf 3547567) (lf 4228259887)) (node (lf 12819341499) (lf 9076870068535266164902) (lf 105563585773596) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 9224227824150620029082) (lf 57731273498697) (lf 136349911810076)) (node (lf 14161207443) (lf 56630687899719) (lf 13577312605488242360368) (lf 109963377180726)) (node (lf 4362346513) (lf 8781650092566125265038) (lf 17249067257) (lf 131956831289446)) (node (lf 11879702671) (lf 53332690034775) (lf 3457353) (lf 11879702671))) (node (node (lf 10000375941) (lf 12685058221) (lf 136905372803301) (lf 12080930868)) (node (lf 99516339626117) (lf 127008023044231) (lf 1728691) (lf 125357211287616)) (node (lf 125906229469349) (lf 132505178579145) (lf 3260675) (lf 125906229469349)) (node (lf 132504104607919) (lf 122610245099679) (lf 3440993) (lf 132504104607919))) (node (node (lf 13356032135) (lf 140200686117039) (lf 16175177957) (lf 12215189558)) (node (lf 118209782210711) (lf 8560226109437932765320) (lf 16577781943) (lf 16644595832)) (node (lf 6715398561535624495238) (lf 1540282755446259734) (lf 3522841) (lf 6715398561535624495238)) (node (lf 12148170917) (lf 17248821409) (lf 3449251) (lf 12148170917))) (node (node (lf 95118293049477) (lf 1614019) (lf 140203773452495) (lf 105565196386356)) (node (lf 105014166282391) (lf 15906480325) (lf 17248919741) (lf 16643981396)) (node (lf 11879686309) (lf 136354476007638) (lf 3424567) (lf 11879686309)) (node (lf 12282405033) (lf 1612349146718330918) (lf 100065222246416) (lf 12282405033)))) (node (node (node (lf 1204359) (lf 35738221977645) (lf 66528037642341) (lf 98966650126366)) (node (lf 1220629) (lf 98530627489893313900199942) (lf 9445818464107209818288) (lf 125356540198966)) (node (lf 88521357631633) (lf 62128917192781) (lf 141304358969585) (lf 16644923512)) (node (lf 16040452263) (lf 53332690001951) (lf 3293515) (lf 16040452263))) (node (node (lf 13221798021) (lf 1564735) (lf 136904835899561) (lf 13423108168)) (node (lf 3691175955) (lf 44535120453701) (lf 991285) (lf 136352327729216)) (node (lf 6641602578041397330052) (lf 8855446076609906966728) (lf 3416479) (lf 6641602578041397330052)) (node (lf 132504104607917) (lf 140202699579551) (lf 3539297) (lf 132504104607917))) (node (node (lf 4899020805) (lf 140200551833775) (lf 16175177901) (lf 13423149128)) (node (lf 153933104447496) (lf 12175328519692063703106) (lf 17249018073) (lf 13422649416)) (node (lf 11342766217) (lf 119311441649815) (lf 3309863) (lf 11342766217)) (node (lf 1499191) (lf 1876069) (lf 3187075) (lf 1499191))) (node (node (lf 113810124972175) (lf 1613893) (lf 9372026984762366017742) (lf 12080283700)) (node (lf 8191075032088930599054) (lf 15906480269) (lf 2089087) (lf 126458199326806)) (node (lf 12684992677) (lf 1794259) (lf 3277117) (lf 12684992677)) (node (lf 12953493673) (lf 128108608413863) (lf 9664364560) (lf 12953493673)))) (node (node (node (lf 1597587) (lf 12953559227) (lf 136904835916005) (lf 10603888670)) (node (lf 1946329093) (lf 127007486189767) (lf 2023651) (lf 131953610063926)) (node (lf 1008911880453079196) (lf 62128917192721) (lf 17249018049) (lf 139654083887216)) (node (lf 35737416622097) (lf 123710025195735) (lf 3539285) (lf 35737416622097))) (node (node (lf 2617434119) (lf 69823350956087) (lf 132506789159081) (lf 15033720928)) (node (lf 3691175943) (lf 12101532530700077023300) (lf 17114800375) (lf 1597524)) (node (lf 56628540137479) (lf 981902380672499858) (lf 3383707) (lf 56628540137479)) (node (lf 12550840499) (lf 1843297) (lf 3375473) (lf 12550840499))) (node (node (lf 110510650499205) (lf 9371810785588751548590) (lf 69826572574823) (lf 15302197348)) (node (lf 102815008792731) (lf 1794255) (lf 2056379) (lf 139651399532616)) (node (lf 1433773) (lf 9076770979996205891734) (lf 3260715) (lf 1433773)) (node (lf 170427993604118) (lf 1044961022799544484) (lf 3408255) (lf 170427993604118))) (node (node (lf 6493974569610265067656) (lf 46734143692805) (lf 9372022478413690945710) (lf 126455917625396)) (node (lf 1318945) (lf 7449862223) (lf 1720444884026638398) (lf 125359358771296)) (node (lf 15906218125) (lf 14698569883) (lf 3440961) (lf 15906218125)) (node (lf 105565331554472) (lf 9076870068535266394278) (lf 11275567132) (lf 105565331554472)))) (node (node (node (lf 4630585349) (lf 12953559221) (lf 132506789404841) (lf 139648580960286)) (node (lf 5704425477) (lf 127007083520135) (lf 2056403) (lf 109964048269376)) (node (lf 1466531) (lf 132506252353743) (lf 3162371) (lf 1466531)) (node (lf 62126769446929) (lf 140202833862863) (lf 3539287) (lf 62126769446929))) (node (node (lf 11208302727) (lf 69823216672799) (lf 1958123) (lf 16643981347)) (node (lf 47832446984199) (lf 119310502125705) (lf 17114783975) (lf 15436636262)) (node (lf 127005875314855) (lf 52232641372183) (lf 3408153) (lf 127005875314855)) (node (lf 6863008549520194945170) (lf 15101321433) (lf 3539313) (lf 6863008549520194945170))) (node (node (lf 86321394720901) (lf 1441187619047604256) (lf 132507192058031) (lf 16107503728)) (node (lf 10477894764999764770828) (lf 1712333) (lf 17249034477) (lf 15435874388)) (node (lf 1053944579064430754) (lf 136904298930391) (lf 3391797) (lf 1053944579064430754)) (node (lf 12819292327) (lf 61029942616103) (lf 85771570872336) (lf 12819292327))) (node (node (lf 7674638256168252850312) (lf 125907840311429) (lf 62129454063665) (lf 136351522422836)) (node (lf 53330676293663) (lf 14966972615) (lf 9445881521099733975230) (lf 15301697636)) (node (lf 3288719375) (lf 1843357) (lf 3227975) (lf 3288719375)) (node (lf 12819325107) (lf 9076870067985174806694) (lf 109961632350236) (lf 12819325107))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 66528037642343) (lf 139648446742556)) (node (lf 12013756563) (lf 56629748359175) (lf 13577312604388730732592) (lf 12214501430)) (node (lf 6509830161) (lf 1712209) (lf 17249067249) (lf 136354877866086)) (node (lf 16040468655) (lf 69825498701915) (lf 3490121) (lf 16040468655))) (node (node (lf 11074117765) (lf 12685058205) (lf 132506789388489) (lf 12215148598)) (node (lf 85771907383428) (lf 7896134315035445444742) (lf 1126035161941164210) (lf 12885778496)) (node (lf 125905424130181) (lf 114912724066449) (lf 3293443) (lf 125905424130181)) (node (lf 132503030849681) (lf 140202699612319) (lf 3473761) (lf 132503030849681))) (node (node (lf 1122313) (lf 140200686117023) (lf 132507057823949) (lf 12886278208)) (node (lf 819742003734659206) (lf 8560262138234951729288) (lf 16577650871) (lf 17047249022)) (node (lf 8486322024707295297670) (lf 122610110882003) (lf 3522845) (lf 8486322024707295297670)) (node (lf 12685058213) (lf 9445746397715736690848) (lf 3473785) (lf 12685058213))) (node (node (lf 918828892453707908) (lf 1630403) (lf 140203773452463) (lf 12080144436)) (node (lf 105014032031895) (lf 13758931085) (lf 2105533) (lf 17046683732)) (node (lf 12685025453) (lf 136354476007624) (lf 3506487) (lf 12685025453)) (node (lf 16711606453) (lf 1612345848116068390) (lf 105562780467216) (lf 16711606453)))) (node (node (node (lf 1335431) (lf 35738221977629) (lf 62129454227529) (lf 100066161770526)) (node (lf 1946329107) (lf 98531217785703672605851654) (lf 9445818464106941382832) (lf 126456051843126)) (node (lf 106113677910161) (lf 62128917192777) (lf 141304358969569) (lf 17046683755)) (node (lf 16040583343) (lf 69825498701903) (lf 3342667) (lf 16040583343))) (node (node (lf 7231862348606289805445) (lf 35738356244535) (lf 128108474212521) (lf 688163)) (node (lf 5838659603) (lf 40136939708425) (lf 827477) (lf 139650862661696)) (node (lf 8412526040113757855906) (lf 14698602707) (lf 3449251) (lf 8412526040113757855906)) (node (lf 132503030800529) (lf 140202699514015) (lf 3359079) (lf 132503030800529))) (node (node (lf 4899086345) (lf 140200551833759) (lf 15906676941) (lf 1376340)) (node (lf 153933775552520) (lf 1695949) (lf 1153058410315186392) (lf 15772221512)) (node (lf 11879653541) (lf 9076798002144061571270) (lf 3326247) (lf 11879653541)) (node (lf 1396149973036613654) (lf 130307766132933) (lf 3416479) (lf 1396149973036613654))) (node (node (lf 96217938911367) (lf 46734412161093) (lf 9372026984762366017710) (lf 117659824472116)) (node (lf 8191210140627843104910) (lf 5436465223) (lf 210015244632158) (lf 15772336214)) (node (lf 11611185293) (lf 2056411) (lf 3350935) (lf 11611185293)) (node (lf 16711688373) (lf 127008828350631) (lf 131951059927056) (lf 16711688373)))) (node (node (node (lf 873787397950718084) (lf 103916399665309) (lf 128108608659657) (lf 123155906297886)) (node (lf 3557007381) (lf 113812943986823) (lf 2023635) (lf 136351656640566)) (node (lf 319523) (lf 123709085573321) (lf 17248952545) (lf 139654620758136)) (node (lf 62126769446959) (lf 123710025162959) (lf 3359063) (lf 62126769446959))) (node (node (lf 4764917767) (lf 69823350956063) (lf 136904835670185) (lf 15302156388)) (node (lf 5838921751) (lf 12101424440460528091144) (lf 16712130791) (lf 14362894422)) (node (lf 10847144907794593103878) (lf 5704818709) (lf 3178761) (lf 10847144907794593103878)) (node (lf 12148170899) (lf 193520556818464) (lf 3457393) (lf 12148170899))) (node (node (lf 110512261111941) (lf 1581121) (lf 69826572574799) (lf 15436415078)) (node (lf 120409073901723) (lf 1794243) (lf 17114816731) (lf 14362001492)) (node (lf 1532077) (lf 9076798002144061472918) (lf 3309867) (lf 1532077)) (node (lf 1396149973036613654) (lf 1062975421309026468) (lf 3441023) (lf 1396149973036613654))) (node (node (lf 7674566190327676371080) (lf 125907840344261) (lf 1974385) (lf 12080472116)) (node (lf 35736342749213) (lf 14027448519) (lf 140204578824383) (lf 15772418144)) (node (lf 8707709976289488437388) (lf 1843419) (lf 3506497) (lf 8707709976289488437388)) (node (lf 1531963) (lf 8781695141208057757862) (lf 98966515908636) (lf 1531963)))) (node (node (node (lf 9463472261) (lf 12953559213) (lf 136904835915977) (lf 1376291)) (node (lf 5704687637) (lf 127008023109831) (lf 2056371) (lf 12885590080)) (node (lf 1859747) (lf 123709085573265) (lf 3187075) (lf 1859747)) (node (lf 11216124826914795126800) (lf 123710025097375) (lf 3318163) (lf 11216124826914795126800))) (node (node (lf 13355786375) (lf 140200686117051) (lf 1925347) (lf 16644333688)) (node (lf 118208171532435) (lf 119311039013061) (lf 17114783959) (lf 876611)) (node (lf 127004935774343) (lf 188022797295686) (lf 3424537) (lf 127004935774343)) (node (lf 1482805) (lf 17248821471) (lf 3252619) (lf 1482805))) (node (node (lf 112709673787525) (lf 1441187618913386528) (lf 140203907735759) (lf 16644374648)) (node (lf 10537312397) (lf 15906513101) (lf 2056429) (lf 876628)) (node (lf 3288703013) (lf 136903762043081) (lf 3522869) (lf 3288703013)) (node (lf 12819292311) (lf 57731273252903) (lf 10939924496) (lf 12819292311))) (node (node (lf 7674638256168252833928) (lf 918844288368394372) (lf 13577312605488510992464) (lf 139650057355316)) (node (lf 4362346525) (lf 16040714439) (lf 9445881521099197104318) (lf 15772450916)) (node (lf 7449485359) (lf 1679517) (lf 3342663) (lf 7449485359)) (node (lf 12819325083) (lf 1908841) (lf 10469670940) (lf 12819325083))))) (node (node (node (node (lf 1335429) (lf 35738222026805) (lf 62129454243913) (lf 10940039198)) (node (lf 14161240211) (lf 56630687948871) (lf 9445818464107210014928) (lf 117659958689846)) (node (lf 6510092321) (lf 62128917192783) (lf 17249067233) (lf 139653412798566)) (node (lf 12819226791) (lf 53332690001999) (lf 3539273) (lf 12819226791))) (node (node (lf 13221601413) (lf 12684992669) (lf 132506789388457) (lf 12886237248)) (node (lf 98966516703378) (lf 8486430125394151096454) (lf 991333) (lf 15772155968)) (node (lf 125906229502117) (lf 132505178579089) (lf 3326211) (lf 125906229502117)) (node (lf 97318390276241) (lf 140202699579599) (lf 3490145) (lf 97318390276241))) (node (node (lf 4899020807) (lf 140200551866551) (lf 132507057823917) (lf 1376323)) (node (lf 2214780949) (lf 8560262142083443769480) (lf 2039929) (lf 13422461000)) (node (lf 11342766245) (lf 119311441748167) (lf 3490079) (lf 11342766245)) (node (lf 12148056213) (lf 15504023779) (lf 3506553) (lf 12148056213))) (node (node (lf 113809185431687) (lf 1728707) (lf 131407143362735) (lf 13087703092)) (node (lf 105014032031887) (lf 1941709) (lf 1941693) (lf 123159664394326)) (node (lf 11879686285) (lf 6376087579) (lf 3522871) (lf 11879686285)) (node (lf 16711688375) (lf 13208364209916567142438) (lf 13087408144) (lf 16711688375)))) (node (node (node (lf 1597575) (lf 35738221912093) (lf 66528037642313) (lf 105563719991326)) (node (lf 3556941843) (lf 98531217821735768159698950) (lf 9445818463007429755056) (lf 12214689846)) (node (lf 123705863954577) (lf 53331750363153) (lf 17249018097) (lf 17047576702)) (node (lf 16040452239) (lf 69825498701855) (lf 3375445) (lf 16040452239))) (node (node (lf 4764803079) (lf 35738356211759) (lf 136905372803273) (lf 1335380)) (node (lf 3691241495) (lf 44535120453641) (lf 827445) (lf 13423370312)) (node (lf 1368103) (lf 14430134419) (lf 3514795) (lf 1368103)) (node (lf 8855301943827497320616) (lf 9371954918371161194702) (lf 3424615) (lf 8855301943827497320616))) (node (node (lf 9740205138888510980100) (lf 140200551768223) (lf 15906676909) (lf 14362673238)) (node (lf 153933775536136) (lf 1679555) (lf 2089211) (lf 131954818023496)) (node (lf 8560081976655523119240) (lf 8191327264458147414166) (lf 3162411) (lf 8560081976655523119240)) (node (lf 170428463505446) (lf 1062977070778040516) (lf 3359103) (lf 170428463505446))) (node (node (lf 927837191354310790) (lf 42336097181701) (lf 8855513644349823500462) (lf 123157382692916)) (node (lf 8191210140627843072142) (lf 7449747535) (lf 210015244632126) (lf 136353804124246)) (node (lf 15906218149) (lf 1794203) (lf 3375425) (lf 15906218149)) (node (lf 16711590057) (lf 131407143297191) (lf 136349106503696) (lf 16711590057)))) (node (node (node (lf 872488965) (lf 12685107381) (lf 128108608659625) (lf 126454441230366)) (node (lf 5704491029) (lf 127008023060679) (lf 2023603) (lf 139650191573046)) (node (lf 1351843) (lf 132505178595529) (lf 17248952513) (lf 1351843)) (node (lf 35737416605713) (lf 140202833862871) (lf 3424599) (lf 35737416605713))) (node (node (lf 4765048839) (lf 69823216705591) (lf 893035) (lf 15436374118)) (node (lf 47832446984211) (lf 12101532530700077006856) (lf 16712130775) (lf 15033983072)) (node (lf 96218610196615) (lf 186922681532436) (lf 3277077) (lf 96218610196615)) (node (lf 12550856883) (lf 1585320401457250336) (lf 3482023) (lf 12550856883))) (node (node (lf 110512261177481) (lf 1441187619047702576) (lf 140203907735783) (lf 1376363)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 17114816699) (lf 15033172052)) (node (lf 1532079) (lf 9076798001593970114710) (lf 3178801) (lf 1532079)) (node (lf 12282388647) (lf 1062977070777794724) (lf 3506559) (lf 12282388647))) (node (node (lf 7674638247921714299016) (lf 112713432342661) (lf 62129856913457) (lf 15772057652)) (node (lf 4362346527) (lf 14966989007) (lf 9445881521099734106334) (lf 136354475212896)) (node (lf 3288719399) (lf 1794205) (lf 3522881) (lf 3288719399)) (node (lf 4228358203) (lf 9076843046387410583718) (lf 100066027552796) (lf 4228358203)))) (node (node (node (lf 11074084997) (lf 12953559197) (lf 136904835915945) (lf 1376419)) (node (lf 83418980840616371454885892) (lf 118211393151111) (lf 1859795) (lf 117660629778496)) (node (lf 99517413531813) (lf 132505178595473) (lf 3227907) (lf 99517413531813)) (node (lf 97318524493969) (lf 140202833862815) (lf 3375457) (lf 97318524493969))) (node (node (lf 11208417415) (lf 106115691372703) (lf 2056427) (lf 17046986878)) (node (lf 118209782145171) (lf 8560262142083443769540) (lf 17114783927) (lf 16107724912)) (node (lf 127005875364007) (lf 188022797295638) (lf 3473689) (lf 127005875364007)) (node (lf 4094074901) (lf 15101272225) (lf 3375481) (lf 4094074901))) (node (node (lf 95118293082253) (lf 9445602264933595480224) (lf 140203907735727) (lf 17047027838)) (node (lf 6936696433977169445004) (lf 14027432077) (lf 16846266557) (lf 1925204)) (node (lf 4094042157) (lf 136904298930377) (lf 3359031) (lf 4094042157)) (node (lf 12282290327) (lf 61029808136231) (lf 11275468816) (lf 12282290327))) (node (node (lf 10134659219) (lf 1026932878448541828) (lf 13577312605488510992432) (lf 105565330604086)) (node (lf 6509830173) (lf 16040845519) (lf 9445881518900173848766) (lf 136354743648356)) (node (lf 11879702695) (lf 123159933714588) (lf 3375433) (lf 11879702695)) (node (lf 12550824091) (lf 62129454243941) (lf 117658213859356) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5e29e85c30b45 0x56a38cc23b09e1 0xd0a11ec23d0486 0xe9c1a642438716) (w 0x17442ca471b897a 0x1c7e2e8855e8e3b 0x1c8e0e887218a72 0x1c9e04e87258192)) (q (w 0x32238cc38f0e31 0x114c2774729816a 0x19403380768e57 0x126c27b406785ae) (w 0x1c7429c472d892a 0x13c2398c33f0e5f 0x165e2cb852d0baa 0xd42399c0b903a1))) (q (q (w 0x13041534735897a 0x173a39bc34f06a2 0x2e41a047398ba2 0xd3c24a83548e77) (w 0x90e0588242869f 0x5160c381db0289 0xd5633c84430ce1 0x125637084430db1)) (q (w 0x1ab239ec5cd0ae1 0x167a39fc5030a26 0x1d0e2e787418ba2 0x140c2664745876e) (w 0x14bc2d383b68e8f 0x17342c847498aea 0x1d363a085948e97 0x164429585a10771)))) (q (q (q (w 0x1d4614b83f68e9f 0x15d42d3c5a90b4d 0x1d5614b83528ea7 0xd3a3abc4cf09d1) (w 0x17442b747598532 0x1d7638f856e8eb7 0x1b4a3afc25b039e 0x17442d946d38a06)) (q (w 0x15542ce858a8b67 0x523b0c1510596 0xb6416347638532 0x17342ad4765858a) (w 0x18f436180148ab7 0x1b0e14c83528b9b 0x173a123c24702b5 0x1d9e12d875b8eb6))) (q (q (w 0x17023b1c2650ec5 0x1da62b985c18b86 0xb5a2d6c5d10b59 0x15540a845d186ee) (w 0x16ce2d985ce8aab 0xcfa2e7c75b0e55 0x1dae2cf85330b2a 0x181e30386110029)) (q (w 0x7b40a181570375 0x752308c11903e2 0x1d7412c476d8466 0xdb61b684a48edf) (w 0x7323b8c13b0c9d 0x8cc3af41cd8eba 0x1d7e11981ce8ebb 0x1dce119876f039d))))) (q (q (q (q (w 0xeba3bac13b0c99 0x3bc07482fb06e2 0xdc626c84a481d3 0x159429785990679) (w 0x8cc1c481cf075f 0x16062e1858089b3 0x133c27b47778b46 0x158e2e185628ef3)) (q (w 0x13c40e7877b8baa 0x85c111815a8efb 0x1d063a0855e8eff 0xf3a19ec3890679) (w 0x11341e84781889a 0x1e1626984a48f07 0x89c0ad47878372 0xdf42e847898432))) (q (q (w 0x1e2e3a184f08ba3 0x3bc07581fd04a5 0x7f638f857e81d7 0x1292129c5290a4d) (w 0x16a42cc4527836e 0x7ca2bfc5650a53 0xeda3c6c1c303ae 0x1d4c12c478f861a)) (q (w 0xee23c9c3b50f23 0x5a42434795861a 0x1d341da4797891a 0x1e661a484cc8e9b) (w 0x1e6427b479b89fe 0x14bc2b281d28f33 0x1e7e1a1879d8b32 0x1e860bf81490285)))) (q (q (q (w 0x1e7a26bc4d702b5 0x14c42c3479f816a 0x1e8e1c4879e8b0f 0x19fa2c2c5a90b09) (w 0x14c42a147a58f3e 0x1e9e05480cc8a87 0xee23d4c0970be9 0x147c00047ab860a)) (q (w 0x61c0a1451f8a42 0x61c0bf825e8a43 0x1eb626c864e84bf 0x19c23d7c32d06e1) (w 0xf4c3d8c66904e2 0x4ec32047b384d6 0x14c42b347b58cc2 0x1ee609c815a8f6f))) (q (q (w 0x19022aec5310ab9 0x1ef633187bb83e2 0x5423dfc7770771 0x4ec34b45518aa2) (w 0x162416547c18cbe 0x88410a815a8b13 0x16d62db85b48f87 0xee424287c58b4a)) (q (w 0xee43bb82b28f8f 0x1dde1868271081a 0x103415947c98ca6 0x140c38047cb84e2) (w 0x140c28787128f9b 0x1f3c3bb86d28f9f 0x1b4e39f81070f9a 0x149a3ccc4cf0f31)))))) (q (q (q (q (q (w 0x5240ad814309a6 0x464246879702fe 0x1e6425687008f2f 0xfac25a82810da6) (w 0x1e1a369c29707de 0x540ad8701865e 0x19f23e6c1250242 0x12940d987cf8962)) (q (w 0x11340ad82d7065a 0x1f341e884db089e 0x140c387865f0272 0x10c08c84b504ca) (w 0x1b4c14e83ed07d6 0x197c0f787ce8da7 0x12d436987990e1f 0x9f2369c3ef07d6))) (q (q (w 0x1f361e7802b05c2 0x1f323c6c1470f19 0x12b432947d1889a 0x10fc16b87d10fa7) (w 0x9543c684a509a2 0x50a3e8c14704ca 0x7b40f3812d02a6 0x4b632281470232)) (q (w 0x4b23e6c1470f9a 0x14308412d828e 0x75c0e1878d0256 0x113416b84d1094a) (w 0x1f3421c816f025a 0x10c08c82650fa2 0x12d42668347028e 0xa7414b83ed07d6)))) (q (q (q (w 0x70e2588640825b 0x1f360a3861183ca 0xb64172805900ed 0xf3c3e440598056) (w 0x1d740cd85df00b2 0x5fc325865b0c86 0xb5c3e681430312 0x994252843f09a2)) (q (w 0xfac0218119096a 0x1e34369829d07da 0x143c0a38645020e 0x4bc14b812d0a26) (w 0x1f2432540598502 0x196c08382810f93 0xcbc00a802b079e 0x10c08c826500b2))) (q (q (w 0x51c32283ed07d6 0xa5c09685130a1e 0xb5c22687d280b3 0x10e426d84a5065a) (w 0x9940a3878d00b2 0x144c14e83ed096a 0x12c433c4059825a 0x136e2588670825b)) (q (w 0x12c4331478d895a 0x1f4625886688f9b 0x157c258875f0cc1 0x41c1dc859f0a66) (w 0x2bc11d87268fab 0xc143ea87cc8faf 0x4b42878149091a 0xfbc369813b025e))))) (q (q (q (q (w 0x12b41aa412d87d6 0x7c40f7812c8fab 0x1a9c2e885f8825b 0x160a3ecc10701fe) (w 0x16de29f85838b6e 0x14f429685a30f29 0x1ea604e87a88a5b 0x1982042c0850375)) (q (w 0x13841e847db8962 0x1f7e2db80ce8fbb 0x2743e585b70191 0x1a0c330868b061a) (w 0xc342c387ca8b6f 0x75433486710ace 0x41c2db82330e4e 0x1f2c0fe81d28b0f))) (q (q (w 0x1a6c33f86a3061a 0x1cdc05487dd0b0e 0x29a0fec28104ca 0x46400a802d0ba2) (w 0xb633b82650086 0xb413d87770ce1 0x46400a828100ba 0x19a413280430fb2)) (q (w 0x17840cd875c805b 0x12c433b82d7005a 0x1f3413287d9025e 0x7f4197832d0fb6) (w 0xfb41f58043025e 0xb609d829d052e 0x176299855f0ebd 0x29e08383b70b3e)))) (q (q (q (w 0x198c30780f90fad 0x17a2053c7db014e 0x29c0fec30d0626 0xb5c1d1806f00ee) (w 0x10e413e80270656 0x1e341e883d30f06 0x7bc265802d0702 0xecc13281490296)) (q (w 0xa5c1f68043025e 0x4e409d8059053a 0x4b423a83eb03e2 0x8343b9402d8da6) (w 0x1a0c33485d10bf6 0x29e09786cd0d36 0x12c43d9874f066d 0x1dca2c3c30d0f52))) (q (q (w 0x1a4435384e9040a 0x161c2e88439087e 0xb40f787d9014e 0x99409d81f1025a) (w 0xa5c1f683eb025e 0xb602c86d3053a 0xcda053c2650ba1 0x1684135852b0b22)) (q (w 0x25c3e483b907a6 0x4b618681070be6 0xa5c096829d014d 0xa0432c83eb07da) (w 0x16601680590c8a 0x177a053c52d019d 0x434053812d809a 0x1f5c30440a781de))))))) (q (q (q (q (q (q (w 0x274053810d8c86 0x3bc10f85f0814f 0x3cc07f80f904be 0x6240c38641014e) (w 0xd2c0f681e70286 0x16428984cd0692 0xfac0218119096a 0xee202cc02d0da6)) (q (w 0x3be06780a78e2e 0x75210fc44f07a1 0x1643254439815e 0x16aa02cc02d052e) (w 0x14ae2b383b90a62 0xb6c3cb452d8ebe 0x134416b865b0086 0x132c0eb84a5087e))) (q (q (w 0x143c32d41d784ca 0x9940eb87368a63 0xfbc1f58043096a 0x75e14e829707da) (w 0xd1c298c5310999 0xd241a581d68acf 0xfac25a85670a62 0x3cc086864083af)) (q (w 0x21407884e704be 0x61c0c4815703da 0x21602181190286 0x436322852d0c85) (w 0x97e08380ff0bf1 0x129404285d1021a 0xc1422482d709a2 0x132c32d87970912)))) (q (q (q (w 0x12d413283490696 0x56414e83ef025e 0x10c08c814302fe 0x1b4c016805903ae) (w 0x12d429883eb07da 0x159c016805907d6 0xfac25a802d00b2 0x1663a5853a805b)) (q (w 0x21628e851b0001 0xd02086c23b0871 0x75e05a81598f3a 0x2d4394872f0681) (w 0x10e621f84d687db 0x10fe26a83a50a01 0x1e9226bc13b0c89 0x1a7c39f8389025e))) (q (q (w 0x135c1408513005a 0x4ec32f44d78a26 0x14762e1853c8a37 0x96c064852d8ae6) (w 0x19f426c87b48a63 0x14f609782810cda 0x159e2fb84d90c09 0x1ec07480450f4d)) (q (w 0xc1418985e30216 0x14cc29c859f076e 0xcf4349860d0b2a 0xecc140838909b2) (w 0x752074c65f020e 0x159432185878462 0x90c05885990a5e 0x6240c3817f01d2))))) (q (q (q (q (w 0x7942b381ef0286 0x10c09781190502 0x143c26b84b10a7a 0xcf2074c02d0a06) (w 0x1f040bfc3890e9a 0xa04074809707da 0x3a628184d7020e 0x14f407481ef0c9d)) (q (w 0xb428184d70962 0x62626784f881d3 0x50c0c387ad0de2 0x4bc08c828103de) (w 0x12c433644d78086 0xfbc05a84d70a5f 0x135e01684b501d2 0x61c0a181ef0fb5))) (q (q (w 0xcf434b84cf09f2 0x46414084d70d0e 0x12d407483ef0086 0x1e8226bc595005a) (w 0x1cf42c8453d8232 0x193c19e865e8acf 0x4ec0ed81890502 0x12d407483ef09ae)) (q (w 0x1a1a26bc595005a 0xa0419e87710eda 0x8ac0ea433d825e 0x1dc40c486870b23) (w 0xd0409784b50de2 0x157c2ca84d7067a 0xb407483ef0502 0x76c0c487ce867b)))) (q (q (q (w 0xed226bc4b503ca 0x16663bc85958702 0x135e25a84d70d2e 0x41c140817f0d0d) (w 0xed41c4852e82ff 0xfbc26b817f03ca 0x167c083802d01d2 0x19b20bfc33d0a66)) (q (w 0x136425887ad03de 0x75c2cc86f089af 0xfbc26b859f020e 0x3a419e853302fe) (w 0xa04097802d096a 0x7c4290818882ff 0x72c0eb869f0de2 0x62219ec12f0232))) (q (q (w 0x79c0a18697030e 0x62226bc11903e2 0x135c356867f03b6 0x7943e6433d867a) (w 0x79c3ed44d78cfe 0x1e8a26bc4d703da 0x14860f8864f025e 0x1e92297c1ef0c89)) (q (w 0x72c290869f0712 0x3a40bf833d09ae 0x4bc25a8281005a 0x1934016c3ef0086) (w 0x5fe02580ce81d3 0x13641c087790dc9 0x4ec34e86850f3e 0xfbc097828101d2)))))) (q (q (q (q (q (w 0x1b52074c4b5005a 0x8342fe433d852e 0x1e642e886e50ee6 0xd843358107053a) (w 0x99436f869d0d0a 0xcf41f7812f0766 0x4ec01684cd01d2 0x19341f584b503de)) (q (w 0x7c432640e9805a 0x3a601680e9067b 0x14cc186859f0771 0x73c14b855f0d8e) (w 0x1a1426c82330daa 0x140c372812f0502 0x1a74083850f0dc2 0x1dd401680e90a26))) (q (q (w 0x75c378402d805a 0x14cc2af81d281d3 0x135e02f807883af 0xee226cc1e90c81) (w 0xb7c19545218ea6 0x1a7216fc07b00e6 0x12c437245338962 0x8040ff84a48abf)) (q (w 0xa941af865083ff 0x1e6c27f82fb099a 0x4640a181870403 0x96a0c3c04304ca) (w 0xd7c26641cd839a 0x13dc17d82a50b33 0xfbc25a83eb099e 0x1b9a2dbc04304ca)))) (q (q (q (w 0xe042db86890f3e 0xa0409784cf09ee 0x16de25a83ef005a 0x19bc2e8c4b10dad) (w 0x7bc2db84cd06b6 0xfbc1f584b5030e 0x76c1004187805a 0x99425a81870276)) (q (w 0xb41f783eb0086 0x80625a84cc830f 0xa04100835b01d1 0x61c09786f90d2e) (w 0x61c28d83eb005a 0x61e17183d081d3 0x3a401685110df1 0x25c07e83ec87d7))) (q (q (w 0x146e0f7865087df 0x3a6074850307d5 0xb7624682dd0911 0xfae14e829306c1) (w 0x17522dbc45309d9 0xf1c1fb45e38b86 0xd322f4c4b50826 0xd4a2f8c32d0726)) (q (w 0x131626280bf065e 0x13ea2fbc0b10c25 0xbf423845f9873e 0x18161e383f28bf7) (w 0x16fa2f1c5e30b5d 0x34c10146838e3a 0x1a4622184e881a7 0xfda34dc03d07ed))))) (q (q (q (q (w 0xc4415b46a38976 0x1094194848c8d9b 0xbae17580648da7 0xd3a129c2530001) (w 0x92c123472f872e 0x92e3ad84f2848f 0x15da39bc29b058d 0x58c0d745778af2)) (q (w 0x1cfe03583028e7b 0x29600580030149 0xf3a2d7c5c30b5d 0x56a2e1c44504ea) (w 0xfc2109c21d0426 0x117c21c474d878e 0xf523a7c4ff09f6 0x92427d47538932))) (q (q (w 0x13fa3adc43902b6 0x6ea27ec4fd0922 0x10ec239411b8236 0x11ae21d846a8377) (w 0x11b2237c43b08dd 0x994153446d8876 0xf2613483c8854f 0xcca152c2650549)) (q (w 0x98c13f433384ce 0x9f6131827c84ff 0x11c20a1c1190285 0x45c09544718876) (w 0x51608c81448257 0x4d2239c43b0bf5 0x9841454115822a 0xa2e130828e826b)))) (q (q (q (w 0x19a146c2610519 0x14940004067801e 0x62918000851f 0x54227fc54f02a1) (w 0x162c16541518aa6 0xb2e2c682ca8a47 0x151a292c5a90a81 0x15e42a245418b52)) (q (w 0x13fe2e584fe8a8b 0x15ea2a3c5bd0a91 0x16c400045498b7a 0x5462d881508003) (w 0x148a147c59d051d 0x15b42a645238b3a 0xb4616880148a9b 0x52133c2670029))) (q (q (w 0x99400a426384c6 0x9a6134801484cb 0x52167c2cf0029 0x192400a42d585aa) (w 0x154e35c80148a9f 0x522b6c6af0029 0x1a6400a45798d66 0x162e36280148af7)) (q (w 0x522c6c6bf0029 0x1a0400a459d8d6a 0x16c635d80148b53 0x522dec6b70029) (w 0x179c00a45cb8cce 0x4e00982d6802b 0xb5a004c00905ad 0x4741e4400f801e)))))))) (q (q (q (q (q (q (q (w 0x9a608e826885af 0x154a1e4c61f0a9d 0x18ac2b6454f8c6a 0x15b631785788aa7) (w 0x162a2bcc6270af5 0x18e42c6457b8c7e 0x1636318859c8b17 0x16c22cec6250b51)) (q (w 0x18cc2de45a98c6e 0x16f631185ca8b63 0x19a00ac5dd0029 0x4c2e640678006) (w 0x172e3858009001e 0xfda2eec2310e65 0x4ee09d85e78986 0x17642fdc7b703a1))) (q (q (w 0x18ae3b482588c4b 0x12a4318c4a70db1 0x13ec0c682508c67 0x19ca31ac4cf0ef2) (w 0x19c231bc67908a6 0x1b8231cc6790816 0x1e5231fc6d90816 0x25c19b4649820e)) (q (w 0x1a0618682b68ccf 0x33c02cc059066d 0x1efc15b4699812e 0x1ace26784fa8d5f) (w 0x13c235ac0ab0a3d 0x6cc06946b7870a 0x1ae62a185ba81a7 0x6d419780bd0111)))) (q (q (q (w 0xb2a068c0a101a2 0x1d0c1da46bb871a 0x1b161c286b70d7f 0xed23b6c0ab03a1) (w 0xeac3594771870a 0x12f43594773897a 0x1a5c122860c8eeb 0x8fc120861a8c1b)) (q (w 0x5442b5423f8c1a 0x9143ba41518422 0x14da120c5090756 0xe3c27940018002) (w 0xe8c2e542458476 0x15ae1a885378752 0xf82046c08d051d 0x4c2bc460d88a6))) (q (q (w 0x11f22bcc009001e 0x1dde3ab861b8882 0x1ad2185c30b0771 0x2bc0e846b58166) (w 0x1d6606087588f2f 0x1b0a3ccc73909e1 0xea41a746c38182 0x1e7625e85008f37)) (q (w 0x1e7e05e80c10b99 0x5e60bc817d09dd 0x1de20bec4ff0aad 0x93435947a18a0a) (w 0x10ec0c5877e8f47 0x404f443b8232 0x183c1d586ac8003 0xd601a83e4813f))))) (q (q (q (q (w 0xbc617882f307c1 0x172201ac0330069 0x147c2ac42f38a86 0x147e3bf81c887cb) (w 0xfc2179c2f30991 0xac1314559852e 0x4c007854e8f4b 0x45c3d2454f8012)) (q (w 0x9743b484c88f4b 0x15e635385788ed3 0x1d5a353c45d0ef1 0x1e23d3c2230896) (w 0xc0a3d6c06b063e 0x1ac18f8459053a 0x4c13243038752 0x1ed628287a68f67))) (q (q (w 0x4c004800f0b19 0x15dc12c46ed8dda 0x14742b982588f7f 0x14b629680ce8a3b) (w 0x96a2b9c73909e5 0xddc2e5424b8496 0x150407047c186fa 0x150638f81d081c3)) (q (w 0x1f260548281069d 0x1f2e18b83230b95 0x13a238cc77b0e31 0x1afc27847cd89a6) (w 0x1de40c6875a89e3 0x13a235fc7a70eea 0x1e9e0ad877f0896 0x1d3a3ebc00f0f49)))) (q (q (q (w 0xe14291474f849e 0x1c840ea47d9871a 0xe341c285888e43 0x1f8e2ec84ee8fc3) (w 0x1d5a2b9c5730b3d 0xbd419547e58a06 0x6ac0d1815a8fcf 0x6ae38b83b68347)) (q (w 0x1fa61ab849f07ed 0x1ece14882990f65 0xd323f5c5410add 0x7223f6c2910752) (w 0x16ac1dc47ef8366 0x150611985408fe3 0xfdc1f8818b0285 0xb5e21e82d68fe7))) (q (q (w 0x10f61638021057d 0x7523fac27f057d 0x1ce427741d58e3e 0x1fe60c6846e8fef) (w 0x1f923bac7750ef2 0xc9416047fb85ce 0x99a029c05304ee 0x1d0c2764277865e)) (q (w 0x1a403c4743876a 0x93c27c41a5834a 0x8d412547fd88be 0x142c26647ff871e) (w 0x8c40e848018966 0xa2a402c0af1007 0xa2e15b82b3008e 0x4d2159c2f1076d)))))) (q (q (q (q (q (w 0x5f40ce4135806e 0x5160a2814e82fb 0xade1178131039d 0x1ad4178c13303a5) (w 0x201e2aa8551051e 0xacc17782ed07c1 0x1ec00e80788567 0xbbe0578586803b)) (q (w 0x13ac1f880e907e5 0xbf415340e98966 0x169c2e343e987d2 0xe7418a83c48b0f) (w 0x20260e1864c873b 0x192405c4af0ca5 0x59c01182e901ba 0x1312011c07500f6))) (q (q (w 0x12a43264065852e 0x59e25f818881bb 0x11f2262c4a90cb9 0xec34d480d8b6a) (w 0x1dae3b583b48d37 0x13cc2ea85af07c5 0x20462c383b6901f 0x1932409c5090311)) (q (w 0x1f4c32648158962 0x66c18987c6902f 0x206622984f28f8f 0x19323e2c7c50771) (w 0x49c1e8481b898a 0xb41f9481d888e 0xf1c1e8481f87e2 0x104c1e383ce9043)))) (q (q (q (w 0x20961ae864a9047 0x207a413c2710ccd 0x20a625a8413078e 0x11f2415c2cd06fd) (w 0x12cc35945b38b66 0x8de11b84ee905b 0xd02366c04d0d99 0xa0c1a0482f8e3a)) (q (w 0x178e2f184ee9063 0xf12138c271066d 0x2d41a048338652 0x20de1e384a4906b) (w 0x191a41cc4b10d61 0x3fc34c464783de 0x16602c80c88d33 0x32241dc0950191))) (q (q (w 0x8c412d483d820e 0xe241198596907f 0x210622888288b2f 0x13f2421c5fb0b35) (w 0x1a0c264484588be 0xa4c1f84683906a 0x13da423c4bb08c6 0x1ac2424c4bb08ae)) (q (w 0x5bc095484b8952 0x1d56260875482df 0x20d2426c2970589 0x1fd2427c5bf0e3a) (w 0x87427447f5887a 0x20f2428c44f099e 0x215604588538e46 0x20b218ec31d0789))))) (q (q (q (q (w 0x1d2c333482d8a06 0x1fac12c48578ae2 0x216607d83b48fd7 0xebe11883af0e65) (w 0x216e25a84190999 0x1e5a42ec4130401 0x8cc395485f8476 0xd34020835090c3)) (q (w 0x30414f834e90c7 0xbdc196800e853f 0xb1c3b28353069e 0xec01f84b706ba) (w 0x1d9606083568077 0x12dc1ad85190999 0x219e28884cc90cb 0xf4a434c44307a1))) (q (q (w 0x1fe427d486b84fa 0x4f4351486d89ee 0x218a351c29b078e 0x1f32248c4910936) (w 0x60424547cd8886 0x21c61e383d290df 0x2d4439c23303a1 0x66c188848290eb)) (q (w 0x191c41c86648623 0xfda323c84b0d82 0xa5c25b87f30076 0x8cc277403b883a) (w 0x20e605481d08d83 0xea3a2c74509e5 0x894348403b878e 0xc5c246484b899e)))) (q (q (q (w 0x123c17c848890ef 0x1af4314817c90f3 0x18a628286be82fb 0x96235ec4610911) (w 0xcb41a846bf8202 0x21f624f83ce90f7 0x5be1e9816f079d 0x4aa353c39b0d4d)) (q (w 0xb8c13f416d82da 0x15b243fc2bf087a 0x1b7c00780090026 0x34e12480d29103) (w 0xd3c1a882a304ed 0x61423842778982 0x149e26185269107 0x4ea442c02b0255))) (q (q (w 0xc6439f413b878e 0x221e20784c88e7f 0xc8618a8321001d 0x1c0e204840f0e05) (w 0x7420b3c24702cd 0x222e38f8889816a 0x11ba09dc4170275 0xcfa446c18f0602)) (q (w 0x7bc30e488f8712 0x147628e80c88c3b 0xcfa448c4a90c59 0x4fc30248938702) (w 0x224430e863a8c0b 0x18ee093821e8c3b 0x224622b84bb0311 0x225618981090771))))))) (q (q (q (q (q (q (w 0x156244bc1290f05 0x1dec2774559878e 0x2266171827c8ef7 0x21da44dc30f0771) (w 0x165c447487788ba 0x84a44fc0b5113b 0x130c30248a188be 0x228e18283b68c0b)) (q (w 0x187431084b10c59 0xae015827c8c3b 0x2242310c50910a1 0x12d440f462d8a0a) (w 0x20de25a8836903f 0x1832425c5051095 0x12f43ba460d87fe 0x1ffe07d87fe8eeb))) (q (q (w 0xfd61fa849307f1 0x17ba1fcc4bd0c51 0x1732314c65d00ae 0x232428c65d00a2) (w 0x1f5a046c61d0126 0x141c3bc40938026 0x2246170802a8faf 0x2b41a048a587a2)) (q (w 0x1e8e25f87a2815b 0xf92398c7310191 0x5f630e819d02fa 0x153a1f2c1f7039d) (w 0x12fc252454f8dfa 0xcb41ab46fd899e 0x2dc0e948a7897a 0xc3418785ec816f)))) (q (q (q (w 0x22a623285008bdb 0xd3a455c5030ef1 0xa3201cc039007a 0x141c3d1403d8afa) (w 0x12dc28784cc851b 0x21630e80848f47 0xa3a129c61d04a5 0x18742aa428f8c3a)) (q (w 0x154630e85508aab 0x1d8227fc61d09fd 0x18740a847618c3a 0x630e800082a3) (w 0x201a35ac61d0d69 0xc14247461d8c3a 0x152c08a48078322 0x10542ac454b851e))) (q (q (w 0x1efe3df85d88ab3 0x203e22983ff101d 0x13e02780850a69 0x120a042c4b31155) (w 0x2d43984535861a 0x2400785b09157 0x121a2d8c6f50026 0xb2a37ac4490646)) (q (w 0x13441bf48ad84a6 0x228440948af89d2 0x22c604a85fc9143 0x4643dc48b3813a) (w 0x21c1b980d68f73 0x3dc058873081af 0x54c0ab8228916b 0x4f415183f6916f))))) (q (q (q (q (w 0xac1e848b98982 0x1c2e254870a8057 0xf245dc0b503ad 0xa413e403d84a6) (w 0xf4444283ce917b 0x204e25d8812910b 0xd0e1c485970685 0x19da2cbc7990add)) (q (w 0x2ec1a046778962 0x41c12d40bb8512 0x1dbe3b788888f33 0x13ca1f7c28307dd) (w 0xe2405a82330c4a 0x19dc0f78658917f 0x1c7441846598dbe 0xd0c1ef877c8cef))) (q (q (w 0x2d411988bf0712 0x1df62d387948687 0xee245fc0ab0191 0x196438543098612) (w 0x18ac26446598dbe 0x5860b084848c57 0x1aca146c39f0519 0x28404444858a0e)) (q (w 0x28609483c88113 0x2400780130b79 0x110c212848e8dbf 0x23060a083f68e17) (w 0x196433186270a3d 0x96012816c8a3f 0xdd41bc86a70dbd 0x19bc33e85070cf2)))) (q (q (q (w 0x10441e7416d8cb2 0xd5433c8627878e 0x8f2353c6710ce6 0x19640ad423d8cb2) (w 0x19e32c806682b7 0x1f0a36fc6590f11 0x196412347898cb2 0x84e32c8212848f)) (q (w 0x1d6a3bfc6590efd 0x1964004475b8cb2 0x3e32c800e8013 0xfe2009c6590025) (w 0x19643d343f98cb2 0x68e32c81a28f4f 0x59a3d9c6590f65 0x196401d41678cb2))) (q (q (w 0xc8632c83208077 0x1ee2049c6590125 0x196445047b98cb2 0x1f0e00485bc8cb3) (w 0x16a2450c22f0aa9 0x230e0048013001e 0x1f0e009800f0f85 0x231600480130791)) (q (w 0x2112463c7fd0eb5 0x93c0ad4845849e 0x125c0d986349193 0x232e04e86608c6b) (w 0x21c2466c09d0c15 0x82c2aa4871882e 0x27433748cf840e 0x234e22f877e91a3)))))) (q (q (q (q (q (w 0x13f22edc1030bb5 0x27433c48d5849e 0x236604e867091af 0x22a625d824f1151) (w 0x1ca46dc12310e1 0x6a40ad48dd80d2 0xbfc1d848df8342 0x1dfa1d8c6b30312)) (q (w 0x1bd4274848f030a 0x122a191c4490646 0x85c3bf88df08be 0x133c22484e905b6) (w 0x1bd600788c48917 0x31e1c480c70769 0x94a462c20302b5 0xfca470c0910136))) (q (q (w 0x25c30148e388e6 0x169c063833e91cb 0x18c06f40c78a52 0x13b4420867280c7) (w 0x48410f44ed8b6e 0x7a40f1867a8b6f 0x116c1f948418952 0x56c21c80d291cf)) (q (w 0xe2c07d876a81a7 0xe942e548e98172 0x894472851c91d7 0x109c1e8451d840a) (w 0xb8413e48ed8886 0x16ac3d582be91df 0xafe2a1826b0502 0xfca2ddc5770b75)))) (q (q (q (w 0xa444c47ab88a2 0x155244cc3d307a2 0x3e43b548f18332 0x23d625686f291e7) (w 0x23ca2ddc5bb04b5 0x12b433848f78716 0x208c228861a91f3 0x175c276461b9052)) (q (w 0x2d444e866289db 0x12b437f48fb8cc2 0x23fe25481ef11fb 0x12a4480c37b11c9) (w 0x32c15688349207 0x1d2c2928529066e 0x240c0e885610aca 0xab625486f7016a))) (q (q (w 0x12ec30183ef0e09 0x141c1cf84fb06f6 0x8c438a8619099e 0x1bdc156822b0466) (w 0x65412d42ad8952 0x158607e872487df 0x2d4480837b0c06 0x162481c4a90dee)) (q (w 0x23941e980fd04d6 0x13ec1bd84930c06 0x18642678507073e 0x8ac11982310e2a) (w 0xab4368842d1206 0x12a409180b50dee 0x1d063a08648855b 0x2394425871103a2))))) (q (q (q (q (w 0x214c05a889d0e2a 0x240e25482ad016a 0xa041828851058d 0xf4c41a83b904f2) (w 0x12840da859b0b56 0x48c05a81c90bf6 0x1b4442a842d020e 0xd8c083851d1206)) (q (w 0x2d415683390766 0x11a4280451d8952 0xa3c47885348bf7 0x169402384510b6a) (w 0x192418686af0a02 0x7243888335092e 0x24404d82251096 0x1c54267808b11ca))) (q (q (w 0x2d43b58381113a 0x1fc219ac4a9020e 0xfb402c85430556 0x41c0918335107a) (w 0x1f7435942ab816a 0x8940e484970942 0x16219ac08b11ca 0xcd441e83ed057e)) (q (w 0x1b44216876b0702 0x8ac116822f0556 0x41c1b187150a3a 0x48c15683b3113a) (w 0x1aac34a80b511fe 0x191c19c81eb03de 0x20b202cc4a91082 0x8c433e860b073e)))) (q (q (q (w 0x1332155c22b0466 0x17e2156c4b30a1a 0x1ea42b042bf899e 0x198405a837b0bea) (w 0x19bc0f886631082 0xaac25480590cf6 0x198c42086610cde 0x164254867b03e2)) (q (w 0x19c421587468557 0x227433e84b3095a 0xecc1548361016a 0xce40f886630556) (w 0x16433d88410cc2 0x1d3c3ad45018952 0x1cc07380de8a3b 0x1f1c2f080570216))) (q (q (w 0x112c0b481730cf2 0x1ea436f87e50882 0x93c08386230116 0x20b4127875b10a6) (w 0x1dac30583810a06 0x12cc083862311ee 0x198c155889d0cfa 0x210433080b503e2)) (q (w 0x140433484a90cf6 0xe04416407380b2 0x19f4039822b0ed6 0x198c155889d020e) (w 0x19ec33081f1016a 0x166254884100b2 0x1f5a039c6770a71 0x1b4a06fc4630976))))))))) (q (q (q (q (q (q (q (q (w 0x1a42073c45f0342 0x39e26780e70efe 0xdfa0b4c3ad11d5 0x210c41841a186d2) (w 0xdd41bc87c28557 0x17e625880588a03 0xf5a33bc0470195 0x1b4e216812504f2)) (q (w 0x74a3a7c49307a5 0x64424147c7825e 0x14b412c4483860a 0x1f761af88328a5b) (w 0x1772419c0f70191 0x1c9a2bfc73b0afe 0x22d239dc0f70462 0xa1c45648418716))) (q (q (w 0x66c12d42878512 0x10b435142898212 0x1ee035807a8d47 0xc4c08487490511) (w 0x210e11688a08e93 0x12ec232824f0311 0x214e11a881890a3 0x1af242ac44f0ead)) (q (w 0x86610c86df11be 0x8643e688df10f1 0x22d210cc4270886 0x2c441943918722) (w 0x4bc14081588d7b 0x8f20acc3f307e2 0x20ce27d86218c42 0x133c27c82ff0d65)))) (q (q (q (w 0x22860f681c290f3 0x1bd2456c41d0b31 0xda43e148eb86ea 0x1666214859891e3) (w 0x93c3bf88550eb5 0x12b437d48558d66 0x22860f888a08df7 0x2284258852f0cc5)) (q (w 0x23de25886748a5f 0xf4a47fc3690b95 0xfda481c2790252 0xc5c2474905807e) (w 0x13440d182750126 0x1f3424c83d1079e 0x204a049c4430d22 0x11941f941a388ca))) (q (q (w 0x9e40928870862f 0x21c6258867a9027 0x1972471c8e307ed 0x14bc258867b03d6) (w 0x87411e81a2920f 0x109404941a38426 0x1c2e194870a8127 0x4c004800f0aa5)) (q (w 0x241e25489069213 0x12ec0ad87b9062d 0x1e0613a8780862f 0x1aaa485c449091d) (w 0x14be29789070952 0x13ea483c461090d 0x59c123845d11fe 0x18f43ab844b0892))))) (q (q (q (q (w 0x112e25f8505099e 0xf4415e8163091d 0x58e21183cf110a 0x1b7a15ec0fd0c01) (w 0x110c26787570ffa 0x4ae001812a897f 0xf3a3fec2491191 0x143c3488499114a)) (q (w 0x2082452c4230886 0x11bc0c448218822 0x22b625a88ac9193 0x1f403a8183035d) (w 0x1f608388aa80eb 0x20b443c87fb11e1 0x1e6412e822b040a 0x14020c1c1070966))) (q (q (w 0x21e4464439d873a 0x23c60fc82289193 0xc0b7c27d02dd 0x233e0ca88ce91ff) (w 0x1f02486c4650c09 0xdcc199490f875a 0x149c1018087810e 0xe8445341b7836e)) (q (w 0xdce26085588667 0x1c2a28cc5190fb9 0xeac1fc45598a2a 0x1c2e26087e887f3) (w 0x34a01ec2610079 0x141424540d38f12 0x18d60d886348917 0x1cea130c261050d)))) (q (q (q (w 0x141425f4287815e 0xcd64168334897f 0x74239dc5111159 0x14e4359871f0456) (w 0x1f405a87290702 0x1cec2818651020e 0x14bc32586430cbe 0x1fec4754789896a)) (q (w 0x118c23283610efe 0x104c1e3885d01d2 0x187c28184ad0ca6 0x18443c482a90cbe) (w 0x16423c4c1c30672 0xe0429c86b30e3e 0x2d4297807d107a 0x182442a87d28b23))) (q (q (w 0x14bc03e88410702 0x16643e947dd8c3e 0x192c32187dd0ca2 0x184432f85030966) (w 0x9243d345998386 0xe7e1cf88548f4f 0x194407e837b0be5 0x12cc29787dd07da)) (q (w 0x215430447dd8a06 0x1f723f4c8e90702 0x166432a86430506 0x70c3c486110cbe) (w 0xf6176803c8b33 0x3f4176c7230e51 0x2274328837b0be6 0x7943218233016a)))))) (q (q (q (q (q (w 0x16662cc81c30a5e 0x1f3a308c1e90fb5 0x1b2c2fc47898a06 0x1f6e30885988d97) (w 0x1f3a3eec4b10cdd 0xa041fb812f0b22 0x41c3c683ed078e 0x12d43ed852f0fba)) (q (w 0x1e363c48599083e 0x12cc2c883dd00b1 0x12c433e86750ce6 0x1f74297810707da) (w 0x16643c685918f12 0x10d4365478d8fb6 0xd7c3e846cb87fa 0x1e3436587cf055a))) (q (q (w 0x16dc0ad46cb8b32 0x1f460f486608f1b 0xfb429c83dd03a9 0x19cc1ce80f30e52) (w 0x144439d835f00b2 0x19bc33a86690c16 0x2d444e83910962 0x1b2c3ed852f0466)) (q (w 0x48c47641d58b32 0x16640f781d48723 0xe7637d85f883ab 0x164420f87890401) (w 0x164619c83b306c2 0x118c28046cb8fba 0x101c33983c701d2 0x10ac2fc84b102da)))) (q (q (q (w 0x136c36587cf0966 0x184415484ad0b22 0x5b62cc81d511ee 0x136e081804d019d) (w 0xe761fe842b0739 0x1f8a155c0b50555 0x7440ac87b708a2 0xaac33984b5078e)) (q (w 0x12c425682330ce2 0x14bc1ce8611016a 0x7bc2cc81d502da 0x756438816d8b32) (w 0x5b434a865d03c6 0xe760b6865c8557 0xbb407e837b0c05 0x2d444e86f70466))) (q (q (w 0x5b4155852f0e2a 0xbb605a82ec8557 0x20841e7812911dd 0x14062218411078e) (w 0x18f422588d302cd 0x21120b3c7b50a0a 0x1a44191877f02d2 0x1414267863d084a)) (q (w 0x18b2225c6d111fa 0x141426788510f4e 0x166605a86948b23 0x112c388461182ce) (w 0x112e0b681d50556 0x1edc22588030c31 0x59c34a833f0b36 0x75415587110c22))))) (q (q (q (q (w 0x23f2308c16d0a5e 0x18641c586f701ce 0x18f436886110896 0x75415587110a0a) (w 0x1bfa073c16d0cba 0x1c1424984030722 0x133c2c88169118e 0x18f424587b50a0a)) (q (w 0xe4445a86188723 0x1c2429785f901ce 0x75415587110cba 0xa0c2bf444b82da) (w 0x112c1c088490e0a 0x17e407383910c32 0x14140b386950cba 0x14bc0b687090e22))) (q (q (w 0x39e15584cf03aa 0x1cfa0b3c2e70ead 0x80a173c3ad08c6 0x9240d980d581aa) (w 0x1e043bf815b0b96 0xf1c45488470c76 0x80e267863d082a 0x3f406442498e0a)) (q (w 0x7540f185988723 0x1f434a444b82da 0x5b40ea852f03c6 0x75c29c407d873a) (w 0x41c41e83ed07ba 0x12b437f82030e0a 0x1f41c0838b0c32 0x17e40f186950da2)))) (q (q (q (w 0x75415587090a5e 0x1f61ce844b02da 0xcfc2cd85430721 0x180c1ce844b0a5e) (w 0x5b403e86f706f6 0x1bfc1ee824883af 0x14e4256871f03a6 0x1b4407e839107da)) (q (w 0x14bc2fc81e30d2a 0x180c1ce844b0e12 0xaac03e86f706f6 0x75c1c0816d03aa) (w 0x8c439186bc80fb 0x1a54225807d0c32 0x14bc0b6839d03c6 0x85c3f7407d83aa))) (q (q (w 0xf1c10f8899062e 0x101c37f87050246 0xe742fc83fd081a 0x1c24073807d0552) (w 0xaac0ea816d0c7a 0x39e0d9831680fb 0x197a0b6c0970be5 0x14bc32180b5113a)) (q (w 0x19740e1865103ca 0x1f4c3f4876a83ab 0x7943218107016a 0x140c25981c30a5e) (w 0x23520e1c61f03aa 0x5a631e80d302d2 0x42418985210511 0xeb412785fa8213))))))) (q (q (q (q (q (q (w 0x6041b484fc83ab 0x1094191848906fe 0x1dfc22f884b0886 0x75e28284cf0d22) (w 0x3a20e1c1c30cb9 0x3a61e3841308c6 0x5b20e1c1c30ca1 0x70e0e1807d06f6)) (q (w 0x22dc46481f904a1 0x1e64445856e8407 0x41c05a876a8493 0x1f425688d88557) (w 0xc8e04e88fa8627 0x4a1cec50f10b5 0x1a8c07485bd06ee 0x9821eec37d1026))) (q (q (w 0xcfc41a830b0706 0x15bc2ba871d0b4e 0x14ac0e84261816a 0x20b41c082aa87db) (w 0x60c23d83ed0456 0x235c1ee867304c2 0x2d43e784b3097e 0x1ea40f488cb0646)) (q (w 0x14bc083809b04aa 0x70c02c86230122 0x16603e809d0cea 0x235c1c480c709d9) (w 0x164281850f0cfa 0x1d1a02cc07d013a 0xc8c33e40918966 0xd840f48091013a)))) (q (q (q (w 0xce4189842b00b2 0x234429782550386 0x23a4465405980fa 0x2334468852f03d2) (w 0xdec03e81c300b2 0x70c0f7807d0f52 0x722063c87100b3 0x5a40a682fb0c6a)) (q (w 0x1f2c22e887710fe 0x122c1bb87c10eae 0x1c5442587b50a0a 0xd8c34a889f044a) (w 0x22c19c81e311ca 0x14bc12a863d00fa 0x1c240e185f907fa 0x31c02c86d10dee))) (q (q (w 0x78c155869482d3 0x60e02c852f0386 0x72425088470f81 0xe0445480d3023e) (w 0xff431e808b0306 0x1f447282250da2 0x1a5444f8715099e 0xffc382852f03c6)) (q (w 0x1c240e185f90dfe 0x93c3c6411f80b2 0x72419a84a10366 0x186408f8123121e) (w 0x89444f871511d2 0x22c0f188e50d2a 0xff4297863d00fa 0x16438481c30bf2))))) (q (q (q (q (w 0x1bdc06381690e22 0x212c47e411f80b2 0x239434a889f0e2a 0x14bc0e1807d03c6) (w 0x164258867b0dee 0x1c5407381c882d3 0x1a54472889f044a 0x16dc063812303c6)) (q (w 0x101c37f8705078e 0x47c0b48711081a 0x18f403e808b0dee 0x70c2fc83fd0a5e) (w 0x1f2063c0590e12 0x16606380591202 0xca43bf845f090d 0x133c28281d70d22))) (q (q (w 0x12a402c407d8886 0x31e119864280b3 0x39e33c84050ce5 0x47e36784050d91) (w 0x58a0b4c0590c99 0xf1c1ce850f0886 0x60e38b80c882c7 0x33a0e1c23f1059)) (q (w 0x12ac33541d785e6 0x964467825a847f 0xdd41bc8880849f 0x1640f486e284c3) (w 0x6060c0815a8557 0x1a12155c2ab02d1 0xaae15582f380b2 0xaac17dc059047d)))) (q (q (q (w 0xc4e1bd85fc8557 0xc8e104820f0aa9 0x562194c3910625 0x13bc36c8451078e) (w 0x176425a841f095e 0x20f411987b70dee 0x56605a805910e6 0xafa194c0590651)) (q (w 0x1b9430984b50a22 0x22242ee822b0dc6 0x1a7419485390e3e 0x1b5a15fc059016a) (w 0xca602c80b5107a 0x1be419ac8931059 0x7040ae825c87bb 0xc4c0ac415d8416))) (q (q (w 0x2d41c882fb00b2 0xafc19441598556 0x56615582fb02b2 0x151c08a80371069) (w 0x41c0ae81c18aa2 0x156c1ec87090dee 0x14942ba871d0a76 0x74c444822f045a)) (q (w 0x14e438f8873057e 0xaac17d80b502b2 0x74c38681c08653 0x8bc11680b510e6) (w 0x41c0ae83351112 0x8ac15f832907ba 0x1c742ba888910e6 0x14e4292855b0e3e)))))) (q (q (q (q (q (w 0x2d41ec81590a76 0x16434e82ab05f6 0x5640f886e282b3 0x164335805905f6) (w 0x21cc11583dc82b3 0x14e438f871d1112 0x72c0f941c1816a 0x5660ac8168845b)) (q (w 0x18aa15fc4ab0dc5 0x16415f42fb820e 0xca602c866a857f 0xc344084335857e) (w 0x2d444743dd910e 0x25418986d687db 0x1a72206c05902b2 0xcd4206889d067a))) (q (q (w 0xaae02c82ab016a 0x198219ac3771101 0xaac194433d89b2 0xca625587108557) (w 0x103635681f10cbd 0x118c1d6c3ad0109 0x1b7c3fd83348897 0x140c31788510896)) (q (w 0xafc0f4864c866b 0xddc1d8444b80b2 0xec619c88890456 0xedc01782af0079) (w 0x14a42d380cd0486 0xe2c1d885650a4a 0x1a141bd86d701f2 0xcd430980b10896)))) (q (q (q (w 0x16437285fd0a06 0x26404a82ab07b2 0xafc25a8159011e 0x221c2c38648805f) (w 0x164017866a807b 0x5660cd85de8163 0x2d407f80950e61 0x19e40f5865a8487)) (q (w 0xabe38f85dc8557 0x87610e823d0cb1 0x8f60a9815504a1 0x1a4215fc45d0759) (w 0x1f1c1fb43358932 0x47e381811e875b 0x19520e0c1c10191 0xec632d864b080e))) (q (q (w 0xee206fc39b01bd 0x210a1cdc5c70b4e 0x97612e82590332 0x112e19283190de9) (w 0xfba1cdc39b0991 0xfbe12e8323045e 0xc8c12e44878a46 0x126640387688917)) (q (w 0xcee140833b0759 0x213a1d6c30b090d 0x2d441d44bf8506 0x1ee18c807a89db) (w 0x3f41c8808d0915 0x148e119888a8a43 0x5fe046817f051d 0xfda063c0c70cbd))))) (q (q (q (q (w 0x195a295c2970842 0xd6c156452f83d2 0x19d40f186568a77 0x1a3c29787090956) (w 0x116622c874c8a5f 0x50a2a3c41d07e1 0x10e1f983f10086 0x15ba2aac5070ee9)) (q (w 0x8cc12c855b8a46 0x19ac02c866c8aff 0x164625886d48b0f 0x16662f5804d0d8d) (w 0xd322cdc0590ad9 0x12a42e645dd8522 0x17ee02c864e8bf3 0x17761ca83590bb9))) (q (q (w 0x192a308c43d04cd 0x17ec326462b825a 0x1bb402c88808c5b 0x1d3c24f834c8c7b) (w 0x12f43eb465987a6 0xbd400782a68d1f 0xc761ca831c8d47 0x16f2356c4b10dc5)) (q (w 0x12a433546bd8956 0x12a411f46c98cf6 0x1b2e25885bc847f 0x1b3e1c6845509e5) (w 0x26c067801b066d 0x16843a585ab0a86 0x33400c80c88df7 0x12f41cb84848033)))) (q (q (q (w 0xf4c010814e890b 0x5dc0e746ff824a 0x125c251834c82ef 0x994133834c8e07) (w 0xbce17986868e2f 0x962343c4a90d39 0x104c1e945978b2e 0x1cc625786d88e47)) (q (w 0x1ce04a80730721 0x190a39dc0590dad 0x1d1e07c80c9015e 0x1d3608c811d07ed) (w 0x1d3e1d383a10f85 0x1da625985031191 0x16723b5c4431041 0xe5c347478983a2))) (q (q (w 0xf5622683d48d1f 0x1e3626785050d21 0xa16099828507cd 0xd321f3c4b10c5d) (w 0x45c3c147a78702 0x1df42dc411d823a 0x175a2dcc47d020e 0x8cc3bec72b0efa)) (q (w 0x14d62dd85348f6b 0xf222ddc1e90791 0x1c00887c183de 0x17e23e3c623001a) (w 0x18bc00680070022 0xf8c09a83e0801b 0x341f387c6826b 0xf8e0f583c8801b)))))))) (q (q (q (q (q (q (q (w 0xf9e25b835b0699 0xfee09783fb0b51 0xe643e3c3e70bf1 0x99c13280f70c0e) (w 0x21ca3e5c00d0ada 0x12a42b647cf8f6e 0x1f2c08385b08faf 0x3416782d105aa)) (q (w 0x15b413387c68f97 0x1f1e0068265072e 0x131c1ee83650f4d 0x7bc08d43dd8552) (w 0x78c36547a783f6 0x11f422884f90f4e 0x110432485a50b6a 0x172c3f28503094a))) (q (q (w 0x99c132826907ba 0xc3426784bd0f96 0xb3c16887c70b62 0x964102800d05aa) (w 0x2421eec7cb0792 0x24242fc835d086a 0xb3c16883c907ba 0xf762b6800d05aa)) (q (w 0x1af223ec0570589 0x102c2d4854f11b6 0xb4413182d5080a 0x1b2a205c00d059e) (w 0x15b420585cb03de 0xb3c16883c907ba 0x154a1eec00d05aa 0x1f1c2d8835d0c92)))) (q (q (q (w 0x3416a82cf05a2 0x1e22205c5750b4e 0x102c1a980a903b2 0x99c1328269094a) (w 0x1c7c26784bd001a 0x15b42fc83dd0ade 0x102e3eb85cc87bb 0x8c430383ab105a)) (q (w 0x1bf21eec3dd0456 0x9a41ee859d0362 0x15b21eec00d04ce 0xf761ee85bd0962) (w 0x17440c845107f5 0x3413282690496 0x8cc12d856f0e72 0x153e2b181d087f7))) (q (q (w 0x15b439381ef0b79 0x9941c083570152 0x12dc3e5800d04ce 0x16741ee857b0466) (w 0xfc22a9c3c90b76 0x206422885a9083e 0x34132826909e6 0x153e054854e8ac7)) (q (w 0xd4c1ad878f0b61 0x11f22a7c4b70a9e 0x153c484835d086a 0x158c2ea85d70b4e) (w 0x154c1fd819b002a 0x16ec2ce82330792 0x99413182d5096e 0x3413382cf05a2))))) (q (q (q (q (w 0x102c1ee857b0f96 0xfc40c58470802b 0xf8c2bc43dd87ee 0xb3c16a82d1002a) (w 0x152409a43e3801a 0xf8c35e41358b12 0x540f8857887c7 0xb5416883e30b96)) (q (w 0xf261e4800d059e 0x1bb21f1c39707cd 0xb4416a83c90b36 0x1b2a167c00d059e) (w 0x218a16ac56d0f82 0x12a436a43938726 0x107414987f487cf 0x11f614e845887f7))) (q (q (w 0xc2c1c18387090d 0x11141e74549876a 0xe8c43d454f8846 0xfc417f834c8aa7) (w 0xbfc1a745638982 0xcc066457985fa 0x24143f94033808e 0x166e1e387228b13)) (q (w 0x10be1ae842f0f45 0x16763d982910011 0x14ac2de87010f71 0x204c45c84c10b6e) (w 0x18e432080e7078e 0x20c30840e787fa 0x15e42b182f9007e 0x20a41e385e907ba)))) (q (q (q (w 0xfe14b835d096e 0xf7416682f907f5 0x11ec3cc43fb8a8e 0x15043c5856f076e) (w 0xd343aa83810152 0x41c11983fb093e 0xfc32081e90cc2 0xff423a8623052e)) (q (w 0x19f433d835d096e 0x1d1423d824a8a57 0xf2427086d28497 0x161c1a88863017a) (w 0x4942ce865888f7 0xcbc133878104f2 0x11ec3ac849f065a 0x92c1c0838f0c16))) (q (q (w 0x7a433081070466 0x18dc1ff86410ce2 0x19bc331852b0ce6 0x24428885130cfa) (w 0x19ec25b835d099a 0x11d4311858701ce 0xb6c3e140e787fa 0x1902125c36905ee)) (q (w 0x63c03742f78856 0xffe21a864080df 0x24223dc4ad0cd5 0x512295c35d0852) (w 0x1a6413e80450006 0xf5c1e3826b05c2 0x594320842b0b6e 0x364295866b11e2)))))) (q (q (q (q (q (w 0x23220a2c5870fca 0xb8441183d70846 0x20b443c83a10f86 0x140c25988b7028a) (w 0x51606c87e50b0e 0x1d1c1c0830d0355 0x1ea4305882d0cf2 0x90431081f1043a)) (q (w 0x19ac2598623028a 0x1f942c3852b0cd2 0x3fc19e81cb01b2 0xe9c2348084828b) (w 0xdf436f83770f86 0x188c3f281450bea 0x101c40641458b0e 0x3a41dc86730b4a))) (q (q (w 0x6ae18683770f86 0xb4c1b588370ff1 0x182c07d81ab06fe 0x198c0ad875b03f6) (w 0x2143108451031a 0x1134227874f105a 0x188c220844306aa 0xf2c28184cf0966)) (q (w 0x161c29583b30cd2 0x7e40c6815a8357 0x123a10ec82d010a 0x72c21181f3029a) (w 0x84c478833d1192 0xdf412585030966 0x8743a782e11046 0x188c3f2814502d6)))) (q (q (q (w 0x22da0a6c1ab0b0e 0x1d3c1be814d0f76 0x1f940a2816b043a 0x5162c386230356) (w 0x1364310842b03e5 0x51433784850a76 0xf120a2c5870c46 0x23e4335414d81c6)) (q (w 0xa240274145828a 0x2bc3b680cd0032 0x199432081e90cc2 0x16bc30680370357) (w 0x17542bb87b70a86 0x19cc429880f0bb2 0x19a42c3842f0cf2 0x51433e8235071e))) (q (q (w 0x15040ef8660806f 0x96c228856f07ea 0x84e05482350ffe 0x15c163878b1145) (w 0x84c0cd86410bc2 0xa5c1fd849f06a6 0x12dc1e58037083a 0x161c217867906ba)) (q (w 0x19f411a838f0cd2 0x4cc1774037828a 0x19040d581e90cc2 0x17642bb87b70a86) (w 0x10a401f867310a6 0x188c11a80370ce2 0x19a42c3842f0cf2 0x3ec0a2867d071e))))) (q (q (q (q (w 0x178a01bc7bb0cc6 0xacc09a40fb8466 0x1fdc2cf41338616 0x3ec11986c50266) (w 0x19d433286730c6e 0x10bc33c80e700b2 0x51433e81e90cc2 0x39e2c386690c82)) (q (w 0x1f0c1e480530bc1 0xe041d180bd0e92 0xd341a986c30fda 0xa5c01f83fb093e) (w 0x10d4330823301ce 0x19f4311864103d2 0x19e41ae84b7028a 0x182c3348587085e))) (q (q (w 0xde3de8107006e 0x19bc28883ff0999 0x161c25b835d006e 0x1edc3cb40378cd2) (w 0xde01b866a807f 0x19cc0f883430cc5 0x19040f480b10cc2 0x1f42029c1450cfa)) (q (w 0x39e0a2867d0466 0xdc0a2877d0cf9 0xc7c3e140fb81ce 0x692099c48d05ba) (w 0x11843e18061064e 0x1ac07540618216 0x4cc03081bb0752 0x1aba075c1ad0216)))) (q (q (q (w 0x86433887b10806 0xaa4311837d0f86 0x81445288f8826b 0xee42d5857704b2) (w 0xdc187866b0552 0x1341878134834b 0xf641bb80eb0bc2 0x51412a80370cd6)) (q (w 0x19e428781e90862 0x14c336810701f6 0x4d61c784f081d7 0x19e2030c0610265) (w 0x39c08380fb034a 0x1843d681ba834b 0x6b4085805b0266 0x3042de81a50bc2))) (q (q (w 0xf641bb80eb017a 0x143c09a860b0862 0x19b408380fb0cf2 0x51433e80e700a6) (w 0x39e1d9882a80c3 0x1f0a075c3271215 0x39e0d680eb01ce 0x22bc24488b70375)) (q (w 0x6b407580e705a6 0x136a073c3d90766 0x1784053c30f014e 0x1843d487d501ce) (w 0x3ec33c850f0862 0x19ac0a28255020e 0x7c43314061806e 0xac430d406180c2))))))) (q (q (q (q (q (q (w 0x199c13587b101cf 0x150c3a585b5019e 0x1e542d585a10b4a 0x198c08382a90f52) (w 0xc34030867303e2 0x19e433585f5006e 0x4ce1c7874481f7 0xf940cc819502a1)) (q (w 0x15dc3db879904b2 0x33c04d866a834b 0xcc0ca854b0096 0x150c0d287990eda) (w 0x19d433285770f6e 0x36433c8107006e 0x7a4330823301f6 0x19f403081f10cc6))) (q (q (w 0x2f438b4033828a 0x1fc205ec2770182 0x7c433181070066 0xce01b8679061a) (w 0x3ae18180eb0f85 0x3aa07dc5ab1135 0x152c1f240eb835a 0x64c0a8809b0166)) (q (w 0x1db426d80cd032e 0x1edc2a1879904b2 0x178402680fb0aee 0x199406c837701d6) (w 0x1a9a04dc6730cea 0x3ae333882704d6 0xed40bc87d90645 0x16843cc82590612)))) (q (q (q (w 0x163c3a585770e72 0x26c2fa80eb0b26 0x19ac11981350c16 0x11d428781e90cc2) (w 0x107c33181070066 0x1994030867303e2 0xdc0a2867d0cea 0xce32080530cda)) (q (w 0x12dc1ad82f70999 0x144423d86710b0e 0xf8a019c0330cde 0xde24d849107d2) (w 0x189a029c4c108f9 0xc040374061888a 0xbd4396871a80df 0xd4178409b85f2))) (q (q (w 0xe3c11a84f2806b 0x12f4310887881d7 0x142425e883281f7 0x10540c583f6826b) (w 0x11c42608297078e 0xe5c2aa414588d6 0x65e2bc873e8327 0x11741d384bd0f41)) (q (w 0x14e2088052834b 0x6ae1e384171171 0x1d820d6c23b0e89 0x189436041bb846e) (w 0x1e2c42c42138466 0xbea10cc233071e 0x1f3c2e4421d8466 0x1f841da42418992))))) (q (q (q (q (w 0x9de26a886c8497 0x96a144c18d08e1 0x105c2db42dd8466 0xb9413e42f1878e) (w 0x5940c042e5804e 0x18cc371416583f2 0x1cbc19780c48303 0xbd625e8397069a)) (q (w 0x32a17bc12f0f55 0xa6c46040cb8c56 0xcc41b842fb8986 0x91c14483f28607) (w 0xc3e26181b703b6 0x4fc302818d03c1 0x170c187431f8986 0xbf40fc8013054a))) (q (q (w 0xf1c26185e703c2 0x554008800b0362 0xcc4041832f0936 0xf1c10b81b683f3) (w 0xfca0dbc32f0936 0x130c0db81db03f2 0xf1c2618785078e 0x18ec0ad41b78362)) (q (w 0x6dc00883c7027e 0xf44223828883b7 0x12940ad81c709ea 0x1fc040831f03c2) (w 0xbf40db80110362 0xf1c0ed83f30bce 0x5c40e4407f8986 0x4a040c12707a2)))) (q (q (q (w 0xa94252878109a2 0x56c18f80bf0106 0xfcc17e807f0102 0x440db81db0bce) (w 0x6c41e384c30016 0x110c47783ce8023 0x104150831f08e2 0xbec0a085e707e6)) (q (w 0x1061e381b10986 0x1042b680590b19 0xa942f340418022 0x1dfc09f860508ce) (w 0x4a448188990392 0x6c41e380410006 0x72410b815a8083 0x4a448188990102))) (q (q (w 0x181408c814104ca 0xf1c26183f307e2 0x231203fc0110362 0x119412380870efe) (w 0x18ec02086fd099e 0x10603f81b1078e 0xa444c82fb04c5 0xf1c093808107a6)) (q (w 0x10203fc0110362 0xb3c2c54041801a 0x130c15188c08103 0x1e9410b81c88107) (w 0xf4a014c2630052 0x1fc0ad80290142 0xfdc09d874d027e 0x20c00881b10986)))))) (q (q (q (q (q (w 0x1292014c3c70082 0x724004832d09be 0xf4c1e8889904f6 0x6c426182650252) (w 0xa5c1e380830022 0x460208029053a 0x1c08b811d10d5 0x10401482970022)) (q (w 0xcb41b64011878e 0x2413d83d48053 0x105c06e40418252 0x105c209865d0022) (w 0x16437740118022 0x2c4327407f8dc6 0x18cc2ac8500810f 0xc4c07e82dd0322))) (q (q (w 0x28605880590ab6 0x2fe02c81eb0c99 0x37c13040b18162 0x1a7405086e50233) (w 0x1daa050c0590162 0x49e22186271122 0x4ee221842507a1 0xe4a0a0c41108b1)) (q (w 0xe9c04d4171865a 0x24e28b80928137 0x2f20d8c29d0ac5 0x109403e40bd8982) (w 0x5de11c817680fb 0xeb2053c105014d 0x9d403041b78202 0x71e004808080c3)))) (q (q (q (w 0x1b620d6c38f0359 0x23820edc6e900b2 0x78606780cd0166 0x11c12988e1117d) (w 0xf4a0f0c1e10096 0x7420fcc41504f2 0x10543a841f783ee 0x1a4211cc4c1078e)) (q (w 0x94e28b84430ea6 0x153c00782a10281 0x1b020a0c4b5078e 0x98607e82330f7e) (w 0x1b6a150c42310c9 0x55c0d742a380b2 0x26c1e242a582aa 0xc3e16d83c4859f))) (q (q (w 0x40e081819b05b9 0xcea18fc1ed0065 0x18cc25d8417078e 0x20c432682a30dca) (w 0xc9e05a833f0682 0xcc626a83a509f5 0x1240ce86cf036d 0xa3c046855703ae)) (q (w 0x1adc0bb832309fe 0x1edc39c85a705ba 0x83c05980ab0aee 0x17242df85c70412) (w 0x41c264821d0482 0xb1a024c6470466 0x1fec0d04177852a 0x56c21c8526833b))))) (q (q (q (q (w 0xce01986c88343 0x19da0b9c17305d5 0xb4c13b41b78166 0x9de45d85be8483) (w 0xca14ac1eb0065 0x120c163421b8436 0xf1c208881c85d7 0x12ec26a84fa8647)) (q (w 0xcf625486d88677 0x19221a0c4b10065 0x9021a6c1070f22 0x10a426642418742) (w 0xd5625886e086a7 0xdae18f81f11029 0x1b821b6c71910bd 0xdac194437180b2))) (q (q (w 0xe4e25486e08653 0x22c2155c3290555 0x8fa194c0330f52 0x12a436d41eb83d6) (w 0xf2625486c68747 0x1baa1e7c4a90dad 0x1cec37342a38546 0xf8e0f7864287ab)) (q (w 0x1a121fdc4b10d09 0x49a1f1c3e30682 0xd74032416382c6 0xc0e181801280cb) (w 0x9341d284cb0675 0xd1426584fa849b 0x24340d08439048e 0x68620983c7096a)))) (q (q (q (w 0x1bc004824d08e1 0x104c1e3881f0602 0xbe4195406f8006 0x91c0378076848f) (w 0xecc20983c7103e 0x18b41ae884c80df 0x104c13c81f9003e 0x1943164247878e)) (q (w 0x104c17d82470102 0x1202032c1e9078e 0x5640fe81070f8a 0x7c39e806f80de) (w 0x208c2cd8441004a 0x5bc12a881f08a2 0xf1c20981e90022 0x11040d7806e803f))) (q (w 0x8401383d1043e 0x5bc197801f0f4a 0xb342bc82ff06ae 0xfdc1ee813f03be) (w 0x95440f8451096a 0xf1c041801103d2 0x1f8826 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(6,163),(7,119860593524871),(8,127008962437301),(9,119860593524883),(10,7932757550916841644097),(12,153933775552517),(14,7674638256168252850309),(15,2832533601332368070892090599815382620732923969),(17,7674566192526900969608),(20,1108009767845683378),(21,71335183677961895713243333),(22,1121523314164293729),(23,127005673316405),(25,1474612),(26,13209264929842041118727),(27,42374233867021091497122782124558704840),(28,999917878961578119),(29,75264155698215245596508328),(30,544997683828957249),(31,238048428613663),(32,8449626719135353708677),(33,609138438975003871658447847592),(36,314473343895708103675260362781),(39,21763099804354644795244548),(41,1085494519158989007),(44,712789),(46,1860056469454905382),(48,1085494519158907081),(49,56825896815999337094086789),(50,9187559539626888208567),(51,4422080338314117699579800034803847),(57,31133049917344037193621526),(58,4868293345967529398097962876371080),(61,62569327548896197049720968),(62,9408924971009639358626),(63,16644751480),(64,131951194325124),(66,140204444598494),(67,127007955779752),(68,63475284052849770200481939),(70,1823994134915096582),(72,140204444549336),(73,8892362078356543864994),(77,9445881502405955821775),(79,8228216236355917185054),(80,8892371098745105473591),(82,10470203527),(83,436889300391591953),(86,188022327394323),(88,15503728727),(91,1396163716931960851),(93,1540287703248461831),(94,69823657410009289765150852),(95,12953493591),(99,1144014372185055295),(101,10331077493571463594004),(104,968373436358566035),(105,77075699505508196780597405),(106,75565944255605904046964895),(107,116010960257179),(110,1376377),(111,140203236532431),(112,129660762420795607546511374),(115,500937021014793877947694687402670017781769),(116,1148554809681158351),(117,14093884489946423107615),(119,436893146467696648),(125,77380661326256385113464994),(129,11806488226453558583313),(132,508960088569397265),(134,1396185707164516383),(138,1324114368627269638),(140,140203236532308),(141,837769598330101906),(142,127558718431395),(143,1080990367828877417),(147,132506655170760),(149,810742502202318983),(150,92368641007625),(153,38387453493353840879337503),(154,77078245403915839551840418),(157,1085493419445919908),(160,75264524642111616764641415),(161,819750800968704134),(162,76775645059170552631640265),(166,633893310382795284248010154135),(168,32038784983802034472189980),(173,102266259734690),(174,96725429056282854917668884),(176,111225344837124888237309997),(177,9187564043226515407016),(178,105016045478050),(179,140754602795196),(180,1376343),(182,92369446412309),(183,574473397570436550677390229636),(184,9076811514592278274183),(185,130302598029444),(187,70125667467950870095790215),(188,210015244132399),(190,2271773491464582780496249394085892),(191,1002816059322052936641653391366),(192,16644866132),(193,194065949966356),(195,8560320698774472663204),(196,1153061708850118846),(201,9408920467961378693326),(203,4503229787095042780060267526144145),(206,9408960997059355705500),(208,5172631012894655746413371577434274),(209,1148544911526043810),(210,140203907539151),(213,1040457422433755271),(214,38387453493353840409575455),(216,70126220951342823417462991),(219,1261048031529304071),(221,519972560380954584605239971059814409551916),(224,5050874617464295482910160529309716),(225,77078208478886545848713246),(227,8855419053362740609158),(230,19647332212727234408218646),(234,9408965512752537133215),(235,544992731664121864),(237,15302574180),(240,123622995615123215393153056),(245,12953395321),(251,1396149423549374486),(252,8523427210626784854149),(255,1108009767241474203),(256,1153058409375654104),(257,348491517859473674017431342529031705968796),(265,572017630178107414),(268,572010483352526879),(269,12953559092),(270,38387859353258005931458615),(271,1044961022799356068),(278,105565197238327),(283,1720444884026351671),(284,1040457422434017446),(286,864796144030818462),(287,1474681),(288,77380661402831324217827543),(289,3579091736497073070109),(290,14093884489946423025695),(292,3579060199205523349552),(293,980554901272097694701622673440),(295,1000352269977598010409617891360),(297,8892362075607764795556),(302,1000352269977598010409483690016),(303,105563586043937),(304,4685968426419391750173),(305,887298196832829572),(306,896305396087570564),(307,950348591616016516),(308,124804368744580),(312,1531279404348022804),(315,207263780757542),(318,112163609419908),(319,125358017388676),(322,108202919607636518232317959),(323,382841706145816607),(324,1144046262788145343),(325,6653437518339196800118881595760708),(326,140202833535135),(327,1823994134176776196),(330,12953395252),(335,8191327264457945768071),(336,1121528813736173783),(337,15436791910),(338,1080969476235993256),(339,1035941177416278150),(341,16107708528),(342,1148554809748234456),(343,1860034479222349855),(345,108211847831768195266109472),(347,1396172513696210991),(350,1008892084880941089),(351,1148554810352066719),(357,15053020595190753755202),(359,633902377437149884406499500192),(360,932334193106534532),(362,136898996650116),(363,15436906723),(366,11806488200064608370720),(367,4868332964281059952614886513688712),(370,13423386765),(371,77077544328550300773507217),(373,61149193859985030140541259505046765672),(374,391847256132943892),(375,1396151622304055327),(376,127008962355369),(377,14362787894),(378,631417430082859085715907788934),(379,9076843046387409870887),(385,74357276762474696936931475),(388,1585320400316342304),(389,1585329197751574560),(391,9445746397715736666272),(392,111225344864159680946511889),(393,15100182556),(395,631419546256495266526410383522),(398,77379554463065167384281233),(399,16711688244),(400,1013429776953188487),(401,1085494519158710445),(403,846844683271344731756153086007),(404,12080873493),(408,9445881518898898518175),(409,1148538315932745878),(410,1153054011127783612),(414,15301812324),(416,1474645),(417,4685936918815998222391),(422,4169401049958750601276),(423,999917878962077846),(425,9445854497301805596873),(426,16107044917),(437,2040001),(438,69825498374175),(440,16107044951),(441,1071983720276877513),(456,1261043631737978900),(457,16107118704),(461,544992736026689568),(462,136905372786904),(463,633902378211944665645212516511),(465,15436030054),(470,3925366735148544090211014647609288722236047389),(471,3468379737512246435871),(472,1080990367829262441),(484,13422764104),(487,15033376864),(490,15034138720),(494,628947897750361596845895565510),(497,16711598134),(498,1396149423549374502),(499,14362288214),(500,1076488417469587590),(501,1040454673789214919),(502,1540300898059345975),(503,1000352269977598010409147957277),(506,1071984270166769830),(508,9408924963311715631263),(509,12214255669),(517,136349240836228),(518,139654687866944),(535,136905372655817),(541,131404324577447),(542,8560262142083443769477),(543,9408947493956786569375),(549,981899631222128785),(566,1144046262788341934),(567,1080995317645164718),(568,1144046262788145326),(569,1144046262788087982),(578,140202833797310),(579,435580207154399965940830382033066233430045),(581,8194885795656482901271741005561885),(586,130299644903508),(588,42540184510209608690311620194592063520),(607,1697913690206576695),(610,16644374613),(619,62870636653085369849487502),(630,10330568524685056933917),(632,572010485298741280),(638,1153061708313116862),(652,9187564039927510933664),(653,136904231526496),(654,633902378211998707190869541023),(655,58035007166108946034851892),(656,435607954930828453739312737378324975894534),(657,1860056470931382327),(658,3514649),(660,3514711),(662,2398355985746635161608),(663,876598),(664,2398355979149565411348),(665,12885426229),(666,2292184663456931848695686485114912),(667,9150589481488032718968),(670,100067437764742),(673,3547417),(674,3547421),(676,479170744036687511011976014467555039379485),(678,3350823),(680,1783483730447679532),(681,9076784491345179041942),(684,1085493419378811056),(686,3547445),(687,17046683701),(688,2398355982997654781972),(691,2793793),(693,5030646713494869977243921834754168),(697,1589840494832894014),(699,3547457),(700,1076479072627450006),(701,1143994578694602878),(703,4685864843627962228768),(704,3449161),(705,3481929),(706,3514697),(708,609136625549358428175966994583),(712,14362001461),(714,193529012559904),(715,4685896368825488080928),(716,109960827142153),(717,1121523316177797284),(718,8043748802220925706402),(723,3514721),(726,3383655),(727,3449191),(729,14130714927699797540944),(730,3481969),(732,279807698323500492043699429441),(736,3449209),(741,1117012568181407864),(743,1445725306958438462),(744,15033172021),(749,702640711069343772),(750,9076811512392852299977),(756,1121523316177813670),(758,1080943081916342345),(760,9076811514592278274246),(763,86867257753623),(765,14362673237),(782,51509735027119074660969475826635653124),(788,1117003217701371920),(790,1753256),(792,15301812308),(793,1867897),(794,77380661294718541593206942),(797,1044961022799421613),(798,119861130412236),(799,1080989263015518292),(803,67),(804,1585329197751541825),(819,186922681532445),(832,99136086640987943144554504),(833,544992735355519031),(835,12885893184),(839,140203706294487),(840,1153058959735431356),(844,436895897662758920),(845,9076843046387410083975),(849,8486484173537817460935),(854,16643981365),(857,1153061708849987774),(858,1787965339640979460),(860,3023129),(861,1010197459362789713817104908354),(863,11806353092076257116189),(864,1720444884026400823),(866,572010485097414688),(870,12101573076290862874641),(871,14093884491595690663998),(879,103915527094429),(890,119860593524904),(893,194069506818053),(895,70126147164344535259332741),(897,999917878962077875),(901,70126220933327874010955926),(903,139654687866965),(909,9408812373322977894598),(910,3383639),(911,3383607),(912,1265545583842869270),(914,279253415614398484),(916,1261055728110796820),(917,1720444884228038718),(920,15301509173),(921,1396163717401862175),(922,9408839395470833500310),(923,70126220906302428157116551),(924,3383679),(927,71939277553794800009076881),(928,1400681613029351489),(929,572017632325910560),(930,38387453493361538668937248),(933,3416405),(939,140754603049148),(940,8191327264457543114887),(942,4685765758937796493344),(943,1396185707835744294),(944,262470492037476332793191841836),(945,7933005284632488460420),(946,74357129229057803179778183),(947,1724914395571945504),(948,9408961005855918506158),(949,132506655170724),(950,170428463505427),(951,3210026236890128506912),(952,1585336894333083680),(953,1153061706769350815),(954,77380661375804228358561998),(955,911201249575181435044543397968),(956,1153061708850118878),(957,170982581846078),(959,103915996954786),(960,1044961022799618249),(961,1044961022799618212),(963,1108009767241474195),(966,140203907653820),(969,3579091724402914983968),(970,1585329197751541792),(973,7969961827575153287318),(974,9408965508355497582782),(975,9150553421901131186296),(983,9076816018191838306482),(986,314470925933356871583122513952),(987,3547447),(996,999917878961037335),(998,1153054011127464123),(1001,15302197333),(1007,180871810416648),(1008,119688342092277903713206338),(1010,140204444582076),(1011,8855446076609772716231),(1013,2398355985748178763798),(1014,74356907868128919269482655),(1017,609136625549358428175966994566),(1021,140204444328124),(1022,1148522919883980959),(1024,1148554810352271576),(1026,170428664832031),(1028,1474728),(1029,15302197301),(1034,1376309),(1035,1867944),(1037,2031784),(1039,9187550532977523703905),(1041,1121526065091354820),(1042,1121515618656649288),(1044,1121527164602982497),(1045,123159933739164),(1046,140204444467390),(1047,227054990180374),(1050,188022327394359),(1051,9224493560170953719986),(1052,170434436251703),(1054,1261061226339942420),(1055,11806208971389683367967),(1057,14905446628856175190060),(1059,9408884439714182586569),(1061,1148550411500036253),(1063,207263780880439),(1067,176477321068573),(1070,1153058409308528856),(1071,170432825581599),(1072,14093884491596093202487),(1073,9076798002144061571207),(1075,1121531562716569816),(1076,1085495068914892964),(1078,633902378359595187678180262094),(1079,77380144857966262831538351),(1081,1396185707835744278),(1082,1396185709312221239),(1084,1153061708849864894),(1085,9076798003793396162710),(1086,1062977070777917636),(1088,119860593524820),(1089,1144046262788145329),(1090,71335183677961894102401192),(1091,206716307120201),(1094,131957436235919),(1098,1585329197751476241),(1099,8560320698774472532101),(1100,8560320698774136848533),(1103,572010484829003831),(1104,16711688277),(1106,1121528813735968956),(1108,9408965504507206557855),(1109,423386197419884564),(1113,10469416981),(1118,112163609419925),(1121,1035947774888738918),(1134,53199193144132843315757192),(1135,1085469776657326242),(1137,628947897750361596845895303334),(1138,1116978477548609557),(1139,74357830281905344559308966),(1145,436900846740168726),(1146,125359358738517),(1150,136354743648341),(1151,574473397570436550677390229639),(1153,8560320698774204096645),(1155,77380144848956864553672879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2635110,get4 s2635110 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2635110 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ca012c36f01e1 0x1be32f8609046a 0x94037830d0c95 0x1822012c349020e) (w 0x167c39c865f01d6 0x41c325830d076e 0x9443d85530702 0x5bc004802903b2)) (q (w 0x54c0c78885089a 0x7c14e84730512 0xf1c40f8451096a 0x7e00881e90826) (w 0x87c227816b0fc9 0x18b400f80910342 0x104c1e3806503d2 0x7a432d401f801a))) (q (q (w 0x58a00fc3e3003e 0xf8c008801f03d2 0x7c0f48644803f 0x194200fc3e303ce) (w 0x9ec004402586b6 0x2174288865080cb 0x44043801f004a 0x461f181e907c6)) (q (w 0x1a2c0f784af0065 0x190c00fc1e90022 0x1be0f28808804b 0xcc00f80111015) (w 0x2202008c02503ca 0xca00fc37706fa 0xb3447f402583ca 0xf1c23984710fe6)))) (q (q (q (w 0x21e28882008107 0x1b92075c1ef0681 0x7bc01941338e1e 0x56611887ea827f) (w 0xe8401481fb1059 0x134c0dc883682c7 0x2a4097870a82d7 0x18f20d0c8730ebe)) (q (w 0x240078013002a 0x119c041401586f2 0x440e584b501d2 0xa4c17340838826) (w 0x61e0c3859a835f 0x205a0ecc69b0e6d 0x7bc00881cb0076 0xee01981ef0c5a))) (q (q (w 0x205a0e3c00f038d 0x77e01981ef0826 0x79601981ef102d 0x18b20e3c013038d) (w 0xd3a0f3c03303de 0x1942cd41fd8b12 0x17b415a40658252 0x41c066853f0b06)) (q (w 0x1d12096c12d0ca2 0x2a4096421f88aa 0xb94010887b00ee 0x104441818f04d6) (w 0xa74239859b0fce 0x7f409488970502 0x6b41c08609017a 0x20a408384510e8a))))) (q (q (q (q (w 0x8cc32d8651061a 0x440e5800d096a 0x79432583c703ce 0x80428880910266) (w 0xcc0f7803b03be 0x7b401981ef0c8a 0x61a01dc39d0066 0x1a7a020c413078e)) (q (w 0x146a094c69d00b2 0xec01981e706b6 0x1bcc25686d6825b 0x1a841ad869e830f) (w 0x118c1d38778831f 0xec19c836083bf 0x796154812d0766 0x5020f3c1070c89))) (q (q (w 0x1ebc029800f05c2 0xcc191815b0366 0xec1b0882908b6 0x12d4154812d0766) (w 0x7fc0444141878e 0x1fcc1a3834b04ca 0x6cc3d780650282 0x440e584b502b6)) (q (w 0xcc19183c70832 0xecc01d836100a6 0x4b4414845b0552 0x47413e859a80a7) (w 0x10640298007022e 0x542003c8170552 0x6540cc8477046e 0x15dc2c082dd0516)))) (q (q (q (w 0xb2c2d585a304da 0x7843ca834d0afa 0xc3408386c50c8e 0x452029c2330d9e) (w 0x15340fb83e50166 0x6540cc82cb0ec2 0x16ac16e82590612 0x14c29285430aea)) (q (w 0x191c38f87390d9e 0x14e08382330d8a 0x78418486bb076d 0xc3402985390b3e) (w 0x195c326865b0d8a 0xf6411981070c8e 0x364322812d0022 0x1e0f28007063e))) (q (q (w 0x8941bb87fb0de9 0x12d4327850303be 0x1c09981e50066 0x49c3e94007827e) (w 0x39a029c64d0552 0x9c419b865304d6 0x150c3a585b5019e 0x1e542d585a10b4a)) (q (w 0x97c029865b061a 0x17cc04b812d063e 0x1e09f864d000e 0x193a029c13f0c99) (w 0x1c01d8065904a 0x14c019805903de 0x1b1c1ae86d4800f 0x65423c81ba8077)))))) (q (q (q (q (q (w 0xee416e86cf0332 0x41c11987710616 0x174c2d085710c8e 0x2262b983b480a7) (w 0x71a04bc4b1000d 0xea073c7fb06d2 0x1c0de802f0962 0x16002811a8077)) (q (w 0x164208ac4af000d 0x45e00381bd005e 0x104c1e3802b1045 0x51c09581428057) (w 0x72c17e84670bd2 0x46e00381bd0022 0x4761bb837d038d 0x1b842fe820d0699))) (q (q (w 0x4cc29982330962 0x440f882f1062e 0x3420983c70076 0x42095c007023a) (w 0x4b600381bd045a 0x13740b78005106d 0x54c1a38885089a 0x72c25a847107ba)) (q (w 0xaa400381bd0022 0x104c1e381170076 0x4d40d1819c800b 0x4ac0968005099e) (w 0x3408b835b023a 0xaa409340059052 0x142e8412b8076 0x1c08b835b0256)))) (q (q (q (w 0x11c40b181c6800b 0x12d44428043089a 0x1c0de80110396 0x55c0aa8413078e) (w 0x11c441485d08087 0xd6c00384b502c6 0x4ac0028157078e 0xcbc0b5412d822e)) (q (w 0x104411812504c6 0x6ac09681c7089a 0x3408b80050086 0x66c2f540058256) (w 0x41c258875d0dc2 0x174429e80770a66 0x4942cd82e50042 0x440e5832f0102))) (q (q (w 0x17a409780e90266 0x6ac0f8830105f2 0xd6c1f583f10106 0xaa420983c7096a) (w 0x1c0de812b0076 0x1662020c117000a 0x33404e83290216 0x159407985250192)) (q (w 0x2a406281d301da 0x5ac41b835703f6 0x6ac269804103fe 0x20c17f830102b6) (w 0xfc4227812f0316 0xb341f5802b0bd2 0x104c006812b000a 0x6f40e584b5078e))))) (q (q (q (q (w 0xec1548011000e 0x1b62002c11706b6 0x1c2588005022a 0x17643db885e800b) (w 0xe0405e86128057 0x1b1c1868745035a 0x220c0a2802d0dfe 0x1b5400684b507ba)) (q (w 0xf1c1ce86e1005e 0x1c0de81cb03e6 0x144c34e8233020e 0x244099801110ba) (w 0x21c36b882908a2 0x45436c80050826 0x1dc2cc80cc805b 0x20401382c70a4a))) (q (q (w 0x166c0a581490aca 0x17a40d0832f0152 0xbfc17c83010236 0xb414e81b10af2) (w 0x20a408382f10356 0x1b5c099869d03e6 0x217404380910a26 0x1b5436c83c70826)) (q (w 0xbc00881cb022a 0x141ce8007037a 0x6e41814005812e 0x13ec01b84fc800f) (w 0xe5c1ad850d0966 0x26c0a685788023 0x9e1cb81930d1e 0x176a016c4b710cd)))) (q (q (q (w 0xc840bb402f81fa 0xea40cb4037838e 0x12dc2f8403b8b3a 0x8d41c780888083) (w 0x190a021c10708a6 0x10c30480c30426 0x194428986450152 0x143c32d84530a22)) (q (w 0x140c32f80050caa 0x1de450864c8087 0x72041c22b1059 0xcbc133846d030a) (w 0xea43f6873f00d6 0x112c30f86f50b3a 0xae0158244810f 0x1de204bc1830771))) (q (q (w 0x12f41d3871b05fa 0x2f603b84c48137 0x1ce436040e98c9a 0x21bc27c40ed8b7e) (w 0xeac28e411588be 0x1bd42ce879a822f 0x79a08dc61f0aa6 0x6d4019412b80ee)) (q (w 0x2fe05f823e825b 0x4a436083df04ed 0x1a0c2df8739017e 0x16436d83390992) (w 0x1f3410b823e817f 0xf5428a855911be 0x4a2099c3390686 0x1b8419e813303d6))))))) (q (q (q (q (q (q (w 0x2fc202864d0802 0x16431783390db6 0xc4a099c0b1017f 0x4bc23b81cd01fa) (w 0x114405083f50dc2 0x20d436083d50502 0x1edc29485d907da 0x4a411981d10aca)) (q (w 0x2d419c83fd0266 0x16fa050c0bf00b2 0x1a1a099c4c90a46 0x2fc05081330162) (w 0x2c606c83128143 0xca00bc017051d 0x72401940bf8442 0x28e05180328267))) (q (q (w 0x8a20a0c1e30065 0x6cc0194143837a 0x52610a8032828f 0xca0a5c2170065) (w 0x71401941238246 0x5461128032829b 0xca0aac2230065 0x34401941638efe)) (q (w 0x5ae1fc803281a3 0xca0b7c43b0065 0x18d401941779096 0x34e06980328307) (w 0xca0cbc39f0065 0x240c019419d8c76 0x6ae0de82028343 0xca03ec07d0065)))) (q (q (q (w 0x1436d40338646 0xf1c0fc41ad8dc6 0x6ce3ef86808363 0x111424782d907ad) (w 0x4c40ca875c836b 0x12c13781b28263 0x8dc30e87610132 0x101c38f87390eda)) (q (w 0xc343a28385071a 0x167c32441b388a6 0x4c429a81990366 0x8cc2298407020e) (w 0x6b402c86ea8263 0x1d5c0d581628333 0xb0413f83cd01f6 0xbd40018039006e))) (q (q (w 0xb340138375072e 0xdec0c982fd062a 0x3428384bd06b2 0x3ee242868f031a) (w 0x19340b688ab0c85 0x52409941ab8c9e 0xaac3544149828e 0x28605086c6835b)) (q (w 0x13da06ac14701a9 0x6ce25e84d50742 0xb8424e88bd0265 0x145c348809304a6) (w 0x102426440938436 0x6ee0a283728373 0x1faa0dec397059d 0x75436f41c5841a))))) (q (q (q (q (w 0x72626784e9023a 0x5960c481650911 0x62614c80390589 0x72e272890702c5) (w 0x73611880b90389 0x1ed205ec0bd0c89 0x206c03b86450256 0x4ae03786550c86)) (q (w 0xd6c0208171054d 0x10c1a84041896e 0xe3c3284043896e 0xe413a8609006e) (w 0xde1c081890eb2 0x90418781bd0de9 0x12dc1ad80050a1a 0x32c35c831082e3))) (q (q (w 0xd3c18e80a90bbe 0x1dc32286a30dea 0x197c22983b10c96 0x196c002865502e2) (w 0x32e1ad830f078a 0x10600282d30081 0x17ec02085110195 0xa842fd40cb8c9a)) (q (w 0x19340b680cb02e3 0x12e407e81aa8197 0x17cc1508423099a 0xeec1c080770c8a) (w 0xe5400a4189877a 0xda40c4865b0c5a 0x33a0c4c0770c8a 0x5b402683110d72)))) (q (q (q (w 0x3cc326810f0bbe 0x176401f8642809b 0x8d4258872b004a 0x1934229804d0c12) (w 0x1dc32280050caa 0xa9401c8066807f 0x9440628111047a 0x15e40c6832f03ba)) (q (w 0x44347809b004e 0xde400a803f0cbe 0x192c25b8041099a 0xf041e180770c8a) (w 0x141d8865b077e 0x32c0b8864d0bf6 0x1934262864d0312 0x11442dc401186f6))) (q (q (w 0x1f9404283b10882 0xc3406e865d000a 0x54437a865b074e 0x192c1bb837d02ee) (w 0x16432780110ca2 0x9e07486450c9a 0x1141d5811300e9 0x1fec067877502aa)) (q (w 0x150c16682e905b6 0x192412085ab06fe 0x17cc08084bd08ea 0x5b405385df000a) (w 0x191432885030c9a 0x117c0b2403981d2 0x108c348844302c6 0x187c28180390cb6)))))) (q (q (q (q (q (w 0x12f426780110c96 0x9c32680590c9e 0x9e40a864d098a 0x221c32e80050255) (w 0xe632585a30b82 0x1e5201fc2330d7d 0x197c325865b0072 0x1dc3228107004e)) (q (w 0xe600886511036 0x17ca020c857007d 0xf5c135804102a2 0x94102814d0c86) (w 0xe42218423114a 0x205440d80770c8a 0x4432880270cbe 0x9ac43e40118c9a))) (q (q (w 0x1d2c1c086670086 0x138422980530112 0x10bc32a84cd0cb6 0x1425b842900ca) (w 0x190c06384a90cba 0x13ac00882a90cae 0x193402c85f3020e 0x1934262806f0c5a)) (q (w 0x18240858086804b 0x2242ef838f006e 0x10a408384eb0212 0x194012837d06ee) (w 0x12dc154864d00b2 0x18b4217865b08a6 0x197400286550022 0x30c08d402781ba)))) (q (q (q (w 0x9c11a80c70c12 0x18b41be8065096e 0x9406e865d00b2 0x13ac00882a90c9a) (w 0x1640328352804b 0x37432e85030966 0xaa432680250cbe 0x9632680bd0022)) (q (w 0x13141ac84290059 0x19440b4864f0c9a 0x1dd2008c011004a 0x1428182411056) (w 0xdd400a4025896e 0x193400887d2802b 0x1ab2013c2950023 0xde255802d86d6))) (q (q (w 0xe62e580051185 0x4201bc037004d 0x129c03f4041827e 0xc4a021c13f03b6) (w 0x16405a804d80e6 0x1fc00281990b22 0x12ac02180370252 0x1b92021c0110086)) (q (w 0x13242df81190a46 0x14e01b80590d3a 0x103c151812706e1 0xa8a032c2a90812) (w 0x1942648053097e 0x3d40e640438086 0x196090801080a7 0x42033c4270021))))) (q (q (q (q (w 0x164378406f8282 0x12a434240758dca 0x21607586d480ef 0x92a043c1e90021) (w 0x324184804b0d6a 0x22629285a7019e 0xdfa042c0850021 0x50a04dc2cd05a6)) (q (w 0x55c07381c706fa 0x21e4416833102a6 0x140c25980050ed2 0x30e2d984ee817b) (w 0x42062c77b03a1 0x10cc00840c78836 0x37621580108197 0x42073c13d0021))) (q (q (w 0x4e400840e98246 0x1b5c1c5861281d7 0x44621a801081eb 0x1592089c0a30265) (w 0xe2c39980b901c2 0x101c207870481c3 0x46e08382bc8233 0x1a52090c0fd0c05)) (q (w 0x53c00841238952 0x4ae21880108253 0xa7a09cc4ab004d 0x12ec0ef413d8752) (w 0x4d62678134827f 0x20fa08bc4bd022d 0x141c0cb40f781ee 0x50e28281648283)))) (q (q (q (w 0x72a0a6c00d0391 0x69c008414f89ce 0x55e0d4801082a7 0x420b2c4170021) (w 0x10840084169885a 0x5c60cf801082db 0x4202bc0570021 0x4dc008405180a2)) (q (w 0x4960928010826f 0x102a008c0550021 0x3a41e9405585aa 0x3413283f082ef) (w 0x15ec134808108ae 0x15ec25d8081018e 0xce402183d48313 0x39405f8062832f))) (q (q (w 0x18e05180e30ffa 0x28e1ab82b906a1 0xf4413a84930a6e 0xf5c13c879f07ae) (w 0x1b541cc8612817f 0x76421e805481c7 0x10541e3814505f2 0x39614b84c106e6)) (q (w 0xfd20a2c1910251 0x3120ccc29b01ce 0x13ba062c23b015e 0xb6c08a419f8ece) (w 0x133c224816702c6 0x32c22b8198822b 0x31c07588e68197 0x3c00980548333)))))))) (q (q (q (q (q (q (q (w 0xde41ba80098012 0x4e01b869c801f 0xf5a0d3c33510d1 0x5d20d4c06701d2) (w 0x17e032805f02a6 0x5d6227806507a1 0x1b820afc15f02c1 0x12a43638161807a)) (q (w 0xe6a0d5c3cf0d0e 0x110c3c682050932 0x1024319850500ce 0x12a436386db020e) (w 0x6ae1e786870356 0x13a403c801d02e5 0x58c079802f0322 0x63417c825904ae))) (q (q (w 0x1a3c1bd822b111a 0x141c2678193090a 0x128c099401d801a 0x17242bb801c805f) (w 0x1a74255811f0992 0x122a00ec1ab0952 0x3f423f817f032a 0x1104342876d050a)) (q (w 0x1bc11584510626 0x133c242868f09d2 0x1b8435886dd0a0e 0x1edc2a185ad0b6a) (w 0x17242df85c50aee 0x12ac00e82050992 0x1a74363811f0356 0x1a1200ec4a90db6)))) (q (q (q (w 0x1b54021807980de 0x12a4363801d0956 0x694007401d8356 0x20ba00ec1ab003a) (w 0x16fc342828d0bee 0x1b5414181b9109e 0x12a436386db003a 0x17a00ec1390356)) (q (w 0x7540044043889e 0xdf4021837701a6 0x17e26784bd02a2 0x241d081830051) (w 0x141403e811505ae 0xa625e816b034a 0x3ee00e806f01f5 0x3ea0a2c12f0289))) (q (q (w 0x34255801d0052 0x225402f85ea81f7 0x13242e385a70c5e 0x17243db88050c26) (w 0x1b8420284ab0992 0x1a7434286d70db6 0x12ac03786330952 0x294017835680bf)) (q (w 0x36a017c2990182 0x23405581d7002e 0xadc01a848b0a42 0xacc24383b506ce) (w 0x15142d685a70616 0x171c2bb87b70a86 0x1b7426485c90b7e 0x40437084050d62))))) (q (q (q (q (w 0x1b6c255806f0d0a 0x1a7436b805f0bfa 0x7401480fb0952 0x5e254862f0956) (w 0xa041ef82eb0251 0x11405b80ad025e 0x1ca400c80cd0002 0x150c3db80b50176)) (q (w 0x16d42df871d0b92 0x5a420284c90b8a 0x364358807901d2 0x1b5c1b181070c62) (w 0x1a74255801d098e 0x1b6c37080170daa 0x625480b10952 0x2ec290822f03a1))) (q (q (w 0x150c38e8079016a 0x17242df85770f6e 0x101400085fd0992 0x1b7434e84ab0dc2) (w 0x5c36a86db0d62 0x18bc03e40018952 0x12ac25480010c66 0x6c2000c139003a)) (q (w 0xcb43c38189024a 0x1e040ba800902b6 0x3ac07383c702da 0x4741bf40178472) (w 0x68c09a81670742 0x66284813f001a 0x13ac1e38847002d 0x2200bc16d0976)))) (q (q (q (w 0x69428281150366 0x56c0038188803b 0x1840d88199108e 0x13ac1e3803301d2) (w 0x1e06580c70976 0x1522014c0df001d 0x58436b40338202 0x5c31940358952)) (q (w 0x400680350d8e 0x6431940358952 0x12a400080350d3a 0xe2c05c88f28033) (w 0x12a4255806f0d0a 0x1edc38e8326806b 0x1b1c44385c90b7e 0x7a02fc6d50dc2))) (q (q (w 0x22542fe85eb035e 0x171c2bb85a70066 0x1ac436e84c90b92 0x1bc34280350c26) (w 0xce00084a90956 0x22a427180d502b5 0x71c3fe83a50662 0x1e0442383d1033a)) (q (w 0xcc31f83c701d2 0x34275805f02da 0x1bc34284cf0976 0xd430980010956) (w 0x1b8436b80190daa 0x9c34e40198952 0xa425484ab0032 0x49c31940198002)))))) (q (q (q (q (q (w 0x18ca014c0010032 0x12ac00c8029000e 0x1d92000c00d0002 0x27a003c0810ec6) (w 0xd94431401981f2 0xa60068081000e 0x58a019c1470f5d 0x12f43c6801d08be)) (q (w 0x1ff40a984d6803b 0x13ec27b806b05f2 0x87a01ac00d10da 0x15740ae405f871a) (w 0x1c8441e40618aee 0x1f6043868480f3 0x40401f80890ae9 0x23605781588103))) (q (q (w 0xddc1be803b0011 0x89c021403b801a 0x27e1b585328087 0x30a052c17111b9) (w 0x12c439840ad88a6 0x2de01b86aa8163 0x1a6205cc0af0e49 0x93a05dc2730096)) (q (w 0x2ac025828f1086 0x25c03080cf036e 0x150c2bb830d020e 0xc22030c6490b56) (w 0x1ad42ba87e10b4e 0x41c3f582590f26 0x340ad40c18466 0x31e00686de8187)))) (q (q (q (w 0x99a065c00d02c5 0x3416840d5801a 0x37e006859c81b7 0x502069c00d01a5) (w 0x343fe40e7801a 0x406006811681f7 0x50a049c00d0125 0x340a74115801a)) (q (w 0x18e0068062822f 0x1a00bc00d002d 0x3400e4007801a 0x761b586a0801b) (w 0x1b84363813100f9 0x1436d86b10dba 0xd6c2e884b10d5a 0x1ab404f855f0d5a))) (q (q (w 0x1a74030868480fb 0x1b74358836b010e 0xd412f40618dc2 0xdac00c860f0bca) (w 0x3cc07c8105020e 0x133c27584b7000a 0x12c403040198a06 0x8143bb40358d5a)) (q (w 0x8ac3bc825908a2 0x15dc2da8879074e 0x19242d585a5003e 0x140c00c836b0d3a) (w 0x1436d8407096e 0x22cc04e86e1061a 0x1f400cc6ad006a 0x18625886c6806b))))) (q (q (q (q (w 0x113c0a64035806a 0x1dcc1d580fb004a 0x21c34482870c2a 0x23d428186d7096e) (w 0x1b5c19c836b031e 0x1f4356803506b6 0x1425886da804b 0x1a740988684806b)) (q (w 0x2b203ec6470dca 0x14bc38686a50466 0x21c03e40ad886e 0xd41868407015a) (w 0xd54258802d0d5a 0x4f406d40198032 0x6600c8060805b 0x12dc06e88670ba1))) (q (q (w 0x1ab401280190162 0x96106803e8033 0xea01ac0350d59 0x9443985fd0152) (w 0x66c2bb87b70bd6 0x114c395819f0bb2 0x641ae81070466 0x184a012c4b10d5a)) (q (w 0x9422984b10056 0x1ab404f80350abe 0x21c1fd40258ba2 0x9601286ad0057) (w 0x12dc012811110cd 0xd5400c86ad06ba 0x641ae81110122 0xcbc06a40198d5a)))) (q (q (q (w 0xd604f86ac804b 0x8cc060804b0a59 0x191c08386dd0dca 0x304372403b8962) (w 0xec04e80990dba 0x814452403b8c8e 0x1744030802b0076 0x6435680b10542)) (q (w 0xc153402b806a 0xdfc13e80a90666 0x8ac0da83d70e4a 0x4043b9815700ca) (w 0x2e201dc443034a 0x1a1401d86130462 0x117c06388b30962 0x144528443022a))) (q (q (w 0x41c1d9850b096e 0xac05880870256 0xee3568019006a 0x200201fc2a10ba1) (w 0xfc095818706b6 0x1ab400c802b0076 0x663568019085e 0x1aca015c2330b2d)) (q (w 0x21c356403b8a0a 0x12e0438688807f 0x18635680190109 0x16ac18584870819) (w 0x13b429285430aea 0x1c4c34b870d0c8e 0x1961c183870712 0x1a5c34684530e85))))))) (q (q (q (q (q (q (w 0x19435680050486 0xaa03ec0610d5a 0x6b43898693041a 0x1ab4030806500fa) (w 0x20c392402b81fe 0x19604a86ad016a 0xe2c03281c30cfd 0x19627586ad0702)) (q (w 0x194121836b0cfd 0x20c3b740658d5a 0x1a141218381041a 0x3fc02c86ad00ca) (w 0xae01f80610056 0xae01584b10bf9 0x7402580b50381 0x1ab400c86e7012a))) (q (q (w 0xac300801d0236 0x2f4383401d8d5a 0x71430b822b0466 0x95434680b500a6) (w 0xae356800501fa 0x6403980b505e5 0x18402c802b0d8e 0x15fa015c03f006a)) (q (w 0xab4179807501fa 0x64042835f0222 0xd400e820d0d5a 0xae35680870056) (w 0x642ff80590625 0x2200ec02b003a 0x6fc392402b8632 0x7c43c822b0ede)))) (q (q (q (w 0xd0c03a84b30a06 0x16400282a3003a 0x41c00c86ad010a 0x12e04382f2807f) (w 0xfe00c86ad007e 0xd401f80b50095 0x1ab404280590dae 0xdec00e403f8032)) (q (w 0x14402a401d807e 0xfb436b403f8022 0xd443a85650a52 0x165401d404b80c2) (w 0xbb42a1822b0b56 0x18405a801d107a 0xee35684b3020e 0x33200fc2bf003d))) (q (q (w 0xc40bd817d00e2 0x14e41058207075e 0xabc04680e10492 0x7c30980f50462) (w 0xec04c808f1166 0x11d436b86e5020e 0x12c05a8035003a 0x7e34286ad00c2)) (q (w 0x1400c804d0545 0x18405a80350d5a 0x22cc1764005803e 0xe0428c837b01e6) (w 0x8cc2b28529067e 0xd7c04886e510ea 0xd400e812b0d8e 0x18405a801f0d5a))))) (q (q (q (q (w 0x1ab40438685000a 0x1402c8060800b 0x437c40058956 0x7603381a68033) (w 0x4a00fc3250055 0x4372402b8952 0x39419785dc8063 0xd61ac84c10376)) (q (w 0xce06180050065 0xee22980ed0991 0x16bc0e887c907c1 0x12e2ec85d50f6e) (w 0x102026c00500dd 0x1d044024041800a 0x14e0a480c280a3 0x1c7c0e783db04c1))) (q (q (w 0x87412c85fd0ade 0x8cc083820502a2 0x18600280010dca 0xb8405480a31179) (w 0x22c27883810e4a 0x128424f80610266 0x21a40d486db0926 0x1b9411984950ed6)) (q (w 0x41c00083cb0daa 0x1403380e908ea 0x1b92030c0770952 0x1dc2548001113e) (w 0x14a030c06100cb 0x1ac03d8023030a 0x42c06f801f0e7e 0xddc08e837d0086)))) (q (q (q (w 0x7e002805701d2 0x1240dd84050db5 0xe0400f85fd0136 0x42427886c70bd6) (w 0x1b7408383b3007a 0xdb430982330dc2 0x12a436a80010dca 0x6032806100ee)) (q (w 0x4a011c0e90125 0x22f2000c4a90002 0x8640998619017e 0x6a4250849f05c2) (w 0x110c0a888690e2a 0x1aac02c86ef001a 0x1b8c0748067006e 0x434a80050e22))) (q (q (w 0x4ec24f80be8027 0x227c37780e90886 0x18640028711084a 0x1ad4439403d8432) (w 0x82416e81790aa2 0x15d42b285d7041e 0x1b4405d80890102 0x3fc3718709007a)) (q (w 0x16400686ee807b 0xf438a80050dc6 0x14011400d8e22 0x239400686ab0e22) (w 0x1a5400986030dc6 0x7a006c0010c8e 0xa2009c37d0a6e 0x124c250849f0226)))))) (q (q (q (q (q (w 0x17ba00fc00501a2 0x86408486190026 0x8cc44f86ef08ea 0x159c24340138d56) (w 0x1bec00d830b0cce 0x33c05580b3009e 0xeb200dc1070722 0x14942a185750b56)) (q (w 0x17a00dc1070036 0x2394084801b060e 0x8cc36280130c06 0x1c2437186ab020e) (w 0x18a409440138552 0x1e40c8819b025e 0x41c05782310a62 0x24234879c8037))) (q (q (w 0x133c1bb80fb01a6 0x7c3c18175000a 0x16437781510756 0x2600280e90dc6) (w 0x11d41d9801b0c32 0x1c54355816901d2 0x7e00280370026 0x30c0b881370251)) (q (w 0x5d401f85ef00aa 0x128409681090342 0x54430c81330462 0x5a423a83b30012) (w 0x22c00280e90292 0x4c38a86ab003e 0x191c34a800d006e 0x28c1e9401f8002)))) (q (q (q (w 0x5a407484a10946 0x942524023800a 0x4a2012c0050342 0x11bc0c581850576) (w 0xa4406f80fb087e 0x1cd41ab844f089a 0x8c012849f017e 0x5c267816901d2)) (q (w 0x16437783ab097a 0xb0a00bc0050dc6 0x9e418282c90696 0x2a43cf80970022) (w 0x1b4078401182d2 0x32c0a580d701f6 0xc017800702aa 0xeac00880170016))) (q (q (w 0x3a402c86ef097a 0x186400286e311ca 0x1c5400f88e50036 0xdc3558013020e) (w 0x1b8c32380e902d2 0x3423a80010d2a 0x14430c4003800a 0x3400186d10d2a)) (q (w 0xb2003c0010d56 0x1a405282df00b6 0x96c0fa81910186 0x9740af88430422) (w 0xa3c021810b0ad2 0x11415880ab0d6a 0x3240db83370bde 0x11d438480a701de))))) (q (q (q (q (w 0x36418683b306ca 0x1bec02c86ef01a2 0x150c2bb81070dc6 0x16d42d0874b0b56) (w 0x1436886490b4a 0xdf441c856a8017 0x16437787150466 0x1e72008c6ab0dc6)) (q (w 0xa443183e900c6 0xeac00487350e06 0x125c24e84a30022 0x1edc005808b0266) (w 0x1c06886490b56 0x11d434a864702a2 0x3400183650da2 0x1b8c02c86ef0766))) (q (q (w 0x1400086ab01d2 0xa3c2bb83ee800f 0x192402380ab0b56 0x239405d80ef012e) (w 0x1aac08380070c06 0x1a5438486e30c8e 0x400186d1061a 0x1040028027001a)) (q (w 0xe02c80848003 0x51a003c0050265 0x140b74009800a 0x36002851e8017) (w 0x45a008c00501cd 0x140bb4013800a 0x1600280e8802f 0x1bda00dc001079d)))) (q (q (q (w 0x6e000801b0082 0x74007831b0025 0x6c03380050a2a 0x4e01b860e801f) (w 0x1c4200ec00f0725 0x3e007801d0082 0x12a443080e30095 0xce42298405018a)) (q (w 0xac1ac83a30466 0x5200ec00f0036 0x17bc0c8810f00f6 0x48408182dd0c52) (w 0x5601b86ab06f6 0x7e01b88610d55 0x3dc17786290289 0x17642bb87b70206))) (q (q (w 0x7e01b86ab003e 0x7c30c85cf0029 0x1c1401b86ab0466 0x140078169003a) (w 0x3a00ac01b0082 0x11d408f802b0076 0x761d18015001e 0x8cc007872b0e09)) (q (w 0x7402080370d56 0x4840bf83ee803f 0x1db4142837b0c06 0x15dc3db85430b5e) (w 0x8cc00f85d90baa 0x1c2432380370d56 0x1b4408c870508a6 0x1040078015003a))))))))) (q (q (q (q (w 0x2400340158036 0xbdc08640078186 0x4bc02e401d818a 0x3b4260845107e6) (w 0x24006401f8b7e 0x43c0ba80a50186 0x7400f80130bca 0x171c3db85850d9a)) (q (w 0xf2420788870b92 0x9ac01b88990982 0xb8c13e802105ca 0x13ac01a800507a2) (w 0x5c00784750036 0x2600a83c702ca 0xa7407580330071 0x13041ec83f107e6))) (q (q (w 0x2c0758006801b 0x238c0c28128800f 0x240ba800d000e 0x9f401088990982) (w 0xd400283d105c6 0x3c23a801b09d6 0x541e38165002e 0x12a405086d4800b)) (q (w 0x1043714007800a 0x14001807e8013 0xf9a001c0070012 0xc0008197000a) (w 0xe020800500fe 0x1bda002c0310dc5 0x12a400240078032 0xdec00340098006)))) (q (q (w 0x1582005c0010006 0x441158619015e 0x180c38a85070d66 0x2dc001800511ca) (w 0x1c5425e83970016 0x400380090dde 0xc00280590006 0x10409140018082)) (q (w 0x602680010d0a 0x23f425480038302 0x2080010006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h44 h58 h64 h92 h106 h110 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2635110 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1493 85),Z2649,Z3952⟩,⟨(R u65 Z441 65),Z1765,(R Z2883 u64 64),Z4052⟩,⟨Z793,(R u101 Z2000 101),Z3263,Z4147⟩,⟨(R u85 Z1157 85),Z2382,Z3654,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1543,Z2683,Z3983⟩,⟨Z491,Z1810,(R u121 Z2943 121),Z4070⟩,⟨Z922,Z2048,Z3322,Z922⟩,⟨Z1215,Z2420,Z3759,Z1215⟩⟩,⟨⟨(R u65 Z129 65),Z1586,Z2753,(R Z4017 u20 20)⟩,⟨Z556,Z1866,(R u121 Z3039 121),Z4097⟩,⟨Z982,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3437,Z982⟩,⟨(R (R Z1309 u25 25) u28 28),(R u110 Z2476 110),Z3860,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1672 1) 37),Z2842,Z4034⟩,⟨Z749,(R u110 (R u101 Z1936 101) 110),(R u126 (R u110 Z3198 110) 126),(R Z4120 u106 106)⟩,⟨(R u21 Z1085 21),(R (R Z2271 u76 76) u106 106),Z3574,(R u21 Z1085 21)⟩,⟨Z1393,(R (R Z2615 u49 49) u59 59),Z3901,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1503,Z2655,(R Z3963 u20 20)⟩,⟨Z455,Z1785,Z2907,Z4056⟩,⟨Z797,Z2022,(R u126 Z3294 126),Z4156⟩,⟨(R u85 Z1167 85),Z2388,Z3665,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1547,Z2687,Z3989⟩,⟨Z512,Z1818,(R u58 (R u57 Z2949 57) 58),Z4075⟩,⟨Z929,Z2054,Z3328,Z929⟩,⟨Z1221,Z2426,Z3763,Z1221⟩⟩,⟨⟨(R u12 Z152 12),Z1595,(R u126 Z2793 126),(R Z4021 u20 20)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1870,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4107⟩,⟨(R u92 Z1020 92),Z2201,Z3501,(R u92 Z1020 92)⟩,⟨(R Z1339 u122 122),Z2537,Z3864,(R Z1339 u122 122)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1704 65) 101),Z2852,Z4038⟩,⟨Z771,(R u110 (R u101 Z1940 101) 110),(R u126 (R Z3206 u122 122) 126),Z4125⟩,⟨(R u85 Z1106 85),(R u110 (R u101 Z2304 101) 110),Z3601,(R u85 Z1106 85)⟩,⟨(R u92 Z1429 92),Z2626,Z3906,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1525 u62 62),Z2674,Z3968⟩,⟨(R u12 Z463 12),Z1796,(R u121 Z2935 121),Z4060⟩,⟨(R Z824 u76 76),Z2030,(R u126 Z3302 126),Z4162⟩,⟨Z1182,Z2401,Z3708,Z1182⟩⟩,⟨⟨(R u1 Z101 1),Z1559,Z2691,Z3998⟩,⟨(R u12 Z519 12),Z1834,(R u58 (R u57 Z2956 57) 58),(R Z4081 u106 106)⟩,⟨Z954,(R u121 Z2109 121),Z3339,Z954⟩,⟨(R u121 Z1265 121),Z2430,Z3823,(R u121 Z1265 121)⟩⟩,⟨⟨Z177,Z1600,Z2806,(R Z4025 u20 20)⟩,⟨Z645,(R u101 Z1894 101),(R u126 (R u121 Z3137 121) 126),Z4111⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2219,Z3521,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2589 u122 122),Z3881,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z359,Z1726,Z2856,Z4042⟩,⟨Z776,(R u37 Z1969 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4132⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3615,(R u85 Z1111 85)⟩,⟨(R u92 Z1438 92),Z2641,Z3940,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z1536 126),Z2678,Z3978⟩,⟨(R u12 Z473 12),Z1800,(R u121 Z2939 121),Z4066⟩,⟨(R u85 (R u65 Z868 65) 85),Z2044,Z3307,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1197,Z2415,Z3722,Z1197⟩⟩,⟨⟨(R u65 Z116 65),Z1571,(R u101 (R u85 Z2736 85) 101),Z4010⟩,⟨Z531,Z1846,(R u121 Z3029 121),Z4088⟩,⟨Z969,Z2170,Z3432,Z969⟩,⟨(R u121 Z1280 121),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3831,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1629 u28 28) u64 64),Z2838,(R Z4029 u20 20)⟩,⟨Z671,(R u101 Z1932 101),(R u121 Z3150 121),(R Z4116 u106 106)⟩,⟨(R u85 Z1068 85),Z2254,Z3547,(R u85 Z1068 85)⟩,⟨(R u92 Z1370 92),Z2594,Z3886,(R u92 Z1370 92)⟩⟩,⟨⟨Z403,Z1754,Z2869,Z4046⟩,⟨(R u12 Z784 12),(R u101 Z1987 101),Z3259,Z4140⟩,⟨(R u21 Z1131 21),(R u126 (R u110 Z2369 110) 126),Z3620,(R u21 Z1131 21)⟩,⟨(R u85 Z1475 85),Z2645,Z3946,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1496,Z2650,Z3958⟩,⟨(R u65 Z447 65),Z1773,(R Z2884 u64 64),Z4053⟩,⟨(R u12 Z794 12),Z2009,(R u126 Z3291 126),Z4150⟩,⟨(R u85 Z1158 85),Z2383,Z3656,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u126 Z1544 126),Z2684,Z3984⟩,⟨Z502,Z1811,(R u121 Z2944 121),Z4071⟩,⟨Z924,Z2049,Z3323,Z924⟩,⟨Z1217,Z2421,Z3760,Z1217⟩⟩,⟨⟨(R u65 Z130 65),Z1588,(R u126 Z2790 126),(R Z4018 u20 20)⟩,⟨Z557,Z1867,(R u121 Z3040 121),Z4098⟩,⟨Z983,(R (R Z2195 u44 44) u59 59),Z3439,Z983⟩,⟨(R u92 Z1316 92),(R u110 Z2477 110),Z3861,(R u92 Z1316 92)⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1692 65) 101),Z2849,Z4035⟩,⟨Z756,(R u101 Z1937 101),(R u126 Z3199 126),(R Z4121 u106 106)⟩,⟨(R u85 Z1103 85),(R (R Z2272 u76 76) u106 106),Z3575,(R u85 Z1103 85)⟩,⟨(R u92 Z1422 92),(R (R Z2616 u49 49) u59 59),Z3902,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1511,Z2658,Z3964⟩,⟨Z459,Z1787,Z2909,Z4057⟩,⟨Z805,Z2025,Z3295,Z4157⟩,⟨(R u85 Z1168 85),Z2389,Z3668,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1553,Z2688,Z3994⟩,⟨(R u12 Z515 12),Z1819,(R u58 (R u57 Z2950 57) 58),Z4076⟩,⟨Z930,Z2058,Z3331,Z930⟩,⟨Z1223,Z2427,Z3764,Z1223⟩⟩,⟨⟨(R u12 Z156 12),Z1597,(R u126 Z2794 126),(R Z4022 u20 20)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u92 Z3097 92),Z4108⟩,⟨(R u92 Z1023 92),Z2205,Z3505,(R u92 Z1023 92)⟩,⟨Z1341,Z2541,Z3866,Z1341⟩⟩,⟨⟨Z335,Z1712,Z2853,(R Z4039 u106 106)⟩,⟨Z772,(R u101 Z1941 101),Z3211,Z4126⟩,⟨(R u85 Z1107 85),(R u110 (R u101 Z2307 101) 110),Z3602,(R u85 Z1107 85)⟩,⟨(R u92 Z1431 92),Z2630,(R Z3907 u106 106),(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1530 126),Z2675,(R Z3970 u106 106)⟩,⟨(R u12 Z470 12),Z1797,(R u121 Z2936 121),Z4061⟩,⟨(R Z826 u76 76),Z2031,(R u126 Z3303 126),Z4164⟩,⟨Z1190,Z2409,Z3715,Z1190⟩⟩,⟨⟨(R u1 Z102 1),Z1560,Z2692,Z4000⟩,⟨(R u12 Z520 12),(R Z1839 u44 44),(R u121 Z3026 121),(R Z4082 u106 106)⟩,⟨Z956,(R Z2112 u106 106),Z3341,Z956⟩,⟨(R u121 Z1268 121),Z2435,Z3826,(R u121 Z1268 121)⟩⟩,⟨⟨Z180,Z1601,Z2811,(R Z4026 u20 20)⟩,⟨Z647,(R u101 Z1895 101),(R u126 (R u121 Z3138 121) 126),Z4113⟩,⟨(R u85 Z1060 85),Z2220,Z3522,(R u85 Z1060 85)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2591 u122 122),Z3882,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z400,Z1727,Z2858,Z4043⟩,⟨Z777,(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64),Z4133⟩,⟨(R u85 Z1112 85),(R u101 Z2320 101),Z3616,(R u85 Z1112 85)⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2642,(R Z3943 u20 20),(R u92 (R Z1441 u76 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z1539 126),Z2680,Z3980⟩,⟨(R u12 Z474 12),Z1801,(R u121 Z2940 121),Z4067⟩,⟨(R u85 (R u65 Z873 65) 85),Z2045,Z3317,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1202,Z2416,Z3724,Z1202⟩⟩,⟨⟨(R u65 Z117 65),Z1572,(R u101 (R u85 Z2742 85) 101),Z4011⟩,⟨Z532,Z1853,(R u121 Z3036 121),Z4090⟩,⟨Z971,Z2188,Z3433,Z971⟩,⟨Z1282,(R u110 Z2462 110),Z3832,Z1282⟩⟩,⟨⟨Z284,(R (R Z1631 u28 28) u64 64),Z2839,(R Z4030 u20 20)⟩,⟨(R Z693 u46 46),(R u110 (R u101 Z1933 101) 110),(R u126 Z3186 126),(R Z4117 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2255,Z3564,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1372 92),Z2601,Z3896,(R u92 Z1372 92)⟩⟩,⟨⟨Z404,Z1757,Z2878,Z4047⟩,⟨Z787,(R u101 Z1995 101),Z3260,Z4142⟩,⟨(R u21 Z1132 21),(R u126 (R u110 Z2371 110) 126),Z3645,(R u21 Z1132 21)⟩,⟨(R u85 Z1484 85),Z2646,Z3949,(R u85 Z1484 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1500,Z2652,Z3960⟩,⟨(R u65 Z449 65),Z1775,(R Z2885 u64 64),(R Z4054 u106 106)⟩,⟨(R u12 Z795 12),Z2011,(R u126 Z3292 126),Z4151⟩,⟨(R u85 Z1159 85),Z2385,Z3658,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u126 Z1545 126),Z2685,Z3986⟩,⟨(R (R Z507 u76 76) u106 106),Z1813,(R (R u121 Z2945 121) u122 122),Z4073⟩,⟨Z925,Z2050,Z3325,Z925⟩,⟨Z1218,Z2424,Z3761,Z1218⟩⟩,⟨⟨Z141,Z1589,Z2791,(R Z4019 u20 20)⟩,⟨(R Z559 u76 76),Z1868,(R u121 Z3041 121),Z4102⟩,⟨Z988,Z2197,Z3458,Z988⟩,⟨(R u92 Z1325 92),Z2486,Z3862,(R u92 Z1325 92)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1698 65) 101),Z2850,Z4036⟩,⟨Z762,(R u101 Z1938 101),(R u126 (R u110 Z3200 110) 126),(R Z4123 u106 106)⟩,⟨(R u85 Z1104 85),(R (R Z2275 u76 76) u106 106),Z3578,(R u85 Z1104 85)⟩,⟨(R u92 Z1424 92),(R (R Z2618 u49 49) u59 59),Z3903,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1512,Z2659,Z3965⟩,⟨(R u12 Z460 12),Z1788,Z2910,Z4058⟩,⟨Z811,Z2028,Z3296,Z4160⟩,⟨(R u85 Z1170 85),Z2390,Z3670,(R u85 Z1170 85)⟩⟩,⟨⟨Z87,Z1554,Z2689,(R Z3995 u106 106)⟩,⟨(R u12 Z516 12),Z1822,(R u58 (R u57 Z2954 57) 58),Z4078⟩,⟨Z931,(R u121 Z2102 121),Z3333,Z931⟩,⟨Z1227,Z2428,Z3784,Z1227⟩⟩,⟨⟨(R u12 Z159 12),Z1598,(R u126 Z2796 126),(R (R Z4023 u20 20) u106 106)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u101 Z1889 101),(R Z3099 u122 122),Z4109⟩,⟨(R u92 Z1026 92),Z2217,Z3506,(R u92 Z1026 92)⟩,⟨(R (R Z1362 u25 25) u28 28),Z2579,Z3875,(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨Z343,Z1723,Z2854,Z4040⟩,⟨Z774,(R u37 Z1959 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4128⟩,⟨(R u85 Z1108 85),(R u110 (R u101 Z2310 101) 110),Z3613,(R u85 Z1108 85)⟩,⟨(R u92 Z1433 92),Z2636,Z3914,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1532,Z2676,Z3972⟩,⟨(R u12 Z471 12),Z1798,(R u121 Z2937 121),Z4062⟩,⟨(R u21 (R u1 Z842 1) 21),Z2042,(R u126 Z3304 126),Z4166⟩,⟨Z1191,Z2413,Z3716,Z1191⟩⟩,⟨⟨(R u1 Z103 1),Z1563,Z2693,Z4002⟩,⟨(R u12 Z522 12),(R Z1840 u44 44),(R u121 Z3027 121),Z4084⟩,⟨(R Z959 u20 20),(R u58 Z2137 58),Z3351,(R Z959 u20 20)⟩,⟨(R u121 Z1271 121),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3829,(R u121 Z1271 121)⟩⟩,⟨⟨Z183,Z1606,Z2814,(R Z4027 u20 20)⟩,⟨Z660,(R u101 Z1898 101),(R u121 Z3143 121),(R Z4114 u106 106)⟩,⟨(R u85 Z1062 85),Z2221,Z3524,(R u85 Z1062 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2592 u122 122),Z3883,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z401,Z1750,Z2859,Z4044⟩,⟨Z780,(R u101 Z1985 101),Z3252,Z4136⟩,⟨Z1128,(R u126 (R u110 Z2358 110) 126),Z3618,Z1128⟩,⟨Z1447,Z2643,Z3944,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z1541 126),Z2681,(R Z3981 u20 20)⟩,⟨(R u12 Z475 12),Z1808,(R u121 Z2941 121),(R Z4068 u106 106)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2046,Z3318,(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1205 u20 20),Z2417,Z3756,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z118 65),Z1583,(R u101 (R u85 Z2745 85) 101),Z4012⟩,⟨Z551,Z1855,(R u121 Z3037 121),Z4091⟩,⟨Z972,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3434,Z972⟩,⟨Z1288,(R u110 Z2464 110),Z3854,Z1288⟩⟩,⟨⟨Z286,(R (R Z1632 u28 28) u64 64),Z2840,(R Z4031 u20 20)⟩,⟨(R u110 Z715 110),(R u101 Z1934 101),(R u126 (R u110 Z3192 110) 126),(R Z4118 u106 106)⟩,⟨(R u21 Z1077 21),Z2257,Z3570,(R u21 Z1077 21)⟩,⟨(R u92 Z1373 92),Z2604,Z3899,(R u92 Z1373 92)⟩⟩,⟨⟨Z405,(R Z1760 u106 106),(R Z2880 u64 64),Z4049⟩,⟨(R u12 Z789 12),(R u101 Z1996 101),Z3261,Z4143⟩,⟨(R u21 Z1133 21),(R u126 (R u110 Z2375 110) 126),Z3651,(R u21 Z1133 21)⟩,⟨(R u85 Z1487 85),Z2647,(R Z3950 u106 106),(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1501,Z2653,Z3962⟩,⟨(R u65 Z450 65),Z1782,Z2906,Z4055⟩,⟨(R u12 Z796 12),Z2019,(R u126 Z3293 126),Z4153⟩,⟨(R u85 Z1166 85),Z2387,Z3660,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u126 Z1546 126),Z2686,Z3988⟩,⟨(R (R Z508 u76 76) u106 106),Z1814,(R u58 (R u57 Z2948 57) 58),Z4074⟩,⟨Z927,Z2053,Z3327,Z927⟩,⟨Z1220,Z2425,Z3762,Z1220⟩⟩,⟨⟨(R u12 Z150 12),Z1592,Z2792,(R Z4020 u20 20)⟩,⟨(R u12 Z566 12),Z1869,Z3052,(R Z4103 u106 106)⟩,⟨(R u92 Z1017 92),Z2198,Z3465,(R u92 Z1017 92)⟩,⟨(R u92 Z1328 92),(R u121 Z2516 121),Z3863,(R u92 Z1328 92)⟩⟩,⟨⟨Z333,(R u101 (R u65 Z1703 65) 101),Z2851,Z4037⟩,⟨Z764,(R u110 (R u101 Z1939 101) 110),(R u126 (R u110 Z3204 110) 126),Z4124⟩,⟨(R u85 Z1105 85),(R u37 Z2291 37),Z3579,(R u85 Z1105 85)⟩,⟨(R u92 Z1427 92),(R Z2619 u59 59),Z3905,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1514,Z2664,Z3966⟩,⟨(R u12 Z462 12),Z1791,Z2911,Z4059⟩,⟨Z812,Z2029,(R u126 Z3301 126),Z4161⟩,⟨(R u85 Z1171 85),Z2392,Z3707,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1558,Z2690,(R Z3996 u106 106)⟩,⟨(R u12 Z518 12),Z1825,(R u58 (R u57 Z2955 57) 58),Z4080⟩,⟨Z936,(R u121 Z2106 121),Z3337,Z936⟩,⟨Z1230,Z2429,Z3787,Z1230⟩⟩,⟨⟨(R Z164 u20 20),Z1599,(R u126 Z2797 126),(R Z4024 u20 20)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u101 Z1890 101),(R u126 (R u121 Z3132 121) 126),Z4110⟩,⟨Z1038,Z2218,Z3517,Z1038⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2588 u122 122),Z3880,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R Z352 u69 69),Z1725,Z2855,Z4041⟩,⟨Z775,(R u37 Z1961 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4130⟩,⟨(R u85 Z1109 85),(R u110 (R u101 Z2311 101) 110),Z3614,(R u85 Z1109 85)⟩,⟨(R u92 Z1435 92),Z2639,Z3915,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z1533 126),Z2677,Z3974⟩,⟨(R u12 Z472 12),Z1799,(R u121 Z2938 121),Z4064⟩,⟨(R u85 (R u65 Z862 65) 85),Z2043,(R u126 Z3305 126),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1196,Z2414,Z3719,Z1196⟩⟩,⟨⟨(R u1 Z104 1),Z1566,(R u37 (R u21 Z2710 21) 37),Z4004⟩,⟨Z528,(R Z1844 u44 44),(R u121 Z3028 121),Z4086⟩,⟨Z968,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3417,Z968⟩,⟨(R u121 Z1274 121),(R (R Z2460 u44 44) u64 64),Z3830,(R u121 Z1274 121)⟩⟩,⟨⟨Z186,(R (R Z1628 u28 28) u64 64),Z2837,(R Z4028 u20 20)⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),(R Z4115 u106 106)⟩,⟨(R u85 Z1066 85),Z2222,Z3545,(R u85 Z1066 85)⟩,⟨(R u92 Z1369 92),(R Z2593 u122 122),Z3885,(R u92 Z1369 92)⟩⟩,⟨⟨Z402,Z1751,Z2866,Z4045⟩,⟨(R u12 Z783 12),(R u101 Z1986 101),Z3258,Z4138⟩,⟨(R u21 Z1130 21),(R u126 (R u110 Z2365 110) 126),Z3619,(R u21 Z1130 21)⟩,⟨(R u21 Z1449 21),Z2644,Z3945,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z1542 126),Z2682,(R Z3982 u20 20)⟩,⟨Z484,Z1809,(R u121 Z2942 121),Z4069⟩,⟨Z920,Z2047,Z3321,Z920⟩,⟨Z1214,Z2418,Z3758,Z1214⟩⟩,⟨⟨(R u65 Z128 65),Z1585,(R u101 (R u85 Z2746 85) 101),Z4016⟩,⟨Z554,Z1865,(R u121 Z3038 121),Z4096⟩,⟨Z980,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3436,Z980⟩,⟨(R u58 Z1307 58),(R u110 Z2474 110),Z3858,(R u58 Z1307 58)⟩⟩,⟨⟨Z287,Z1656,Z2841,(R Z4033 u20 20)⟩,⟨Z718,(R u101 Z1935 101),(R u126 Z3193 126),(R Z4119 u106 106)⟩,⟨(R u21 Z1078 21),Z2266,Z3572,(R u21 Z1078 21)⟩,⟨(R u92 Z1375 92),Z2613,(R Z3900 u20 20),(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1763 u106 106),(R Z2881 u64 64),Z4050⟩,⟨(R u12 Z790 12),(R u101 Z1998 101),Z3262,Z4145⟩,⟨(R u85 Z1156 85),(R u110 (R Z2377 u106 106) 110),Z3652,(R u85 Z1156 85)⟩,⟨(R u85 Z1490 85),Z2648,Z3951,(R u85 Z1490 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
