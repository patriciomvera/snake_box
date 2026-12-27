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
private def s2720983 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833321) (lf 1585320401457250336) (lf 3547567)) (node (lf 6493974569610265067656) (lf 33538661785629) (lf 9150666052579047833768) (lf 9664225296)) (node (lf 10478020867438799962124) (lf 56630151028807) (lf 1859763) (lf 1925283)) (node (lf 11342766245) (lf 53331750395921) (lf 3293443) (lf 14362894422))) (node (node (lf 1409359877) (lf 12148170917) (lf 57731273252903) (lf 3359063)) (node (lf 1220629) (lf 69823216705591) (lf 1080994218402152620) (lf 786460)) (node (lf 4362346527) (lf 118211393151111) (lf 2039929) (lf 15436415078)) (node (lf 1433763) (lf 14161584277) (lf 3375385) (lf 13422559304))) (node (node (lf 4765048839) (lf 12282290327) (lf 9076870067985174806694) (lf 3506535)) (node (lf 5838659591) (lf 140200551866527) (lf 140203773452463) (lf 109961766567966)) (node (lf 319523) (lf 114912455614601) (lf 2089087) (lf 15772057652)) (node (lf 12684992653) (lf 122609976533143) (lf 3227943) (lf 15301640288))) (node (node (lf 110512261111943) (lf 1531963) (lf 136905372803303) (lf 3539321)) (node (lf 1261025489326342152) (lf 581699) (lf 141303419363561) (lf 12886237248)) (node (lf 8412490009117514285188) (lf 5302181903) (lf 17249067249) (lf 139650191573046)) (node (lf 12819226791) (lf 53332690001999) (lf 3522869) (lf 136354877866086)))) (node (node (node (lf 1106053) (lf 132504104607913) (lf 193520556703776) (lf 3293511)) (node (lf 7674638256168252850312) (lf 12953559221) (lf 1941739) (lf 136349106503696)) (node (lf 86441664369572614550765582) (lf 56630687948871) (lf 991285) (lf 16644333688)) (node (lf 11879653541) (lf 132505178595529) (lf 3449251) (lf 15302418532))) (node (node (lf 9463472261) (lf 1499191) (lf 1612345848116068390) (lf 3539287)) (node (lf 3557007381) (lf 96114251527134608856825886) (lf 69826572574799) (lf 1925148)) (node (lf 4362346525) (lf 8486466157489704943750) (lf 1153058410315186392) (lf 16644374648)) (node (lf 1925307) (lf 118761350267028) (lf 3490073) (lf 15772221512))) (node (node (lf 13355835527) (lf 16711606453) (lf 57731273498697) (lf 3342703)) (node (lf 47832446984199) (lf 140200551768223) (lf 8855513644349823500462) (lf 126454441230366)) (node (lf 1859747) (lf 8560262138234951729288) (lf 210015244501054) (lf 105565330604086)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 3195179) (lf 16107044960))) (node (node (lf 110512261177481) (lf 12685107355) (lf 128108608430249) (lf 3359103)) (node (lf 153933775536136) (lf 1859779) (lf 9445818464107210014896) (lf 1597603)) (node (lf 10846928735012479320070) (lf 14966972615) (lf 141304358904001) (lf 117660629778496)) (node (lf 8781505959783715618958) (lf 53332689936415) (lf 3506487) (lf 16643981419)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 1062977070778040516) (lf 3457353)) (node (lf 1812127763) (lf 1564735) (lf 1941613) (lf 1376284)) (node (lf 8191075032088930599054) (lf 98531217821735768159698950) (lf 16712130775) (lf 12215189558)) (node (lf 15637815465) (lf 114912791167120) (lf 3178761) (lf 1925187))) (node (node (lf 13221601413) (lf 170428463505430) (lf 128108608413863) (lf 3440993)) (node (lf 12147925125) (lf 106115691372719) (lf 110620845065368920025317422) (lf 10603487262)) (node (lf 4362346513) (lf 44535120453641) (lf 2105595) (lf 12080144436)) (node (lf 4094042157) (lf 188022797295638) (lf 3391773) (lf 14362083414))) (node (node (lf 1122313) (lf 12953493673) (lf 66528037642341) (lf 3506545)) (node (lf 118209782145171) (lf 1441187619047702576) (lf 62129856716849) (lf 139648580960286)) (node (lf 95119098552453) (lf 1695939) (lf 140204578824383) (lf 117659958689846)) (node (lf 4228243495) (lf 16711885015) (lf 3326251) (lf 15301697636))) (node (node (lf 11543879812) (lf 16845856923) (lf 136904835899593) (lf 3539327)) (node (lf 102815008776339) (lf 11953940561512599404548) (lf 9445818463007429755056) (lf 14362632278)) (node (lf 127005875314855) (lf 14966972559) (lf 141303956250817) (lf 12885778496)) (node (lf 62126769446929) (lf 140202699579599) (lf 3326271) (lf 136355548954736)))) (node (node (node (lf 1597587) (lf 6863008549520194945170) (lf 1062977070777794724) (lf 3244363)) (node (lf 12013723795) (lf 35738356211743) (lf 16175177957) (lf 548892)) (node (lf 1318945) (lf 127008023060679) (lf 17114783927) (lf 13423149128)) (node (lf 1433773) (lf 1728659) (lf 3178765) (lf 16644595832))) (node (node (lf 2617319431) (lf 12282388647) (lf 9076870068535266394278) (lf 3539297)) (node (lf 5838659603) (lf 140200686117039) (lf 140203907735759) (lf 100066161770526)) (node (lf 106113677910161) (lf 12101424440460528091144) (lf 17248919741) (lf 12080382004)) (node (lf 11879686285) (lf 119311441748167) (lf 3490079) (lf 15772336214))) (node (node (lf 4899086345) (lf 105565331554472) (lf 132506789404901) (lf 3424633)) (node (lf 118209782145159) (lf 12953575613) (lf 13577312605488510795824) (lf 12080930868)) (node (lf 125905424130181) (lf 12249124497688531337228) (lf 9445881521099197104318) (lf 12214689846)) (node (lf 7449600047) (lf 1826911) (lf 3375413) (lf 139653278580836))) (node (node (lf 96217938927759) (lf 33539064504349) (lf 136905372803241) (lf 11275468816)) (node (lf 15944730714125) (lf 15369543813) (lf 2023603) (lf 15302156388)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 3195139) (lf 139650862661696)) (node (lf 106114751783057) (lf 139652943757518) (lf 3440961) (lf 106114751783057))))) (node (node (node (node (lf 155655) (lf 132504104607917) (lf 193520556818464) (lf 3178821)) (node (lf 7674566190327676371080) (lf 11658617006051033448476) (lf 1925227) (lf 13087408144)) (node (lf 10478020867438799912972) (lf 56630687899719) (lf 1728691) (lf 16107044899)) (node (lf 92919941079177) (lf 62128917192777) (lf 3326211) (lf 786499))) (node (node (lf 2483101701) (lf 12685058213) (lf 61029808136231) (lf 3424599)) (node (lf 1946329107) (lf 69823216705567) (lf 1957999) (lf 15301640220)) (node (lf 6509830175) (lf 127008023044231) (lf 25233924200) (lf 1376363)) (node (lf 1532079) (lf 1777861) (lf 3408153) (lf 125357748158536))) (node (node (lf 10134560903) (lf 9076653868811560468630) (lf 1908841) (lf 3539303)) (node (lf 5838921751) (lf 105015642808479) (lf 131407143362735) (lf 117658348077086)) (node (lf 1351843) (lf 8560262142083443769540) (lf 69826438225983) (lf 131953475846196)) (node (lf 15906349229) (lf 9076798002144061571270) (lf 3309863) (lf 15435874400))) (node (node (lf 92918464454789) (lf 4228358203) (lf 132506789404841) (lf 3187075)) (node (lf 153933775552532) (lf 1614019) (lf 132507057856689) (lf 548899)) (node (lf 1368103) (lf 14027448519) (lf 17249067201) (lf 12885450816)) (node (lf 16040452263) (lf 69825498701911) (lf 3359031) (lf 139653412798566)))) (node (node (node (lf 1204357) (lf 132503030800529) (lf 15504023779) (lf 3342663)) (node (lf 7674638256168252833928) (lf 12953559213) (lf 1958123) (lf 10603446300)) (node (lf 105014166282391) (lf 56630687883271) (lf 827445) (lf 17046683683)) (node (lf 97318121808009) (lf 114912858284177) (lf 3514795) (lf 15435874371))) (node (node (lf 10000343173) (lf 34638307581975) (lf 13208364209916567142438) (lf 3318163)) (node (lf 3556941829) (lf 106115691405495) (lf 69826572574767) (lf 16107044892)) (node (lf 6509830173) (lf 1646665) (lf 2089211) (lf 17047027838)) (node (lf 1053944579064430754) (lf 1761367) (lf 3522841) (lf 131954818023496))) (node (node (lf 11208417415) (lf 12953510057) (lf 66528037642343) (lf 3375473)) (node (lf 84023517546408279781031942) (lf 7084410014100092207262) (lf 9372026984762365821102) (lf 15771877406)) (node (lf 1351717) (lf 8560262142083443769480) (lf 1720444884026638398) (lf 12214362166)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 3244331) (lf 16643981408))) (node (node (lf 1155085) (lf 12819325107) (lf 136905372803301) (lf 3383707)) (node (lf 1269787) (lf 1613893) (lf 8892402629997261095088) (lf 13422362659)) (node (lf 10847144907794593103878) (lf 16040714439) (lf 17249018097) (lf 12885688384)) (node (lf 1450033) (lf 69825498701855) (lf 3522871) (lf 16644923512)))) (node (node (node (lf 1335431) (lf 12148170899) (lf 1062977070778040484) (lf 3490121)) (node (lf 10134659219) (lf 35738356244535) (lf 62129722662989) (lf 12080021532)) (node (lf 8191210140627843104918) (lf 118211393167559) (lf 16712130743) (lf 12886278208)) (node (lf 8560081976655523119240) (lf 131955422773392) (lf 3211529) (lf 16107044931))) (node (node (lf 11074183301) (lf 170427993604118) (lf 127008828350631) (lf 3473761)) (node (lf 98966046916740) (lf 106115691372703) (lf 140203907735783) (lf 10940039198)) (node (lf 6509830161) (lf 57729259986953) (lf 2056429) (lf 13087703092)) (node (lf 7315267629) (lf 188022327394326) (lf 3440925) (lf 125358687682646))) (node (node (lf 4899020807) (lf 16711688373) (lf 62129454227529) (lf 3539313)) (node (lf 100615985488007) (lf 1441187619047702560) (lf 62129454063665) (lf 1376291)) (node (lf 125905692598437) (lf 1925327) (lf 9445881521099734106334) (lf 12214599734)) (node (lf 3154436111) (lf 136903762043081) (lf 3457327) (lf 15772450916))) (node (node (lf 9961593105863934074886) (lf 1548349) (lf 136904835899561) (lf 9663905808)) (node (lf 10604470418) (lf 15369576645) (lf 2056439) (lf 786467)) (node (lf 127004935774343) (lf 16040714383) (lf 1157564758855909568) (lf 15772155968)) (node (lf 11215908654132681342992) (lf 122609976598687) (lf 3350935) (lf 139654083887216)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 1892455) (lf 3293515)) (node (lf 12013756563) (lf 69823350956087) (lf 132507057823917) (lf 1597468)) (node (lf 2214846493) (lf 118210990497927) (lf 16577781975) (lf 14362673238)) (node (lf 1417379) (lf 14430134419) (lf 3293455) (lf 17046683715))) (node (node (lf 4764803079) (lf 12282388631) (lf 8781695141208057757862) (lf 3359079)) (node (lf 3691241495) (lf 140200686117023) (lf 140203907735727) (lf 105563719991326)) (node (lf 12886220958) (lf 12101532526851584983048) (lf 2105533) (lf 125356405981236)) (node (lf 15906250925) (lf 119311441649815) (lf 3522847) (lf 131955757547606))) (node (node (lf 9740205138888510980100) (lf 136352328237236) (lf 136904835916005) (lf 3449251)) (node (lf 819742003734659206) (lf 9445602264933595480224) (lf 13577312605488242360368) (lf 12214255651)) (node (lf 125906229502117) (lf 1695823) (lf 9445881518900173848766) (lf 15772074038)) (node (lf 91277957943850287122137102) (lf 53332690034775) (lf 3391797) (lf 15435915366))) (node (node (lf 113810124972175) (lf 35738221977645) (lf 132506789159081) (lf 98965710602256)) (node (lf 85835946946058649289785356) (lf 1026930679425286276) (lf 2056419) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 3227907) (lf 13422362691)) (node (lf 132504104607919) (lf 122609909481630) (lf 3473729) (lf 132504104607919))))) (node (node (node (node (lf 548871) (lf 132503030833297) (lf 1585320401457250336) (lf 3227973)) (node (lf 7674638247921714299016) (lf 12953559227) (lf 893035) (lf 117657408552976)) (node (lf 1302559) (lf 47833655336967) (lf 1126035161941164210) (lf 16107462768)) (node (lf 11879653543) (lf 53331750363153) (lf 3350935) (lf 1597536))) (node (node (lf 2483134469) (lf 12148056213) (lf 1612349146718330950) (lf 3473751)) (node (lf 3556941843) (lf 69823216672815) (lf 69826572574823) (lf 15435874332)) (node (lf 53330676293663) (lf 7896134315035445444742) (lf 16712130777) (lf 1925288)) (node (lf 1925295) (lf 1777813) (lf 3424537) (lf 126457259802696))) (node (node (lf 11208302727) (lf 12953510069) (lf 62129454243941) (lf 3309933)) (node (lf 47832446984211) (lf 140200551833775) (lf 140203773255855) (lf 10603986974)) (node (lf 1368227) (lf 7969930299079227113608) (lf 210015244632158) (lf 136351522422836)) (node (lf 15906218125) (lf 8191327264458147414166) (lf 3326247) (lf 876640))) (node (node (lf 110510650499205) (lf 4228341787) (lf 136904835915977) (lf 3219847)) (node (lf 153933104447496) (lf 1630403) (lf 141303419347153) (lf 1597475)) (node (lf 56628540203047) (lf 14966989007) (lf 141304358969585) (lf 13087801408)) (node (lf 16040583343) (lf 53332690001951) (lf 3424567) (lf 16107044971)))) (node (node (node (lf 1335429) (lf 132504104607889) (lf 8634112179769926238370) (lf 3375433)) (node (lf 1204243) (lf 12685058221) (lf 1925347) (lf 286748)) (node (lf 122606218076311) (lf 98530627489893313900199942) (lf 17114800375) (lf 17046986878)) (node (lf 11342749833) (lf 132505178595473) (lf 3547567) (lf 15436636262))) (node (node (lf 13221568645) (lf 1396149973036613654) (lf 128108608643271) (lf 3375457)) (node (lf 10182836931262867980292) (lf 106115691405471) (lf 69826438291535) (lf 16643981340)) (node (lf 53328528777233) (lf 40136939708425) (lf 2056379) (lf 100067638165556)) (node (lf 1417261) (lf 52232641372183) (lf 3326235) (lf 136352864600136))) (node (node (lf 13355901063) (lf 16711688375) (lf 62129454243913) (lf 3457393)) (node (lf 100615985488019) (lf 9371810785588751548590) (lf 1974385) (lf 131951999451166)) (node (lf 10773348923200854310916) (lf 8560262142083443753096) (lf 141304358887647) (lf 13087719478)) (node (lf 3288719375) (lf 9076798001593970114710) (lf 3260715) (lf 17046683744))) (node (node (lf 9887797121270329483268) (lf 12819325083) (lf 132506789388489) (lf 3441023)) (node (lf 50029859676187) (lf 55530505183301) (lf 9445818464107209818288) (lf 13423108168)) (node (lf 96218610196615) (lf 13893165199) (lf 17249018049) (lf 125357211287616)) (node (lf 62126769446959) (lf 69825364451415) (lf 3277117) (lf 17046683755)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 1044961022799544484) (lf 3539273)) (node (lf 10403094675) (lf 69823350956091) (lf 62129722466349) (lf 12214255644)) (node (lf 8191210140627843072142) (lf 127007486189767) (lf 17114783975) (lf 1376323)) (node (lf 385069) (lf 131955422724240) (lf 3227913) (lf 16107724912))) (node (node (lf 13221798021) (lf 1396149973036613654) (lf 131407143297191) (lf 3490145)) (node (lf 1237015) (lf 140200686117047) (lf 132507192058063) (lf 11275583518)) (node (lf 6510092321) (lf 57729796874249) (lf 16846266557) (lf 109963242962996)) (node (lf 11879686309) (lf 1540282755446259734) (lf 3490077) (lf 126458199326806))) (node (node (lf 1140924421) (lf 16711590057) (lf 66527500738633) (lf 3252619)) (node (lf 118208171532423) (lf 1441187619047604256) (lf 13577312605488510992464) (lf 1376419)) (node (lf 99517145063557) (lf 15705161922) (lf 9445881521099734106302) (lf 125356540198966)) (node (lf 7449468967) (lf 16711885001) (lf 3178801) (lf 131956697071716))) (node (node (lf 87420906365063) (lf 35738222026805) (lf 128108474212521) (lf 86871082516496)) (node (lf 12483543195) (lf 13490495621) (lf 2023651) (lf 1335392)) (node (lf 127005875364007) (lf 8781650092566125265038) (lf 3162371) (lf 131954281152576)) (node (lf 11216124826914795126800) (lf 140202699579551) (lf 3375425) (lf 139654620758136)))) (node (node (node (lf 1089541) (lf 1387141674136010772) (lf 61029942616135) (lf 3342667)) (node (lf 14161240211) (lf 69823350956079) (lf 16175177901) (lf 13422362652)) (node (lf 35736342749213) (lf 127007083520135) (lf 16577781943) (lf 1376352)) (node (lf 1532077) (lf 1777875) (lf 3277077) (lf 17047249022))) (node (node (lf 2617434119) (lf 12819292327) (lf 9076843046387410583718) (lf 3424615)) (node (lf 5838725143) (lf 105015911309471) (lf 132507191861423) (lf 10603749406)) (node (lf 12886220944) (lf 12101532530700077023240) (lf 1941693) (lf 126455917625396)) (node (lf 12684992677) (lf 122609976631495) (lf 3178789) (lf 136353804124246))) (node (node (lf 92918464454791) (lf 136352328237224) (lf 128108608659657) (lf 3473785)) (node (lf 2214780949) (lf 1597507) (lf 13577312604388730732592) (lf 12215148598)) (node (lf 125906229436549) (lf 5436465223) (lf 9408965512754617893054) (lf 131953610063926)) (node (lf 11879702695) (lf 69825498701915) (lf 3424565) (lf 15772467302))) (node (node (lf 113810124955783) (lf 35738221977629) (lf 136904835670185) (lf 100065222246416)) (node (lf 10477894764999764770828) (lf 1630279) (lf 2056371) (lf 15436374118)) (node (lf 8486322021408760414342) (lf 53331750395977) (lf 3252619) (lf 13423370312)) (node (lf 132503030849681) (lf 139652943691934) (lf 3506497) (lf 132503030849681))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 1585320401457250336) (lf 3227975)) (node (lf 7674638256168252850316) (lf 12685107381) (lf 909419) (lf 15771762704)) (node (lf 86441664369572614550798358) (lf 56629748359175) (lf 991333) (lf 16643981347)) (node (lf 11342766217) (lf 62128917192721) (lf 3416479) (lf 15301640259))) (node (node (lf 4630683653) (lf 846776247694688404) (lf 1612349146718330918) (lf 3490135)) (node (lf 1946329093) (lf 69823216672799) (lf 62129856897071) (lf 876572)) (node (lf 2214830097) (lf 8486430125394151096454) (lf 17249018073) (lf 16107503728)) (node (lf 1532067) (lf 1613973) (lf 3473689) (lf 13422649416))) (node (node (lf 13355786375) (lf 12282405033) (lf 66527500755045) (lf 3285391)) (node (lf 47832447049751) (lf 140200551833759) (lf 9372026984762366017710) (lf 125354929586206)) (node (lf 1466531) (lf 8560226109437932765320) (lf 210015244632126) (lf 139650057355316)) (node (lf 1433647) (lf 9076798002144061571222) (lf 3162411) (lf 1925216))) (node (node (lf 110512261111941) (lf 12819341499) (lf 136904835915945) (lf 3416479)) (node (lf 153933775552520) (lf 1728707) (lf 9445818464107210014928) (lf 1335363)) (node (lf 56628540137479) (lf 16040730831) (lf 141304358969537) (lf 109964048269376)) (node (lf 16040452239) (lf 69825498701903) (lf 3473719) (lf 16108052592)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 1876069) (lf 3424585)) (node (lf 1543675923) (lf 864795044787683500) (lf 2056427) (lf 1335324)) (node (lf 105014031999119) (lf 98531217785703672605851654) (lf 16712130791) (lf 12080971828)) (node (lf 15637749925) (lf 132505178546321) (lf 3383707) (lf 876611))) (node (node (lf 10000375941) (lf 170428463505446) (lf 131407277777095) (lf 3408225)) (node (lf 12147925139) (lf 140200686117051) (lf 69826438291503) (lf 17046683676)) (node (lf 53330676293661) (lf 57729796874311) (lf 17114816699) (lf 105565196386356)) (node (lf 3288703013) (lf 188022797295686) (lf 3375389) (lf 139651399532616))) (node (node (lf 13356032135) (lf 16711606441) (lf 66527500755017) (lf 3482023)) (node (lf 118208171532435) (lf 1581121) (lf 62129856913489) (lf 136350046027806)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 140204578824415) (lf 109963377180726)) (node (lf 7449485359) (lf 14564384969) (lf 3309867) (lf 126459138850916))) (node (node (lf 95117487743109) (lf 12550824091) (lf 132506789388457) (lf 3506559)) (node (lf 10404369013426501148690) (lf 42336097181701) (lf 9445818464106941382832) (lf 14362001443)) (node (lf 127005338443943) (lf 16040845519) (lf 17248952513) (lf 126456722931776)) (node (lf 62126769446957) (lf 69825364418591) (lf 3277119) (lf 17047576702)))) (node (node (node (lf 1335443) (lf 12550824083) (lf 1062975421309026468) (lf 3162443)) (node (lf 10403111059) (lf 35738356211759) (lf 13429720636300764741676) (lf 12885426204)) (node (lf 8191210140077751713934) (lf 113812943986823) (lf 17114783959) (lf 1597608)) (node (lf 10994736881380318609442) (lf 1761491) (lf 3326217) (lf 16643981379))) (node (node (lf 1543577607) (lf 12819292339) (lf 9076870068535266394310) (lf 3514795)) (node (lf 3691175955) (lf 106115691307167) (lf 132507192058031) (lf 98966650126366)) (node (lf 53330676293649) (lf 12101532530700077023300) (lf 2105581) (lf 117659824472116)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3522845) (lf 14362173526))) (node (node (lf 4899020805) (lf 16711688361) (lf 66528037642313) (lf 3375481)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 13577312605488510992432) (lf 12080021539)) (node (lf 125906229469349) (lf 5436448837) (lf 9445881521099733975230) (lf 126456051843126)) (node (lf 4228243471) (lf 136354006221000) (lf 3211569) (lf 136354743648356))) (node (node (lf 113809185431687) (lf 35738222026781) (lf 136905372803273) (lf 10939924496)) (node (lf 12483518610) (lf 125907571875973) (lf 2023635) (lf 15301640227)) (node (lf 127005875298439) (lf 1712209) (lf 3187075) (lf 136352327729216)) (node (lf 132503030849705) (lf 140202699514015) (lf 3408193) (lf 132503030849705)))) (node (node (node (lf 872488965) (lf 12685058227) (lf 61029942616103) (lf 3391821)) (node (lf 7748434236364146507923) (lf 69823350956063) (lf 15906676909) (lf 14362001436)) (node (lf 53328528793629) (lf 127008023109831) (lf 16577650871) (lf 15302197348)) (node (lf 1925293) (lf 1728709) (lf 3277079) (lf 117661166649416))) (node (node (lf 4764917767) (lf 12819292311) (lf 9076870068535266164902) (lf 3457383)) (node (lf 3691175943) (lf 140200551866551) (lf 140203773452495) (lf 13087522846)) (node (lf 1335331) (lf 12101532530700077006856) (lf 140754267504828) (lf 12080472116)) (node (lf 15906218149) (lf 118211661586583) (lf 3211559) (lf 139652339056726))) (node (node (lf 110510650499207) (lf 136352328220840) (lf 128108608659625) (lf 3506553)) (node (lf 1543675913) (lf 565315) (lf 132507192107217) (lf 12885426211)) (node (lf 6641602578041397330052) (lf 7449747535) (lf 17249067257) (lf 136351656640566)) (node (lf 12819243183) (lf 53332690034719) (lf 3506485) (lf 131956831289446))) (node (node (lf 113811198828687) (lf 35738221912093) (lf 8855486620552901755048) (lf 105562780467216)) (node (lf 10478020867438799962132) (lf 47834058006599) (lf 1859795) (lf 1925155)) (node (lf 97318121824421) (lf 62128917192781) (lf 3260675) (lf 14362001475)) (node (lf 97318390276241) (lf 193520556818512) (lf 3522881) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4743fbc29905a5 0x1fee18183ae8ff3 0x1ff63ab844b0eb9 0x1ffe2d2865b0c61) (w 0x6aa400c2a70a91 0xed2401c2af0572 0x39c2d0858f0c42 0x201e1f283b4900b)) (q (w 0x202628b83f10785 0x178a405c66b0c41 0x8c42d0880d8cd6 0x2002408c0e3101f) (w 0x16f40a6480187d6 0x53600385750aee 0x151a2dec0c301c5 0x53c2504813894a))) (q (q (w 0x140c1d0822702ae 0x1c403b8084902b 0x202c2d0407786aa 0x39c40cc3b1102f) (w 0x162433685489037 0x31c118481d8c46 0x208628b83c6903f 0xf141e3851b064d)) (q (w 0x209633586689047 0xf161e284f70795 0xf2e05882f50751 0x1cea403c0bd100d) (w 0x1daa413c7430932 0xadc0d548298ada 0xf5439a42ad855a 0xf543b3482b8e8a)))) (q (q (q (w 0x55c20c482d8eee 0x199c2d8482f85e6 0x1de2418c62f0b63 0x18b2419c55f0ada) (w 0x20de33488358cd6 0x157c2944839880e 0x177632d85dc9077 0x101a41ec62d080d)) (q (w 0x1dda41fc58b0c6a 0x210641987f50ac6 0x210e31f864f0c49 0x1042422c2f30691) (w 0x212617988478932 0xeba425c8350c41 0x213e2c7884d8c42 0x18d2428c84b075d))) (q (q (w 0x21562fe88538c6e 0x19ba42bc3190791 0x20e42a448598b16 0x2176295853e90b7) (w 0x53c0ab87d30355 0xc6c1e2414f8286 0x218614d854890bf 0x1f02431c66b0be9)) (q (w 0x20342fa4865888e 0x21a616a822f10cf 0x74e0eb81d3045d 0x75e28685110f7d) (w 0x14fa325c66b0c95 0x2144203486b89fa 0x16d62c585b490db 0xd3c2e7862b0c35))))) (q (q (q (q (w 0x12ec0d5486f832e 0x126425d84e890e3 0x65c2c285d090e7 0x21d633385da8ba3) (w 0x1e6638487990035 0x6aa43bc31b0791 0x218c33442bf857e 0x196632d865890c7)) (q (w 0x19ac31d48798bf2 0x177c2da80fa8c77 0x173c0cb466b843a 0x192e32586688b9f) (w 0xec2334c1570325 0x18b4310c58f0c42 0x6a43ec40710f7 0x21f235fc6b30d7e))) (q (q (w 0x219c169487d87c6 0x9f42b6876890ff 0x220e3dc83549103 0x8b2442c12d0809) (w 0x14c4282422d90ce 0x21a614d8868910f 0x8ba444c29b045d 0xfe2445c29b10fe)) (q (w 0x10521fcc11506d2 0x189c1d7488d85e6 0xf8c11785e90b16 0x196c311488f8536) (w 0xebc448c66d0c47 0x183e32d860e9127 0x225e19e88958c62 0x14ac2a94899880e)))) (q (q (q (w 0x179632d85e49137 0x1524117889d8cda 0x21361f1884c913f 0x2286143828d0355) (w 0xeba41ac8350bc5 0x14b428248a387c6 0x1522453c217114b 0x9b416648a9906e)) (q (w 0x160a088c1150222 0x84c04f42cd8b0a 0x161610a85048b07 0x227a455c6370c4d) (w 0x101a456c3eb054e 0x215416948af8706 0x100a459c4031163 0x4d4201485190a2))) (q (q (w 0x22de12b871a916b 0x139a45cc3830811 0x100a0ddc4ef0376 0xf4429448bb9096) (w 0x162c31383b2917b 0x8ca45fc2350bd2 0x2306313858b0bd2 0x14bc0d548c3876a)) (q (w 0x230e06188c2918b 0x1cac17e83e30e22 0x1c4c4478710918f 0x1c62464c16305fa) (w 0xe0c43648cb87aa 0x184e31b861290db 0x16aa466c8c30e91 0x2d407345ab8b1a)))))) (q (q (q (q (q (w 0x23461c38406919f 0x1a469c3770811 0x17aa2bdc57d0af6 0x225419c457d8b1a) (w 0x5bc0d545eb8812 0x16362c685e091ab 0x1c9a2f0c2570e1d 0xe142f548d78706)) (q (w 0x23661c183368bd7 0xd3a2e5c5cb032d 0x193c32646198c32 0x137446dc6330c9b) (w 0x15ac3f948dd8812 0x14b42c248df8abe 0x7740c281ab02f2 0x6ee0a284ef0376))) (q (q (w 0x18420eec39b114d 0x18462d385858c9e 0x16942c486311171 0x238629b8412914f) (w 0x2222471c61101d1 0x239e2c788e58bc6 0x23a609a84070c5a 0x19e2475c5f905a9)) (q (w 0x1ffc20448ed80b2 0x23c624f841291df 0x23ce09a812b0d2d 0x15d62bb8575000d) (w 0x30c2bbc8c10765 0x16f440b83b291eb 0x21642a248f78186 0x123c46246278c4e)))) (q (q (q (w 0x2316061823290b3 0x169247cc1710e55 0x23f62fc88fb8cb6 0x22ec45148ff81c6) (w 0x14ac2aa490187c6 0x24161ec84029207 0x1c4a483c0bd0d71 0xf54192490984aa)) (q (w 0x1c6a486c2e51217 0x22f4486490f863e 0x143c294804f121e 0x2324395490f8862) (w 0x5bc0ba8903121e 0x2326287843503c2 0xe0c48583150e31 0x14a4172862d080e))) (q (q (w 0x242e218850f009e 0x242a487c05701d1 0xeac17e83e3109e 0x240c389872b026a) (w 0x5144648179047a 0x8f62878435009e 0xd8c393839d0375 0xeac172832506a6)) (q (w 0x14a421983d5009e 0x8f428784350862 0xf541b183248377 0x1fca11ec2e509de) (w 0xda4461889b07c6 0xb941ea875d064a 0x14a41d5823d05fa 0xe7647a8760847b))))) (q (q (q (q (w 0x223c09a886d0e9d 0x226c1ce83e3119a 0xbf4172832506d2 0x61411e83d50756) (w 0x13c0b181bb02e2 0x10c42878529086a 0x6ee13e869e830b 0xda444d87bf1116)) (q (w 0x24343a88737026a 0x13c0b183d10ed2 0x5c42948185086a 0x8f6218850f04aa) (w 0x8f41cec3d10e35 0x10c42878529030a 0xf44463871a830b 0x5e40f089030a52))) (q (q (w 0x143c0c28257049a 0x10c40278163028a 0x18b42044185886a 0x220434f423d8706) (w 0x1cdc3a881351116 0x213e1f181630ed2 0x26410c81a906a9 0xf441cb83c7110e)) (q (w 0x51428782e5063e 0x15b4427886d8866 0xe5c411484f87b2 0x90438d8319063e) (w 0x9060b8804f05ca 0xf8c4278171073a 0x163c426482387b2 0xe0c426c4070c5a)))) (q (q (q (w 0x1c6409a82fd109f 0x1c4a463c1711103 0x231c39348c98ada 0xf441ea871b1192) (w 0x5c40c288230ad6 0x1c9c4408712918f 0x1c6c1de88869103 0x15b421988810482)) (q (w 0x5c40c288230ad6 0x8e628788c70472 0xbf438981351201 0x5c411c83190e36) (w 0x101a11cc1850ada 0x142c3aa424189a2 0x2334447872d077b 0xc54446888305fa))) (q (q (w 0x10c40b182e50632 0x10ce2b688230866 0x1a74355838311d1 0x1cd2440c6950d2e) (w 0xb4c13e87430706 0x2394474858f0bea 0xc7c1aa48838536 0x220c3a8875b110f)) (q (w 0x208c44088f305ca 0x22060b1856d0ad6 0x1da2441c50b0ed9 0xb944408773110e) (w 0x22060c084330ada 0x223c3a7884f0eb9 0x10cc44088cd026a 0x58c17e82590302))))))) (q (q (q (q (q (q (w 0x15b411c88230ad6 0x7bc0a64239830a 0x8c28580b7017e 0x87407180e905ae) (w 0x162c2ed85a50bfa 0x18c431a85870b12 0x4d41c184070c5e 0x1ebc35780a904fa)) (q (w 0xbf446187bf0632 0x5363cd870b02c6 0xf6443688f50f7d 0x58c17e8761029a) (w 0x20cc2af874711be 0x8e447c81850472 0xd520a6c1850abe 0x9543954239862a))) (q (q (w 0xb9411c44338abe 0x161e17283548473 0xc7c38d83e31099 0x8e438c85870706) (w 0x1c4c3928727026a 0x534219825505fa 0x5360c2856d0ad6 0x10520c2c62d0805)) (q (w 0x23f4073423985f2 0xb1c2ae443385ae 0x163c2f182328b13 0xed442584068b17) (w 0x169630880e68b1f 0x4522edc0bd0d81 0xf8c39545e38566 0xb042ae46118e36)))) (q (q (q (w 0x208e127870e8c6b 0xb54419c8550811 0x21b61c1858e909f 0x9c6138826f0a09) (w 0xb52297c52f0c69 0x230c3d8422d845a 0x14ac2a983d90ea6 0x10d40a682fd02c6)) (q (w 0x10c428788bd0a1e 0x10c40b8871c8863 0x143c2944431829a 0x53421887cc886b) (w 0x18d60a687cc8863 0xea2440c8ff05ad 0x95438e4887872e 0x10c42af8634911f))) (q (q (w 0xfbc14f85488863 0x230e25285448c6b 0x10f232dc65b0cd9 0x231e287845b0816) (w 0x132a1cdc39b0791 0x102c21c48c986d6 0x18f632d863c919b 0x1ada31fc64f0c7d)) (q (w 0xbf421e465b8576 0x22441d848e582c6 0x23e624c853e91d3 0x23f63dd83030f55) (w 0x1102023c0470879 0xb3400348ff8a36 0x242e28a8438859b 0x102c22c851b0879))))) (q (q (q (q (w 0xafe16282be921b 0x14fa162c8630a95 0x128c2ae486389e6 0x17fe30085fe9223) (w 0x18d61f788e90c69 0x1552474c07b06e9 0x18f42a5491390b2 0xa2c14281aa922b)) (q (w 0x24662058436922f 0x21622ddc6010b75 0x246e2ad85570976 0x21640d582c10aad) (w 0x1564279855a90b3 0x5f60a2817c8ab3 0xca210cc1470431 0x122c264432985ca))) (q (q (w 0x131e24584c68993 0x1032193c2e5064d 0xb94192440d85d2 0xbee17182fa864b) (w 0x5ea0bcc14502f1 0x122c265417b828a 0x128624484a08997 0x57a0b0c14302c1)) (q (w 0x144445e415f8286 0x22f624588c88ab7 0x5a224bc485092d 0x5040b541698282) (w 0xbc616f82f082d7 0xc42186c2e10619 0xb84187431185c2 0x12c624384b0861f)))) (q (q (q (w 0x1da40ac4891029 0x16040034077802a 0x15e62bc80068b03 0x65a003c57f000d) (w 0x17240cb457f8b8e 0x65e2e681968b8f 0xd3a0edc5d303b5 0x186c1a745c98c2e)) (q (w 0xd3e30e834e8b9b 0xd66333861f06b1 0x16a20edc64f03b5 0x18dc2dc45a98c6e) (w 0x16de30085b68b73 0x17222bfc6630afd 0x19942bc45c98cc6 0x171e33285c68af3))) (q (q (w 0x17022cac6550b29 0x195430245c18caa 0x180632a86068ba7 0x65a003c647000d) (w 0x18ac2cd41978c8e 0x181631586088b37 0x17322c0c62b0b01 0x17cc2f845cd8c56)) (q (w 0x16b62f985ac8be3 0x165a2e2c5f30b89 0xd4400d45978be6 0xb9e173801a86a3) (w 0x6a171c2e30035 0xb7400d45f38dca 0xb96172801a85bb 0x6a174c2e90035)))))) (q (q (q (q (q (w 0x1e2400d46078e2e 0x185e3be801a8c13 0x6a30dc7650035 0x1e5400d461d8f3a) (w 0x18ae3c0801a8c3f 0x6a31bc74d0035 0x1e1400d46478f1a 0x1956399801a8c9f)) (q (w 0x6a331c6830035 0x641aa401b8d36 0x199637483548033 0xd52007c00f06a9) (w 0x1c043324015802a 0x10360a4840c86ab 0xb7209fc13f0be5 0x52417442dd8dce))) (q (q (w 0x17ce36a860685d3 0x185a303c6f90c11 0x1b8430d46098dda 0x186e386861c8c2f) (w 0x18aa30ec7050c3d 0x1b7431b461f8de2 0x18de37e86468c57 0x1952323c6f50c9d)) (q (w 0x19dc331464f8db2 0x6e347801a8cab 0x1e6203bc00900ed 0x1fac00780150032) (w 0x199614c881e8cc7 0x5c4333c51d0879 0x1a0e2be82308cef 0x21e4169469b8ce2)))) (q (q (q (w 0x1cd4181873c8dcb 0x118c25984e88dd3 0x155c0f282ca8e03 0x1cf238bc52b1136) (w 0x1cea399c743094a 0x1d723a6c74308a2 0x1e8a3b2c75508a2 0x1f7a3bec45108ae)) (q (w 0x1d3a3c0c44708a2 0x1cea3c2c6c10532 0x1cea3c4c5070a12 0x22e23c6c73508aa) (w 0xf3c1d44795826a 0x23261c1833e8f3b 0x15ea48ec52b0aad 0xf742a4491f816e))) (q (q (w 0xdec1bf834e9243 0xf7e1ef84029247 0x249625183d90aa5 0x167a04fc0cf013d) (w 0x125a065c0cb000e 0x100a24bc5cd0c8a 0x2dc118459f906e 0x249e1ee84028c8b)) (q (w 0x24a628b83f51239 0x1ae2495c5171239 0x1b42496c7610576 0xace49682b3056a) (w 0xa0e14181970bd9 0x158c1fa82bb1255 0x1e003859c8bdb 0x152a2cec3f50785))))) (q (q (q (q (w 0xb72496c2a707d6 0x2022497c0af0162 0xf3c33189318626 0xfcc3314933872e) (w 0x24de0518580926b 0x185a49cc4a50849 0x24ee00780150032 0x186a49ec0b5078d)) (q (w 0x24fe3f7800f002a 0x10224a0c5631239 0xa8c2a4494386fe 0x121424384d48547) (w 0x247e05f891e928b 0x1bac11983cf1279 0x8c249ec3970282 0x35442f49478176))) (q (q (w 0x2526412854890bf 0x98c15481970bdd 0x17be06a8876832f 0x21de06780d50f31) (w 0x252e0e581cf0a8d 0x25360e581cf0a95 0xf0a4a7c57f0ba9 0xf1a4a8c51b0632)) (q (w 0x226a4a9c397079e 0xb1c48e49558ac2 0x72c0e4823492af 0x1e00380ac92b3) (w 0x2b601e803f0851 0x4224adc5ab0cc1 0x15bc3b1407380e6 0x734084495d8f26)))) (q (q (q (w 0x256c29141cd8396 0xa4413982d292bf 0x258e01a82e292c3 0x181a4b2c385067d) (w 0x259e0078019002a 0x25a61cb83cf10ad 0x258a4b5c6130cbd 0x21e429149638286)) (q (w 0x35c121487985ae 0x24ee3b9893a92db 0x1dea4b7c3e70a91 0x2ec119497192a6) (w 0xa3424e885c92e7 0x25de00c82e492eb 0x25d24bcc6490961 0x5430f497b8ac2))) (q (q (w 0x25f63dc8019001e 0xf224bfc4fb0ab9 0x260628f831b01b2 0xf324c1c5ff05a5) (w 0x225c2044985872e 0x261e412854a912f 0xf12162c2c505a9 0x8c24c4c877126a)) (q (w 0x161419f498b901a 0x169e07383850b4e 0x80c0fd88031225 0xaec2ac49138ad2) (w 0x83409c82da931b 0xf3c1cb8950841b 0x263e1c4866292a3 0xea2400c89d1001)))))))) (q (q (q (q (q (q (q (w 0x2c057899185f6 0x2656296853e9327 0x21624cbc59f0a91 0x25d4495889b03ca) (w 0x228424e853e92eb 0x544b149998356 0xea400782fa9337 0x154c27d8438933b)) (q (w 0x267e23085650966 0x5342a984fb086d 0x1594230899f0966 0xf9c1ee85cc933f) (w 0xf9c1ee86189343 0x1fbc00c893e9347 0x261e4c3862c927f 0x26963d783f50d81))) (q (q (w 0x100a4d3c6710a95 0xfd435e49a990aa 0x157c42e49ab8f36 0xe061c08408935b) (w 0x80e10181fb0355 0x26be05a82fd0799 0x26c607487ff080d 0x25de189831b12ed)) (q (w 0x10fa4d9c98b0be9 0x26d618c89510a9a 0xf0a4dbc3970795 0xb924dcc31307e6) (w 0xa6c4c549bb86aa 0x10dc0f181789317 0x23ec47541e3887a 0xf0c1ec885a91d7)))) (q (q (q (w 0x26f6246840c90b7 0x26fe1a5802d0685 0xa6c4c585f505a9 0x270e05783a89383) (w 0x226c4e2c1e50991 0x20dc2a2492b9256 0x15524e3c403106f 0x14a24e4c4bb0592)) (q (w 0x89a4e5c50d0aca 0x1644b249cd874e 0x2ec14c823092cb 0xcdc0298310939f) (w 0x1041864311867e 0x253e4a781f4861b 0x274614b8165045d 0x160448f81670465))) (q (q (w 0x10924e9c5cf0b96 0x1dea1aec35f06ba 0xd7e17082df066e 0x27560448029010d) (w 0x10e21f4c3e9080d 0x14342a084370862 0x10bc1b583268863 0x275e429865e885f)) (q (w 0x27660998385080d 0x21c044802900e1 0x22e038808a8053 0x1c3a4edc50b0e3d) (w 0x1c24eec71f0a16 0x20c04481b9005e 0x1c61b48328805f 0x240a041c5070e3d))))) (q (q (q (q (w 0x18fc21241b98a32 0x193426a49df8c4a 0x1454259891293c3 0x11e02280469227) (w 0x214243dc87b0805 0x275c20348518606 0x27962b1890293c7 0x13724f3c80b0ff5)) (q (w 0xe1c46e49e9870e 0x12942a548dd83e2 0x136c46d840893d7 0x27864f0863291b7) (w 0x27b638c844f0e41 0xc0c3fd89250849 0x27be1bb8346924b 0x1c844f8c44b0e4d))) (q (q (w 0x27d6284870e93e7 0x10e24fbc4570e4d 0x101a0a6c437029a 0x104a4fcc12507ca) (w 0x102c20849fb8816 0xe5c1e449fd88b6 0x2c405785f293ff 0x280e1bb84ec9403)) (q (w 0x532502c3030769 0x281e287845b0816 0x10a24efc9df0769 0x192c26a48439086) (w 0x2826286891c8c97 0x155a505c2a10a8d 0x202c1d94a0d8ace 0x284618183b2941f)))) (q (q (q (w 0x151a509c66f0a91 0xf6c43d4a158c7a 0x28660a0822e942f 0x141250dc0c30765) (w 0x95c38a4a1d8816 0x1c52510c763143f 0x28963988a2384aa 0x38a513c0a901c5)) (q (w 0xa6c40e4a29826a 0x1e6c516c3e31457 0x286c2b6855f0ec6 0x11e438a4a2f85c2) (w 0x110c19b83830f26 0x28c62c282df05c2 0x18a2519c2e11435 0x12ec2ac46838d06))) (q (q (w 0x28de50d877e946b 0x236251cc5090e61 0x28ee16f82e108ae 0x28da51ec2510e29) (w 0x28ec3bd8a3f879e 0x195c32f880b0c26 0xb8451f4a4185c2 0x290e2838786947f)) (q (w 0x28d44cc4a458932 0x14ac3c886e70ac2 0x12fc18a8436948f 0x1e4400c4a498a2a) (w 0x145425985529497 0x228c1f1881c949b 0xb72528c2e1149f 0x1e1a529c019001e)))))) (q (q (q (q (q (w 0x6fc0af4a5582ae 0x215e28d885694af 0xea24b5c96b0a45 0xfdc2ac4a5985e6) (w 0x202c50d4a5b8972 0xa2c29f4a5d8cae 0x28e252fc49f0a56 0x55c5214a3d947a)) (q (w 0x291a530c22704ba 0x1e4437389990592 0x28542124a638a56 0x9a45304a65894a) (w 0x26c04a852101ea 0xb4c1398a6094cf 0x28da530c7630a42 0x195c520880b1042))) (q (q (w 0x102c446482185c2 0x1e2c520c157146f 0x115c22587150ef6 0x1e4c41085230886) (w 0x1e6c52583f7148e 0x25c04e82910536 0xbcc20c40f181e2 0x14f4523c77b1043)) (q (w 0x113c3c54a4b9476 0x104c179840b0ef6 0x292c3c984990832 0x110c38a8157044e) (w 0x17e432c860f0a46 0x141c3c380f114c2 0x1a64094878314ce 0x25451e87630e96)))) (q (q (q (w 0x97204aca390136 0x26e497822702aa 0x3dc13782691472 0x28f404a82dd0a42) (w 0x21641fb800e812b 0x3dc079819d0346 0x157c28687910dce 0x203c51440f185ba)) (q (w 0xbe41d480a104df 0xf0c05a831f081a 0x3c13883f3078e 0xf441cb80f701e6) (w 0x1e44528877f0a22 0x3c43cd829b05ba 0x14ac4e440f18f06 0x1e5c07887629497))) (q (q (w 0x28ca078c74b012a 0x17aa530c0c30d06 0x17ae16f82e100b2 0x2543cb8a1f01e1) (w 0x299e40b80e281e3 0x29a61e383690791 0x29ae28883d1078d 0x265a536ca670765)) (q (w 0x1af43cd81350532 0xf641f983f10f06 0x25c04e876314d6 0x155a537c7910032) (w 0x1af4286855f07ee 0xa4414d82990f36 0x29ce23b89ca94e3 0x298253ac12f0d31))))) (q (q (q (q (w 0x1dfc3c8801914e2 0x298650f876314de 0x17fc169827d1449 0x29ac1ec85490ce2) (w 0x1a64527829b0efe 0xb8414d878314ea 0x28963cd8097013a 0x2a4527ca67076d)) (q (w 0x94c39880c30256 0x1e6c3c183e305c2 0xfcc00c4a678a56 0xf442798791078e) (w 0x1a6407a8a670efe 0x28943b18097013a 0x25e530852d0a56 0x10d204ec55f1411))) (q (q (w 0x25c0784a0988ca 0x25604a87970e96 0x25e0a581eb0325 0x2022078c47d0e29) (w 0x26cc1694a25863e 0x299e092840294c3 0x2992537c1230805 0x119c38a4a6585c2)) (q (w 0x143c230852894e3 0x29de22d843494eb 0x1dea53cc2a7128d 0x11cc38a4a7b81e2) (w 0xf0c02683c694fb 0x103413880f694ff 0x2541cb85110022 0x3ca206ca7d0f22)))) (q (q (q (w 0x103419183c9021a 0x441cb83d114fe 0x2362086c511012a 0xf12206c2df05c2) (w 0xb5246cc0d50642 0x29fa53ec299024a 0x2a06288839707a2 0x129414d89150849)) (q (w 0x157c3c987630f36 0xd2248ac56b0ada 0x1e1c18d82f300c2 0x96422684450ef6) (w 0x14a42b5856d0f26 0xa6c5324a838a22 0x2a0c3c987630f36 0xf442b5856d0abe))) (q (q (w 0x2452532c74b0ab6 0x288c532491585c2 0x1c52511c10d012a 0x14a2532c43d02e6) (w 0xd9400a4a8387a6 0x12c1e9834b078a 0x3541e64a85808a 0x15341b783fc950f)) (q (w 0x29fc06a804b087e 0x14441e885290792 0x104a1fec4ff0646 0xff4532454d8932) (w 0x434511878b0646 0xf22086c511012a 0x29c429443fd8096 0x29962af8a238a1e))))))) (q (q (q (q (q (q (w 0xf8c2b68a2b0ec5 0x1e6c3c182e11146 0x1dfc3a58a651446 0xa6c5104a23821a) (w 0x30c314857d0462 0x1dfc17087831146 0xf640d688589443 0xa4c2c786bd0b8e)) (q (w 0x16fc3b181350cca 0xe0c38a816b04ae 0x1b9c25984c10f26 0x143c786e30f22) (w 0x8c40e8850f0836 0xb8450d86290afa 0x13ec21840058186 0x1e0c51880050aaa))) (q (q (w 0x8c414883d50ef6 0x23d431486250afa 0x28843cd80c31436 0x149c287877f05c2) (w 0x6b6511874b021a 0x14342a989c50aad 0x288617984108aa7 0x1d8c511c29b14a1)) (q (w 0x14a4286879b143e 0x1d2c086877f01e2 0x13ba515c3d50f06 0x128c34087930416) (w 0x10941bb83850706 0x294616f82e1066e 0x1d8c09a80c301cd 0x18a42d58335143e)))) (q (q (q (w 0x161431f8a3114a2 0x13c250fca330c4a 0x1643404a658932 0x29c622687930416) (w 0x164340838d0029 0x287c19c8a7114ca 0x112422687870f26 0x161431f8a3114a2)) (q (w 0x1dec38a8a330c4a 0xb7c3c882e11456 0x1d2c086877f012a 0xb7e3c181ad0f16) (w 0x1e6c3b183e310c1 0x228c44885650ae2 0xce617085650f36 0x2244340c3e31185))) (q (q (w 0x1e4c2af879b1146 0x1e0c16f82e10672 0x4343bf81ad0f16 0x115c4b5410d8e96) (w 0x15843c941ad9476 0xce63bd82df835a 0x161451d8a2312b9 0xce43cd88a30c4a)) (q (w 0x1d8a19cc2e10ef6 0x158c3cd4891947a 0x11d429b841892d7 0x1cc4167825d02ae) (w 0x141c3c382f30a12 0x1e5c19c88910f2e 0x1e7219cc74b021a 0x1e1c3cec2f3072e))))) (q (q (q (q (w 0xce43bf88918a0e 0x1e5c2d58a290142 0xb7c3cd4a1f821a 0x287c3bd82310536) (w 0x4343cb874b0afa 0x64c0b9878a943f 0x1c543bd8157089e 0x14405081eb1122)) (q (w 0x17d40738a2905aa 0x8c42f4880d0b52 0x141c3c38443026a 0x25c451d87929457) (w 0x26ac06a85170ac2 0xa6414d86bd0f36 0x142429187311456 0x25450f86150cc2))) (q (q (w 0x1e5c3a583390efe 0xfcc00a4a1f821a 0xc6c1e783c51457 0x1af406a81ad0ef6) (w 0x25742b1879b054e 0x1e5c518c7630f22 0x29960d6895c9477 0xfac08385b91425)) (q (w 0xf3c42f4a138246 0x1a6c538c54907b2 0x158c3cd8a130d7a 0x1d8c51d8a650ef6) (w 0x1dfc04a80eb143e 0x4343cb874b0672 0xf3c42b878a9427 0x148c4ae844b072e)))) (q (q (q (w 0x1dec5188a70943f 0x209405d86bd14ca 0x29943bd8a1f0cae 0x25ae3b1896b016a) (w 0xdd250fc3210799 0x13d41c6841109c2 0xf141e6813d0746 0x68c190807d0222)) (q (w 0x1e4424c80f7002a 0x1af42b98397016a 0x25ac16785410176 0x1e5c19c877f1426) (w 0x254008874b021a 0x44608687971486 0x1e6c28b82df12e1 0x1dfc50980b50222))) (q (q (w 0x28ac08687970672 0x1e4450980bb0d7a 0xce43bf874b012a 0xb7e1fb80148223) (w 0xb7c29f826914c5 0x1e6c3c9852b0932 0x9a63c88a23035a 0x1e1a19cc6570a45)) (q (w 0x141c221831b108a 0x28cc51f85230efe 0x18b4318880b0cb2 0x1e4451580f289c3) (w 0xe3403b48458022 0x1c543c9805d0416 0x4f41e7877b035a 0xc8403e8115078a)))))) (q (q (q (q (q (w 0x5406a819d04da 0x443c880f301ee 0x4343cb8a3d108a 0x13d44464077812a) (w 0x9a448e81570ef6 0xa44221871505be 0x199411885230d7a 0x15f432b87870e62)) (q (w 0x202c28385090f36 0x30c5198a230c52 0x28f43b180770efe 0x1e5c04a87910222) (w 0x1de3c1874b021a 0x1e2c19181731219 0x1f622b844f0f26 0x25614c812105a5))) (q (q (w 0x1c52079c20909e1 0x54529410d88de 0x4f624c89948223 0x1052088c7910221) (w 0xd9c2ac42698816 0x20344e7426d86ca 0x211614d823085bf 0x184c1af490d8186)) (q (w 0x25ae22684250c82 0x1614221840d0f05 0xa444a3440d94f6 0x128c44d89031356) (w 0x18ec49c84250f36 0xb84288835f0c1a 0xe0c20685e70886 0x1e2c3c180f10ef6)))) (q (q (q (w 0x179e3a5871508ce 0x143431d852b1249 0x228c1af879b0c1a 0x119c3c585e70efe) (w 0x3c43bd83830e2a 0xb84221840d0c4a 0x202c51940f18f06 0xf8c3cd440d8e96)) (q (w 0x30c09a80050b1e 0x281c12b876311ea 0x114c22687870f16 0xe0c206860d06be) (w 0x1e0c3a582e10ef6 0x10361ea8528800b 0xf8c3a586271465 0x14343cd84a50f06))) (q (q (w 0x14206850f0f16 0x1dfa002c71501e2 0x1607880050ab6 0x1d2c0028a2f0f05) (w 0x13442be89a681e3 0x22a44e08231080e 0x254442b83d9016a 0xa6c3c18135072e)) (q (w 0x15b43b1855f0f36 0x1dfc1e9874b000a 0x2a1421e45e781e2 0x119418c851103c6) (w 0x22a4269840691eb 0xf0c1ec82c5122a 0x1e0c09a84a50536 0x1e2c28883d3072e))))) (q (q (q (q (w 0x1e6c2b687630bce 0x1dfc3a580050abe 0xc4c08844d381e2 0x134e078877f09a6) (w 0x1dec17084a512d5 0x245614d85468bcf 0x4d420349258e96 0x13fc1e883c707b2)) (q (w 0x1dfc2888467029a 0x249425185850c66 0x1d8c1af860d104a 0x179c3c580f10ada) (w 0x1e6c269877b0706 0x1c543c180050abe 0x25ae05a8230924b 0xd7c30a857d124a))) (q (q (w 0xe0c2b687630536 0x1d2c26987830ef6 0xd7e002855f0f36 0xf641e1831f0b0d) (w 0x8c42be86710a96 0xe5c1e8829b0a22 0x249641c854a8b0f 0x161c05a83c707b2)) (q (w 0x128c1e88397026a 0xd7c2298787140e 0x1dec1c185e70f16 0x1d8c3cd829b09a6) (w 0x1d2c3c8856d0abe 0x1dfc28880050f06 0x15ac2ad400581e2 0x1a621afc47701e3)))) (q (q (q (w 0x95c3b18a290152 0x16ac06182550e62 0x1d2c3c18a330c52 0x3c43bf44d38e2a) (w 0x1e4c38a847909a6 0xe242774005800a 0x13c41b384e889a7 0x80c088810d0b0f)) (q (w 0x141c3c38499027a 0x143cb87910dce 0x179c1448a388bcf 0x1334002879712ba) (w 0x28fc4db45e78ec6 0xbe420c495d8e96 0x26562b08a4a92e3 0x25c43c349a78a2e))) (q (q (w 0x291429185070886 0xa6c16985f90cb2 0x9cc45089a70f36 0xb3c3c886e70136) (w 0x179c38a8155026a 0x143cb87830e96 0x110c11c87868137 0x143cb85230a0e)) (q (w 0x1e3c371894e934f 0x6c434c82771296 0x1d2c14d82d305aa 0x1e0c2f38135099a) (w 0x1e6c2b089748dc7 0x100c2f583d90dc6 0x179c09a87910dce 0x17fc42984f90f06))))))))) (q (q (q (q (q (q (q (q (w 0x14044d386610cbe 0x1c540aa88250136 0x26e405895d0ef6 0x203404d89cf0d79) (w 0x25c204dc5e70e96 0x1c543c38155148a 0x195c29185070886 0x26e00287970136)) (q (w 0x141c38a8a55044d 0x1d2c2fa809504e6 0x1af416f80050f2e 0x26c16e8213013e) (w 0x179c3a58077125e 0x234c1a54077872e 0x28fc18d847b00c2 0x89a04dc74b0f06))) (q (q (w 0x1e2c1d38a510a76 0x1dec280840b00fa 0x55c04d84130832 0x1e1c24c810d0e2a) (w 0x197c30988530a0e 0x179c09a80050f2e 0x18ec40580770f06 0x55c03e8a468137)) (q (w 0x1e1c24c87150886 0x26c03ec5230a0e 0x26e03b80050f2e 0x1dc04d865700f9) (w 0x19a203bc0050f2e 0x144450871503ee 0x58c08680e711f2 0x1e1c2d585610a56)))) (q (q (q (w 0x141c314879b0aee 0x1dfc51980c3145a 0x1e4437382e100ee 0x4d400287970e96) (w 0x1e5c51c87830bce 0x234c1a24077800a 0x1a6409582f309c2 0x1cc44978317074a)) (q (w 0x6b43bd81110a12 0x1e0c3a580770f26 0x1c5203ec0050f2e 0x1dec497807d00c2) (w 0x1cc403b8793035a 0x1e0c00287970a12 0xd1c18a878a80fb 0x1441bb84430896))) (q (q (w 0x195c07384090a46 0x18a440585ab0c5a 0x22443bf8a330186 0x44434c812b00fa) (w 0x1e4c0d6877b05e6 0x1e5c3c1874b00ee 0xf642034077800a 0x1e5c03b8a4280fb)) (q (w 0xbcc1a14005800a 0x1de189838908da 0xd2a04dc4bd09d1 0x4bc169409f862a) (w 0x4461b28344821b 0xf0a0aac3e50805 0x9b427641ad864e 0xb7627f841084db))))) (q (q (q (q (w 0xb7e20a8a570821 0x201a270c51f0485 0x14642c4453b85c2 0x146416382428b13) (w 0x17ae03283448bcf 0x25a2334c515086d 0x145421f46998a36 0xd40af46e38966)) (q (w 0x10a40ea8168806b 0x102c33b4169884a 0x1d2e1c588e88dcf 0x160a3bdc4570a45) (w 0x1f7a2c1c399015e 0x6e23c3c44f08ae 0x30c11841b9857e 0x1aaa403c80d0f1f))) (q (q (w 0x7fc0c948918152 0x1b9a0a8c06302a2 0xdcc26446e788be 0xf8c1d841e783ce) (w 0x24be12a86d291d3 0x204a4a7c8ab1435 0xe0c44b495d8ce2 0x25c61e789b692d3)) (q (w 0xb4a31ac0bd0c69 0xf641d8411d823a 0x23360ba88cc92eb 0x1b4a09fc0af027d) (w 0x126437b49a7848e 0x12644fd49ab8a0e 0x113c37b86fb02ae 0x115c381844308aa)))) (q (q (q (w 0xce64068338936f 0x290437b49c19112 0x26dc3694a138df6 0x288e12886d2936f) (w 0x24bc3834a2b8dbe 0x253e4a78640945f 0x23c2518c5111505 0xce41194a3382b6)) (q (w 0x28aa19cc4430282 0xa44494870b1112 0x148c330857d1432 0x30c05d86ef0d62) (w 0x1b6c0a084430672 0xce64978707134e 0x269c36d829b1455 0x296442f813e9457))) (q (q (w 0xf641cb83cf12e2 0x141c37585490dee 0x195c3388523136e 0x28ac50c880d0afa) (w 0x1c1c37789a70db6 0x22b4358413f925e 0x269c36d8141027e 0x1e7437b413f8de6)) (q (w 0x148c4db85070dd6 0x1ac41488928915b 0x24a60a089731432 0x2bc498801505d1) (w 0x22341cb83cf12e2 0x141c11286eb0dee 0x195c29188ad136e 0x4fc3858929101a)))))) (q (q (q (q (q (w 0x269c36d86ff0dde 0x4fe19c892f0e0e 0x39c02888d3068d 0xbf4179868d0256) (w 0x141c3758a1b0dee 0xce43798523136e 0x17a442988ab0b52 0x30c119880d0cae)) (q (w 0x1b6c4978707027e 0x212209fc141134e 0x240a112c6f70816 0x1bda19cc4b30a2a) (w 0x26ac36986eb105e 0x148c22189b7088e 0x141c11286ea8dff 0x8962918443136e))) (q (q (w 0x11443758a130da5 0x4dc20446eb8896 0x148c517482f870e 0x24f2424c80d0cae) (w 0x1bbc28b83f50f2a 0x1ac432f88530186 0x1b7c38382990a46 0x28ac38585630abe)) (q (w 0x5044248a190466 0x4fc37989a70db6 0x1b7c4e0870a8d63 0x15ac2b785610e0e) (w 0x1b6c0a086b10e06 0x1bea358c13f134e 0x1c1c2b986ff044a 0x203432b892f027e)))) (q (q (q (w 0x1b6c16781411112 0x1baa112c70b134e 0x157c381870708ae 0x288c36f82250ac2) (w 0x4fe09f86b10886 0x89614d889d0a8d 0x1512358c1411189 0x14542ab46eb87c6)) (q (w 0x1bfe1c284088df7 0xc92093c12701d1 0x552381c43906d6 0x12e426941558246) (w 0x212612b86d289a7 0x1b4a44ec3d514e5 0x12cc21848ad849e 0x7160e284a0918b))) (q (q (w 0x165e02d85971245 0x16a451480a90d19 0x1b5c35880c30bd2 0xe8c4fe46b1827e) (w 0x1ac445686da91a7 0x1ac642486df0de6 0x30c424ca2d11d1 0x11cc28586f6915b)) (q (w 0x24a625d89168def 0x2332497c3e31169 0x142438348cd8a3a 0x4fc36b86b10e0f) (w 0x231623088c48d63 0x4d4445827d0d19 0x4fc36b81410de6 0x95c36f824f0db6))))) (q (q (q (q (w 0x157c38541418da6 0x1ac4377855b0282 0x4fc36b86d30dee 0x4fe09f86d70e0e) (w 0x297a0a0c39714d5 0x158419c468d8ac6 0x10a622384288673 0x532358c515133d)) (q (w 0x1434506414d8a1e 0x1b5e2878a1c8da7 0x24e203bc3cf00ed 0x121424b46db888a) (w 0x1b7e28b892a892f 0x10fa377c51b1369 0x264a21dc43b09ea 0x1a4344443f8732))) (q (q (w 0x1843cc46f38e52 0x24c1cd46f78e52 0x4fc05389368737 0x1c2e00c899a8e0f) (w 0xeca40bc8171435 0x255a495c3030172 0x206407149378a32 0x24e6131822e9033)) (q (w 0x109249ec1cf084d 0x158c37d49578606 0x1f4c4b346fb8a56 0x14ac28c850492cf) (w 0x264e05c83b092e7 0x18b24cdc5070fb1 0x8ca4cfc409141e 0xf943df49a7818a)))) (q (q (q (w 0xf8c36849ab87d6 0x1eaa4d5c9ab0d86 0x1df63be87d508aa 0xed24dac5070fd5) (w 0x141c3e0484b9096 0x226a4e0c7cb136f 0x20e44614a0d8abe 0xa6c4d982d09427)) (q (w 0x17ae17a85ea9433 0x14a21f6c3ed0a89 0x15d2511c5110ad6 0x4fc2bc4575827e) (w 0xb3609f82cc8af3 0x16022bdc13f0af5 0x4fc2e74581827e 0x174609f85d08b9f))) (q (q (w 0x15fa2e5c13f0b95 0x4fc2e3457f827e 0x32e09f80ca8b8f 0xa0a437c13f10dd) (w 0x4fc0034283827e 0x65e09f8196800f 0x274a48fc13f123d 0xddc278413f827e)) (q (w 0xfac2a449d383d6 0x170c0b54a2b853e 0x111c3ab4a2f8b02 0x28dc3da4a398eaa) (w 0x10e251bc79f0f66 0x28ee205817108be 0x1f5a51ec50b0fa9 0x260c3384a3f8a16))))))) (q (q (q (q (q (q (w 0x260e092829f1456 0x6d60df81b509d5 0x15d602d85750b21 0x1d842c8c50d1419) (w 0x29061c184da9457 0x290e286850f0fc5 0x6400780150c8d 0xb341a74a458f8e)) (q (w 0x24a649489e4948f 0x206246ac14511a9 0x29460908a4b817a 0x5cc529c3230879) (w 0xf6c30c4a558a36 0x73c2584a5787c2 0x297e0b884408963 0x14fa531c5090fd5))) (q (q (w 0x28ea532c489091e 0x116421c4a3b8a3a 0x1864300830e94d7 0x29ce1918a8694e3) (w 0x288253dc5090e81 0x6b2510c48d0912 0x6b62888a81072e 0x1d024f7c2fd13dd)) (q (w 0x1c94128825714c6 0xa242b18a6494c7 0x2a0e18183369503 0x123c1cb851f0a09) (w 0x1552542c20f091a 0xd42084a878a2a 0x3ac08940358826 0x2a2606283b08227)))) (q (q (q (w 0xeba4f2c51513c9 0xb1c3654a8b85fa 0x123c1ec83e50aba 0x28b41da4a8d8916) (w 0x25242fa4a2d87c6 0x104a547c2d51293 0x6a40d287d3029e 0x1d040a7c48d0912)) (q (w 0x1aa20d2c5090a0e 0xfd42ae4a9184fa 0xa6414d86cb0fde 0x2a4e245848f0522) (w 0x2a4c14d85170fdd 0x26b412a828e9527 0x298c24481a9033e 0x1f1a0d4c1a50fd6))) (q (q (w 0x1ee40a083d9116a 0x17f405a80c310a6 0x1d0454882d11432 0x1dcc3ad829b03d6) (w 0x1fbc127825514c6 0x6960d287eb0352 0x6a618580c90765 0xb520d2c1a50e49)) (q (w 0x64439242d1826a 0x13c1fe4191834a 0xff628587d2834b 0x22ca45ac24f0e49) (w 0xb643e38773026a 0x28342aa83d90522 0x2994139848b0a1a 0x95c39242d9891e))))) (q (q (q (q (w 0xf8c51887b8891f 0x1f743d484a50a96 0x1f9c246814d1172 0x1224245819109d2) (w 0x17f441288530f8e 0x299413982d30bea 0x1d6c24787730536 0xb6616c87ef116a)) (q (w 0x1dcc16c81350f8d 0x21fc3c742d9891e 0xa6c34d854a8913 0x1d6a43fc3e30186) (w 0x1f74252887f116a 0x1f9c246848b029a 0x1dcc2af87ef0ad6 0x22d616c87c7091e))) (q (q (w 0xff2506c2550e49 0x283650687411442 0x1f742af8a130fdd 0xe0c2478773026a) (w 0xf642b587e70f52 0x22d43dc8a0d035a 0xb643e3814d0a4e 0xb661a9848d0916)) (q (w 0x170a1a9c80b1421 0x227a245c1690b02 0x21fc1f18a2d0846 0x20f2246c0c30536) (w 0x188c3fd448f8706 0x149e1f186eb0cda 0x230a311c9a905ad 0x22e2375c3031126)))) (q (q (q (w 0xff43a047dd90a6 0x1c9416c825508e6 0xff6024832685b3 0x1022013c027000d) (w 0xb644da474186fa 0x53e0a78a7a90ff 0xb643f587d308de 0x14c2bc85d68fa7)) (q (w 0x1f4a449c1f500ae 0x1f4e39287e710fe 0x1aa23f3c2950a8d 0x30416646a98256) (w 0x6cc26a487f8172 0x11440a7489f89b6 0x1f4c0a7c7250886 0x230a45ac2d90fd6))) (q (q (w 0x1aa420149a9904a 0x22d4291865f10a6 0x22d616c87eb0f8e 0xf8c3f785191519) (w 0x30c01c8232936b 0x16543ca805a8073 0x1f4c3c8848314ae 0x20bc01c8021116a)) (q (w 0x30c3b980e301ce 0x26d43f7875b1502 0x16ac2be88b507c6 0x214c35489430cc2) (w 0xb643f585230cbe 0x254a241c7d30f8e 0x145c3ca87a912d6 0xb4c1398a650ae6)))))) (q (q (q (q (q (w 0xf6426682cf1526 0xb6435487d3116a 0xf2c09c808a8b2b 0x1ea434383cf00d2) (w 0x102445c8377070e 0x2a043f783eb0d96 0x2a143ad85950ee6 0x67c24187b9072e)) (q (w 0x17fc45a87250322 0x197c42986610afa 0x1f4c16c87eb0a46 0x1fac53d87c70d52) (w 0xb643f5814f05b2 0x171c2df408b8fa6 0xa542e7414f82d6 0x58c11a4191853a))) (q (q (w 0x7440ec8426833f 0x120e372852285b3 0x2241b680750651 0xa2434b4595868e) (w 0x1aa615d86fa8d0f 0x8d2365c4d50fc9 0x5742f942358846 0x1bee13e821c8dcb)) (q (w 0x1062392c1770879 0x105a3adc49908da 0x99c43847738a7a 0x6f427a891b1136) (w 0x11b43ad84110286 0x22c29588f90932 0x146415a8940837b 0x102c2598a6a8f23)))) (q (q (q (w 0xad42ab47a98a2a 0x1cb4397852b0a32 0x1d1c39785630e8e 0x1f1e22c84108f73) (w 0x1f1a062c0c50461 0x209c3a187c78816 0x200a3e9c73b0e7a 0x22c0d547eb8116)) (q (w 0xab604582ac8357 0x245a15fc08b057d 0x22c45047ef8116 0x216604588589007) (w 0x52007c08b001d 0x22c00c40158116 0x21c604589988033 0x80a450c08b1339))) (q (q (w 0x22c48942038116 0x244e0458976916b 0x6e247ac08b11e9 0x22c38541b98116) (w 0x235604588d48e17 0x1cf2045c08b1251 0x1adc39787470d52 0x245e007864e8d53)) (q (w 0x18aa48dc2970b9d 0x18da494c00f0032 0x254e0078019002a 0x245a1a2c0690689) (w 0x106248bc019002a 0x25ae23781530936 0x25de00780190be5 0x28d24ccc9c910b1))))) (q (q (q (q (w 0xb240d5499d8592 0x2b60568168936b 0x173a134c45f04d1 0x10624e4c27504f6) (w 0x6f2506c46f0932 0x128c2ac41bd8ac2 0x28660ab82689427 0x28860fb82010355)) (q (w 0xaf616182bd0355 0x2474481836f07f5 0x28c61fb893a8587 0x3c00c80150035) (w 0x25de00a8976946b 0x6aa494c0151251 0x7440b542ab8556 0x3164d380c514c7))) (q (q (w 0x269e31b84690ced 0x13a2155c2b10555 0x1d0c39d882708de 0xba44d386088563) (w 0x34c0668798934f 0x1c0e381843c94cb 0x22f421c4a6b88ce 0x54e0a988f094f7)) (q (w 0x1bfa478c4b70871 0x210c50d46ff826e 0xf94092887a9087 0x12f42764a81818e) (w 0x200c29e81f7097b 0x12642378412950b 0x23de18188f6951b 0x26b2329c5ff0ca5)))) (q (q (q (w 0x12942934a918942 0xdec184858e8a4f 0x48c43d4a9387c2 0x129c0b28426952b) (w 0x194e32982d4894f 0x2a5254bc2bb0da5 0x7b416a4a9587ca 0x20d641a87949533)) (q (w 0x168254dc4c50ab9 0x102c546435386a6 0x2a7e1fb8662953b 0x2842510c2c11441) (w 0x27414886838d06 0x2a8e02980e49543 0xd241a683630651 0x2a9e251843a954b))) (q (q (w 0x11d40ac82f70831 0x291e1828a469553 0x299a555c4f50829 0x4dc46e4aad87ca) (w 0x65e0e8819691bb 0x74609983870811 0x2b605685c114ad 0x2a9a535c50f14d5)) (q (w 0x7c416a4aa785fa 0x193426e4aaf826e 0x2ac60f782d689bb 0x2ace0b3830b0aed) (w 0x246a4f4c1f113d1 0xb24481491b8526 0x27aa55ac5150982 0x127c42e4ab7853e)))))))) (q (q (q (q (q (q (q (w 0x85447881aa9573 0x147415e82430a02 0xf8c49b87f491e3 0x2aee1f286cf07b2) (w 0x281a55ec3850679 0x1a42ca4abf917a 0x2b061fb89288b2b 0x2b0e0a18a8d0e09)) (q (w 0x2aca460c8c10761 0xbf42bb40c98192 0x15de21c843702c6 0x2472559c68d0fd5) (w 0x2b16295855506de 0x2162563c2730439 0x247416488031572 0x2ae624e87ea90b3))) (q (q (w 0x13a2564c33910ba 0x22d425983391572 0xbdc0ae8414916b 0x133e26785449573) (w 0x22ac316866f07fe 0x128c27443ff9016 0x1c2c1c484f09597 0x13ec20984110406)) (q (w 0x2b3624c88f9027a 0x10e24f2c4c113c9 0x55c54e4acf8982 0xbdc0ac8268953b) (w 0x1c7c439872a84d3 0x21ce53d843c85ef 0x29ee3a282510e51 0x1fbc14587eb13c9)))) (q (q (q (w 0x2b362368acc93cb 0x6400780150c11 0x2b4e122871095a3 0x2b563ea844b0f9d) (w 0x2b3a56bc13d0405 0x2b3e28a81ab11aa 0x13a256cc2c10355 0x24da56dc49d036e)) (q (w 0x4a43504add953e 0x2b86004815e95bf 0x21824dac2c11369 0x11644fd4ae3904a) (w 0x2b962c686fa93f7 0x2b42264c4c91205 0x2b142644ae787ee 0x99e133828e8993))) (q (q (w 0x2722147c54309b5 0x524561454383da 0x6b61e881ac9587 0x29c245ac5691169) (w 0x59449e4a7185c2 0xe00180c4927b 0x2a52062c44912ad 0xa441184957817a)) (q (w 0x1c5e42c8716952b 0x16f2574c2c110e1 0x924388480f901e 0x20de41b840695d7) (w 0x2402576c24f0e59 0xd1a20ec9c7083a 0x55c5464aef862e 0x4c402c80e895e3))))) (q (q (q (q (w 0xfbe1f78ab695e7 0x12e42698a210ab1 0x8cc21083b29443 0x2bde061880e95eb) (w 0x14ac55a8ae90671 0x4a40714ab58ac2 0x2bee2c585a095f3 0x1c5e2af850d0e2d)) (q (w 0x4dc1c38833155d 0xfdc1648a9a9067 0xce40f087a89537 0x116c25f843095fb) (w 0x12ac16244318816 0xb4440385f495ff 0x2c0e01c80e69603 0x17d42fc880d11f6))) (q (q (w 0x2c1e061887a960b 0x20ea53ac56b14e9 0x7b42e8483b8a1a 0x115438f4b0983de) (w 0x27dc38c4b0b8e32 0x127456d853e93ef 0x158419c84b3057e 0xa6c3884adb8a56)) (q (w 0x1cec223873c961b 0x1f0a588c509161f 0xa442a5486590ca 0x10ec28084a30486) (w 0xec417e80b5087a 0x147440588251146 0x5fc3804b1387c6 0x12644fd85610f52)))) (q (q (q (w 0x7560ea8a2e82ff 0x1ae2380c95b01c5 0x1e923d4c6dd156a 0x1f3a4adc455088e) (w 0x256e4ad87a3089e 0x52438684b31215 0x3c174490b828a 0x2b52517c0150032)) (q (w 0x85456747818f02 0x1d0c225873c956b 0x1e9258ac50915ab 0x1ca258bc7ab0896) (w 0xcd44264b198ad6 0x101a199c3e30666 0x202c31c88a3065e 0xccc07485a10b56))) (q (q (w 0x248c41f432f87c6 0x64457f85ce907f 0x2bfe05c8818909b 0x150c13a827b1099) (w 0x34c066864e84eb 0x2c6e29b8410909b 0x234a58ec2f3081a 0x20da469ca750932)) (q (w 0x4d41d5872b0c22 0x20dc2188976906f 0x234c25187270706 0x1c7458e814d0e32) (w 0x102c394850f08b6 0xad4562483793ba 0xf8c1f286a8856b 0x1ffc0714b1d87b2)))))) (q (q (q (q (q (w 0xf9405e8407163f 0x1c4412687129643 0x3a241bc729106e 0x27d441b495f92be) (w 0x1f4c1798734906f 0x2c8e28385090f12 0x45608a80790fdd 0xb52525c3e51495)) (q (w 0x150e0c882d30a86 0x2c96205845d1119 0x1fd255dc24f1575 0x128c56e83af0c4e) (w 0x1b9c51d86cf05fa 0x93c3bb87d714a2 0xf8c43d46279576 0x90c55a857290f7))) (q (q (w 0x2f436782bd11e2 0x1c240b8851d016a 0x1b9c0a982fd14da 0x1f5c09a840b08be) (w 0x142c313824f0eee 0x93c3e54627906e 0x1d12313c8370c4e 0x189e41b8627049e)) (q (w 0x28ee1d18a0d0779 0x16042a182751561 0x26c431c80570bfe 0x9d609a8383080e) (w 0x1d724d8c8530805 0x141f182751476 0x2e43a487590e5a 0x12fc4944a3b8182)))) (q (q (q (w 0x1d845608a2b9456 0x28ae515876094a3 0x14a40c08a3b14a1 0x143c233840d0e9e) (w 0x1a5251dc0bd0d72 0x82c0c9814b15ca 0x2bcc074867d00a2 0x4d420186390b56)) (q (w 0x143c233840d0e9e 0x29441f182750eba 0x2e406086b91476 0x1d643968005017a) (w 0x119c206874f0e92 0x24145154a3b8a1e 0x16ac405863911d2 0x4d451d80e30b42))) (q (q (w 0x2c941de4a2b8e92 0xbcc1de4a3b8302 0xddc33e8069069a 0xd363ae840711a2) (w 0x872528c27d0d29 0x14452882d7012e 0x17fc2d5858d01d2 0xf5451d834d0c72)) (q (w 0x1406082750e9e 0x2bfc3ae84670eb2 0x20643b083e3026a 0x157c2b5876107c6) (w 0x1d4c3a481351456 0x20dc313875f0e5a 0x92c12b875e812f 0x1aba04bc837012e))))) (q (q (q (q (w 0x18b213ac6a1125e 0x1424397434d9626 0xd361a6892e8c4f 0x245a515c1710e8e) (w 0x28ac49b8a3b87ee 0x28ae09a8a4b0d6e 0x1ce2528c1ef0321 0x28ae31385091456)) (q (w 0xcbe291832f1645 0x4d41978b130cad 0x158428487390e8e 0xcbe0b8841b099a) (w 0x29b620581590471 0x334283864f0e76 0x54c3c440cd81a6 0x179c2808215159e))) (q (q (w 0x4d452586b7019a 0x15cc28486d90e72 0x28ac0b88521065e 0x25c3138837012e) (w 0xba41728676819b 0x9dc13f85ce81a7 0xb4c52882d6842b 0x9e414085ce865f)) (q (w 0x179e40588e884f3 0x20dc066845f0f11 0x33641b824b012e 0xacc28a8ac11281) (w 0x6544e442b38ec2 0x1ae20cac543065e 0x142439642b38566 0x1ce204bc097019a)))) (q (q (q (w 0x201c2d080cd9452 0x30c284872f0536 0x33606180cc8a87 0x1dec3c4817f0e85) (w 0x1d1c06685a90cbe 0x5fe2a185090e5e 0x8cc1d9840b11c9 0x1684406880b0f12)) (q (w 0x1cd428a80cd08d2 0x150c284872f0e8e 0x33604b80c302fe 0x5fe39c8b1d0761) (w 0x82415884b50e15 0x1d0c2058a8d0ade 0x141c3bd87890fa6 0x4ac39c42b18836))) (q (q (w 0x19842d580e30d26 0x25c06185090562 0x202c0bf4543819a 0xb3c061841b0cae) (w 0xffe1ff83b082ff 0x148c5918739163a 0x33416780c302fe 0x150c20d80970a12)) (q (w 0x2b14525865a82ff 0x1a4c39c89170256 0x5fc3a385630a2a 0x3364fa80cd0a12) (w 0x1f04251840b0aed 0x143c233850b0a8e 0xa6c2be87cb0ce2 0x5fe06188451452))))))) (q (q (q (q (q (q (w 0xfe22a1c0c30c41 0xa44535804d0092 0x20740b1840b118e 0x142c1d888c10eda) (w 0x1dac1f181230d76 0x15041d5817f0eee 0xcac06180e30232 0x2114474876a8093)) (q (w 0x1242d0880d1016 0x12604b80cd0186 0x30c57c8a290d41 0x96e114825a82ff) (w 0x25d404e43f9812e 0x21ba310c7cd0aef 0x196e1ed83e10e82 0x9ec10e81af05ad))) (q (q (w 0x1432d83b0835f 0x22ba13dc0c30452 0x2743f2865b87b2 0x6bc13d87ed0672) (w 0xa5c1498291026a 0xa4406186210f1e 0x17f431c83f90f1e 0x16ac43a880d1016)) (q (w 0x5fc2d185a10b52 0x1dd213dc0970092 0x155c19c83d9115e 0x203431c878f0522) (w 0x23cc07185a10b56 0x1dac3bc850f0a56 0x12413d87771082 0x12604b80cd0186)))) (q (q (q (w 0x286a0bfc17f012d 0x172c2e0816b0082 0x1f2c09a81af04f7 0x168c43a841b0fd2) (w 0xa4c2d485fd1016 0x2034119878f052e 0x334061817f0b42 0x1fb413d43f9812e)) (q (w 0xa4c06188450466 0x6bc2bb878f052e 0xa441fc8621026a 0x202c2fe878f108a) (w 0x16842d48875101a 0x30c20d817f0b46 0xf8c2a1417f812e 0x168447980e284f7))) (q (q (w 0x1dac21a884104f6 0x5fc3bb882d08ce 0x25c06680c30092 0x5fe09586ac8093) (w 0xfe63e580c301c6 0xfe42bbc27b0b41 0xa4440743f98f96 0x198c3e58ac50256)) (q (w 0x21043fa85150d5a 0x124167825707f2 0x12604b80cd0186 0xfe614c81210911) (w 0x1d0a137c0c304dd 0xa4419c891d0cb6 0x157c41d882b04de 0x16ac13d86390e8e))))) (q (q (q (q (w 0x1ce409a8a290b42 0x143c23382570e5e 0x25c06180490e8a 0xa443104049819a) (w 0x2034405878f108a 0x962137c0c30b42 0x188602480970452 0x33602480cd0e51)) (q (w 0x38c32dc12b0d21 0x38a2bbc5770186 0x2b240958727114e 0x15dc39589e50d22) (w 0x15b406186d50e3a 0x33431080970092 0x15de232840c812f 0x15da33bc50f0e32))) (q (q (w 0x25c33b45778a1e 0x1884066856d0092 0x25e22b84d48093 0xd5400a801905c5) (w 0x142435640cd85f2 0x1c2e0b88b128c43 0x188602480a90c41 0x1c2a407c1350905)) (q (w 0xbb4523483788c6 0xeba176c33f067a 0xc1440243af85c2 0x180c178480580a6) (w 0x1d7c1258728914f 0x1dec1c189e29183 0x5c4234834c91cb 0x1d0c47287350e1e)))) (q (q (q (w 0x24ba1a6c13507c6 0xd3438788370c5a 0x1cbc39c87450e5a 0x92c387434d8c42) (w 0xd36310834d0e5a 0xd3241bc0c311d1 0x9ec32b425b84b6 0x23a41ff852291d3)) (q (w 0x106c3a18739163a 0x2c8a1ffc2cf0186 0x1ce2158c41b0562 0x1334158865704f6) (w 0x18843a2870f07fe 0x1a8212dc34d04b6 0x612158c6950e16 0x23cc158834d87c6))) (q (q (w 0x119c02480a90d42 0x228a158c25b04ae 0x2a434843ff85c2 0xac615880490e17) (w 0x1a82474c24d0eb9 0x1a5a497c0490152 0x30c42480a904ae 0x12412d892f0e16)) (q (w 0x208c39642b18562 0x61212dc2b104b6 0x1a4c095825b04f6 0x96e158873907c6) (w 0x273a158c5090fe1 0xe42ba48238afa 0x241a497c0050e22 0xe2c1ba49078186)))))) (q (q (q (q (q (w 0x1aba4bac07b062a 0x278e12d80490152 0x28ae3bc82570e55 0x1642385c24f0e15) (w 0x292e25f8a4787ee 0x294652580a91469 0x101c34b88230c71 0x1aac348838304ae)) (q (w 0x1a2c1f281230d3a 0x27242dc81cc9047 0x207c58084890bd2 0xce445a82910d2e) (w 0x20142c0882308c2 0x1a5434e812307ca 0x1a3c35386a10d16 0x1c2c5288907000a))) (q (q (w 0x2a44f1855f0aee 0x188402480a50156 0x1dec4eb8794839b 0x16e44ba87348b73) (w 0x1aa414888330cf6 0x245c25f83f70aba 0x1454295841b0e86 0x96c3a38739020a)) (q (w 0x2932082c1cd0e8a 0x41429585611476 0x4160e6825b0e8e 0x41435b89570e71) (w 0x292c48b4105839a 0x124c1ac46218e8e 0x114c1768619065a 0x41c39d80f901da)))) (q (q (q (w 0x29c14884310af6 0x1a4c16189170146 0x18bc31885bb0c1e 0x101c18282ff0c72) (w 0x1cfc1d583830b1e 0x15dc39a85150e62 0x48c05e87470abe 0x96c31086b707ca)) (q (w 0x73402481050e72 0x201c31681548093 0x2b6c148872d01db 0x1243a184610672) (w 0x41439c86210d6e 0x96c0e686d90e8e 0x58c55388a28093 0x202c41288890a96))) (q (q (w 0x3e614d83e3101a 0x1e62082c1f10cf1 0xd9c00a41078a12 0xb0e28587c084b7) (w 0xad2176c5d112f1 0xb7452c42b58a32 0xb7624c82f308da 0x65a0b0c161044d)) (q (w 0x2b220cbc2330502 0x296c4bb428193ca 0x280c20043058576 0x9b41fd432d8a7a) (w 0x2062136c5590a7a 0x30c09583598152 0x6ac25d826c87f7 0xa1436c87eb0406))))) (q (q (q (q (w 0x1d52101c2890516 0x23e43c442858a0e 0x10061d582030a56 0x23e420082510105) (w 0x80e1d582030a56 0x10063a382510e55 0xeac13681f70e25 0x28143b3426d8976)) (q (w 0x13a4316846d1016 0x126413681df065a 0x47c1f285070eda 0x12ec35d80c70d2e) (w 0x1dd4370872f1006 0xcb6283876c84db 0x200c136876f15fa 0x9b639787750dc2))) (q (q (w 0x9b429588f90659 0x944182426d8eea 0xcb615d8a5b122e 0x12ee3a182510e4d) (w 0x273420b432d865a 0x24ec1608a5a8aef 0x203433245d190e2 0x1a2402c87ac8c1f)) (q (w 0xa2c3f5808a8c43 0x1fac24e89ac8117 0x13b2145c50d0116 0x6de1b2849d036e) (w 0x6760cc819d0595 0x291a317c2671521 0x11dc20646658972 0x16962d2833c8d53)))) (q (q (q (w 0x5e41d2800902c1 0x240a0b0c1e11006 0x18a4251857d152a 0xc0c06183b513be) (w 0x1ad20f0c71f0892 0x1b541ec83e51332 0x2b140ef82f68893 0x11ac47c89771006)) (q (w 0x1b5422481e1081e 0x1c644bd850d0a56 0x25da0efc50d0d52 0x14040b086e306d2) (w 0x11844628a750672 0x8a44bd87210d62 0x88c1d1841882c3 0x126423588f91396))) (q (q (w 0x231437e41e18a56 0x7840ef81610292 0x24220b0c72b15d6 0x6dc44d41df84a6) (w 0x6de25c85190372 0x296a0f0c3f71339 0x142439c42238576 0x82404d87ee85ef)) (q (w 0xda64a784248137 0x2c5a224c5090f71 0x141c3ea44618f0e 0x1b8e04980b28d63) (w 0x2a4137c26f01c5 0x1ce2385c0c30252 0x1dac38e870b04aa 0xcb4101470b8d42)))))))))) (q (w 0x296c0f08ad8865b 0x20161fb89768f73 0x207e2ac899d15d1 0x207a411c3f712a5) (w 0x25ec29581b91582 0x373 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11438305440071300866067),(2,1491011),(3,19949194611137382822494212),(7,1687685),(10,1687687),(12,1687699),(13,80273342496796),(19,20856405592772658119983110),(20,7674638262766329274510),(23,7674566192526900969608),(26,71335183677961894102401192),(28,1396163716931723271),(35,9076843046387410083975),(36,15503622231),(56,1035950524204638342),(57,389327891109150983242244042177918649106438),(59,1085493418707771593),(62,1585389670891126816),(65,15302197369),(69,9408947495604309172386),(74,1441187618913443871),(75,111225640025578960065265737),(77,5192893616968946760687558669443234),(78,140204444467390),(79,70126220906302428560302216),(86,3991977687542609293825567331096167787627200535),(98,13208364209366677250121),(100,56630687752199),(101,212945636025492529259076435972),(102,15369617605),(105,574474000446768720772995268740),(118,436896996771946527),(120,136905372795095),(121,77380144848956864553558185),(124,1022608598670229528097451417655),(130,756683909819277361),(131,1116972980930379829),(134,11806353092076257116189),(136,67405584369311056089612424),(137,8191210140627843072027),(138,4503172834296785021528260092280977),(142,11806208975238779363357),(147,1261023839924658184),(158,1153054011127464123),(159,51509735027119074660969475826635653124),(160,136904097587350),(166,9187550532977523703905),(167,32040297616812779986280454),(168,8560068465856640852101),(169,1044961022799356073),(170,193520556761119),(175,810742502202318980),(176,633900564638531598842468245591),(180,108209708009455643145977862),(181,1324114368627269638),(188,819750800968704134),(189,1035923583082487942),(190,1035927981128999046),(191,136347495702561),(194,226505905651744),(200,14905541226988472623148),(202,1000352270494138392211066626080),(203,421971072472991200474520751224708365787158),(206,864796144030818462),(207,1396207697866973206),(210,9076770979996205637767),(212,1540287703248461831),(213,102266259734690),(214,9187514498681872695496),(215,96725429056282854917668884),(218,8892402627796626940069),(219,77380661380295181387358370),(220,633902378027517733114232430646),(221,963817603619856437),(222,9408924971011048808644),(226,131957302001805),(230,127005673316405),(232,193521630584849),(233,170427993677839),(234,33551454927356013437829124),(235,136905774579798),(237,128452426897000134244352014),(238,1108009767577018515),(239,16711589952),(240,9445881516149314019487),(241,609136625549358428175966994566),(243,131957436235919),(257,633902378027315058483864985652),(262,77380144655278989489987729),(266,14905446628856040898589),(268,837769598330101906),(273,9445881516149314166943),(274,1400689310483095607),(278,19647332212727234408218646),(282,93695846661227923003334678),(284,1044961022799282309),(286,1855545175393771552),(288,106389641590200916993515552),(301,16040730759),(307,864796144500637868),(308,1040457421494231173),(310,348491516764020500307617859336957835272244),(311,616523156993816361039915302932),(312,1108009767241474203),(314,1585406712650145820),(316,14905446626656480772125),(317,1860056471602651191),(320,9445881516150924779682),(321,32038784983802034472189980),(322,125356540370998),(325,9408961006403191300258),(327,911162256478245234053829091376),(337,1720444882952609823),(341,869299743725289634),(342,869299742987010207),(344,136355548889141),(345,8523265056845909639198),(346,1153061706232504503),(350,860288145685758111),(351,1148522920622260386),(353,15301607477),(354,38387453479834795660148768),(358,1842008532686258180),(360,1441205211435089968),(364,1612345848116011055),(366,1085493418774831252),(367,70126147164355531113824388),(369,887298196832829572),(370,896305396087570564),(371,950348591616016516),(372,124804368744580),(374,277332120402588641210264829996),(376,1459221259950268420),(379,12080586848),(381,125357748953220),(386,9445881516148374438047),(390,12027664488512367419431),(391,12027736546106405347334),(392,6653437518339196800118881595760708),(402,963883583378350214),(403,1035941177416278150),(404,1035945575865442438),(406,633902378027315038142295892020),(407,1000352270494138392211066683424),(409,38387269025916952812716041),(412,140203907670206),(418,65289669010057028514947217),(422,1855552871975280672),(423,15053020595190753755202),(424,932334193106534532),(425,1265568125979009046),(426,1687715),(428,3468379728164182794262),(430,1612345848116158543),(431,136905372655817),(436,4058752127208035762231),(448,1585320400316006417),(461,9076770979995400183955),(462,136903761657942),(471,188022797295683),(478,125356539822133),(482,999917878962077846),(485,972892981723308165),(495,1585320401255530527),(500,12986944721041146249247),(502,1720444884026613847),(503,115457101755155196991250463),(508,391848905736118303),(509,3579091736497073070109),(510,1035941177416278159),(511,1540300898059345987),(512,139650929770548),(518,1153058410315186377),(526,38387269052944049544814624),(532,13208413748962578186278),(535,1076488417469587590),(536,1148554809681158351),(537,2398346971950310670344),(538,1153058409375654104),(541,1071984270166769830),(543,1026939475719528595),(548,8191165085937320853558),(560,1080990367828877417),(577,4464580475937247166496),(580,3210026236890128506912),(581,7261360160767892067384578992553988),(582,4685936918815998222391),(583,15200626076827186176032),(587,32946918338680239438708780),(592,131957302001836),(595,13208377720715449131055),(600,13503521126143398363185),(605,131954348261428),(606,77380144848943670346776751),(611,1144046262788341934),(612,77380661402831324217589934),(613,1144046262788145326),(615,14093884491596227657809),(617,77380661380308926490812592),(622,15680241428791619616816),(624,7932955736241568268438),(659,4685981958111478079561),(663,9408947493956987871391),(669,1540284404713676831),(673,227055460081719),(678,1085495068914892964),(681,633902378359608698477062373582),(684,1153061708313116862),(685,140754200363223),(698,21763099804354644795244548),(699,71335072983965762309210276),(700,1769950938648330244),(701,1787965337157812228),(702,3547447),(703,1751958533056086060),(704,1823994134176776196),(705,99516138307731),(706,3481929),(707,9445818463007429746864),(708,9408965508355497320607),(709,227052842434582),(710,3547445),(711,29319919505397767626555414),(712,140204444598494),(714,315820256148460409418912161107197832716433),(715,153825244086824920865449173164300229984260),(717,3318031),(718,77078097771412606093410463),(719,210562987048992),(722,31435023117833409923301384),(723,257520847316015649066422771720),(724,3514649),(725,3547417),(726,3350811),(728,3416349),(730,3514653),(731,3547421),(732,544997683828957249),(733,3547423),(734,1261055728110796820),(736,3252519),(738,3350823),(739,1769972931565568044),(740,14352044320389790793794),(741,1783483730447679532),(742,14942340130748496445506),(743,1819512527466643500),(744,42540468498609103616566822840793555008),(745,3252549),(749,900806792731754519),(750,3449141),(752,136902151143476),(753,67102504256071074493677710),(754,3449143),(755,1860056471602651158),(757,7969930299079226695813),(758,140202162528415),(759,74356907868128918866485383),(760,3350847),(761,92368775725188),(767,3547457),(768,3252551),(770,3318087),(771,1026900988382969956),(772,900800198816596040),(775,1860034479222349855),(776,1144031964371361887),(777,3514697),(779,864771401797632064),(780,14610298737421724516418),(781,1143994578694602878),(782,1080944183911415920),(783,963850593599782998),(784,1117002668415320073),(785,3579091724402780667936),(787,105565196853312),(789,819735405523927094),(791,631424684523279032526239596716),(794,69824827367455),(795,1035908187637710950),(797,3383655),(798,3137895),(799,3481959),(802,170428463505427),(803,80273342496864),(805,14130714927699797540944),(806,3481969),(807,810728206269186100),(809,1661864000788758560),(810,657604719426961424),(812,3449209),(813,11275083809),(817,16644685944),(818,1148554810352066719),(819,8560329705973257527462),(820,9408911461862038323398),(821,148568824309665231264286933004),(827,1153058409308029000),(832,14093884491596093464663),(833,3800421132488084480022),(835,103915996053532),(838,140203102052525),(844,127008023060630),(845,210560637919254),(852,1153058410315260105),(856,131956697145456),(863,711649014467035166),(869,111230030337156604477898832),(873,9408965514402811355326),(875,9224493560170953719986),(877,13208440776058035019846),(879,77380661375804228358561998),(881,98966181159044),(882,8449424029661579591814),(883,1040457421293019305),(884,8486403092793753395252),(885,4685981958111276752969),(887,77682892794679637919211686),(889,1117003217701371920),(891,9150490364358582894712),(893,11363487112520337170452),(895,1585320400047841297),(896,207260089499668),(897,609136625549358436973267959942),(899,1823994134915096582),(901,1121501866774683703),(907,5172631012289934469583091386458274),(914,74357498236005667501957255),(921,8855473082259450224692),(928,1585320400316342304),(933,71939277553794800009076881),(934,8855464075059792781364),(941,1085493417768157348),(946,8855464076159304409142),(953,1031448572636668068),(957,206716307120201),(958,1080989268317249641),(960,1080990369707925609),(962,7379517371482253041727),(963,1080990362527146057),(964,15302295673),(966,8412616116501197168692),(967,170430141284407),(968,140202632290487),(970,1585329197751541825),(972,1116972980930379896),(974,125908511432852),(980,77077913371507719519256606),(988,77380661380295180246335647),(995,1085497268072390852),(1001,7231934386406568001588),(1006,1932106369059069984),(1011,1720444884026400827),(1013,1148524020670759074),(1015,106115557081250),(1019,11806208974138932199455),(1020,11806208974138932191261),(1021,1540287703718486089),(1022,8855473083358559150134),(1023,2892057),(1024,1400689309610598431),(1025,103915996954786),(1026,140202699194527),(1027,227054990114871),(1028,9408812373322977894598),(1029,3383639),(1030,3383607),(1031,4464580493529634553916),(1032,279253415614398484),(1033,1720444884228038718),(1034,72544293883936524698296489),(1035,154487222747191),(1036,423386195876298772),(1037,423386195876298760),(1038,188574767759422),(1040,1062977070777835684),(1041,1148544363783250022),(1042,3383679),(1043,1067452075250319412),(1044,141303955062848),(1045,977380083239551028),(1046,977386680309317696),(1047,1585329197751476241),(1048,2892061),(1050,1400681613029351489),(1051,1540300898059345975),(1052,1724931989905735712),(1053,140204444549336),(1054,1855536379099480096),(1055,8702163913194689032935436039241760),(1056,141295700869184),(1057,3837386685926659776550),(1058,1396185707835744278),(1059,1085495068914892996),(1060,4685909891719199383574),(1061,1589822351347335190),(1062,6752319066331931508788),(1063,3579028674008131698720),(1064,3800466180030908145696),(1065,3514721),(1066,2892097),(1067,8523368657784919367830),(1068,633902378211944663995945074847),(1069,40878142403238244656329589621535522848),(1070,140754603049148),(1071,8191327264457543114887),(1072,1720444882952658999),(1073,140754066178236),(1074,1035953266741813344),(1075,2629943),(1076,4685765758937796493344),(1077,140753327587507),(1078,279803768798001336046537932822),(1079,262470492037476332793191841836),(1080,77380476912842898882805922),(1081,628947897750361596845895303334),(1082,3416373),(1083,9150553421901131186296),(1084,4464580475937112850464),(1085,572010484828733462),(1086,4685909891720205828118),(1087,1842020080779714564),(1088,2398346971950310670356),(1089,125357210992693),(1090,12986944728737794727953),(1091,118761685811348),(1093,4685765761687045324832),(1094,1044961022799585444),(1095,16711589984),(1096,131948911960085),(1097,2271810634803806764752605657825289),(1098,2892105),(1099,31435650338658765257310216),(1100,257520848090832965900962103304),(1101,1153061708850118878),(1102,140204444623049),(1103,13577312605488242360365),(1104,8412688190593614545044),(1106,1108009767241474226),(1107,1747451636101980164),(1108,194072325898302),(1109,3514711),(1110,572010484829003831),(1111,12987016787982039982112),(1112,1589806406750928928),(1113,3579091724402914983968),(1115,136903560536150),(1116,1585329197751541792),(1117,188572754493472),(1118,1144046262788087982),(1119,3210048754887929675798),(1120,136352394838070),(1121,1720444884228038750),(1122,1148554810352263394),(1123,1121523316177813670),(1124,99136086640987943144554504),(1125,136903761657928),(1126,8781695141208258961583),(1127,153941761589256),(1128,12987016787982039646225),(1129,136905372786917),(1130,1040433780048076967),(1131,1080956276055875657),(1132,8191327264457945768071),(1133,34156213156237183216386080),(1134,4169450606599229415441),(1135,141303955308656),(1136,1157552662952820900),(1137,180871810416648),(1138,4464621025928227135520),(1139,1860056469454905382),(1140,1121528261563514934),(1141,1265547233580154912),(1142,92368641007625),(1143,154487893917728),(1144,4888635188480499354405059534512278),(1145,12885696545),(1146,75264155684704446714396840),(1147,3800421132487614529556),(1148,1153058959735431356),(1149,3449113),(1150,8855401035659521876039),(1151,8781690634858913120422),(1152,572010484829044768),(1154,193529012559904),(1155,100066162040855),(1157,1085495069048594558),(1158,1396185709312221239),(1159,1261048029985800197),(1160,9408965512753543889007),(1161,968384434159239300),(1162,1720444884026400823),(1163,13825900596),(1164,9076870068535266418886),(1165,14905446628856175190060),(1166,1153061708849987774),(1167,1787965339640979460),(1168,1720444883154198590),(1169,123314603042287727034376258),(1170,38387453493361538668937248),(1171,1585336894333083680),(1172,13825916982),(1173,1540287703248609299),(1174,14093884489946423025695),(1175,6287997638084412191396031828664324),(1176,9408812373322977894601),(1177,1148554258851373176),(1178,1117015317564088440),(1179,1153061707239055519),(1180,1396149423549374502),(1181,13825998912),(1182,13208337187765825708079),(1183,17047339134),(1184,1148553159809441982),(1185,1585329197751574560),(1186,1657386792460812368),(1187,170428463505439),(1188,176480139853886),(1189,210015244132399),(1190,1720444882952527919),(1192,127008492937417),(1193,15436726374),(1194,1148553161084879070),(1195,6510272543),(1196,1396146124343336982),(1197,1035953272043544681),(1198,1945624865596563518),(1199,544992731664121864),(1200,1441256896803119136),(1201,108312969494662),(1202,12101532540045925842961),(1203,15302508644),(1204,34155991763769906499420168),(1205,1085493417432424617),(1206,74356870862035935812698271),(1207,1720444883154100286),(1208,118210990350469),(1209,1148542163887775922),(1211,1687720),(1213,140203907260589),(1214,14362984534),(1215,9408947493957323702462),(1216,7969961829224622252167),(1217,572010483352567839),(1218,1108007568553853078),(1219,1589840494832894014),(1220,74961370777929633565278328),(1221,1860056469454905366),(1222,9445881514501053358239),(1223,1117025212766429304),(1224,8412688190593211465860),(1225,188022797295635),(1226,1148553161084362911),(1227,572010485298741280),(1229,139653278580857),(1230,9445881516150320652447),(1231,3579060207452397240342),(1232,122408425186410819356295234),(1233,119688342092277903713206338),(1234,8228216240753963761694),(1235,490279570148915054280358805576),(1236,1860056472676524126),(1237,1144031963700273247),(1238,140204444582076),(1239,9076798001593969074199),(1240,235851754487840),(1241,176475777458198),(1242,1148522919883980959),(1243,15301812320),(1244,74356907868128919269482655),(1245,927850934444277892),(1246,15436906723),(1247,8560262142083443769477),(1248,16644866144),(1249,972892981387763859),(1250,1080995317645164735),(1251,572017632325910560),(1252,14905446628856040955950),(1255,170428664832031),(1256,1396172513696210991),(1257,9445818463007428714545),(1258,7674638256168252850309),(1259,3088737),(1260,1585320401457192977),(1261,15302197301),(1262,15302295720),(1264,13023910283277224443984),(1267,1860043277261791305),(1268,111225344855152483302383633),(1269,14093884491596093440062),(1270,1035937876733272169),(1271,8560194581487600410695),(1272,1080956277666685031),(1273,1080990365681393769),(1274,12080971897),(1275,1080973873006977129),(1276,12986944724889504325663),(1277,1085497268072390820),(1278,1121526065091354820),(1279,1108004270018969750),(1280,99517077823622),(1283,1121527164602982497),(1284,1153058409308422345),(1285,1720444884026351671),(1286,1085493417432391844),(1287,227054990180374),(1288,1540287703248609302),(1289,1153061707239112815),(1290,197370860912702),(1291,436899197472735254),(1292,1040457421158785193),(1293,188022327394359),(1294,9224480049372071608498),(1295,74357129229057803783684231),(1296,42540468476323463933257597833727721631),(1297,1121528813937426647),(1298,9408879927867479834831),(1299,1261037034869596182),(1300,1261061226339942420),(1301,139654687866944),(1302,38386973832966430800666646),(1303,1859790),(1304,1148540513412177984),(1305,1044961022799421613),(1306,1687580),(1307,70125593482758460514418760),(1308,8486529194685113376822),(1310,131956697071669),(1311,136354743648309),(1312,111225344864159682557190192),(1313,136905774579814),(1314,1687648),(1316,9408884439714182586569),(1317,1148554809680978079),(1318,9445881521099398504670),(1319,3468379737510031573012),(1321,74357498236005668642668679),(1322,8560329705974398263431),(1323,119687567288493311217205314),(1324,1031443076018151572),(1325,9445881516149314142367),(1326,207263780880439),(1327,74357719596934552016576681),(1328,2398355985748178763798),(1329,1324114369768120326),(1330,9150409306713055330424),(1331,1585320401457127455),(1332,9076770979996205965462),(1333,616563963369094323334083297414),(1334,1044962122512277637),(1335,193520556818463),(1336,262474119257666047147497807878),(1337,74357461301979076927676551),(1338,136905372786904),(1339,1153058409308528856),(1340,170432825581599),(1341,136352394838068),(1342,11806353092075787255839),(1343,9076798002144061571207),(1344,436896996973273119),(1345,99135754595085519656919108),(1346,633898145569524365858163728546),(1347,9445881521099197178046),(1348,1540282755446136851),(1349,188029843783767),(1350,1085493419445657764),(1351,4685896368825487982624),(1353,34155954870289456265691158),(1355,9408965514402811355295),(1356,11806425149670294937632),(1357,9408965512752537133215),(1358,1085494519158710441),(1359,1148554259387900024),(1360,631424683858633238186994098198),(1361,1261048029314711559),(1362,574473699433001609407595872390),(1364,1062975419631083653),(1365,1112516666678870180),(1366,1585320400987365407),(1367,11806425167262682431505),(1369,1148543812014432418),(1371,115457101755155197461012511),(1372,8560320698774204096645),(1374,99135754568056224639754248),(1375,628948804444721803116825395297),(1376,1148540512741089334),(1377,125905424113776),(1378,1153061708849864894),(1379,1387212592636002324),(1381,9445818463007429492847),(1382,77380144817414623725060258),(1383,631419546256495266526410383522),(1384,13826064456),(1385,106115020161078),(1386,8855473082259047522356),(1387,77380144817410225342914722),(1390,9445881519995993972856),(1391,6442983457),(1392,810742502202318983),(1393,1860056471401144375),(1395,1148540513949048904),(1396,5192928283521619089315592613937311),(1397,136901345738806),(1398,1121495274603593780),(1399,70125372315538792245166215),(1400,1085493419445756073),(1401,1261048032200392721),(1402,103374595031311085921034262),(1403,391847256132943892),(1404,1261043631737978900),(1405,154485075001366),(1407,423386195876282387),(1408,3579060199205523349552),(1409,93702081588658444687294471),(1410,11843201538727830798343),(1411,436900846740365344),(1412,15089945617330784911409),(1413,1026930677478531177),(1414,819747499681521727),(1415,8486529193585601749044),(1416,1035953270701367401),(1418,1080990366486700137),(1420,141303418781816),(1421,1157552662952820932),(1423,194065949966356),(1424,3579060207449847095316),(1426,127008962584740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c25c80c515a1 0x7f401440c58372 0x4ac35241b98332 0xc142848202903f) (w 0xcb2101c7130e56 0x26742e84305899a 0x14ac266826d1462 0x9b610d83050dc2)) (q (w 0x1a52196c12b0d1d 0x2ba22e8c6af126e 0x7862958a5b03c2 0x1cac38786b512ee) (w 0x26c432f48338daa 0x27d2451c3e31113 0x2b5c56548b58512 0x1c3c2218289138e))) (q (q (w 0x18c432c85090a46 0x4ac36a84990806 0x1c4c348820307c6 0x70401442038106) (w 0x21743954029810e 0x1c44307862c810f 0x20cc4bb81b7155a 0x21c28486d50e56)) (q (w 0x2b2c2a240878932 0x209432c85230886 0x188c316863103d6 0xa20e0c3e30806) (w 0x200c03f838d03fa 0x1a3c51a868b0ce6 0x49409781370d26 0x70613981c10232)))) (q (q (q (w 0xbf4179843713d9 0x148c22189010822 0x271c31884a30cb2 0x6aa311c3e30806) (w 0xe3403d815b0372 0x28d434586730aee 0x4bc09b86930d1e 0x13f43118119024a)) (q (w 0x23e409e84f309f6 0x80c28480870382 0x6aa043c0830932 0x21c38e413783fa) (w 0x100c08f86b4810f 0x13142ac83d907ee 0xaec35a41b98572 0x70608c811f05b6))) (q (q (w 0x1d3a0fec12b0b79 0x4bc34842038186 0x7660ec84d68573 0x1a4a262c8b50e25) (w 0xba43b945598d0e 0x5400780cd0032 0x135c1fb8a128b7b 0x70408f81eb0d6a)) (q (w 0x17c4154878e823f 0xf6c1f28923094e 0x98408f84030812 0x214c32681b90356) (w 0x197c32e857d0c76 0x27c429186610cae 0x2b1438885150e42 0x1a442488977056a))))) (q (q (q (q (w 0x1cac559868d10ba 0x1b5439187270e26 0x20c04384c50e2a 0x2344010892e823f) (w 0x214c07381fd1512 0x197c2be85ab1016 0x8a41f186610cae 0x133c43e41b98186)) (q (w 0x148c1d888ab0cde 0x1c9c47280c30372 0x1a4456981b987c6 0x47c04385090e1e) (w 0x1c9a08fc7130cb6 0x222429141c1810e 0xaa6429840884c3 0x28c49744c58cbe))) (q (q (w 0x30c0fe80e7014e 0x102449b83830e22 0x1a4435a812f07ee 0x1cac4178977155a) (w 0x214c33085ab0afa 0x70408f85230cbe 0x102c52489768383 0x1cac4f889f70e42)) (q (w 0x20c04381c10886 0xae41f182608383 0x128c28e8436899f 0x18b407c89c70e22) (w 0xf8c4bb8403062a 0x27dc39082b90816 0x704267844313e2 0x21e0438083023e)))) (q (q (q (w 0x1c7207cc3170691 0x7bc48d4087810e 0x1caa08fc2d705a6 0x70609785611146) (w 0x29c074801f01f5 0x1b4267c5b70b56 0xeca036c2650202 0x914024410190fe)) (q (w 0x6e438889a90e42 0x184439585230cae 0x15bc39383ab0ac6 0x2c6a0dcc0870e26) (w 0x27c439084d78816 0x1c6417981b90886 0xeac2b1861111ca 0x21c389856f0e4e))) (q (q (w 0x135a0dcc6910106 0x135e4fb872105e6 0x17c6389856f0e4d 0x6e2343c38b12ed) (w 0x27c426b41b98cb6 0x196e1ed840289af 0x9fc10a849703b1 0x148c0e0872683b3)) (q (w 0x148a0e0c1b9010e 0x1b44074497898a 0x7b40f7821510de 0x16642e686610b6e) (w 0x197c42989430b92 0x764168406d8a46 0x1c8c2e6806d10f2 0x250c33085ff0e2a)))))) (q (q (q (q (q (w 0x193432f8853105e 0x9841f085230cba 0x20c207865b0382 0x148c32f88530372) (w 0x7060dc82b90d22 0x30c388851d0c45 0xccc4f6840b1036 0x1c820ecc1350656)) (q (w 0xbcc208840b083a 0x1cac09a81d90e32 0x15840e084430372 0x135c0418499010e) (w 0x7042218083010e 0x135c2b086108373 0x20c0e084430372 0x10020dcc0870756))) (q (q (w 0x1d0a0e0c56f060a 0xa5c54c41d98a12 0x173415cc11f042a 0xcce28387a2860b) (w 0x1b2a079c56f01e5 0x1b1a200c485090e 0x85408f441d8a0e 0x10244e9887889af)) (q (w 0x14ac2b088f904e6 0x158c4c645998932 0x1a364eb85228c47 0x1e4435d45998b32) (w 0x11bc2cc468f8d72 0x27e1c5809e8b33 0x24a2365c9430609 0x11ec49b86dd1442)))) (q (q (q (w 0x4ac34547738ac2 0x206e0618a268f1f 0x20ce20383310769 0x21f63b882510e7d) (w 0x20ce3a08a571065 0x16c201838114ad 0x15ec2bc85931066 0x1a4a02dc0210146)) (q (w 0x21f402d869704a2 0x1407180e70072 0x19ca1c0c0c30452 0xaec2b182db040e) (w 0x4cc2ac878f0d2e 0xe0408c812b0246 0x15f42d5880b10a6 0x148c33086570cbe))) (q (q (w 0x1b2a103c1b90a12 0xb6e11480050cb6 0x1f942cc85070fa1 0x195c40581b900b6) (w 0x16ac073865f10a6 0x28d21c0c5230cc2 0x1a2c355856114b6 0xe0400386450522)) (q (w 0xe4010860f000a 0x28a407386570afa 0x30c29186610b56 0x1e10382290a12) (w 0x16c2ba83831289 0x214c32b880b0146 0x8432e864d0cbe 0x13141c185968703))))) (q (q (q (q (w 0x1c41783810d4e 0xe4010826107b6 0x140618a2901ce 0x214c33085ab0afa) (w 0x8a410385230cbe 0x1d1a003c207026a 0x1de412882078a12 0x195c40583b107c6)) (q (w 0x1c0dc80c30a46 0xc3c30285c28703 0x16c13a430f82d6 0x20dc07387ed0072) (w 0x214c09a80c31452 0x197c2be85ab1016 0xe0429186610cae 0x1e1148005000e))) (q (q (w 0x16e23a82f3068d 0x1cf213ac24b0d2d 0x2a2c02d43818a12 0xf640038448898b) (w 0x2442224c26107c6 0x146416384250a56 0xb84002879b0d7a 0x21e416c821485c3)) (q (w 0x19842ff806d05a2 0x173429186570c76 0x20bc24b837f0d26 0x1adc49b85610e86) (w 0x142439687470e7e 0x197c31d885305c2 0x1c22485230cae 0xf6c1f083e307b2)))) (q (q (q (w 0x1241c0826107ca 0x1126128874885b3 0x91c3b04519848e 0x1dcc06287548b27) (w 0x18ec1ec85610b32 0xb6428c85230cae 0xf9435c86dd0372 0x1b434a40c5800e)) (q (w 0xf6c1f0827310f2 0x197c429882f0eb2 0x3143ae85190a46 0x6e416c800704c2) (w 0x165e23a888c80db 0x38c1d689430159 0x165c28082270142 0x55c03685b90e9e))) (q (q (w 0x3143ae85070eaa 0x18ec33085ab0eb2 0x148c32f88530cae 0x1c16c82610a32) (w 0x6e416c82470372 0x6e413083e30b26 0xb82036c2d9000e 0xebc29d83ff07b2)) (q (w 0x148c32b880b0c76 0x55c592406d80da 0x2b63a785070eaa 0x1d843d485b90eb9) (w 0xf94159874905b2 0x9841f1806d0eae 0x6e43ab80ad000e 0x1b603682d9000e))))))) (q (q (q (q (q (q (w 0x1b2056c5070f9d 0x1b60dc82d9048e 0x1b409580070d29 0x4d413a81b8800f) (w 0x1e003806d0256 0x1cd4566809b122d 0x110c36c8b0f104e 0x15bc22784470896)) (q (w 0x1c02481b90a12 0xe040248007162a 0xb5a036c6270092 0x23e4139840913a6) (w 0x17fc2b0852b0932 0x26e32f88530cc2 0x3163ae84570e9d 0x245c13384f51589))) (q (q (w 0x23e4179896b0822 0x142458788270e6a 0x110c0dc852b0ac2 0x1334024806d059e) (w 0x986003844f088e 0x1424396848d0e8d 0x112c0ec806d04c2 0x1b600380490702)) (q (w 0x6e4224856104d9 0x986128876c83b3 0xbcc133c2510ecd 0x6e41308157141a) (w 0x1c227844704db 0x7ac14c8b0084eb 0x259c0f084d30d8e 0x1c22186f912b6)))) (q (q (q (w 0xd9444d41e18ac2 0x16f427a8a850972 0x55c5788ac311f2 0xace2b0852b099a) (w 0x6e415981e10ea9 0x9d400384470836 0x111c42487d883c3 0x12343d742d98186)) (q (w 0xb640ab8a0d05e6 0x9d4003844f0372 0x28320f0c06d03c2 0x28e43a7815705e6) (w 0x6e420d844f03c2 0x1dba0f0c06d000e 0xcd413642d984a2 0x18b407384070a0e))) (q (q (w 0x1c1f1827b0b42 0x7043bc426d8186 0x764224821b04da 0x2b20e0c06d0372) (w 0x1f8a056c1b90566 0x2b606180ad1092 0xa441ec88070309 0x14ac2b08339149a)) (q (w 0x141c54e87d883b3 0x6e405681d9115a 0x141c54e8754815b 0x7840e080ad0eae) (w 0x1dd2056c06d0372 0xb6422581c184a2 0x786283826083b3 0x115c13342618372))))) (q (q (q (q (w 0x7640ab8b250382 0x1b400381b904c2 0x1a8a0ecc0ad0383 0x18b4203837b05b6) (w 0x11443e885430bea 0x1041874261800e 0x8c411983b3052e 0x30c020c80b101a)) (q (w 0x18b436586a284cf 0xf841ed82670bea 0x1ac422887d104c2 0x1e043be841b0656) (w 0x10841da4261800e 0x30c0c2880b0b16 0x20344058af484cf 0x14e4113426d8b42))) (q (q (w 0x1fcc16dc0a110b2 0x1b3413683e31452 0x112c13383d907ca 0x110c1798aab0832) (w 0x165c0a480c30a02 0x1c0dc846102ae 0x10602085a084cf 0xf8c51482db0fc5)) (q (w 0xf841f286c90082 0x30c1338b0707b2 0x106455585010292 0x11843c382f30b2e) (w 0x9840ab80070886 0x205428240418372 0x145456782870422 0x1c143f982678a56)))) (q (q (q (w 0x1bb413387ae84db 0x104c456826d08ae 0x28642058b251466 0x6e413081570082) (w 0x1d3a020c0070886 0x1d9450c845705e6 0x76402087fd0eba 0x1c0dc806d015a)) (q (w 0x2c440034041800a 0x3cc1c7867280db 0x82c1c78594815b 0xbcc05686bb0cfe) (w 0x4cc40f844f0d3a 0x1b424c812b0246 0x1c22181b90756 0x9d416c406d8232))) (q (q (w 0x1b602081b900da 0x1b40248a9d03c1 0x1154351406d8372 0x10409a806c815b) (w 0x10602081350382 0x1b63b7844f0ecd 0x3c00a82e90821 0x13a41b38019019a)) (q (w 0x1264104856f01e6 0x91c125862681e7 0x12208cc0410372 0x91c3c441c1848e) (w 0x1eba0ecc0410372 0x1cd20f0c7e3089e 0x1424130c73d089e 0x54174426d800e)))))) (q (q (q (q (q (w 0x158442e81b70032 0x60412141b78932 0xaf4426850109ea 0x81c28486350d6e) (w 0x25ac3ad8411036e 0x110c13682f31552 0x126408c8041000e 0x6e426681d91586)) (q (w 0x12402081b9048e 0x4660dc8041048e 0x1c0dc82471629 0x122003c1190082) (w 0x1a08ccb2502ae 0x1e0dc80410382 0x1c1c10a40418e3a 0x6e600389b6836f))) (q (q (w 0x4720e0c2510db1 0x8d42a3411d84fa 0x15f4061829b14ba 0x76632b88250cc2) (w 0x8d6060830b0769 0x4a457c870709ad 0xc0c495848a84db 0x1424128873884eb)) (q (w 0x1a8216cc0070ed6 0x30c0d484a704da 0xacc3e482470ea6 0x16ac2ff87c50f06) (w 0x195c31d880b0cc2 0x142439c82d90a46 0x91c3a941a9800e 0x6a43e681d90567)))) (q (q (q (w 0xb6429185090e72 0x55c17b41a9800e 0x1f243d082f3141a 0x1c0d4844b089e) (w 0x766125872c8353 0x170c2bc8707121d 0x6a40dc42db8b7e 0x2c0c13641a98082)) (q (w 0x1c0d487c285c3 0xc3e14d88068353 0xce6383890f0b01 0xbda1c0c5070d45) (w 0xc3c15942f7800e 0x148c32b82670f9a 0x28643e4841308ae 0xb6417b8a9d02ae))) (q (q (w 0x1e84020845f02a6 0x6e420580070dea 0xbe420b40078352 0x14dc043404182ba) (w 0x46420582f30822 0x1c0dc81a908ba 0x15ac2b78776800f 0x4663758774810f)) (q (w 0x1d9a0d4c0070e51 0x4661f1876f0232 0x184439386eb0e55 0x6e61d5871d0e42) (w 0x99e405863b04e9 0x101c02980570c5a 0x15fc2ea42759132 0x157c0dc42b383ea))))) (q (q (q (q (w 0xbde0618a2c85b3 0xc0c38e816115d6 0xc3e4ee81a903be 0x30c2c783d91541) (w 0x6e438888f30706 0x924181871d0e4e 0x277418781a904a6 0xc3e0038b190373)) (q (w 0x6e418782d90351 0x1c420dcc7190e42 0x6e40248249115a 0x1c7216cc1a90e3a) (w 0x15ac02482d902c2 0x1ad20b0c1b90352 0x1e54525862d0c1e 0x1cac124871112ee))) (q (q (w 0x6a438c80490e4e 0x1d4a16cc1b902c2 0x12416c82490e16 0xb6616781b90352) (w 0x2baa187c0490371 0x101c316880b106e 0x19dc3938383026a 0xb6418781b907c6)) (q (w 0xb6638e81a902c2 0x20f2187cb0d0e55 0x1cac308871104f6 0x1c6409a83ab11ae) (w 0x157c0dc80490492 0x6a416c81610e3a 0x124129871282c3 0x5860dc81a902c2)))) (q (q (q (w 0x10f20dcc2a10a91 0x1002150c31908d2 0x1c8a16cc7e50706 0x91c391438f849e) (w 0xe3c3f485090e7e 0x12d448c438f8eb2 0x1f6c54e87e4875b 0xebe22784570e46)) (q (w 0x1da21d9c9e71079 0x26bc19e43ff800e 0x197c2d5861301ce 0x52428244018cc2) (w 0x1fdc3b04421828e 0x90a223c7790da2 0x1c378404f809e 0x117628387bc8893))) (q (q (w 0x1414216c42d1379 0xdac276448b8786 0x1466284864e89a7 0x14e61f384a90a95) (w 0x19a229dc44d1505 0x38a2a1c4bf063e 0x210a2bcc0e70042 0xb322c5c1670616)) (q (w 0x203447d86450af2 0x8ba2c9c5f50bf2 0xb9c1e145958392 0x2524169459985ca) (w 0x16fe13e89828b7b 0x21b2313c45b0829 0xd4c073465b8606 0x2a41a98af88cd3)))))))) (q (q (q (q (q (q (q (w 0x5140a4843c8ce7 0x19fe1f889168cef 0xb7a358c0070e6d 0x51447f42df88d6) (w 0x119c2f946bd8292 0x1b7623985f28d8f 0x6840a28abf118d 0x1d9628586068e17)) (q (w 0x1326286855f0991 0x10823b9c49913f5 0x141c3034781872e 0x51400987028c0f) (w 0x117c2f947038292 0x1e0629587808f07 0x1af23c7c1250905 0x50c20946bd8632))) (q (q (w 0xc0419b47a98292 0x145c3c0430186ba 0x14ac2b088f886bb 0x50c24c84168f03) (w 0xc1c21547f78292 0xfcc1aa430782ce 0x50c236888c8ffb 0xd8c19348158292)) (q (w 0x13244b089ac903f 0x20be26681350342 0x128441787dd0bf9 0x66c2398467098e) (w 0x4d436a84cd0342 0x204c3ee866e8337 0x29023eec1350536 0x26840c846538ca6)))) (q (q (q (w 0x342dc87988323 0x26ea417c013002e 0x3400b8441063e 0x20ce0a481450026) (w 0x18ac41ec24f0be5 0x4c00680170fba 0x1c0c55086368fbb 0x24dc315819b0186)) (q (w 0x1acc286855f0b22 0xeac1f183e50e1a 0xcac009800d002e 0x5c41e419b87b2) (w 0x1c32424c013001a 0x1c240cd861f06ba 0x4c00680170b72 0x16e438486370fba))) (q (q (w 0x1f760098017001a 0x3400b86c70871 0x21360a481450026 0x4c00680170d8d) (w 0x20ec1dc84208d8f 0x19dc45e83b98a56 0x14443ee884d0d8e 0x5c266819b0c3e)) (q (w 0x1c240d08013001a 0xee4386419b8b72 0x1b1c2a587030cee 0xcac287884d0946) (w 0x1fec1ae861e8773 0xee431b89eb0e1a 0x101c316880b104a 0x4c00680170336))))) (q (q (q (q (w 0x16e438481350706 0xee612a85f28337 0x1b64009800d002e 0x18ac4b686b28843) (w 0x51c00b829b053e 0xa440a28013001a 0x1b1e424882e828f 0xa6435983f50139)) (q (w 0x51c38686c70c56 0xa44009800d002e 0x66c41786fd0a1e 0x1b1c53585f28d8f) (w 0x4c00680170dfa 0x20bc1958149028a 0x1bf6264870c8d8f 0x66c148882f0a4e))) (q (q (w 0x684363841b099a 0x14440a386fc8fbb 0x5c00687dd0c3e 0x66c148882f0026) (w 0x684363841b099a 0x66e12b86d4828f 0x1b1e38481470dc2 0x1c2c46384310649)) (q (w 0x95c0b081450026 0x10c61d580070e12 0x7ca196c32d11c9 0x1b1a0f9c5c70bae) (w 0x1e0c33b432d865a 0x133428d8833117a 0x1c341f1861f0342 0x4c00b800d065a)))) (q (q (q (w 0x70628481c08b8f 0x25c24887a90902 0x1484291865d0c9a 0x1b841c1832b099a) (w 0x18dc252844d028e 0x4c00680170b8e 0x1b742ad40978e1a 0x187c04b87090ada)) (q (w 0x3400b870d07c6 0xcb40a386e10026 0x1c2415d84c8812f 0xf9400384310d66) (w 0x10c60d0835d0de2 0x1b8421880970c0d 0xcb4266832b028e 0x25e0098017001a))) (q (q (w 0x1b8404b819b0e11 0xdbc4a84097828e 0x48c4e341478d7a 0x12941ec87fd0d7e) (w 0x25c37681470c6e 0x66e009800d002e 0x197c1c381330551 0x36c3a585230caa)) (q (w 0x66c1e183c50a3e 0x51c31b84c70896 0xf3c0d084cd0626 0x1c341cb80970dda) (w 0x34003861f06ba 0x1e641aa8013002e 0x51e0098017001a 0x66e213830d0849)))))) (q (q (q (q (q (w 0x2232154c7010a45 0x5240a186f908e2 0x142c0a380970dda 0xb4204bc1470842) (w 0x1bd20a1c23110ce 0x9442f94097812e 0x7c409882d6828f 0x58c22086368293)) (q (w 0x204c28d8636861b 0xd762be8844865b 0x4d452244218ce2 0x36a213c09706a2) (w 0xd12218c3c9049e 0x10245688377079e 0x109c17282e30f2a 0x2914291865f10a6))) (q (q (w 0x10c21a2c09706a2 0xd1433183d10b3a 0x195428b82e705ca 0xd4452285f3155e) (w 0x157c2ad4345812e 0x120603483488863 0x1e6422b8ad1079e 0xd4417282e30862)) (q (w 0x17cc1a28443012e 0xd445228aaf0caa 0x23943044345812e 0xf341e483d9079e) (w 0x131e04b82e705ca 0x223415081830691 0x17cc31b8967079e 0x110c225845115a2)))) (q (q (q (w 0xb8c17485230ef6 0x60e04b835105ca 0xfd406d44518a2e 0xf441e183c90476) (w 0x196428284510cc6 0xb9417483450bf2 0x145c04b82e706a2 0x16e430443458a56)) (q (w 0x2743cc8451879e 0xa6435f83f50b32 0x25c1a88a450a2e 0x2912264c3450522) (w 0x25ca228c35108a2 0xba4264862b041e 0x1662264c09705ce 0x1e6404b851708a2))) (q (q (w 0x11461a28291013a 0xfd406d823b0a09 0x145c17382e908a2 0x146211dc52b012e) (w 0x20f433144518992 0x1afc14c862b08a2 0xb9411d83cd07ea 0x25c1a8851705ce)) (q (w 0x128c186423b868a 0xba416288e713d6 0x17d4412809705ca 0x50a186c29b05aa) (w 0x179411841438536 0x114612a864e868b 0x25c1ec83d10b31 0x119c21b44c98a22))))) (q (q (q (q (w 0x152c4f584a30c6e 0x166604b82e505d2 0x12022cec8af1489 0x167456883d308fa) (w 0x19542cc866f10a6 0x17cc264830d03e2 0x144441e862b0536 0x25c1a882e505c6)) (q (w 0xc3611d861b084e 0x60e18681830f31 0x146c31b844b0a45 0x60e18687990306) (w 0xf642a582411489 0x90419683cc8483 0x214c16a8231016a 0x197c2ff857d104a))) (q (q (w 0xa6c0c186610cae 0x25c173835105ca 0x60e11d861b084e 0x152c31b84a314bd) (w 0x25c17282e913d6 0x148c22589a68483 0x90433686590ef6 0x90604b82e50be6)) (q (w 0x35c35f83eb1489 0xd4417283d9079a 0x8ec30d809705ce 0xcb60c1862b0a3e) (w 0x1afc06b84c71489 0xd441968241053e 0x8ec30d8427012e 0x18ac28f830d0f32)))) (q (q (q (w 0x1a6c4f541838306 0x9061e883a88477 0xd440c181471275 0x18040cd4147812e) (w 0x51e0a38518861b 0x198c0c182571275 0x17cc04b8351028e 0x60e34d8548828f)) (q (w 0x15d20f1c46503c5 0x1a41c9432d8172 0x1d921c9c3430692 0xb8c266839308ea) (w 0x25c1a88ad105ca 0x1c3cc43938be6 0x25f41c983d5084f 0x25c1a88ad1028e))) (q (q (w 0x51c4be842708a2 0x78a1c9c09706a2 0xe4c2f941e38a1e 0x30c3398a348727) (w 0x95c12786170c56 0xee402486370c9e 0xd440a3897d0726 0x25f421385f3012e)) (q (w 0xe4e04b8351028e 0x9c2213c31f0031 0x9b2138c5830732 0xec2228c5ff0b56) (w 0x12062bd80c314ae 0x131e05b833909ad 0x99e02b805304cd 0x13263fa82550e8d))))))) (q (q (q (q (q (q (w 0x2121d6c31f0759 0x1324395451980ea 0x152628587d88993 0xd4c071459988e6) (w 0x1ebc52c854886a7 0x30c27b86af0ce6 0x171e17985488b3b 0x171c55280110165)) (q (w 0x28401983530f5e 0x14940c687790b3a 0x1d840618257031e 0x143c28981d71486) (w 0x1efa0ebc21b0a22 0x10342ad87af11ee 0x1243df418f831e 0x63c3f184670ab6))) (q (q (w 0x93c3b0418f8436 0x17ec24a84dc86a7 0x196c08f81ef14ae 0xde42c744dd8706) (w 0x1264274452587c2 0x39a2cec7f30946 0x59e029816715f6 0x171e061881701cd)) (q (w 0xda42e38335133d 0xc0c28587d90b3a 0xa5c45f43698186 0x246a2cec0c302ca) (w 0xda4244844d09ba 0x16042bd859d1392 0x1e6c3f6830302ce 0x1243f143698186)))) (q (q (q (w 0x6243df877906d2 0x156c3e687af04ae 0x2940558599081a 0x86c0eb8353031e) (w 0x4d412b87788313 0x21040c4c1890f9a 0x1f320c7c7f50e56 0xe5c12041d7826a)) (q (w 0x33c06a861a8483 0xda62a484c886a7 0x108c1bf849509b1 0x19341198a1b0902) (w 0x17d42fd880d1016 0x160448d811f03de 0x237c02487e30192 0x1fb410e80a50156))) (q (q (w 0x326244821b0f36 0xe42c0811f11bd 0x38c0738579014a 0x21d440685a90bee) (w 0xe606485d90bbe 0x1fb405a83530f7e 0xfcc49f40c98f36 0x30c01c411f8282)) (q (w 0x1efa01cc79b0fda 0x52c0648039023e 0x63c3e6818903ae 0xda40ac824f0ec2) (w 0xe63fa84c90e56 0x63c01c827d0d5d 0x93c22340398992 0x9f410e88750bee))))) (q (q (q (q (w 0x2a40a582570ef2 0xe435786d10236 0xe63fa84c90e56 0x81a064c1110789) (w 0x46e01c872b02ae 0x146c21b836f0785 0x15c046857a823f 0xf4073418980a6)) (q (w 0x46c4cd418f80a6 0xe644e140398072 0x75e1ab82f08237 0x1ada103c40b0c4d) (w 0x12439b42f1819e 0xbc40a043578632 0xa6c49283d907d6 0x93c32787470e5a))) (q (q (w 0x1cdc09a8a550862 0x95c02484a30e5e 0x1cf4503840b14da 0x113439d870f0e8a) (w 0x110c1c1845308ae 0x244c189800e85e3 0x193c0ee88d486d3 0x295428d81530542)) (q (w 0x1c3c56a840b04d2 0x245a0eec4430e9a 0xa6c162426986ca 0x7c409887470946) (w 0x61c33d86ef0876 0x95c397855b00d2 0x61e18c824f0e5a 0x1032150c4730e1d)))) (q (q (q (w 0x9b4349442388fa 0x162c2fa85a102ca 0x108c3748a0f1086 0x1cfc39882590186) (w 0x157c28682cf0452 0x1cf2223c41b088a 0x1ce2223c4470092 0x1ba4507862d0f2a)) (q (w 0x1032229c0c30e6a 0x1cec024845308e2 0x10362af850d088e 0xa862af82a10ab5) (w 0x67453480cf0431 0x1414317891704d6 0x96423c8467137a 0x157c2ad852b0a1a))) (q (q (w 0x9ae150839707a2 0x8fc282842d0791 0xc7c23f4237846e 0xa2c48b89311012) (w 0x1b6411b826b04ae 0x157c2ad852b0a1a 0x8de150839707a2 0x143411b8ac5122d)) (q (w 0x103439742378abe 0x1cdc12782570e5a 0x12e43a1870f046e 0x255c35b423f922e) (w 0x1ce411f859107ee 0x8de11b8737122e 0x172a11fc29b1429 0x15ac354426b861a)))))) (q (q (q (q (q (w 0x19c42be89468517 0xa86252829b125a 0xe5c28889b9122d 0x61c134834a861b) (w 0xa8439e835712a2 0x1adc1f5835f0e86 0x20ac127872d061a 0x1ce411b87470a42)) (q (w 0x1cbc39a870f08fa 0x123439741878bc2 0x8dc3a382a184ae 0x12439e824f0e5a) (w 0x1ce438781870e6e 0x1cb4150873c830f 0x1d1c387824f0092 0x11e451142a1846e))) (q (q (w 0x14c2288638861b 0x169445c869303da 0xbf406b872d0286 0x5041e186b7016a) (w 0x4d449283d907d6 0x8dc3a3873f0e62 0x1cdc1cb83d10a22 0x50e0c383830542)) (q (w 0x106c11b87470e66 0x61c1868743089a 0x1cdc1e882570e5e 0xa6c576430d8542) (w 0x1d1c12b872f061a 0x23bc579430d846e 0xfcc06d4357870a 0xf0c21d839b0096)))) (q (q (q (w 0x90448b831f14d2 0xd7e1cb83d10a22 0x209431989210d95 0x185430685850bfe) (w 0xbac42d82fd066e 0x50c25184a906be 0xbc4127872d0536 0x1cfc39883d1072e)) (q (w 0x8dc3a384670a22 0x1cf412b872f026a 0xe0c1508737061a 0x3c43a18693030e) (w 0x1cdc186873d08ce 0x2405940f18542 0x1ce4078870e8287 0x61e2f0874481e3))) (q (q (w 0x7ee0fd87ef15ad 0x245c11bc51b0759 0x1cd413084570e86 0x9a41a142a18886) (w 0x245a134c9510632 0xbcc1348ad500ee 0x9a63c484430542 0x113c22a83a30fa5)) (q (w 0x9a41e7873508ae 0xa864a6886e84d3 0x2a3c41381eb09d5 0x1d1c35b8135053e) (w 0xfcc1b783650e72 0xbc626683d90cfe 0xc3606b851f0799 0x1adc18689150e59))))) (q (q (q (q (w 0x128c1b5854507d6 0x19ec105838d09d6 0x2094309874712ca 0x148c32b865f0136) (w 0xbac1cb8739026a 0x11bc179873505e2 0x15ea04dc269081e 0x125a178c05700a6)) (q (w 0x1ce40ee867b0266 0x1ac41bb83890716 0x1e3428d891883bb 0x125a130c44304c2) (w 0x1a4c39c835f8256 0xd9c1b181dd04c2 0x77648b86b106ee 0xf0a130c5691499))) (q (q (w 0xe2e28883d1072e 0x99e3168267112d 0x7760ee80f10e89 0x152a1c3c3871109) (w 0x245a1c6c3eb053e 0x15bc0fd43ad87e6 0x145c5598ac483f7 0x4e403c8028881b)) (q (w 0xda41a1402983f2 0x1b640fcc3cf05e6 0x77407887450d62 0x77423a870e83bb) (w 0x10b62b1840c83bb 0x111e1f58123080d 0x12e41f8851712a9 0x1d140ee878888a3)))) (q (q (q (w 0x116411b41dd81e2 0x114e14c878e846f 0x1cba22ac3ab0d61 0x209c237809b01e6) (w 0xa8204dc8b90e86 0x6c441282a31242 0x2a3c291880f0cae 0x3ce1f58123053e)) (q (w 0x2452150c3eb14dd 0x299a151c29b0d36 0x11fe14d83eb1152 0x1c3a240c2690a45) (w 0x1cd4349812b0136 0x141c3c482f3122e 0x197c42980f10e8a 0x3c43a287390902))) (q (q (w 0x50a04dc3970752 0x247c30c41438022 0xd6c39a874100ae 0x1cfc398891706d2) (w 0x147c396812b0db2 0x2d41e28397078e 0xaa433085ab01d2 0x4ac493809b0142)) (q (w 0x148c32f88530d26 0x2414078874504d2 0x197c42986930256 0x3c43a282690a46) (w 0xa6c407409b8e72 0x1d14134835e8903 0x1a4c04d873907a2 0x118c0a888f08913))))))))) (q (q (q (q (q (q (q (q (w 0x1ec327832702e2 0x3f203ac6d900ea 0xc3403a808500d6 0x247c04680910e5a) (w 0x14402b820b0af6 0x186438780b5006e 0x4ac49382a901d2 0xe5c39f87310d26)) (q (w 0x214c33085b70b56 0x1d1413485230cbe 0xde41be837707a2 0xe1433d83830e86) (w 0xf3c39a87390912 0x2ec0ec406b8136 0x3cc154872f0e1e 0xde403586b70246))) (q (q (w 0x1cfc398848906fa 0x1ce413483cf0e6a 0x1ae04d83d10e8a 0x198203ac1b105a9) (w 0x1a4a079c52306ba 0x268c20140fd8256 0x28c3a0857b02a3 0x15e407380530d26)) (q (w 0x1cd439f873101fa 0x214c33085ab079e 0x1ce403585230cbe 0x26c1e8874504d2) (w 0x1cf418f891681fb 0xcec18681d70852 0x63c01f872d067a 0x1adc2e9857b123e)))) (q (q (q (w 0x1cfc39883eb1346 0x18ec33085ab072e 0x37c3a0808f0cae 0x184c42980fd01ba) (w 0x1ce403585230cbe 0x1cd41e8874504d2 0x1ce2047c09b079e 0x374053808f0806)) (q (w 0x148c32f885301fa 0xf443a2826900d6 0x1a32035c6930136 0x26c1e8874504d2) (w 0x1ce403583d914de 0x23c1d686b6811f 0xde41f4406b80d6 0x26e0f284ca811f))) (q (q (w 0x54a06ec29b05a9 0x1b6a06fc40b08be 0x1a7a07ecab70c7a 0xc7439241538152) (w 0x79412141718a3a 0x76628e8175119a 0x102c28e83991149 0x28cc0d541e5841e)) (q (w 0x79400b840b02ea 0x104c0e1822682eb 0xdac00c41c382b6 0x14740ba86670872) (w 0x34c2f941758816 0x1c1440a870281a7 0x5419241e5812e 0x8e41714269896a))))) (q (q (q (q (w 0x1b9c2f942a9882a 0x10f40bb82a902ba 0x794205817504d2 0x57415442698a3a) (w 0x10e421b817705ca 0x14740f281750816 0xc9e1c9861c864b 0x10520aec2a902ba)) (q (w 0x14140ad81c30742 0x90c45e8551057e 0x5dc333804d03b2 0x5d4107840b02ba) (w 0x70e192851d03ca 0x9a40b88ab901a5 0x14740f283250386 0x1b92069c1750816))) (q (q (w 0x102c0ba82a902ae 0x3412385f282e3 0x1c920b8c17502e2 0x34c0b8851d0646) (w 0x25c38240d38816 0x117c22d81a8812f 0x34c22f871b01a6 0x3c21382e482e3)) (q (w 0x25c0b88323063e 0x3d20b8c0d308b2 0x9c41e6801907e6 0xe5c0b880d10b06) (w 0x187207ac51d0816 0x14cc0204147828e 0xdbc2a7809a8083 0x5dc1e6844109c2)))) (q (q (q (w 0x51a04dc51d01b2 0x141404d804101ea 0x83c205851d072e 0x1060b880d308b2) (w 0x117c04dc0070e35 0x116c394804101a6 0x1042020c0d308be 0x27dc39440d3819a)) (q (w 0x90c107825e81eb 0x49e0548126828f 0x5c61188a630465 0x25a0bac90b012d) (w 0x205404b41778fee 0x7662b182b48387 0x29b20f2c5690445 0x158c140420f88be))) (q (q (w 0x47e18f811e8447 0x1492134c48705d9 0x48c590427185fe 0xaa615285948503) (w 0x59a15ac13306ad 0x4bc3654167817e 0x1d3c227875685db 0xc8e007832685ff)) (q (w 0x172a131c2630461 0x93c390432585e2 0x75c19d43578eae 0xa6c34141d7867a) (w 0x4c40f880dc867b 0xd7612980f08263 0xdf62bd8a570805 0x1540fa853905d9)))))) (q (q (q (q (q (w 0x160438385d512be 0x248415482150afe 0x15f4412885301ba 0x9fc05f80b70bfe) (w 0x198432b865f04ee 0x4d4291848101e6 0x15611480050536 0x19242588923092d)) (q (w 0x1f9c4b7816b0b8a 0x209449082831272 0x2fc28481b10cae 0xaa4114800501e6) (w 0xa6c2be85ff01ba 0x4d424085230cc2 0xf6443040f380aa 0x1b64206891683eb))) (q (q (w 0x1e2403587470ac6 0x30c5824187830e 0x4de10281368507 0x8161f2884b1559) (w 0xe860f6829705a1 0x101a102c0bd0409 0x1ac35843ad86f2 0x245a035c0f10e8a)) (q (w 0x73c21543e988a2 0x11543a241c98392 0x2f41da440d81e2 0x16e41f48742884f) (w 0x1d1c39c81dd0e6a 0x1cdc078874500d6 0x1cdc0c3872f081a 0x2fc551406b881a)))) (q (q (q (w 0x136c0d981f281e3 0xdb41fe418789aa 0x77609288888367 0x1aa0f9c25100d5) (w 0x22c43ca42518512 0x4a44754289826a 0x95c39343e995f2 0x1036238852887fb)) (q (w 0x2964446803305bd 0x276c1ea847705e6 0x15c435484f509ee 0xd7410d83fd04ae) (w 0x268a1fec2570e32 0x200453c443d923e 0x5944a581da8883 0x74e15281d3095e))) (q (q (w 0xd0a0edc3fd0561 0x76c25d42a5862e 0xac6284806a83b7 0x34606c80d1064d) (w 0x1ed206cc2450561 0x1c3d84245800e 0x115612a8710862f 0x231c21c836b1251)) (q (w 0x116c205850f0302 0x29dc22d840b11c2 0x115402444398e22 0x10e621c83d10ea2) (w 0xd222ac24f0e35 0x47c26581990a6e 0x93c1e8855b072e 0xd6205845b0082))))) (q (q (q (q (w 0x666020804908a9 0x5340cc84310069 0x234c21c845b0816 0x1243d840358e3a) (w 0x10e412780348093 0x53645d83b4806b 0x66612a850b00d5 0xed612780350eaa)) (q (w 0xf943b08a970d71 0x1c42218c3d907c6 0xd44ed4439876a 0x10e4124806b076a) (w 0xed61f983cc806b 0x2a1a21cc4ff10ad 0x115646284b309f6 0x116625a831f0875))) (q (q (w 0x1f62124c24900d5 0x2bc11344818332 0x66439544898426 0x116c47044958fb2) (w 0x125601c84950816 0x125421a84670e55 0x30c57c44958746 0x125410384808953)) (q (w 0x5c201cc72b0072 0x39c051805305b6 0xb6e12a806a82e3 0x1206307862d13f1) (w 0x50212dc25b0695 0x50605a882503ea 0xf6405a84210a95 0x7d614d83c30792)))) (q (q (q (w 0x85e29682170dad 0x1202210ca770e3d 0x2d40cf44818706 0x23d20cfc3c90876) (w 0xd411483d30872 0x78c18a800e8793 0x95401a822905ce 0x78e04b839909fe)) (q (w 0x11e18e80470691 0xe7c0238a7503c5 0x11e287846509fe 0x191c30f82f702e9) (w 0x6417e82e50c2e 0xd418a8319063a 0x11c1e5846504a6 0x6c4268826883c7))) (q (q (w 0x222c0e3838d0372 0x5e43388405045a 0x10ec2be88a902c6 0x24c41b7819f0072) (w 0x1ad400c829906b6 0x254405a80cf07b2 0x1c4c38d81350792 0x95401a82290836)) (q (w 0x44287846504a6 0x6e62af8038833f 0xd4061813510f6 0xd320efc1df1412) (w 0x77c0cf422d84f6 0x67e0f18047111e 0x282401a822d0371 0x10c12d843a8373))))))) (q (q (q (q (q (q (w 0x1c6c2f983c9034a 0x119428783cb04aa 0x69447981b8834b 0x67c0f1804704a6) (w 0x1ac12a871d00d6 0x67e00a8322808f 0x1a44187810507d1 0xbc05087130e4e)) (q (w 0x36c00480431322 0xd941b883f30276 0x29a4512838b016a 0x1c6c0cf8397063e) (w 0x94c287843f02c2 0xbe01a822904aa 0x104c1cf82211439 0x143c298853713fa))) (q (q (w 0xbc53b845b0816 0xbe035804714ea 0x67a023ca810d69 0x115401c419f8032) (w 0x69601a82910536 0x6e625f83f11135 0xd20efc88f00d5 0xbb439341e3900e)) (q (w 0x1c8c3898229000a 0x16ac31c85a90bfa 0x78c2b281a48443 0xbc401c80e70442) (w 0x20344058003106e 0x23cc11480050836 0x1c4c01a80c303be 0xe2e0869106ba)))) (q (q (q (w 0x12a407380a305e1 0x1430c80030b42 0x30c0ef88f30452 0x1c8c1ae8713006a) (w 0x5c425440038d22 0x1d0431c857d0b56 0x1a441388a170006 0x1420d80c30e26)) (q (w 0xd7447980350452 0xbc1e8871b03be 0xf9c182400385b6 0x18b44a18407124e) (w 0x5c611480050bea 0x69610a80bf0671 0xbc00182db1195 0xbe4c384028007))) (q (q (w 0x86c0e6850b0f65 0x142c00141df8006 0x604570817883c7 0x127c1b584c3118e) (w 0xe8c4fe820712fa 0x1ec450380350452 0x77c001821b039a 0x6061cc821682f3)) (q (w 0x3920bcc3d102f1 0x962072c5e90b52 0xd4114843508ce 0x77e0bc80030436) (w 0x29e2103c8a9088d 0x67a10bc6710afa 0x102c22d811f823e 0x86c02487c1072e))))) (q (q (q (q (w 0x1260bc8a750006 0x5e412b856d0841 0x5c40a08810845b 0xa6c09a80030152) (w 0x1f443518383006a 0x1ecc0bc8a750faa 0x124001821b039a 0x77c2af80390eda)) (q (w 0x9f43514141845a 0x1e8c34c80b514c2 0x1db409a829b0282 0xc10d81cd0f66) (w 0x77c2af80390092 0x187a01cc035045a 0x21cc0d581730302 0x734287897d0986))) (q (q (w 0x29d404b80030436 0x37c22d840b02f2 0xe5c08f40df841e 0x116c503825901be) (w 0x77c2af80390816 0xd41148049045a 0x5e453a80030436 0x1724453400383c6)) (q (w 0x33c06a8616806b 0x1ad409087128073 0xa7c1f5802e8093 0x1c42017c135094a) (w 0xbc35a80d70546 0x1c742b68713016a 0x1c842b58727094a 0xbe2af872b0006)))) (q (q (q (w 0x7a433c810b13a9 0x21c429f84e30dfe 0x1b542458211043e 0x14a423b871908d6) (w 0x23b455e40df8a22 0x14cc276411f8cf2 0x37c296811f026e 0x1c6440f81b3085e)) (q (w 0xc17e86d508ee 0xeec2948443077e 0x18541e0802f0a22 0x13406785f30c72) (w 0x19e447685a681bf 0x5061f88976826f 0x20441ec82910139 0x142c1ae4171949e))) (q (q (w 0x13a41b3897682f3 0x11ac24c81fb09e2 0x15c436a81790e3e 0x12e025817c8303) (w 0x1c8438e85270739 0x232c0c087270006 0x77e562819e82fb 0x159c36a81611566)) (q (w 0x1c6c0be872b0a1a 0x5f60c083d507a2 0x24b20bcc1790e3d 0x2c7c20441e3842e) (w 0x1a4409580a9041f 0xe5c0cf8a69016a 0x103438c87270706 0x60438e81790a22)))))) (q (q (q (q (q (w 0x5f42b6825300d6 0x5f61ec83fa82f3 0x271a10bc181033d 0xe1a10fc3e30256) (w 0x1a42116c2a71152 0x60439384a5043e 0x1c6c00187210e3a 0x4ac408418182f2)) (q (w 0x1a4414880c30152 0x604395850d158a 0x1ac0bc871b042e 0x15b412682530e22) (w 0xdac44d41798e3a 0x60628b83f11012 0x1c38d839712ee 0x1cac0bc87290ac6))) (q (q (w 0x3d411189ec842f 0x1ca436a83cf0a46 0x5e4394809b02f2 0x6a60bc81a881eb) (w 0x87e0bc809b0e51 0x28c17883df0c31 0x2ec04780e301ce 0x4ac3a085ed0d6a)) (q (w 0x214c10f83cf0e32 0x3d4330865f0b56 0x1cac3918715042e 0x7644bb408f8d22) (w 0x1c74395808f0e22 0x36606c8710811f 0x217c1e280cf0be5 0xfcc18983cf12e2)))) (q (q (q (w 0xac435a81a90e36 0x36207ac1790e52 0x1ca438e80f50882 0x23e4bb808f02f2) (w 0x20a06cc0cf0789 0x27dc1af40f58f3a 0x23c38c8383099a 0x2c2a0d4c1790e52)) (q (w 0x85210bc9ed046e 0x72608682d50392 0x68c0eb818901ed 0x5ec07584cf0852) (w 0x51c08b821502c6 0x180c0e48291053a 0x249c2e485cd0c32 0x1c5438981350e82))) (q (q (w 0x17fc1ad85210e46 0x184c32b863b0cc2 0x1c84291865f10a6 0x4e42f140f78d22) (w 0xc841b6811f01ee 0x35c18682fd063e 0x148c32f86130a3e 0x77207bc39707e6)) (q (w 0x1a1c2f5411f87d6 0x24c44bb414787aa 0x1c720bdc397079e 0x260435a87110882) (w 0x4444bb41898bde 0xe6c0c485f30056 0xf3c1cb83c3110e 0x4441d380f48223))))) (q (q (q (q (w 0x15434840f58e56 0x146c38889f30e3a 0x1c8c39580f50a3e 0x5ec0478713099a) (w 0xa7c08282c481eb 0x34435a81470242 0x14444ff871301ae 0x23c1c583d9079e)) (q (w 0x5ec39584a5099a 0x3d439480030e42 0x1c44187823a81a3 0x2d40bd872b01a2) (w 0xe2c39089ff07b2 0x3d439480030a22 0xf3c047871305fa 0x416412891481a3))) (q (q (w 0xc4c03b80f50e4d 0x3d604d808312ee 0x1aa088c1eb01b9 0x252c26d41478426) (w 0xa3c16a41898956 0x197432686610bfe 0x4a405481ae8347 0x72623a8728835f)) (q (w 0x1aa0eec21b0431 0x86c0594213844e 0x2be057806a8167 0x1aa058c0b100d5) (w 0x8440354219848e 0x87e143806a8423 0x1aa0abc15700d5 0x86c12f415b82b6)))) (q (q (q (w 0x89e10d82588447 0x1aa0afc21b02bd 0x200c035423b851a 0x94e4bd806a848f) (w 0x1aa12ac3cb00d5 0x25c403542599402 0x97e38b806a84b7 0x1aa143ca3300d5)) (q (w 0x2bc4035428d9572 0x73610d81cc851f 0xb7a14ec57700d5 0xebc03542a38436) (w 0xb1610d86e28563 0x1aa16fc3b900d5 0x574035411b8236 0x50e10d814282bb))) (q (q (w 0x1aa020c04100d5 0x37c035421b8912 0x37e02c812680d7 0x2322093c3a30a51) (w 0x39411942e791c6 0x5940f6886881cb 0x15c17782e682cb 0x282c09f886f0156)) (q (w 0x113440688250c8a 0xe0c49283dd07ce 0x18b43ca413f894a 0x59432981ef027e) (w 0xa6c252844d026a 0x1454295855c827f 0xb9e28b898482cb 0x39c02983a104d9)))))))) (q (q (q (q (q (q (w 0x1e5431c85ff0b56 0xbde06182ef825e 0x1dd2186c0a315fd 0x113c29141db83b6) (w 0xc5613e8a60861f 0x95c18cc1bb0ed1 0xc40987b4863b 0xa6c16985f5104a)) (q (w 0x11d40ab84188643 0x28bc24c80d28647 0xbcc1a1838901a7 0x11b4069434388da) (w 0x62c0af407780ee 0xdac55281b509d6 0x198c0e6898f0066 0x11b417982dd0932))) (q (q (w 0x1dc28487bd0686 0x139a019c2f30eb6 0xd041b584990ad6 0xcc0018aa50652) (w 0x11b4179834300ee 0xcc0a182dc8067 0x541c482a48067 0x70c1a880d280ef)) (q (w 0xbcc019811b08da 0xa3427f82548237 0xbcc03b811a8287 0xce23680330286) (w 0x1de01983cf0135 0xbcc28481570eb5 0xc5a03bc0770137 0x2bba08dc033079e)))) (q (q (q (w 0x90a0a1c35100c2 0x10e1a380450086 0xdd4297807f0355 0x13a022c4b907ee) (w 0x56c20c404d809a 0x1234389404f8936 0x26c38d808f0e42 0xf3c17984990f8e)) (q (w 0x34a03fc11b0066 0x6f42b084e706de 0x26e23682f30932 0x1c425c84f512fd) (w 0x10e026804280e3 0x1b3a026c0710651 0xaf43fa882d0c6a 0x70c02182bf0556))) (q (q (w 0xbcc555804f0656 0xf541e780770f7a 0x11b444685010066 0x26d407686ce8087) (w 0x1c614888ad0fea 0xab43fa89ab0305 0xa4403887770fd6 0x11b402787cb0386)) (q (w 0x1ef43af80c305e6 0xcc03b83cf07aa 0xcc1ea8a7a81db 0x50c00a411b80ee) (w 0x24021811b04ba 0xcc1ea81c30022 0x198a004c46d05e6 0x1fd4367804d008a))))) (q (q (q (q (w 0x1ef4456807112ae 0x10e10c87288023 0x20b400880458ebe 0x13c1e7832b0386) (w 0x1f2c0048b251556 0xbcc01983d500ee 0x1dc53d846d111a 0x1dda004c03307aa)) (q (w 0x15543fa88ad14f6 0x1ef4555875f01da 0x139426f84fb079e 0xf5403b87cb0832) (w 0xbcc236888d0012 0xf5403b80430066 0x55c39440098066 0x1dc01983d50012))) (q (q (w 0x4602f85188013 0x2a447c86fb010d 0x100c31c858d158e 0x4ac05487f507c6) (w 0xe2435684fb0136 0x1d6c33184110296 0x1f2c23682f30932 0xf3c1ea80770f7a)) (q (w 0x1ca2004c0090066 0x5fc3e5403380b6 0x1fc40e886f28087 0x3a42d586390012) (w 0x1ab405480510086 0x9cc0618432809b 0x7c437b821b0ebe 0x1bcc03381570432)))) (q (q (q (w 0x10c00487f10e52 0x13e026877700a2 0x13402781f3011d 0x13e534819e809b) (w 0xe5c00482f31556 0x24c0c68475079e 0x1e7401587290dee 0xae3e5804d0f7a)) (q (w 0x1e7412d80af064d 0x18e4176404d8012 0x7241a4405f8bfa 0xe9407c879880cf) (w 0x198c109821b0162 0xc8c2cb85010a7a 0xac179847502ae 0xddc26240718e52))) (q (q (w 0x16ac4058639080e 0x1f2c01580430b42 0x9f4125877680ef 0x177c2da8102811f) (w 0x8c00f808f043a 0x1dc40d80e90ebe 0x1c435687290156 0x20c407f40778086)) (q (w 0x65c10e408f8806 0x16840a58875101a 0x7f44088aab0b46 0xaec3af85570186) (w 0x1fa416787910ac6 0x24e3fa852b0d9e 0x7f42d485ab00bd 0x3ec012821c80bf)))))) (q (q (q (q (q (w 0x19aa012c5b110ea 0x168c0748023003e 0x79c08b80eb004a 0x1d7c5328589058e) (w 0x1e5c3bb827d00be 0x1fc4055801d0fd2 0x8e0e48092803f 0x10c00482f3003e)) (q (w 0xf6403881cd0156 0xf9436783db07c2 0x1dc1f187f50a56 0x32200fc6ad0f96) (w 0xf3c3318313058a 0x7400f87bd0f3a 0x76038802b05e6 0xf3c331831300cd))) (q (q (w 0x1d7a00fc02b05e6 0x188c2c4877700be 0xf8c36787f50a56 0xbf41b5814d07ca) (w 0x9605487e90f2e 0x285c012802b0065 0x1f8454986630d5a 0x1f2c00f87bd039a)) (q (w 0x243f8804300e2 0x941bb820e804b 0x1f2c02186ad0152 0x304196402580e2) (w 0x9f407180e90292 0xcac3bb86ad0152 0x7403880430f2e 0x243f8801f0f7a)))) (q (q (q (w 0x100a019c5a10bea 0x1d7c3c887f507c6 0x1ef403880431036 0x18b42d087cb003e) (w 0x1fd2019c6ad0066 0x30c3af87910d02 0xfec1f2802280bf 0x179c3fa87910ebe)) (q (w 0xbcc35680a900be 0x243f887cb0086 0x1ef403881cd0fc2 0x8e0198825003e) (w 0xd9c1b5805b0445 0xac29585890cc6 0x30c3af802300e2 0x1ef401280bd0d9e))) (q (q (w 0x20fc2fe402b803e 0x16e252819507da 0x160401587f507c6 0x9406080b910fe) (w 0xcc41280230eee 0x7402187e90f2e 0x1f8400487f10f96 0x1c400f87bd039a)) (q (w 0x2f454f86ce8047 0xec4011801f0f7a 0x7c3de802307b2 0x1fa43bb805b0fea) (w 0x209400487f10086 0x744c98581059a 0x1f8440582350f2e 0x8c1ec8071039a))))) (w 0x763e5801f0f7a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(2,1491011),(3,991319),(4,16175112393),(7,1687685),(8,62871559003799303648018567),(10,1687687),(12,1687699),(13,80273342496796),(14,15238127623499249352824),(15,1117018616099315832),(17,1117018616569077880),(19,20856405592772658119983110),(20,7674714833306850156689),(23,1157562007861657751),(26,262473514794756239832709087236),(28,7932964730244871258176),(32,127008962437172),(33,16643981345),(34,136347495350324),(35,6198817630839686832183),(36,105564391850017),(37,1035927981128999063),(38,1031442525657808948),(39,9076879066937354240150),(42,314473343895708103675260362781),(53,4817299924167422437117617093409736143552389172),(54,8486403099393105141824),(56,1117018615159128116),(57,389327891109150983242244042177918649106438),(58,11806208975238846586912),(62,1585389670891126816),(63,8892362078352114130999),(65,15302197369),(67,141303418388544),(69,9408947495604309172386),(71,29319919383774186656972820),(74,1441187618913443871),(75,1966243),(78,140204444467390),(79,70126220906301878401376392),(86,1026887242540982300),(87,10000425012),(88,10000310324),(89,81923415244853),(98,8855337975369738035254),(101,212945636025492529259076435972),(102,15369617605),(104,968384432078463047),(105,132506722279630),(108,8191327264457341788307),(110,11806488200064608370720),(111,1261048031395160081),(114,247718871702863880),(120,1261048031529304071),(121,314473343895708106426186997815),(122,13490258041),(123,35727201298644405109577205984214655049),(126,314470925933374897526839713823),(128,15090976931200427900932),(130,1860056472474886199),(131,1116972980930379829),(134,11806353092076257116189),(136,11806713414131508502560),(137,8191210140627843072027),(138,4503172834296785021528260092280977),(140,594280739471172763566899650624),(142,11806208975238309601309),(143,1697926885017133087),(147,1153058410315186373),(152,11806488226453558583313),(155,415991378366753555648574914582),(158,1153054011127464123),(159,21103786607845173868458687461906112565),(160,140202699579560),(163,12013690932),(166,3579091736498079531030),(167,32040297616812779986280454),(168,980554901272097694701622673440),(169,117653515968533),(170,193520556761119),(171,125905424130100),(173,125905692565556),(174,594281345004146868788713799732),(176,125357748715607),(178,1148548762367148222),(179,463910897484824583),(180,108209708009455643145977862),(181,1324114368627269638),(184,631424678877863701902774157332),(186,127558852305022),(187,15369535651),(188,16711688360),(189,140202162593960),(190,8227684753870762188829),(192,9445881502405955829967),(194,226505905651744),(195,61146779990770191806619569453269368848),(196,115465993148854618477428783),(199,1261048030455660551),(200,2576128492272046993798201755557932),(204,16711491685),(205,886463599641382996313480216648),(206,864796144030818462),(207,1966286),(209,7646782891502649991184493312344096),(210,3122248619648405979245350634697131741044465682),(212,869287094643335197),(213,102266259734690),(214,9187514498681872695496),(215,11807303351597028188189),(217,126457260597391),(219,262463238002875734110222065670),(220,9445881518899704029391),(221,963817603619856437),(224,106114214813817),(225,15369576611),(226,131957302001805),(230,15502860341),(233,128462463042712374295846959),(234,33551454927356013437829124),(235,812186592599971412728172576772),(236,140201625657527),(237,131948912115776),(238,837769598262722613),(239,1153061708850135230),(240,9371981927318366920809),(241,572017632325591071),(242,1148550410023739551),(243,131957436235919),(249,12953395252),(250,4990007617582793537149608980389943),(252,8560320692727360069794),(253,1085493417231130786),(257,900819986871287831),(258,436896997308899359),(259,4685909895568496771103),(262,77380144655278989489987729),(263,436893146467713044),(264,12550823988),(265,846774597487591476),(266,14905446628856040898589),(267,72845713664088188186992745),(268,12282306612),(269,103365100068916),(271,12685107252),(272,5699951367879614256070743099367453),(274,1400689310483095607),(275,105565331456053),(278,314470925711982422001839218705),(283,1085494519158989007),(284,1044961022799282309),(285,12684992564),(286,1855545175393771552),(287,1616862092596879415),(288,136903627669652),(290,126458199482470),(291,103915527094324),(292,16711606324),(296,12953559092),(297,140203907194932),(300,92368977051700),(301,118210989957172),(303,5172631012289934469583091386302516),(304,9408965510005369061569),(305,1396149423549374486),(307,480495984145638690157464497096575884378144),(308,33854018585804027250196524),(309,487302628465918862921066335602695125450796),(310,435607954930828453739312737378324975894534),(311,616523156993816361039915302932),(312,3579060206902842753046),(314,141574580417182622171313540293319308263456),(316,14905446626656480772125),(317,1860056471602651191),(320,436896997979709460),(321,1445703312832987143),(322,125356540370998),(323,1044961022799355956),(324,4169401049958750601276),(325,136905708413129),(327,1085493419445657652),(334,71335072983965762107768884),(336,193522570108959),(337,616566985794377865345715175477),(340,1396185707164606511),(342,869299742987010207),(344,8449153780144805584948),(345,33853833920188962826453008),(346,436889300391591953),(348,1000352269977598010409147957277),(353,15301607477),(358,1842008532686258180),(360,1441205211435089968),(364,13577884560991651110985),(365,16711491636),(367,1121476580557750324),(368,29233489743258859057703015209929316687934063353878),(369,887298196832829572),(370,896305396087570564),(371,1148539965200187542),(372,124804368744580),(375,2292174757820111906087150316396566),(376,1787969188669833225),(379,2292174757820628446446962002550813),(381,125357748953220),(383,8486403093895547002934),(384,108210962388052655999623236),(386,435580207154399965940830382033066233430045),(387,108202919607636518232317959),(390,423386195876356115),(391,206716307038281),(392,6653437518339196800118881595760708),(394,19647332212729982784610326),(395,14362288224),(396,963875879145414709),(398,9187442411942118400053),(400,5050849868033644202590963159719968),(402,262465353659940037060821401609),(403,131951194325124),(407,1000352270494138392211066683424),(409,125357748330568),(412,1002816059322052936641653391366),(414,38387195193896964582727702),(418,231451358846998),(423,15053020595190753755202),(424,932334193106534532),(425,9371914350785645805694),(426,1687715),(427,136904633532470),(428,3468379728164182794262),(430,16711688244),(436,118210990497954),(446,58488181990140950046975194948603789316),(448,15301812252),(453,136904097587398),(455,876598),(457,80273342496881),(470,12986944728737727979552),(473,31133418946813199999639584),(474,74356870952121123841761430),(478,125356539822133),(503,115457101755155196991250463),(508,391848905736118303),(509,3579091736497073070109),(510,136902150586440),(511,117660630065216),(512,62644859323837023775130256417501741064),(518,9445854497301805596873),(526,125354929758238),(529,1153058410314932393),(531,1540282755446259743),(534,9408870920117932269730),(536,619045282396224069032445927478),(542,2576128492272046993798201084141572),(544,69825498374175),(548,14362632313),(552,140203907539151),(553,36573843402994766131421215),(556,8892375605649576943782),(558,136353803968598),(560,1080990367828877417),(575,572010483352526879),(576,34155733464316877956636703),(577,4464580475937247166496),(582,4685936918815998222391),(583,15200626076827186176032),(587,544992736026689568),(592,131957302001836),(595,13208377720715449131055),(606,77380144848943670346776751),(611,29233155004771096251301176074476658079882593624070),(615,15975150601404246343685),(617,77380144848943670346965168),(619,8194885795656482901271741005561885),(659,4685981958111478079561),(669,99136086636478846428848196),(673,9408884439714182652111),(676,139653278580789),(678,1085495068914892964),(681,633902378359608698477062373582),(684,103908144218140),(685,140754200363223),(698,21763099804354644795244548),(700,153933775552517),(702,3547447),(704,1823994134176776196),(707,9445818463007429746864),(709,468430991934283783),(710,3547445),(711,29319919505397767626555414),(712,140204444598494),(713,1012731970867714610004028997638),(717,3318031),(718,3800421130839018364975),(719,210562987048992),(724,3514649),(725,3547417),(726,3350811),(728,3416349),(731,3547421),(732,544997683828957249),(733,3547423),(734,4685896368825488080928),(735,4685909879623765975069),(740,14352044320389790793794),(741,1783483730447679532),(742,14942340130748496445506),(743,1819512527466643500),(744,9445732852276197244956),(749,900806792731754519),(750,3449141),(755,1860056471602651158),(760,141298519375936),(761,92368775725188),(767,3547457),(770,3318087),(771,1026900988382969977),(772,900800198816596040),(776,1144031964371361887),(777,3514697),(779,864771401797632064),(780,14610298737421724516418),(781,1143994578694602878),(783,963850593599782998),(784,1117002668415320073),(789,819735405523927094),(795,1035908187637710950),(797,3383655),(799,3481959),(802,170428463505427),(803,80273342496864),(805,14130714927699797540944),(806,3481969),(810,657604719426961424),(813,279805582297442755326731616278),(817,16644685944),(818,1148554810352066719),(820,3800421132486070943752),(825,31133049917344037193621526),(839,9408839363574861578270),(852,1153058410315260105),(873,9408965514402811355326),(879,77380661375804228358561998),(885,4685981958111276752969),(889,1117003217701371920),(899,1823994134915096582),(928,1585320400316342304),(946,1026900988382969909),(953,132506655170724),(957,206716307120201),(958,1080989268317249641),(960,140203907653820),(962,7379517371482253041727),(963,1080990362527146057),(970,1585329197751541825),(972,1116972980930379896),(988,77380661380295180246335647),(1015,106115557081250),(1020,11806208974138932191261),(1023,2892057),(1026,140202699194527),(1027,227054990114871),(1029,3383639),(1030,3383607),(1031,4464580493529634553916),(1032,279253415614398484),(1033,1720444884228038718),(1035,154487222747191),(1036,423386195876298772),(1037,10330568524685056933917),(1038,188574767759422),(1039,1035942826683719814),(1040,1062977070777835684),(1041,1148544363783250022),(1042,3383679),(1044,141303955062848),(1050,1400681613029351489),(1051,1540300898059345975),(1052,1724931989905735712),(1053,140204444549336),(1058,1396185707835744278),(1059,1085495068914892996),(1063,3579028674008131698720),(1064,3800466180030908145696),(1065,3514721),(1066,2892097),(1070,140754603049148),(1071,8191327264457543114887),(1073,140754066178236),(1074,1035953266741813344),(1077,140753327587507),(1082,3416373),(1083,9150553421901131186296),(1088,2398346971950310670356),(1089,125357210992693),(1091,118761685811348),(1094,1044961022799585444),(1096,131948911960085),(1097,2271810634803806764752605657825289),(1098,2892105),(1101,1153061708850118878),(1102,140204444623049),(1103,13577312605488242360365),(1104,8412688190593614545044),(1108,194072325898302),(1109,3514711),(1110,572010484829003831),(1113,3579091724402914983968),(1115,136903560536150),(1116,1585329197751541792),(1120,136352394838070),(1121,1720444884228038750),(1127,153941761589256),(1132,8191327264457945768071),(1133,34156213156237183216386080),(1134,4169450606599229415441),(1138,4464621025928227135520),(1140,1121528261563514934),(1145,12885696545),(1148,1153058959735431356),(1149,3449113),(1150,8855401035659521876039),(1155,100066162040855),(1158,1396185709312221239),(1162,1720444884026400823),(1166,1153061708849987774),(1167,1787965339640979460),(1168,1720444883154198590),(1169,123314603042287727034376258),(1170,38387453493361538668937248),(1171,1585336894333083680),(1177,1148554258851373176),(1178,1117015317564088440),(1179,1153061707239055519),(1182,13208337187765825708079),(1184,1148553159809441982),(1185,1585329197751574560),(1189,210015244132399),(1192,127008492937417),(1193,15436726374),(1196,1396146124343336982),(1197,1035953272043544681),(1198,1945624865596563518),(1199,544992731664121864),(1201,108312969494662),(1204,34155991763769906499420168),(1207,1720444883154100286),(1211,1687720),(1214,14362984534),(1220,74961370777929633565278328),(1221,1860056469454905366),(1223,1117025212766429304),(1224,8412688190593211465860),(1226,1148553161084362911),(1227,572010485298741280),(1232,122408425186410819356295234),(1234,8228216240753963761694),(1238,140204444582076),(1241,176475777458198),(1242,1148522919883980959),(1244,74356907868128919269482655),(1246,15436906723),(1247,8560262142083443769477),(1248,16644866144),(1250,1080995317645164735),(1251,572017632325910560),(1252,14905446628856040955950),(1255,170428664832031),(1256,1396172513696210991),(1260,1585320401457192977),(1261,15302197301),(1264,13023910283277224443984),(1268,111225344855152483302383633),(1269,14093884491596093440062),(1271,8560194581487600410695),(1275,1080973873006977129),(1277,1085497268072390820),(1285,1720444884026351671),(1286,1085493417432391844),(1287,227054990180374),(1288,1540287703248609302),(1291,436899197472735254),(1294,9224480049372071608498),(1295,74357129229057803783684231),(1297,1121528813937426647),(1300,1261061226339942420),(1301,139654687866944),(1307,70125593482758460514418760),(1310,131956697071669),(1311,136354743648309),(1313,136905774579814),(1314,1687648),(1319,3468379737510031573012),(1321,74357498236005668642668679),(1324,1031443076018151572),(1332,9076770979996205965462),(1336,262474119257666047147497807878),(1337,74357461301979076927676551),(1342,11806353092075787255839),(1343,9076798002144061571207),(1344,436896996973273119),(1350,1085493419445657764),(1353,34155954870289456265691158),(1357,9408965512752537133215),(1359,1148554259387900024),(1365,1112516666678870180),(1367,11806425167262682431505),(1371,115457101755155197461012511),(1376,1148540512741089334),(1378,1153061708849864894),(1390,9445881519995993972856),(1391,6442983457),(1393,1860056471401144375),(1395,1148540513949048904),(1403,391847256132943892),(1404,1261043631737978900),(1412,15089945617330784911409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd2012c1d9033d 0x20941ec87f11186 0x206c012875e8057 0x1ab420186390b56) (w 0x1f2c021801d0056 0x1c40e687e10012 0x8c1ec801f0f7a 0x1f2c01183d9030a)) (q (w 0x19416f401d8086 0x58400880850436 0x26b412f81c5037e 0x19e4139827d03d6) (w 0x2abc16982d506ce 0xa444e282c1136a 0x1b542c8809d03ce 0x5e4389812f0006))) (q (q (w 0x4626680070e52 0x1c44008848d0e55 0x5e438980030e42 0x271a008c0070e52) (w 0x92200fc4a5025e 0x8e04e8291023a 0x8c395859f07dd 0x1c4c09780030e42)) (q (w 0xf94003872902f2 0xc2418580728047 0x207433883b70b76 0x9614c80c707de) (w 0x26b40ce840d0941 0x1cac286809d0abe 0x173c1ea859b004a 0x9fc0f881ed0e32)))) (q (q (q (w 0x29f4240827304ee 0xf9401187110ff2 0xc39087230d6a 0x1ca40bc8713025e) (w 0x272011c4cd000e 0xb1c0038729100a 0x85c4bb40258e36 0xce01d82cc8057)) (q (w 0x1c38d802b13ed 0xddc25e81aa8057 0x25dc015849702b6 0x4f427d84fd053a) (w 0x17c424c81fb11f2 0xb3c38e86d50e4e 0x6a4348403b84a2 0x142401d40438e3a))) (q (q (w 0x1a4409580830086 0x11444bb403b8e3a 0x10c2dc87268087 0x1c7438c80070e36) (w 0x25da02dc03b0e26 0x47c38886b501ee 0x1cac015852300aa 0x1c8c01d871300b6)) (q (w 0x1c7438c80070e36 0x67a015c0f50d22 0xe5c145803b9372 0xac394851107a2) (w 0x17e1f9897680b7 0x19601587290716 0x4dc2ff81110109 0xbac018802d00d6))))) (q (q (q (q (w 0x2c417782410e4e 0x1a4409a84430e56 0x17cc38882270e3a 0x35c02585290302) (w 0x207c05a802f019e 0x17c53f83c7035a 0x16c38c80650366 0x1c4c00187150e46)) (q (w 0x14441e8839702f2 0x36a016c02b0e52 0x29a400585bf0492 0x1c4c45089910d22) (w 0x1ad4288839702f2 0xf44511846b005a 0x1a42005c02b0e52 0x5e438982590b7e))) (q (q (w 0x2ada017c02b0e52 0x2c39383831072 0x1c8409283eb005e 0x1ca40bc87130006) (w 0x1c6401686b50056 0xc60c0819e8017 0x2c39580430abe 0x1ca41e883970e3a)) (q (w 0x296438f400b8056 0x1cac1f5802f01fa 0x1c9c38e80d102f6 0xc390800b0516) (w 0xf441cb81790e26 0x1ad401587290a22 0x22a4150400b805a 0x14440058a7f07b2)))) (q (q (q (w 0xb435a829f072e 0x1ca41e881790e26 0x1caa016c71d0056 0x2c53f802d0282) (w 0x1ca428883d1072e 0x248c26a400b8056 0x285c2c9864d0922 0x30c14185fb135a)) (q (w 0x1c4411380110476 0x1c543918025136a 0xa440bc8713025e 0x12e439384a3013a) (w 0x110c2c886d512ee 0x1c6c01587291076 0x552008c71d0016 0x4435a802310aa))) (q (q (w 0x12e4393800b0e36 0x1ca438e859112ee 0x24dc01140118056 0xbdc31c87110bfe) (w 0x441ea87190f2a 0x16444bb84b90e4e 0x1c4c38a87230abe 0x1c74005871b02f2)) (q (w 0x45a008c02b0e52 0x3ac33c829100f6 0x23c15a88b3016a 0x9f440c89770d6a) (w 0x1c4412485bf0152 0x1c841ea8719091a 0x1c4c097871b0006 0x1cac015872902f2)))))) (q (q (q (q (q (w 0x1c7400580110c22 0x14a423581608047 0x1c9a016c56b0516 0x1c44289802d003e) (w 0x1c6c0018721091a 0x1ca40bc87130016 0x1844011801f8056 0x1c7400580110e56)) (q (w 0x7c34840118d22 0x1cac00883d90e3a 0x1ca41ea84711076 0x124c46e401f8056) (w 0x15e41668575069e 0xc3450b822101ce 0x4d40618a930b16 0x1c4c38a87230d22))) (q (q (w 0xf64005871b02f2 0x111419584cd0022 0xc390801f0e3e 0xac394871d0e22) (w 0x92400f89da8047 0x7e01587290046 0x12405e865b0e39 0x441ec81790d6a)) (q (w 0xac39480030e42 0x2c38d801f0e32 0x1c84375872b004a 0xf6401587290006) (w 0x1c6c00f87190022 0x4d432d40238016 0x8c38880c30e3a 0xc390801f0e32)))) (q (q (q (w 0xac39481790e26 0x441ec800b0e36 0x1cac4028046803f 0x1c4c0018721091a) (w 0x1c6c015872902f2 0x1c4438e80110016 0xd941b784e68047 0x44235849912ee)) (q (w 0x1ca400f87270ad6 0x144c01140118056 0x1c9c00881610516 0x1ca4005871b003e) (w 0x20940c4400b8056 0x4632e864d0cae 0x43200fc0750905 0x7cc00540238536))) (q (q (w 0xae12b800a804b 0xbe331800312a5 0x1eca021c2db0015 0x2dc19c404788ba) (w 0x12e0618a4e8093 0xcf202dc22b1421 0x2b8c2fa405f8186 0x2ec153881080cb)) (q (w 0x170c0b440678246 0x1ce237800a80d7 0xca03ac2190015 0x8619f83370042) (w 0x32a019c24f0015 0x144c113403f807e 0x247c0a840778a52 0x3a4071874100ae))))) (q (q (q (q (w 0x10a03dc5a910a6 0x8c3df40838376 0x17dc4e786c30cca 0x8742ec8875101a) (w 0x20c0a9869f12fa 0x1d443d8814b0086 0x49a041c00b049e 0x15ac5468a0d09ea)) (q (w 0x6643d9408588f2 0x20e0058083010a 0x20c042c8b70ed1 0x157c28681de8107) (w 0x1434211800a811f 0x20c0cf40938abe 0x26e2af850d158a 0x26a05cc24f0ea1))) (q (q (w 0xc64144409b8522 0x20c3dd82cf0f62 0x21404d80930f3e 0x151a042c00b05b6) (w 0x4142fa409b8c96 0xc7419040c1894a 0x22dc3b487b1026a 0x2c04287bf0086)) (q (w 0x2c05c80830f76 0x15741fb897c8107 0x2e6231800a810b 0x2a063c47b0015) (w 0x5cc00540c988e6 0x35e0ab800a81a3 0x2a056c0ad0d39 0x1fc3d040db82de)))) (q (q (q (w 0x1f5a03fc7cd0ea6 0x92c00540e3803a 0x3b623e800a81d7 0xfc42a184fb04c1) (w 0x113422b87e081eb 0x4d409086c481ef 0x3ee09a8ade81f3 0x181a081c1290d59)) (q (w 0x1c3a84105851e 0x45e1f8819e8223 0x2a08dc46f108d 0x11e4005411d8326) (w 0xf441938a230243 0x187c17186070e12 0x1bb444e870c824b 0x19543158059091a))) (q (q (w 0x95c105824f0dc2 0x5144b180510326 0xc9c23c81250c8e 0x1c2400186370016) (w 0x19a2093c2e30c0e 0x93c304862b0186 0x1c3428685650d52 0x18dc0058327024a)) (q (w 0xb8c30387090006 0x12343704127824e 0xcac12783fd0c56 0x494323839305f6) (w 0x1c2400186370016 0x49a092c2e30c0e 0x49412b8617026a 0xb8c00586070e12))))))) (q (q (q (q (q (q (w 0x2a3400541258c8e 0xba41938963024a 0x4940bb8606824b 0x15ac23c855a824f) (w 0x2c19381270e12 0x19941658ac4824f 0x69c0d0850d06aa 0x123432341378ad6)) (q (w 0x18dc31581370c36 0x11243848003049e 0x1b8400581270c3e 0x7043cc4127864e) (w 0x49e005812704ae 0x145c04587810c0d 0xac3cc80070c3e 0x92045c327024e))) (q (q (w 0x93431541378a12 0xf8c181814d0186 0x186c09282410c3e 0x198c1fe802f0116) (w 0xe4c0938351026e 0x6e323801b0256 0x198c00d80b306b9 0x6e0938351026e)) (q (w 0xc9c08d82a3020d 0xbe3b2812505d2 0xb6c0b0846b01a5 0xd44003866307aa) (w 0x186a045c327024e 0xb6c456802d0a1a 0x22c1248a450c56 0x198c00d8617064e)))) (q (q (q (w 0xb60938351000e 0x58423b83d500ed 0x1d9203bc56b0546 0x198c01680770236) (w 0x4941748327000e 0x6e00d812706a2 0xb62b581210ab5 0x1e6417481050015)) (q (w 0x6c30f8327005a 0x5c093401b805e 0xbe1f988d8802f 0x6e203bc3650cc5) (w 0xc2a9408b8a2a 0x34e04b815c8167 0x2a082c1c303f1 0x804005410783fe))) (q (q (w 0x486104800a8237 0x2a092c45f0015 0x11a4005412788ea 0x5060fb800a827b) (w 0x2a034c0690015 0x174005406380c6 0x186030800a80bb 0x2a0a1c16d0015)) (q (w 0x35c20a400b82b2 0xb9421b414580e6 0xba419384b302ea 0x52619380b90c36) (w 0x5920a5c94b0565 0x13aa0a6c2c90982 0x5040d5415380e6 0xc0c213411b8236))))) (q (q (q (q (w 0x23020aac7ad0f7a 0x49420941578186 0x1841a441598816 0xc61cb803080c3) (w 0x494205800b0471 0x56e17c88868017 0x1e82064c0c90a51 0x112c22787c90012)) (q (w 0x134a0aec7c310ca 0x4c00b415f86c6 0x22c0cf400d801a 0x5400c801a8027) (w 0x35c20c400f801e 0xb643d3401580e6 0x662848074802f 0x250a045cb09069d))) (q (q (w 0x3d400741618256 0x5a6228800e81eb 0x9b207ac0b901e9 0x4020b6c5cb123e) (w 0xdec1bf892314e2 0x35606a8a1e8203 0x1d4c3a485b90e9d 0xe0c24b416f8eba)) (q (w 0x118424b4173826a 0xcc446782e682eb 0x5d4212817785fa 0x145c148855d0946) (w 0x195c31d85ab0a56 0x148c33087df026a 0x164449417588c2 0xcec0db802682f3)))) (q (q (q (w 0xf3417e817912be 0x24f411880b5017e 0x191440782d1003e 0x4d40b987df02ea) (w 0x142400283970a2e 0x19842be85ff02de 0x197c30986570c76 0x148c32e864d002e)) (q (w 0xdec0cd401f88c2 0x1a7426b8605092e 0xa4414b855d0946 0x195c31d85170756) (w 0x5c3d5852b026a 0x19842ff865d0c9a 0x134421240278a46 0xf3417e849702eb))) (q (q (w 0x9c1688231016a 0x7c3d587a5026a 0x17fc0b783970a2e 0x195c31d86610afa) (w 0x1b3200fc4610a46 0x273c4d24027939e 0x3e420380270706 0x150400f83d907ea)) (q (w 0x214c330857d02de 0x7e23085230cbe 0x128c44f816d0d41 0xa4414982970aba) (w 0x1f243e2852b0a2e 0x135c35040f987ea 0x191416a858103da 0x1004029805701f2)))))) (q (q (q (q (q (w 0x15f42ff83970a2e 0x197432686610b56 0x3e61fa87c90f8a 0x10ac350822b04d9) (w 0xa5c2ae84a3060e 0x1f1429585170522 0xb520b6c3f50f92 0x3e40bb816d02ea)) (q (w 0x1f2432b863b0b56 0x15f44e786c507ea 0x3ec29186610bfe 0x1400f87c30f42) (w 0x1d9a00fc16f08c2 0x214c3b587751172 0x118400f85230cbe 0x7e00f876b11e6))) (q (q (w 0xf0a07cc93d0429 0xe5c28b811706d2 0x7c04bc3cf012e 0x1cc08e40198032) (w 0x158c36f401f81ae 0xf3404c81dc823b 0x26f4157836b0a0a 0x10b42b189411136)) (q (w 0x341cb85170a56 0x6609b80188133 0x1e52009c5630025 0x273c362416d90a6) (w 0x1b020b7c57d0ea6 0x15f40b9874f139e 0x2544291866102de 0x9c3ae416f8032)))) (q (q (q (w 0x148c330857d02de 0x214c09188b8804f 0x9b20b7c5230cbe 0x41c0404173898e) (w 0x5241ca806300de 0x43c4da80cf06ea 0x12fc2a080d50216 0x3428b831f079a)) (q (w 0x12fc0b2802700c7 0xe5c00c8951033e 0x1dd40b7876a804f 0x18c01386bb0ece) (w 0xe5c0cf84bf02ca 0x9e09b801912a2 0x1052031c0d114a5 0x35c2058543019a))) (q (q (w 0x1d401384430efa 0x5a400c89510a12 0x9e04c811c8033 0x6600c83f1001d) (w 0x1be2438915071d 0xf9c1bc84ad1249 0x2660e782688103 0x81a00ec01d147d)) (q (w 0x1ec2fe40cf87d6 0x54a068c12f0046 0x30401140d58932 0x111407187ac8183) (w 0x8a071c7e101ee 0x332032c27d00ca 0x129404d410787e6 0x1b3c03388c08137))))) (q (q (q (q (w 0x29cc005801a8217 0x39a005c3970a36 0x61a087c2f1123e 0x24f42d58a0b01be) (w 0x18e4328866f0c82 0x129445c807b11b6 0x4761c180a90256 0x1eb2013c3f1004d)) (q (w 0x4763cb87e9023a 0x47209bc4a704d5 0x8a401387f5003a 0x1fc407187e1059e) (w 0x1f2c356819f1182 0x1b3c05a83b4804f 0x1eb41c18067041e 0x1bca08ec0a90256))) (q (q (w 0x1dc1a586cf045a 0x254409e89b907b2 0xe5c28d811d079e 0x67c3fa88c1063e) (w 0x1f2c01387f10026 0x24d44a840138d5a 0x83401487ee804f 0x83c1bb83850d12)) (q (w 0x1b3c16780870256 0x1eb435680a900ce 0x44c07f4029801a 0xce434482790272) (w 0x16ac2db81d301be 0x1e5c3f486390c66 0x45203bc1670152 0xe14344820d0272)))) (q (q (q (w 0xb3c04380770812 0x19bc2f480670d9e 0x1e5c09587e900f6 0x2d405b800d0152) (w 0xa63d686ad0052 0x57c1e687ef10c5 0x204424e80b50cc6 0xa414882b7055a)) (q (w 0x21c0958121126a 0x2a403386cf059e 0xa600683970d5a 0xf3203bc5870cc5) (w 0x14fc49a815f09e6 0x1fbc24e80b50cc6 0xa4415b82ad1022 0x341cb82cf010e))) (q (q (w 0x263c4df8988816f 0xa41e780c706d2 0x1ab405480670d9e 0x11443314029801a) (w 0xa4063c7f500cf 0x4c3e587e11182 0x7a403c83908053 0x36c25b845909de)) (q (w 0x2d407240798172 0xc7c22c83cd02c6 0x8343318621126a 0xe5c05b80790fde) (w 0x3ac3af80b90a36 0x3409082cf010e 0x9c05487cb0256 0x42c00980290d5a)))))))) (q (q (q (q (q (q (q (w 0x1fd435680a90f96 0x4e009802901ea 0x72c13280910649 0x3fc16b820f01d2) (w 0x9f4054810d035e 0x16dc3568027826a 0x18e42ff85ab0b1a 0x1eb43f883830f2a)) (q (w 0x1fa43cb87cb0eee 0x31a014c013003a 0x9f43cb87e901a2 0x1e635680a90eee) (w 0x43420187410321 0x21d42fe8639035e 0x4d42d185a90b56 0xa540a5408784fa))) (q (q (w 0x17dc0d7810d05ae 0x16cc2d888250bba 0x32c04880ff0b5e 0x2be4074803700ae) (w 0x9f409a85bf010e 0x31c01bc0a9056a 0x13343cb87e90756 0x4c35680790eee)) (q (w 0x4e3d680290f96 0x4c02bc009147d 0x340d540138052 0x1e600682468053) (w 0x26d2043c00d06d1 0x343dc4091801a 0x36006811a816f 0x30205cc397009d)))) (q (q (q (w 0xf40a740c184fa 0x36e015876a8197 0x37e2c685b7004d 0x242072c3d10025) (w 0xac00940e9893e 0x17fc01386a481d7 0x16dc1c185ab0f16 0x1f7c3ca86390b1a)) (q (w 0xc3b780030fb6 0x83c05a804e804f 0x1aba027c3970706 0x1434b8695027e) (w 0x1dc414d809a81eb 0x26e242838f0fda 0xcc027812b01e9 0xe0c226809b0a22))) (q (q (w 0xcc07a404f8026 0x113404d804f0152 0x4c07280270706 0x34401b402781d6) (w 0x1e4c1d586ab04fa 0x1fcc3ba88910fca 0xc2013c0eb004e 0x39400980318abe)) (q (w 0x3043b34027804e 0xc3d2802b0d3a 0xcc3a787ab0026 0x9c3d780270026) (w 0x9e00980e50062 0x15f442280b50171 0x1f0c3e6829b12ba 0x32401988290ea6))))) (q (q (q (q (w 0x1f2416185110006 0x142c3e740318062 0x3940138030806f 0xe5c01d40278026) (w 0x78c35d83d30a22 0x1de43b7876b094a 0x1d22018c0030056 0xc6018802b0066)) (q (w 0x41404383650715 0xc01b803b833e 0xde009802701da 0x14441cb808703e9) (w 0x9c00984a507a6 0x13c01d8548809f 0x9c01880ed006e 0xec1de40318026))) (q (q (w 0x9c009803301da 0xec51e40318062 0xc4013801301da 0x9c1e980ed1076) (w 0x4e009802d0026 0x18e42d5881b1181 0x1ab43e5812b1172 0x1eb43bb87f10f7a)) (q (w 0x7343de40278026 0xde3f080318026 0x1ab2013c01d004d 0x30c3f087ad0ce6) (w 0x4c3de80270ebe 0x1e5201dc01d0062 0x8a409a879704ce 0xc0c1c1841b01c6)))) (q (q (q (w 0x1eb400987bd0fe2 0x26e09a8358809f 0xec01b801d009d 0x1ef2013c7cb004e) (w 0x198a01bc013149e 0xdc1f187f503ca 0x1f2c35680a90256 0x1ddc01380130f7a)) (q (w 0x4c3de87e10606 0x1ddc0ab80310f5a 0x9c02b80130f7a 0x173419a806a8063) (w 0x1d04138858f142e 0x14c18187e90f2e 0x2f4054881b01c2 0xc436783e50246))) (q (q (w 0x18b435680130f7a 0x189440585ab0c7e 0xf943f081550c52 0x1eb43de80310d9e) (w 0x4c3de81cd0026 0x2142018c7cb003a 0x2b7201bc13507c6 0x9c01b87f50ac2)) (q (w 0xc433980c30ebe 0x1ab400987bd0f5a 0x1b3a013c7e10f96 0x1f841818027040a) (w 0x1f2c00987ad0f7a 0x4c3de81cd0062 0xa6c2de401d803a 0xc62b0891c804f)))))) (q (q (q (q (q (w 0xee00180c30ead 0x13e001881b0ead 0x1a9435785270d39 0xac00e40578d56) (w 0x149c10185e680d7 0x30601b8756816b 0x4641f180650e9e 0x1d84061867280cb)) (q (w 0x1943f187af0ef2 0x17c3a9406580ae 0x1e843e6876b0f86 0xc009808300ca) (w 0x16ac06f405f803a 0x72032c6390bfe 0x206c1ab40c98066 0xe0c20386390b56))) (q (q (w 0x20c1f180030a4e 0x23a206fc01d0026 0x2a401b87750096 0xc06f87df11fa) (w 0x74009808307c6 0x4c04180570256 0x206a01bc01d0006 0x4ac05a874f0b42)) (q (w 0xdc3d287ab0066 0xc009808300ae 0xac02f4037803a 0x1943ca405f803a) (w 0x17c126877900cb 0x1fb43f987af0706 0xc02b80370f36 0xde00e80130106)))) (q (q (q (w 0x1d4a02bc8171035 0xc0c02b805f8066 0x20c00187c30f42 0x36a05ac01d0026) (w 0xdc35080b50252 0x1f43694037803a 0x20442d582910c72 0x14ac01d804f0152)) (q (w 0xec18180568077 0x10c41d9403b8706 0x14ac001803b0eae 0xa44047403b8706) (w 0x13e05480c31022 0x13c3ac80650e91 0xee00283830076 0xa441ec86d30ee9))) (q (q (w 0x30c408804b0ce6 0x1f7c47e875d0152 0x7404180030076 0x77a01dc0130a56) (w 0xa04364804b858e 0x20c28680030152 0x13e00e855f0026 0xf641f289370d1d)) (q (w 0x157c3b182750452 0x19d2032c3030452 0x7ac0f880510112 0x4ec1b388db12d2) (w 0x24dc05984a306e6 0x157c1ec83e50b22 0x1941d983830a56 0x9340278303089a))))) (q (q (q (q (w 0x4c00e80830706 0x67a027c0370076 0x12c366405187ee 0x9343ba8673017a) (w 0xc01d804f0fbe 0x20c01b855f0a1a 0xee0958013003a 0x13e1818a0f0479)) (q (w 0x2f434580510ba1 0x157c2a0804f0186 0x20c00186a50d56 0x23ca027c01d0026) (w 0x7401d804f0056 0x5f404e403b806e 0x2a406188110522 0x24dc360404f8256))) (q (q (w 0x176a028c3d907ca 0x1d9c028809b0096 0x1a74027874f049a 0xdc2af850d0076) (w 0xde00e80130106 0x1f0c061867301b5 0x1e84350805f0006 0x740098083006e)) (q (w 0x740098082806f 0x250c1828a2a8077 0x16a42d585fd0c72 0x1d843f680051036) (w 0xf6c1f083e30fe6 0x1d5c25289c68097 0x7400183fb0ec2 0x13e01d801d0096)))) (q (q (q (w 0x1fcc3ae827d004d 0xcac025804f03b6 0x4ac00e803b006e 0x9c049801c804f) (w 0x1a5a013c0c9006e 0x24c357402b8056 0xc3528695091a 0xdc00e80330056)) (q (w 0x9e01380130d3e 0x36c02f80c304dd 0x7400987b10152 0x9c35080db01f6) (w 0xe0c1d94013803a 0x1a5c4798056804f 0x1dac3b787490606 0xc01d803300d6))) (q (q (w 0x24441402b803a 0x133401583fd0ece 0x1a82015c01d0026 0xc3e180c30ce6) (w 0x24342f488ab106e 0xde00e802b0076 0xdc3d080090585 0x24342f488ab106e)) (q (w 0xde01d802b0026 0xa6401888230d91 0xc54352404b8522 0x1f8c52181350096) (w 0x4c00e80030f86 0x8ca025c03b0186 0x1684406880b00b6 0x1f3409a8a2915ee))))))) (q (q (q (q (q (q (w 0xac01d80c30096 0x7409a8170809f 0x13c350803b0186 0x30c02586730606) (w 0x1aba027c02b0076 0xac01d80c30ce6 0x1a2c332800e80a3 0x4c35389c907f2)) (q (w 0x59c2c0801d0076 0x19cc18181350b3a 0x1a84015803b0186 0xac01d80c30ce6) (w 0x13c05580a500a2 0xac01b804b000a 0x1ebc00485488097 0x2b9c018404f8026))) (q (q (w 0x1a72018c2910f0a 0x1e8409a8031062a 0x4c027850d0d52 0xec061801d0056) (w 0x302018c0370096 0x1d4c00e802b0006 0x241de40038076 0xe00980030e9e)) (q (w 0xde2c884b9001d 0x2b04483809b0d29 0xc3b0803707b2 0xc43a9801d0026) (w 0x74019802b0076 0xe00e80130ad6 0xa009c12b00f5 0x1400940038a12)))) (q (q (q (w 0xf6420040138452 0x84305401d93b2 0xe1400e40218622 0x643b0401d8266) (w 0xfc19d402b8ea2 0x64368403181ce 0x643b440338d86 0x16400e40378ef2)) (q (w 0x1f3200ec65f10a6 0x173201dc7b10032 0x1d0449389a1075a 0x1eca025c12f007f) (w 0x1fca027c7d90032 0x1eda028c7bb0032 0x1c3cf4057800e 0x16e1f9800e80b3))) (q (q (w 0x17e3cf80190f5d 0x13a032c1271041 0x36400d406b8a0e 0xbd404383f3005e) (w 0xe5c1e783a9001e 0x1f6096803e80f7 0x1f8a041c41f1229 0x512043c7d913f6)) (q (w 0xc2058237019a 0xa6c40980f28113 0x24e03a8110811f 0xaa411886450349) (w 0x17fc2be85ab01ba 0x4a429184830cc2 0xc012409b8536 0x49c18d8060813b))))) (q (q (q (q (w 0xc179804d079e 0x8c07c82d4809b 0x18614d80fb0096 0x227c2e7807d030d) (w 0x209425280111416 0x193432f88530cae 0x84a008c3830cba 0x8ba03ec003074e)) (q (w 0x17d440688250106 0x15403e82730046 0x943b340238536 0x140434e80230107) (w 0x153403f80150f4a 0x35c24c80730112 0x1c02f82290032 0x8e001804d0f4e))) (q (q (w 0x51c10d85351439 0x1054083800b00ff 0x146c205800b82b2 0x1a7402a844308c2) (w 0x35c3d084410d82 0x1e9c003805f072e 0x8c0418003009a 0x5aa011c003009a)) (q (w 0xfc11785c3031e 0xac440688fb10a6 0x17e42fe815d089e 0x3ec16984830bea) (w 0xc11480050536 0x180c17881d6807f 0xf342e4861905fa 0x249c3a080a70146)))) (q (q (q (w 0x4c08380390602 0x1aec31d861310a6 0x148c22086570cbe 0x1b43b7876b0256) (w 0x103c01f85590ee2 0x8a4002804d072e 0xbe417584f50112 0x94403c81c704e6)) (q (w 0x1cc2a6850100fa 0xc06b8499002a 0xddc25180d48073 0xf3417e8337084a) (w 0x41c1a9863b0c26 0xc3c01986570cbe 0xec04381e108a6 0x5041288039006e))) (q (q (w 0xbe403e827300f2 0x5427a850105d6 0x126403980890a9a 0xe5c06b8007081e) (w 0xce001804d0032 0x2094037808f0d55 0x1a8401cc5230cae 0x195c412806f0136)) (q (w 0xfe11480050a46 0x34a02fc00300fd 0x102c0ac805f00c6 0x35c22187870a36) (w 0x14202fc003072e 0xfc3e680070b72 0x8c019805f0032 0xf9c01a80208033)))))) (q (q (q (q (q (w 0x249c47280a70146 0x23cc0b080130022 0x1c3ba83830d2e 0x214c3098229000a) (w 0x5c01285230cbe 0x1974326804d081e 0x46001805f0a46 0x4400180250ed5)) (q (w 0x4600c80230066 0x640088025006d 0x1d2008c003000e 0x17400f40178006) (w 0x6600181410286 0xbc407784cf0061 0x249c1a786190b5a 0x47c40782950e82))) (q (q (w 0x184c33085ab01f6 0x2343a4865f10a6 0x184c18080190036 0x195c32f867d0c76) (w 0x1d4c17f830f003a 0x1d3c3ab802b0d2a 0x94403c8017000a 0xbac17c807d04e6)) (q (w 0x153400a84f50a02 0x1c24c80730112 0xc026839701ae 0x12c10a832e8033) (w 0x101c0d1869503da 0x1d740028383026a 0x197c42986610bfe 0x1c0158753003b)))) (q (q (q (w 0x1d2200fc75d0ef6 0x1d3c062801f004a 0x441c78019002e 0xe2008c003009a) (w 0x27bc26a401980aa 0x1a404284a3084a 0x27a436186850122 0x15c00c87bf139e)) (q (w 0x195c31d86610afa 0x112c291865d0c9a 0xffa00cc0070f76 0x1ec400c801f804a) (w 0x2234248849f09f6 0x49c0328aab146e 0x103c02c800905e6 0xc003801101ae))) (q (q (w 0x1b0c4ca87be8013 0x214c1ff89cf00c2 0x1e42ff857d0c76 0x198432b865f04a2) (w 0x113c187807d0d3e 0x5412284f50a02 0x1cc3b9854d0f62 0x1dfc02b80d70932)) (q (w 0xc00480070022 0x1eec2dc83168033 0x2400c801f000e 0x4404980030022) (w 0xe9401740098006 0x2bc058801b001e 0xc02140118006 0x1eb401687aa8033))))) (q (q (q (q (w 0x1d040878618803f 0x209447d88531242 0x17e42fe80a3014e 0x9cc08680d10bea) (w 0x1404040807d0d5a 0x22400a854d0fc2 0x4d414d849900e6 0x35c3f487770fe2)) (q (w 0x13400f8017000a 0x1fc40b487f50006 0x5600b80190ebe 0xc27c80110425) (w 0x861398288803f 0xa6c06786cf003e 0x2c40ad401f8706 0x8e00180b910ee))) (q (q (w 0x21ac24889e11171 0x4400183830426 0x1f8407b84a50042 0xa6c06786cf026a) (w 0x13342a085730706 0x1eb43af8777002a 0x35c00b8019009a 0x2a010c0030012)) (q (w 0x7c010840b024a 0xe5c14d80cf0d9e 0x1ddc00b875f01ae 0x643d680150706) (w 0x2e0018009009a 0x217200fc835139d 0x105a010c91d01d2 0x8c01085370746)))) (q (q (q (w 0x140408b801f0d9e 0x1d7c28b84cd0426 0x543d680d7002e 0xc00c804d0eee) (w 0x7c00886ce8043 0x1ddc00b875f0042 0x1eb400a800b0fea 0x46004804d0032)) (q (w 0x7c3678a9b0cc5 0x1d7c3d6801100f2 0x1ddc00a804d002e 0x2c3fa852b0a2e) (w 0x9400180190012 0x2400c87cb0006 0xc24680448017 0x1fc413d848e8023))) (q (q (w 0x1f8402087730ebe 0x1eb41f181350022 0x1f2c00180d700e2 0x46004800b0f7a) (w 0x1e0403b821f0019 0xc24c80730ac2 0x1e5444a853a801b 0x561c183a905d6)) (q (w 0x84c3318a9b00f1 0x1eb400a84f70a06 0x56001852b00e2 0x7e09a80c3041d) (w 0x1b3c00a80a1008a 0x35c09a802707ca 0x1eb400687f10706 0x84a00ac00300e2))))))))) (q (q (q (q (q (q (w 0x53403c80290422 0x1b3c00f8a9f0142 0x4943af82870902 0x543f0840b0082) (w 0xf5c00687f10706 0x2c3de80710f5a 0x1ddc00887f501ae 0x243e580030012)) (q (w 0x260018043013a 0x2e2d586390f29 0x2ba006c0170ebd 0xc12940118006) (w 0xe001825a802b 0x1f2a010c0190f95 0x110414240238076 0x2420e40258012))) (q (q (w 0x24012841c804f 0x1d7c23f86ce8053 0x110435d40298052 0x244e080290e92) (w 0xf3c42f801a8053 0x1ec008805b0006 0x1bc02a83808007 0x242918657104a)) (q (w 0x8bc06582308023 0x26200dc29b0552 0x15f4112867112de 0xb4c0d882770036) (w 0x1f4414d813501ba 0x75200dc0090a0e 0x8c448a80a7007a 0x20940098645045e)))) (q (q (q (w 0x6c2fa85fd101a 0x106c28387d10f46 0xc008895b015a 0x1414280090536) (w 0x448f40118012 0x5e42e5833901ce 0x16ac322894b042a 0x9dc06e81b10afa)) (q (w 0x852000c29b05a6 0x431c804b1296 0xa6c09a82d301ba 0x100c21e89588003) (w 0x12c3a080a7042a 0x19bc2be88530026 0x1fa435680010ce2 0xb4c06e80030f5a))) (q (q (w 0x542000c29b026a 0x4c3a080a7021e 0x1914356801390a6 0x17e42fe880d11f6) (w 0xc3d680010bea 0x443af87e90536 0x11c0148135000a 0x141c3bb40018012)) (q (w 0x2400080118eda 0x600b80091382 0x9c00480030665 0x23c00e401b804a) (w 0x115c32b882500de 0x4266801b0ef6 0x4241b081368037 0x19c42be85bb04c6))))) (q (q (q (q (w 0x12944f580fd047e 0x1f5c3f487e101c6 0x198a00ec0090536 0x1bcc00e813d013e) (w 0x4c434487ad079e 0x25409a80dd03de 0x2ec1f5898b0bea 0x33a00ec6cf0ebe)) (q (w 0xa6c367801d0706 0x1ffc025401d8ebe 0x9609a82b902e6 0x203447d86450025) (w 0x4e2fa85f90bfa 0x9431880bf0689 0x37415c81ed0096 0x1ab409a829b0026))) (q (q (w 0x1fa400e80030f5a 0x4002801b0ebe 0x244e08009008e 0x400480108003) (w 0x600c809d002e 0xe1d588ad07fd 0x1ddc14d8135132d 0xe000800307c6)) (q (w 0x400180070019 0x1fc2001c09d0032 0x1c010400d800e 0x5ca000c0030002) (w 0x1c027400381e2 0x4600080090fae 0x2dc00740138a0e 0x5ca007c561002a)))) (q (q (q (w 0x2e09a84a70016 0x15f42d589d10005 0xae4383800b0c86 0x17f2001c13502ce) (w 0x1ab4001800b82da 0x1fc401187ad088a 0x4400280671266 0x1fd43de875f0fd2)) (q (w 0x1f2a001c0010026 0x1fd400786cf1502 0x4c35640158002 0x1c1c1bf801e8037) (w 0x7609a82b9060a 0x15e44a180a306f9 0x17f447d885315f2 0x6c50b801d0bf2))) (q (q (w 0x1409a8a930b16 0x3422280c30fd2 0xc009875f002a 0x5c00987cb0022) (w 0x24000806a8007 0x31c3de4007800e 0x1fd2004c001000e 0x1c00487bd012e)) (q (w 0x14c383400d8002 0x122008c20f01ce 0x18e42d58011017e 0x1fa400282b91172) (w 0xe0c08186ad0ebe 0x1fc400687ad0046 0x2c00080070012 0x1eb400487f10046)))))) (q (q (q (w 0x260008007001a 0x1fd4540800f0d9d 0x400480070ebe 0x15f42d582e08003) (w 0x2e06186390bfe 0x18b40058297100d 0x2a006c1350806 0x4d4204884f03da)) (q (w 0xdfc4d98304801f 0x4d40618a17001e 0x402008c00d07c2 0xa0c440880b014e) (w 0xc1404582150bea 0x2c0b084090b9a 0xf8400882970526 0x1fa43568a17001a))) (q (q (w 0x1fc409a80c30006 0x143af80090002 0xa5c0054003800e 0xe0c35688b9001e) (w 0x1400087f10006 0x4d4003875f0fd2 0x5c00387cb0012 0x2743bb40018032)) (w 0xc80010026 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u110 (R u106 Z2361 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2367 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2372 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2374 106) 110) 126)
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
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1221,(R (R Z2457 u44 44) u46 46),Z3620⟩,⟨Z400,Z1517,Z2698,Z3904⟩,⟨(R Z695 u46 46),Z1771,(R u121 Z2943 121),Z4008⟩,⟨(R u92 Z1017 92),Z2026,Z3325,Z4084⟩⟩,⟨⟨(R u1 Z37 1),(R u92 Z1316 92),Z2604,Z3716⟩,⟨Z459,Z1566,(R Z2802 u102 102),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u12 Z783 12),Z1809,Z3052,(R Z4027 u20 20)⟩,⟨(R u85 Z1065 85),(R u106 Z2152 106),Z3432,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1375 92),Z2646,Z3791⟩,⟨(R u12 Z521 12),Z1595,Z2850,Z3969⟩,⟨(R u21 (R u1 Z842 1) 21),Z1851,Z3211,Z4045⟩,⟨(R u85 Z1110 85),Z2214,Z3501,(R Z4133 u112 112)⟩⟩,⟨⟨Z177,Z1447,Z2678,Z3864⟩,⟨(R (R u12 Z587 12) u44 44),(R u37 (R u1 Z1672 1) 37),Z2890,Z3988⟩,⟨Z932,(R u37 Z1971 37),(R u126 Z3292 126),Z4064⟩,⟨(R u85 Z1166 85),Z2387,Z3570,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1226,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3649⟩,⟨Z404,(R u126 Z1539 126),(R u101 (R u85 Z2736 85) 101),Z3915⟩,⟨Z749,Z1782,(R u58 (R u57 Z2950 57) 58),Z4012⟩,⟨(R u92 Z1026 92),Z2043,Z3333,Z4088⟩⟩,⟨⟨(R u65 Z62 65),Z1341,(R (R Z2618 u49 49) u59 59),Z3724⟩,⟨(R u12 Z471 12),Z1577,Z2814,(R Z3956 u78 78)⟩,⟨(R u12 Z789 12),Z1817,(R Z3099 u122 122),(R Z4031 u20 20)⟩,⟨(R u85 Z1073 85),(R (R u106 Z2167 106) u122 122),Z3437,Z4109⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1424 92),Z2650,Z3825⟩,⟨Z532,Z1599,Z2855,Z3974⟩,⟨(R u85 (R u65 Z875 65) 85),Z1868,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4050⟩,⟨(R u21 Z1130 21),Z2220,Z3519,(R Z4137 u112 112)⟩⟩,⟨⟨Z186,(R u85 Z1481 85),Z2683,Z3880⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2907,Z3992⟩,⟨(R Z957 u20 20),(R u101 Z1995 101),Z3299,Z4069⟩,⟨Z1180,Z2391,Z3578,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R Z2588 u122 122),Z3656⟩,⟨(R u1 Z417 1),Z1553,Z2753,(R (R Z3943 u20 20) u78 78)⟩,⟨Z772,Z1791,(R u121 Z3028 121),(R Z4018 u20 20)⟩,⟨(R u92 Z1033 92),(R (R Z2059 u102 102) u112 112),Z3351,Z4092⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2630,Z3760⟩,⟨(R u106 Z505 106),Z1584,Z2829,Z3961⟩,⟨(R u12 Z794 12),Z1825,(R u126 (R u110 Z3187 110) 126),Z4036⟩,⟨(R u21 Z1078 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3452,(R Z4124 u112 112)⟩⟩,⟨⟨Z141,(R u92 Z1431 92),Z2658,Z3831⟩,⟨Z554,(R (R Z1628 u28 28) u64 64),Z2869,Z3980⟩,⟨Z921,(R u101 Z1894 101),Z3252,Z4055⟩,⟨(R u21 Z1140 21),(R u106 Z2252 106),Z3525,Z4142⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R u85 Z1493 85),Z2687,Z3886⟩,⟨Z656,(R Z1737 u42 42),Z2911,Z3998⟩,⟨Z971,(R u101 Z1999 101),Z3308,Z4073⟩,⟨Z1202,Z2425,Z3612,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1282,(R Z2593 u122 122),Z3665⟩,⟨(R u65 Z446 65),Z1559,(R u126 Z2790 126),(R Z3947 u78 78)⟩,⟨Z777,Z1799,(R u121 Z3038 121),(R Z4022 u20 20)⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2100 106) 121),Z3372,Z4098⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1369 92),Z2642,Z3764⟩,⟨(R u12 Z516 12),Z1588,Z2840,Z3965⟩,⟨Z811,(R Z1840 u44 44),(R u126 Z3199 126),(R Z4041 u112 112)⟩,⟨(R u85 Z1105 85),Z2198,Z3465,Z4128⟩⟩,⟨⟨(R u12 Z159 12),(R u92 (R Z1441 u76 76) 92),Z2674,Z3860⟩,⟨Z558,(R u92 Z1633 92),(R Z2883 u64 64),Z3984⟩,⟨Z925,(R Z1931 u46 46),Z3261,Z4059⟩,⟨(R u21 Z1144 21),Z2382,Z3563,Z4147⟩⟩,⟨⟨Z334,Z1506,Z2691,(R Z3900 u20 20)⟩,⟨Z676,(R u106 Z1758 106),(R u121 Z2938 121),Z4002⟩,⟨Z983,Z2016,Z3319,Z4078⟩,⟨Z1216,(R (R Z2429 u109 109) u112 112),Z3616,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1223,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3632⟩,⟨Z401,(R Z1525 u62 62),Z2700,Z3905⟩,⟨(R Z697 u46 46),Z1773,(R u121 Z2944 121),Z4009⟩,⟨Z1018,Z2028,Z3327,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z38 1),(R u92 Z1325 92),Z2613,Z3719⟩,⟨(R u12 Z460 12),Z1569,Z2806,(R Z3953 u78 78)⟩,⟨(R u12 Z784 12),Z1811,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4028 u20 20)⟩,⟨(R u85 Z1066 85),(R u110 (R u106 Z2154 106) 110),Z3433,Z4106⟩⟩,⟨⟨(R u65 Z116 65),Z1393,Z2647,Z3792⟩,⟨(R u12 Z522 12),Z1596,Z2851,Z3971⟩,⟨(R u85 (R u65 Z862 65) 85),Z1865,Z3231,Z4046⟩,⟨(R u85 Z1111 85),Z2217,Z3505,(R Z4134 u112 112)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),Z2680,Z3866⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2898,Z3989⟩,⟨Z936,(R u101 Z1985 101),(R u126 Z3294 126),Z4065⟩,⟨(R u85 Z1168 85),Z2388,Z3572,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1227,(R u121 Z2516 121),Z3651⟩,⟨Z405,(R u126 Z1541 126),(R u101 (R u85 Z2742 85) 101),(R Z3940 u78 78)⟩,⟨Z756,Z1785,(R u58 (R u57 Z2955 57) 58),Z4015⟩,⟨Z1027,Z2044,Z3337,Z4089⟩⟩,⟨⟨(R u65 Z63 65),Z1358,(R Z2619 u59 59),Z3756⟩,⟨(R u12 Z473 12),Z1580,Z2815,(R Z3957 u78 78)⟩,⟨(R u12 Z790 12),Z1818,(R u126 (R u121 Z3132 121) 126),(R Z4033 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,Z3439,Z4110⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1425 92),Z2652,Z3826⟩,⟨Z538,Z1600,Z2856,Z3976⟩,⟨Z883,Z1869,(R (R Z3236 u59 59) u64 64),Z4051⟩,⟨(R u21 Z1131 21),Z2221,Z3521,(R Z4138 u112 112)⟩⟩,⟨⟨Z247,(R u85 Z1484 85),Z2684,Z3881⟩,⟨Z618,Z1712,Z2908,Z3993⟩,⟨(R Z959 u20 20),(R u101 Z1996 101),(R u126 Z3301 126),(R Z4070 u112 112)⟩,⟨Z1182,Z2392,Z3579,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1271 121),(R Z2589 u122 122),Z3658⟩,⟨(R u65 Z434 65),Z1554,Z2765,(R Z3944 u78 78)⟩,⟨Z773,Z1796,(R u121 Z3029 121),(R Z4019 u20 20)⟩,⟨Z1038,(R (R Z2061 u102 102) u112 112),Z3352,Z4095⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2636,Z3761⟩,⟨(R (R Z506 u76 76) u78 78),Z1585,Z2837,Z3962⟩,⟨(R u12 Z795 12),Z1828,(R u126 (R u110 Z3192 110) 126),Z4037⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3454,Z4125⟩⟩,⟨⟨(R u12 Z150 12),(R u92 Z1433 92),Z2659,Z3832⟩,⟨Z555,(R (R Z1629 u28 28) u64 64),Z2878,(R Z3981 u20 20)⟩,⟨Z922,(R u101 Z1896 101),Z3258,(R Z4056 u112 112)⟩,⟨(R u21 Z1141 21),Z2257,Z3540,Z4143⟩⟩,⟨⟨(R Z323 u5 5),Z1500,Z2688,(R Z3896 u78 78)⟩,⟨(R (R (R Z666 u69 69) u78 78) u109 109),(R u106 Z1752 106),(R u121 Z2935 121),(R Z3999 u112 112)⟩,⟨Z972,(R u101 Z2000 101),(R Z3315 u112 112),Z4074⟩,⟨(R Z1203 u20 20),Z2426,Z3613,Z4164⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2594,Z3668⟩,⟨(R u65 Z449 65),Z1560,Z2792,(R Z3948 u78 78)⟩,⟨(R u12 Z778 12),Z1800,(R u121 Z3039 121),(R Z4024 u20 20)⟩,⟨(R u85 Z1061 85),(R u121 Z2106 121),Z3388,Z4101⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1370 92),Z2643,Z3784⟩,⟨(R u12 Z518 12),Z1589,Z2841,Z3966⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z1842 u44 44),(R u126 (R u110 Z3200 110) 126),Z4042⟩,⟨(R u85 Z1106 85),Z2205,Z3467,Z4129⟩⟩,⟨⟨(R Z164 u20 20),(R u92 (R Z1443 u76 76) 92),Z2675,Z3861⟩,⟨(R Z559 u76 76),Z1656,(R Z2884 u64 64),Z3985⟩,⟨Z927,Z1958,Z3262,Z4060⟩,⟨Z1154,Z2383,Z3564,Z4148⟩⟩,⟨⟨Z335,Z1511,Z2692,Z3901⟩,⟨Z692,(R Z1761 u102 102),(R u121 Z2939 121),Z4003⟩,⟨Z985,Z2019,Z3321,Z4079⟩,⟨Z1217,(R (R Z2430 u109 109) u112 112),Z3617,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1224,(R (R Z2459 u46 46) u64 64),Z3635⟩,⟨Z402,(R u126 Z1530 126),(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨Z724,Z1774,(R (R u121 Z2945 121) u122 122),Z4010⟩,⟨(R u92 Z1020 92),Z2029,Z3328,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z41 1),(R u92 Z1328 92),(R (R Z2615 u49 49) u59 59),Z3721⟩,⟨(R u12 Z462 12),Z1571,Z2811,(R Z3954 u78 78)⟩,⟨Z787,Z1813,(R u92 Z3088 92),(R Z4029 u20 20)⟩,⟨(R u85 Z1068 85),(R u110 (R u106 Z2156 106) 110),Z3434,Z4107⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1421 92),Z2648,Z3816⟩,⟨Z528,Z1597,Z2852,(R Z3972 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1866,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4047⟩,⟨(R u85 Z1112 85),Z2218,Z3506,(R Z4135 u112 112)⟩⟩,⟨⟨Z180,(R u21 Z1461 21),Z2681,Z3868⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2899,Z3990⟩,⟨Z954,(R u101 Z1986 101),Z3295,Z4066⟩,⟨(R u85 Z1170 85),Z2389,Z3575,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1228,Z2537,Z3652⟩,⟨Z406,(R u126 Z1544 126),(R u101 (R u85 Z2745 85) 101),(R Z3941 u78 78)⟩,⟨Z763,Z1787,(R u121 Z3026 121),Z4016⟩,⟨(R u92 Z1029 92),Z2047,Z3339,Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1362 u25 25) u28 28),Z2623,Z3758⟩,⟨(R Z484 u42 42),Z1582,Z2823,(R Z3958 u78 78)⟩,⟨Z792,Z1822,(R u126 (R u121 Z3138 121) 126),Z4034⟩,⟨Z1076,Z2188,Z3449,Z4111⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1427 92),Z2653,Z3829⟩,⟨Z550,Z1601,Z2859,Z3977⟩,⟨(R Z906 u20 20),Z1870,Z3245,Z4052⟩,⟨(R u21 Z1132 21),Z2222,Z3522,(R Z4140 u112 112)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1487 85),Z2685,Z3883⟩,⟨Z622,Z1724,Z2909,Z3994⟩,⟨Z968,(R u101 Z1997 101),(R u126 Z3303 126),Z4071⟩,⟨Z1191,Z2394,Z3602,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),(R Z2591 u122 122),Z3660⟩,⟨(R u65 Z437 65),Z1557,Z2769,(R Z3945 u78 78)⟩,⟨Z775,Z1797,(R u121 Z3036 121),(R Z4020 u20 20)⟩,⟨(R u21 Z1044 21),(R (R Z2063 u102 102) u112 112),Z3353,Z4096⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1366 u28 28) u59 59),Z2639,Z3762⟩,⟨Z512,Z1586,Z2838,(R Z3963 u20 20)⟩,⟨(R u12 Z796 12),Z1837,(R u126 Z3193 126),Z4038⟩,⟨(R u85 Z1103 85),(R (R Z2195 u44 44) u59 59),Z3456,Z4126⟩⟩,⟨⟨(R u12 Z152 12),(R u92 Z1435 92),Z2661,Z3854⟩,⟨Z556,(R (R Z1631 u28 28) u64 64),(R Z2880 u64 64),(R Z3982 u20 20)⟩,⟨Z923,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3259,Z4057⟩,⟨(R u21 Z1142 21),(R u106 Z2263 106),Z3545,Z4144⟩⟩,⟨⟨Z331,Z1501,Z2689,Z3897⟩,⟨(R (R (R Z668 u69 69) u78 78) u109 109),(R u106 Z1753 106),(R u121 Z2936 121),(R Z4000 u112 112)⟩,⟨Z980,Z2009,Z3317,Z4075⟩,⟨(R Z1205 u20 20),Z2427,Z3614,Z4166⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1309 u25 25) u28 28),Z2600,Z3670⟩,⟨(R u65 Z450 65),Z1562,(R u126 Z2794 126),(R Z3949 u78 78)⟩,⟨Z780,Z1801,(R u121 Z3040 121),(R (R Z4025 u20 20) u112 112)⟩,⟨(R u85 Z1062 85),(R u110 (R u106 Z2144 106) 110),Z3417,Z4102⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1372 92),Z2644,Z3787⟩,⟨(R u12 Z519 12),Z1591,Z2842,Z3967⟩,⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R Z1843 u44 44),(R u126 (R u110 Z3204 110) 126),Z4043⟩,⟨(R u85 Z1107 85),Z2207,Z3488,Z4130⟩⟩,⟨⟨Z173,(R u92 (R Z1445 u76 76) 92),Z2676,Z3862⟩,⟨(R u12 Z566 12),Z1659,(R Z2885 u64 64),Z3986⟩,⟨Z929,(R u37 Z1959 37),Z3263,Z4061⟩,⟨(R u85 Z1156 85),Z2385,Z3566,Z4149⟩⟩,⟨⟨Z344,Z1512,Z2693,Z3902⟩,⟨(R Z693 u46 46),Z1765,(R u121 Z2941 121),Z4004⟩,⟨Z986,Z2022,Z3322,Z4080⟩,⟨Z1218,(R (R Z2432 u109 109) u112 112),Z3618,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨Z403,(R u126 Z1533 126),(R u37 (R u21 Z2716 21) 37),Z3913⟩,⟨Z747,Z1775,(R u58 (R u57 Z2948 57) 58),Z4011⟩,⟨(R u92 Z1023 92),Z2031,Z3331,Z4087⟩⟩,⟨⟨(R u1 Z44 1),(R Z1339 u122 122),(R (R Z2616 u49 49) u59 59),Z3722⟩,⟨(R u12 Z470 12),Z1572,Z2813,(R Z3955 u78 78)⟩,⟨(R u12 Z788 12),Z1814,(R u92 Z3097 92),(R Z4030 u20 20)⟩,⟨(R u85 Z1069 85),(R u110 (R u106 Z2161 106) 110),Z3436,Z4108⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1422 92),Z2649,Z3823⟩,⟨Z531,Z1598,Z2854,Z3973⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4049⟩,⟨Z1129,Z2219,Z3517,(R Z4136 u112 112)⟩⟩,⟨⟨Z183,(R u85 Z1475 85),Z2682,Z3875⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2906,Z3991⟩,⟨Z956,(R u101 Z1987 101),Z3297,Z4067⟩,⟨(R u85 Z1171 85),Z2390,Z3577,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),Z2541,Z3654⟩,⟨(R u1 Z408 1),(R Z1547 u78 78),(R u101 (R u85 Z2746 85) 101),(R Z3942 u78 78)⟩,⟨Z767,Z1788,(R u121 Z3027 121),(R Z4017 u20 20)⟩,⟨(R u92 Z1030 92),Z2056,Z3341,Z4091⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2626,Z3759⟩,⟨(R u106 Z495 106),Z1583,Z2824,(R Z3960 u78 78)⟩,⟨Z793,Z1824,(R u121 Z3144 121),Z4035⟩,⟨(R u21 Z1077 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3451,Z4113⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1429 92),Z2655,Z3830⟩,⟨Z551,Z1606,Z2865,Z3978⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),Z3251,Z4053⟩,⟨(R u21 Z1133 21),(R u106 Z2251 106),Z3524,Z4141⟩⟩,⟨⟨Z285,(R u85 Z1490 85),Z2686,Z3885⟩,⟨(R Z644 u5 5),Z1725,Z2910,Z3997⟩,⟨Z969,(R u101 Z1998 101),(R u126 Z3305 126),Z4072⟩,⟨Z1197,Z2401,Z3610,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1280 121),(R Z2592 u122 122),Z3661⟩,⟨(R u65 Z443 65),Z1558,(R Z2778 u62 62),(R Z3946 u78 78)⟩,⟨Z776,Z1798,(R u121 Z3037 121),(R Z4021 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2093 106) 121),Z3359,Z4097⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1368 92),Z2641,Z3763⟩,⟨(R u12 Z515 12),Z1587,Z2839,Z3964⟩,⟨Z797,(R Z1839 u44 44),(R u126 (R u110 Z3198 110) 126),Z4040⟩,⟨(R u85 Z1104 85),(R (R Z2196 u41 41) u59 59),Z3458,Z4127⟩⟩,⟨⟨(R u12 Z156 12),(R u92 Z1438 92),Z2664,Z3858⟩,⟨Z557,(R (R Z1632 u28 28) u64 64),(R Z2881 u64 64),Z3983⟩,⟨Z924,(R u37 Z1906 37),Z3260,Z4058⟩,⟨(R u21 Z1143 21),(R (R Z2274 u76 76) u112 112),Z3546,Z4145⟩⟩,⟨⟨Z333,Z1503,Z2690,Z3899⟩,⟨(R (R (R Z669 u69 69) u78 78) u109 109),Z1754,(R u121 Z2937 121),Z4001⟩,⟨Z982,Z2011,Z3318,Z4076⟩,⟨Z1215,Z2428,Z3615,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 Z1315 92),Z2601,Z3672⟩,⟨Z455,Z1563,(R u126 Z2797 126),(R Z3951 u78 78)⟩,⟨Z781,Z1808,(R u121 Z3041 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1064 85),(R u110 (R u106 Z2148 106) 110),Z3427,Z4104⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1373 92),Z2645,Z3789⟩,⟨(R u12 Z520 12),Z1592,Z2849,Z3968⟩,⟨Z830,(R Z1844 u44 44),(R u126 (R Z3206 u122 122) 126),Z4044⟩,⟨(R u85 Z1109 85),Z2211,Z3500,Z4132⟩⟩,⟨⟨Z174,(R u92 (R Z1446 u76 76) 92),Z2677,Z3863⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1666 1) 37),Z2888,Z3987⟩,⟨Z930,(R u37 Z1961 37),(R u126 Z3291 126),Z4062⟩,⟨(R u85 Z1157 85),Z2386,Z3569,Z4150⟩⟩,⟨⟨Z346,Z1514,Z2696,Z3903⟩,⟨(R Z694 u46 46),Z1770,(R u121 Z2942 121),Z4006⟩,⟨Z1016,Z2025,Z3323,Z4083⟩,⟨Z1220,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3619,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
