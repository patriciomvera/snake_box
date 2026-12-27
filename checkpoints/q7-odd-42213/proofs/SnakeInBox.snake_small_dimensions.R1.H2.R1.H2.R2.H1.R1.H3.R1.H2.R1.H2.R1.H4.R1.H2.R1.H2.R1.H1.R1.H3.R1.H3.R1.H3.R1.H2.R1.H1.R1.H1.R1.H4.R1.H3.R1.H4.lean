import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2720569 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115624304816) (lf 3391797) (lf 9518817198302440767492)) (node (lf 117108525670547) (lf 8707854109071898083468) (lf 116558702215196) (lf 117108525670547)) (node (lf 55528894341157) (lf 14967070935) (lf 14362001475) (lf 55528894341157)) (node (lf 103366241058964) (lf 130857723101360) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 13221666949) (lf 8412670172896167502018) (lf 3342667) (lf 13221666949)) (node (lf 118207768879239) (lf 1712333) (lf 14227767331) (lf 118207768879239)) (node (lf 127005875364007) (lf 1876069) (lf 126458065109076) (lf 127005875364007)) (node (lf 66524816023607) (lf 7986798679) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 110512261111943) (lf 8486430125394151096454) (lf 3457383) (lf 110512261111943)) (node (lf 17044376608787) (lf 122060220711062) (lf 1376376) (lf 17044376608787)) (node (lf 11879686309) (lf 57731273498697) (lf 138553901154406) (lf 11879686309)) (node (lf 139100906021021) (lf 17114579134) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 927837191354310790) (lf 1679555) (lf 11275534360) (lf 927837191354310790)) (node (lf 10551960982613777367054) (lf 68725718556701) (lf 12214796342) (lf 10551960982613777367054)) (node (lf 12953460911) (lf 69826438291535) (lf 12953460911) (lf 12953460911)) (node (lf 106115691372719) (lf 3375385) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 1204359) (lf 680003) (lf 3522869) (lf 1204359)) (node (lf 99516339626117) (lf 14966972615) (lf 139648446742556) (lf 99516339626117)) (node (lf 95119098552453) (lf 14967038111) (lf 1597560) (lf 95119098552453)) (node (lf 93696104730989123407855638) (lf 2072805) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 79187223900077411688054791) (lf 43435608825863) (lf 3490133) (lf 79187223900077411688054791)) (node (lf 118209782210711) (lf 1712273) (lf 1925155) (lf 118209782210711)) (node (lf 792726454291169416) (lf 13134568226422340206628) (lf 139652204838996) (lf 792726454291169416)) (node (lf 1531963) (lf 2072701) (lf 1531963) (lf 1531963))) (node (node (lf 92919001391241) (lf 4899528773) (lf 3252619) (lf 92919001391241)) (node (lf 102814874558611) (lf 8120885321) (lf 12080144436) (lf 102814874558611)) (node (lf 15906349229) (lf 1958123) (lf 17047576702) (lf 15906349229)) (node (lf 139100905906333) (lf 8523817025) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 10403111059) (lf 1794255) (lf 10201096216) (lf 10403111059)) (node (lf 1581215) (lf 14832853149) (lf 13087801408) (lf 1581215)) (node (lf 106114751733905) (lf 16040911055) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551866551) (lf 3490073) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1089541) (lf 55530505183301) (lf 3506487) (lf 1089541)) (node (lf 1237015) (lf 1712209) (lf 10604183582) (lf 1237015)) (node (lf 1026919682631049348) (lf 140202699579599) (lf 17047249022) (lf 1026919682631049348)) (node (lf 104465886920854) (lf 1876149) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 11208417415) (lf 127007486189767) (lf 3375461) (lf 11208417415)) (node (lf 7896026205551422750854) (lf 120960574849172) (lf 12080971828) (lf 7896026205551422750854)) (node (lf 96768365985928) (lf 108203214782563847118798886) (lf 14362280022) (lf 96768365985928)) (node (lf 1548349) (lf 139104060407996) (lf 1548349) (lf 1548349))) (node (node (lf 15944059559941) (lf 114362699792580) (lf 3391869) (lf 15944059559941)) (node (lf 981871590655615122) (lf 5704851481) (lf 117659824472116) (lf 981871590655615122)) (node (lf 12819243183) (lf 16980484325) (lf 12819243183) (lf 12819243183)) (node (lf 35738356211759) (lf 3227907) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 29139004497941) (lf 1679437) (lf 117657945423896) (lf 29139004497941)) (node (lf 1581209) (lf 16980353229) (lf 15772155968) (lf 1581209)) (node (lf 3959857203) (lf 140203773452495) (lf 3959857203) (lf 3959857203)) (node (lf 140200551768223) (lf 3490077) (lf 140200551768223) (lf 140200551768223)))) (node (node (node (lf 11074084997) (lf 125907840344261) (lf 3547567) (lf 11074084997)) (node (lf 100615582834835) (lf 14027448521) (lf 12080021539) (lf 100615582834835)) (node (lf 96218610196615) (lf 1827025) (lf 13422755912) (lf 96218610196615)) (node (lf 35737953558581) (lf 8121147479) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 40133315338245) (lf 127007083520135) (lf 3539301) (lf 40133315338245)) (node (lf 84122774184073) (lf 14899929286) (lf 13423149128) (lf 84122774184073)) (node (lf 1532079) (lf 15973802150) (lf 138553766936676) (lf 1532079)) (node (lf 68723570745373) (lf 115457101795695841518534718) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 918828892453707908) (lf 114362699792520) (lf 3383707) (lf 918828892453707908)) (node (lf 10478164998020038557708) (lf 14967070875) (lf 12214362166) (lf 10478164998020038557708)) (node (lf 16040452239) (lf 16980484269) (lf 16040452239) (lf 16040452239)) (node (lf 69823216672799) (lf 3416479) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 46732801187861) (lf 14832738501) (lf 139648178307096) (lf 46732801187861)) (node (lf 319523) (lf 9298154428528259072156) (lf 13422362691) (lf 319523)) (node (lf 11363464596172608782356) (lf 15906513073) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 11806208975238779568176) (lf 3178789) (lf 11806208975238779568176) (lf 11806208975238779568176))))) (node (node (node (node (lf 1106053) (lf 1597507) (lf 3424565) (lf 1106053)) (node (lf 117110136283283) (lf 1695823) (lf 117658213859356) (lf 117110136283283)) (node (lf 55528894275589) (lf 17114587355) (lf 14362894422) (lf 55528894275589)) (node (lf 1499191) (lf 15973613744) (lf 1499191) (lf 1499191))) (node (node (lf 13221798021) (lf 8412634141899923931268) (lf 3391821) (lf 13221798021)) (node (lf 118209782161559) (lf 1712329) (lf 14362001443) (lf 118209782161559)) (node (lf 1035923583082487942) (lf 59930430971941) (lf 15772319828) (lf 1035923583082487942)) (node (lf 66524816023605) (lf 7986798647) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 92919001325701) (lf 8486466154191170060422) (lf 3539303) (lf 92919001325701)) (node (lf 32437673631771) (lf 5839167561) (lf 16912810108) (lf 32437673631771)) (node (lf 12685025453) (lf 66527500738633) (lf 139653412798566) (lf 12685025453)) (node (lf 106115557138605) (lf 140203706269886) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 11879456905) (lf 1794253) (lf 98966247473176) (lf 11879456905)) (node (lf 10671579287) (lf 68725718491165) (lf 138550679928886) (lf 10671579287)) (node (lf 106114751766697) (lf 69826438291503) (lf 106114751766697) (lf 106114751766697)) (node (lf 140200686117047) (lf 3408153) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 1597575) (lf 1614019) (lf 3359031) (lf 1597575)) (node (lf 117108525670533) (lf 16040714439) (lf 10603749406) (lf 117108525670533)) (node (lf 99517145063557) (lf 17114587343) (lf 16912449603) (lf 99517145063557)) (node (lf 93696104703966975552176150) (lf 2072789) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 10134560903) (lf 56630687899719) (lf 3539287) (lf 10134560903)) (node (lf 118209782145159) (lf 1744981) (lf 983075) (lf 118209782145159)) (node (lf 96768366002340) (lf 13134550210374361710628) (lf 125358687682646) (lf 96768366002340)) (node (lf 12819341499) (lf 8389501021) (lf 12819341499) (lf 12819341499))) (node (node (lf 110512261177481) (lf 5436416069) (lf 3449251) (lf 110512261177481)) (node (lf 120407060603027) (lf 5839069209) (lf 13087703092) (lf 120407060603027)) (node (lf 15906218125) (lf 1941613) (lf 16912449656) (lf 15906218125)) (node (lf 7084401006900703232156) (lf 8389599297) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 84672462880915) (lf 1925327) (lf 13087473688) (lf 84672462880915)) (node (lf 1286297) (lf 14832804045) (lf 109964048269376) (lf 1286297)) (node (lf 12953460905) (lf 16040911023) (lf 12953460905) (lf 12953460905)) (node (lf 140200551866527) (lf 3522841) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 2483200005) (lf 55531042054213) (lf 3522871) (lf 2483200005)) (node (lf 30238650343447) (lf 44535523123217) (lf 138549069316126) (lf 30238650343447)) (node (lf 1368103) (lf 140202699579551) (lf 116561655005256) (lf 1368103)) (node (lf 12752183462) (lf 1745077) (lf 12752183462) (lf 12752183462))) (node (node (lf 13355901063) (lf 113812943986823) (lf 3391845) (lf 13355901063)) (node (lf 1253401) (lf 1761367) (lf 12886278208) (lf 1253401)) (node (lf 10994736881380318609442) (lf 108203214755541699262988326) (lf 138552827412566) (lf 10994736881380318609442)) (node (lf 35738221977629) (lf 2089087) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 24740957921293) (lf 936859236700815496) (lf 3416479) (lf 24740957921293)) (node (lf 981886983952629915) (lf 8120868889) (lf 12080578612) (lf 981886983952629915)) (node (lf 12819226791) (lf 15906676941) (lf 12819226791) (lf 12819226791)) (node (lf 35738356211743) (lf 3326211) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 46731190542357) (lf 100344827939109294114897932) (lf 15771828248) (lf 46731190542357)) (node (lf 1581201) (lf 14832738461) (lf 12885884992) (lf 1581201)) (node (lf 3557187603) (lf 9372022478413690945710) (lf 3557187603) (lf 3557187603)) (node (lf 9371810785588751483038) (lf 3440927) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 13221568645) (lf 112713432342661) (lf 3457353) (lf 13221568645)) (node (lf 118207768879251) (lf 1712335) (lf 12214255651) (lf 118207768879251)) (node (lf 100616656707719) (lf 1810641) (lf 138551887888456) (lf 100616656707719)) (node (lf 31339772813337) (lf 8121147447) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 40133852274697) (lf 127008023109831) (lf 3359079) (lf 40133852274697)) (node (lf 10268893321) (lf 122060220711062) (lf 14228455508) (lf 10268893321)) (node (lf 128655344124076) (lf 130857387475110) (lf 139653278580836) (lf 128655344124076)) (node (lf 106115557187765) (lf 140203773386943) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 17043571204103) (lf 114362699776136) (lf 3473791) (lf 17043571204103)) (node (lf 12684861595) (lf 122060556427418) (lf 109963377180726) (lf 12684861595)) (node (lf 1450033) (lf 15906480301) (lf 1450033) (lf 1450033)) (node (lf 69823216607263) (lf 3514795) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 99516071190675) (lf 15906480325) (lf 10469269532) (lf 99516071190675)) (node (lf 417827) (lf 1826911) (lf 13423370312) (lf 417827)) (node (lf 11363446580124630417428) (lf 15973843152) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12953575613) (lf 3244331) (lf 12953575613) (lf 12953575613))))) (node (node (node (node (lf 1204357) (lf 565315) (lf 3473717) (lf 1204357)) (node (lf 99516071190661) (lf 100949364644900102929432590) (lf 10469965852) (lf 99516071190661)) (node (lf 10773348923200854310916) (lf 14967038159) (lf 1925187) (lf 10773348923200854310916)) (node (lf 93694038668630720082395158) (lf 15839396016) (lf 93694038668630720082395158) (lf 93694038668630720082395158))) (node (node (lf 7231862348606289805445) (lf 8412670172895966150788) (lf 3440975) (lf 7231862348606289805445)) (node (lf 118208171532435) (lf 14027399313) (lf 15301640227) (lf 118208171532435)) (node (lf 1035927981531652230) (lf 59930162274341) (lf 14228062292) (lf 1035927981531652230)) (node (lf 66524279119897) (lf 7986667575) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 110511187370117) (lf 8486466157489704943750) (lf 3211631) (lf 110511187370117)) (node (lf 50029859676187) (lf 8120885333) (lf 17047027838) (lf 50029859676187)) (node (lf 15906250925) (lf 909419) (lf 983147) (lf 15906250925)) (node (lf 139101174472877) (lf 8523849849) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 7674638247921714299016) (lf 1925325) (lf 100065759117336) (lf 7674638247921714299016)) (node (lf 14966579355) (lf 14832853205) (lf 139650191573046) (lf 14966579355)) (node (lf 11879686313) (lf 13503584176538449985582) (lf 11879686313) (lf 11879686313)) (node (lf 140200686117039) (lf 3424537) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 1597587) (lf 1630403) (lf 3408183) (lf 1597587)) (node (lf 117110136283269) (lf 16040845519) (lf 109961766567966) (lf 117110136283269)) (node (lf 125905424130181) (lf 17114587295) (lf 16913031292) (lf 125905424130181)) (node (lf 93696104730989123407757334) (lf 2072757) (lf 93696104730989123407757334) (lf 93696104730989123407757334))) (node (node (lf 11208302727) (lf 47833655336967) (lf 3318163) (lf 11208302727)) (node (lf 6715326495144419672198) (lf 12544200348022960848916) (lf 16912449571) (lf 6715326495144419672198)) (node (lf 92919873962120) (lf 1892455) (lf 126458199326806) (lf 92919873962120)) (node (lf 12685107355) (lf 14020088513050138345532) (lf 12685107355) (lf 12685107355))) (node (node (lf 110512261243017) (lf 99135754491495030974873608) (lf 3219847) (lf 110512261243017)) (node (lf 120409073885339) (lf 8120885273) (lf 109963242962996) (lf 120409073885339)) (node (lf 7449468967) (lf 68726792429645) (lf 17046683768) (lf 7449468967)) (node (lf 9298010295745849426076) (lf 3162371) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1220629) (lf 1794243) (lf 109961363914776) (lf 1220629)) (node (lf 1581213) (lf 16980353237) (lf 116561118134336) (lf 1581213)) (node (lf 11879653521) (lf 17114718415) (lf 11879653521) (lf 11879653521)) (node (lf 105015642808479) (lf 3391773) (lf 105015642808479) (lf 105015642808479)))) (node (node (node (lf 78582687194285503361908741) (lf 55530236715013) (lf 3375425) (lf 78582687194285503361908741)) (node (lf 47832447000599) (lf 44535388905489) (lf 139648580960286) (lf 47832447000599)) (node (lf 56628540203047) (lf 9371950412022486253726) (lf 117661166649416) (lf 56628540203047)) (node (lf 12752183446) (lf 8523817079) (lf 12752183446) (lf 12752183446))) (node (node (lf 13356032135) (lf 127008023060679) (lf 3424613) (lf 13356032135)) (node (lf 10330428896601853558792) (lf 103367511432038389123694614) (lf 1376323) (lf 10330428896601853558792)) (node (lf 1433773) (lf 131407143297191) (lf 139652339056726) (lf 1433773)) (node (lf 68723839311925) (lf 8523735135) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 42333143965709) (lf 936859236700815496) (lf 3441021) (lf 42333143965709)) (node (lf 51131384569883) (lf 8120770585) (lf 138550545711156) (lf 51131384569883)) (node (lf 16040452263) (lf 15906676909) (lf 16040452263) (lf 16040452263)) (node (lf 69823350956087) (lf 3350935) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 46732801155093) (lf 14027432133) (lf 10201530392) (lf 46732801155093)) (node (lf 864778000343957648) (lf 16980353181) (lf 138551351017536) (lf 864778000343957648)) (node (lf 1482805) (lf 16040960209) (lf 1482805) (lf 1482805)) (node (lf 9371806279240076607646) (lf 3490079) (lf 9371806279240076607646) (lf 9371806279240076607646)))) (node (node (node (lf 10000375941) (lf 117111478853765) (lf 3195211) (lf 10000375941)) (node (lf 118208171548823) (lf 14027432137) (lf 12885426211) (lf 118208171548823)) (node (lf 127005875314855) (lf 14899970256) (lf 139651399532616) (lf 127005875314855)) (node (lf 66524279136309) (lf 8523800679) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 92919001325703) (lf 127008023044231) (lf 3408231) (lf 92919001325703)) (node (lf 10268876937) (lf 14899929238) (lf 14362673238) (lf 10268876937)) (node (lf 1417261) (lf 15503769766) (lf 15435915366) (lf 1417261)) (node (lf 139101174472891) (lf 17114710238) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 25840603766799) (lf 12175328519692063703106) (lf 9664659472) (lf 25840603766799)) (node (lf 34636696870927) (lf 1810525) (lf 116560447045686) (lf 34636696870927)) (node (lf 106114751783081) (lf 9298226494919463764140) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691405495) (lf 3547567) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 117108257235091) (lf 15906611405) (lf 10469531676) (lf 117108257235091)) (node (lf 811043) (lf 52232909938719) (lf 14227767363) (lf 811043)) (node (lf 11363464596172608667668) (lf 15973843120) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12953575601) (lf 3309867) (lf 12953575601) (lf 12953575601))))) (node (node (node (node (lf 1597573) (lf 581699) (lf 3506485) (lf 1597573)) (node (lf 117108257235077) (lf 14027448519) (lf 138548935098396) (lf 117108257235077)) (node (lf 99517413531813) (lf 17114587351) (lf 983107) (lf 99517413531813)) (node (lf 93696104730989123407855654) (lf 974899) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 4764852231) (lf 1630279) (lf 3539279) (lf 4764852231)) (node (lf 118209782145171) (lf 14027399313) (lf 15435874339) (lf 118209782145171)) (node (lf 97318121824393) (lf 13134568226422340206660) (lf 138552693194836) (lf 97318121824393)) (node (lf 66524816023577) (lf 8523849851) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 110512261111941) (lf 1646665) (lf 3482023) (lf 110512261111941)) (node (lf 87421711769747) (lf 5839167513) (lf 105565196386356) (lf 87421711769747)) (node (lf 15906218149) (lf 1941739) (lf 1925240) (lf 15906218149)) (node (lf 103915996946589) (lf 8523849793) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 10134659219) (lf 1695939) (lf 105563317338136) (lf 10134659219)) (node (lf 1302681) (lf 16980353243) (lf 12885450816) (lf 1302681)) (node (lf 12953460909) (lf 17114718439) (lf 12953460909) (lf 12953460909)) (node (lf 105015911309471) (lf 3473689) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 106662426886276) (lf 1613893) (lf 3473719) (lf 106662426886276)) (node (lf 6641530511650192507012) (lf 16040714383) (lf 116558836432926) (lf 6641530511650192507012)) (node (lf 99517413499013) (lf 140202699612375) (lf 17046683715) (lf 99517413499013)) (node (lf 105015642742935) (lf 1876181) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 13355786375) (lf 118211393167559) (lf 3514795) (lf 13355786375)) (node (lf 7895918115861830975622) (lf 14832804037) (lf 17046683683) (lf 7895918115861830975622)) (node (lf 96768366002312) (lf 108203214782563847118798918) (lf 15772336214) (lf 96768366002312)) (node (lf 104466222637210) (lf 16980353213) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 7379382255801213173892) (lf 114912455598217) (lf 3375485) (lf 7379382255801213173892)) (node (lf 837756402579759250) (lf 8120868937) (lf 116560312827956) (lf 837756402579759250)) (node (lf 11879702695) (lf 68726792429613) (lf 139654889193596) (lf 11879702695)) (node (lf 1564735) (lf 3187075) (lf 1564735) (lf 1564735))) (node (node (lf 29139004465171) (lf 1053962173398220994) (lf 116558433779736) (lf 29139004465171)) (node (lf 1253521) (lf 14832803997) (lf 117660629778496) (lf 1253521)) (node (lf 3691421747) (lf 17114718383) (lf 3691421747) (lf 3691421747)) (node (lf 140200551833775) (lf 3440925) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 10000343173) (lf 117111747322053) (lf 3408193) (lf 10000343173)) (node (lf 47832447049751) (lf 14027448521) (lf 1376291) (lf 47832447049751)) (node (lf 100617059377319) (lf 1827037) (lf 15772221512) (lf 100617059377319)) (node (lf 12282282134) (lf 8121147495) (lf 12282282134) (lf 12282282134))) (node (node (lf 1122313) (lf 118210990497927) (lf 3457381) (lf 1122313)) (node (lf 10268893333) (lf 122609976533143) (lf 1597608) (lf 10268893333)) (node (lf 1532077) (lf 15973802182) (lf 15301804132) (lf 1532077)) (node (lf 68723570810909) (lf 8523735103) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 918828892453732493) (lf 110514207752328) (lf 3539325) (lf 918828892453732493)) (node (lf 10478164998020038606868) (lf 14832853147) (lf 139650057355316) (lf 10478164998020038606868)) (node (lf 16040583343) (lf 16980484301) (lf 16040583343) (lf 16040583343)) (node (lf 69823350956063) (lf 3391749) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 29139004465157) (lf 15906513101) (lf 138548666662936) (lf 29139004465157)) (node (lf 303139) (lf 139103053652125) (lf 139650862661696) (lf 303139)) (node (lf 11363464596172608782372) (lf 16040960177) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1581121) (lf 3522847) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11074183301) (lf 117111747289221) (lf 3293515) (lf 11074183301)) (node (lf 100615582834823) (lf 14027432137) (lf 13422362659) (lf 100615582834823)) (node (lf 127004935774343) (lf 6913040483) (lf 117661971955796) (lf 127004935774343)) (node (lf 35737953558553) (lf 8523800631) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 110511187370119) (lf 7896134315035445444742) (lf 3424615) (lf 110511187370119)) (node (lf 84122707067016) (lf 14430027926) (lf 1925288) (lf 84122707067016)) (node (lf 3288703013) (lf 66527500755045) (lf 15436021862) (lf 3288703013)) (node (lf 103916399665309) (lf 17114710206) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 43432789811215) (lf 1695949) (lf 10200834072) (lf 43432789811215)) (node (lf 10551960982613777399830) (lf 68725718605853) (lf 117659958689846) (lf 10551960982613777399830)) (node (lf 11879702697) (lf 1957999) (lf 11879702697) (lf 11879702697)) (node (lf 140200686117051) (lf 3457287) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 99516339626131) (lf 15906480269) (lf 109961632350236) (lf 99516339626131)) (node (lf 1351717) (lf 52232641437727) (lf 14228676692) (lf 1351717)) (node (lf 103915996881045) (lf 130857723101360) (lf 103915996881045) (lf 103915996881045)) (node (lf 12953559217) (lf 3375413) (lf 12953559217) (lf 12953559217))))))
set_option maxRecDepth 65536 in
private def p2720569 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22408781c70301 0x77c0f2813a821f 0x77e2298432838f 0x102a0f2c3110571) (w 0x114c228431188b2 0xf3c1fc81048817 0x622082c001079a 0xaea1e6c09702de)) (q (w 0x5e21e7c305045e 0xe342a543f980e2 0x114618f832e8867 0x13ca1f6c45307d9) (w 0x154e248855181d2 0x130a20bc453082d 0xc722aac4bb0716 0x112c20145578546))) (q (q (w 0x156618883fe8807 0x6740bd455b830e 0x7e420b84008abb 0x157e11a82be882f) (w 0x10522b0c3090579 0x58c09d45638622 0x148c0e3852882c7 0x159e10b82b08acb)) (q (w 0xfc22aec16f0ab9 0xe2c29243db87b6 0xe341c584ce87e3 0xff4216841e8ad3) (w 0x134a1fec13304ba 0x46c0cb441f871a 0x15ae0b58200885b 0x15722b6c237001d)))) (q (q (q (w 0x5bc1cd819d0ab6 0x15be08d81908ab7 0x15c612b827504b1 0x10020a0c1410275) (w 0x1424007457388a6 0x15d61ab83b08a13 0x10bc20342f785ee 0x45c0c844298852)) (q (w 0x15e60f4813a8aef 0x15b22bdc0f1098d 0x3c4277456d841a 0x10ee22c843a8afb) (w 0xdca22cc2f10639 0x9ec1bd457f8516 0x160e08e81968b03 0xe12065c0cb05b5))) (q (q (w 0x10322c2c35902ca 0x5bc200818907b2 0xf661cd855d033a 0x1006098814706f9) (w 0x11522aec16b025d 0x7540c344038806 0xad41ee842a8b0f 0x11241e842b58826)) (q (w 0x5da1e8c00107f6 0x72409d43fb82de 0xf541e941c98382 0xe0c0a2837a87a7) (w 0xf361d283cc87ab 0x104e1bd83d506b9 0x8021f5c3dd07d5 0xd720a9c153029e))))) (q (q (q (q (w 0x10ae1be838304ee 0x4ca1eec3dd0811 0x47426d413387a2 0x6ec09d43d18972) (w 0x1026223841a8377 0x6121f2c44b07c9 0x6ea0c2c18d070e 0x15640bc418d8386)) (q (w 0xe0c13b837c8377 0x30c06283fc84ef 0x106e1518252870f 0x112609a813703e5) (w 0x15660028003015d 0xae22c4c3050571 0x29c15f458b8602 0x163e05385088b1b))) (q (q (w 0x78c2c8c3070781 0x165618683c08b27 0x165e0198035032d 0xd8e1b0836307f9) (w 0x110221ac44b0869 0x1740994441888e 0x38406180c100b6 0x111c21b459981be)) (q (w 0x166e0f18192886f 0x5022cec3c50a4d 0xbc19e414182a2 0x168615183828b3f) (w 0x202cc27f00b1 0x14c1c3400187a6 0x6e41e9c0d701b2 0x37c02f805d070e)))) (q (q (q (w 0x1761f783f301c2 0x15e20dcc3c509c9 0xc7c19841ef83de 0xfbe11c82588663) (w 0x2c21f9c3070579 0x652058c0050006 0xc7c19944e583de 0x168e1d0822b0af3)) (q (w 0x9622d2c1e30329 0xb2c28c45a78546 0x10fe225843e8597 0x6f60e281bd0275) (w 0x71609a81390399 0xfda107c20f04a1 0x8e42d343f78832 0x4ec0f583c08473))) (q (q (w 0xdce1a483728833 0x902122c20d0489 0x83411f4241841a 0x8861058220847f) (w 0x88a112c20b0449 0x83412142238416 0xd761a3835c8487 0xd92225c3490afd)) (q (w 0xd042d14365868a 0x161e1cf85868aff 0xd8a200c1650801 0x3dc0824363868a) (w 0x561eb8014820b 0x972014c3df0051 0x108412e43d7883a 0x9ce211827284bb)))))) (q (q (q (q (q (w 0xa121efc4270509 0x114c00a4285884a 0x9ce2298272802b 0xfa2014c4470051) (w 0x10bc1fa43e9885e 0xf5e22683d687eb 0x3a133c267001d 0x80c007420b8416)) (q (w 0x836106800e8407 0x3a130c261001d 0x12dc007426d84da 0x108627d800e883b) (w 0x3a211c4ff001d 0x1434007442589d2 0x10be288800e884f 0x3a223c503001d))) (q (q (w 0x132c007444d88d6 0x36006826e801f 0x9ba003c00704dd 0x158c0fc400b8016) (w 0x8e2137c1d3079a 0x5c4099403f807e 0x34284413382e6 0x5c62a380070016)) (q (w 0x5ce04f80990a11 0x114e0ec819d0799 0x11ae16282c90a25 0x84402a829504e5) (w 0x153a108c34d05c6 0xc72139c3cb0792 0xb8e18582958536 0xd3624681d309b5)))) (q (q (q (w 0x4b40c981e90281 0x9ba0a0c11d025e 0xf320f4c1b30332 0x664137c16f0376) (w 0x294035448d83a6 0x792063c07f018e 0x3421241e5845e 0x10ba25bc0070016)) (q (w 0x132e2a480070016 0xef226dc0ab0b1d 0x78c1e044e986ce 0x13fe1b3838289f7) (w 0xf0a281c31f064d 0x8d419b450d86ce 0xe5c2bc451186ce 0x15e6011820a8ac7))) (q (q (w 0x12da046c08d084d 0x24c0c544b789e2 0x168e1b683bc8b1f 0xce22d4c00d0419) (w 0x48419c45ab86ce 0x2c223412186d6 0x16b6297800d000e 0xaf22d7c1e10401)) (q (w 0x2ac15f45b189b6 0x94a2dac2370b67 0x7bc1e045b7842e 0x16ee0e383c08b73) (w 0x16f60b381c7077d 0xd9c2de836704ed 0x170611a82588b7f 0x132a2e1c1f10781))))) (q (q (q (q (w 0x2d2265c549001a 0xf9405a43e987d2 0x59c0b0813a8b8b 0x8bc11b85a88b8f) (w 0x172610d825a8b53 0x172e2b8822504ad 0x173612c801b04a1 0x94a2e7c22504a1)) (q (w 0x2ac15d45d18056 0xdb420945d3846e 0xdbc0f883be8bab 0x24c0e9818883e3) (w 0x74408a81868baf 0x11141b241158746 0x74608b8192830f 0x12ca1b2c3cb0981))) (q (q (w 0x12c426081a301e2 0xd942594445871a 0xd9622284c301e2 0x130a222c3670b79) (w 0x2742b045bd878a 0x1586016859e813b 0xaf21a9c3530709 0xa24120459f8146)) (q (w 0xc409145d9857a 0xe4c16984ba8bb7 0x17761b284610982 0x644091c14f0245) (w 0x178615183848bbf 0x177425881a50981 0xc721b2c36508c2 0x177618284b1852e)))) (q (q (q (w 0x13f22f1c0e708d1 0x179e16985e58726 0xfcc07480690159 0x17a416685008bd3) (w 0xf1428780f108d2 0xe2c27e45e98a0e 0x17a428585eb85a6 0x141c2f4c0f108d2)) (q (w 0x22c10e82b08bdb 0xc7415184f88117 0x142c1c584fd059e 0x17be28382d705b2) (w 0x17ba2f8c3cb0a0d 0x141c2f684e70796 0x17be1e5850a8bdb 0x1a41f983c90a1d))) (q (q (w 0x27604e80eb01a2 0x17ce07580e701a1 0xe2c2f8c5f10a15 0x27428082c509fa) (w 0x17d61c5850a813b 0x27627385ed0139 0x17b61b6830b0785 0x80e00680070405)) (q (w 0x10a415645f78536 0x5bc03c81b302f2 0x8160d082050412 0x272156c07902f1) (w 0xa842fb409d81e2 0x179e2f384688853 0x3422fbc16b0255 0x17342e745f981d2))))))) (q (q (q (q (q (q (w 0x178415183570b9f 0x17a42f784e68bf7 0x17ae2f584688bd3 0xafa04ec5e9013a) (w 0x6222f4c2bd0512 0x17be0b780930336 0x10a22fec29f04b5 0xe9415a44298a0a)) (q (w 0x14040e98097079a 0x81c18683070916 0x17ba2ffc2fb0412 0x27428345ef83b2) (w 0xae401982bc813b 0x180e1fa84108c03 0x18160b7819902f1 0x141c1c582c509f9))) (q (q (w 0x17ae2f585068c0f 0x180e06f86030311 0x143c07883c909cd 0x17ac05083f30c13) (w 0x141c04e86070a02 0x5bc0bc45eb8be2 0xb6416b85568be3 0x17ac27380090bf2)) (q (w 0x17ac27380ed013a 0x27416a84f8813b 0x17ac27380f108d2 0x5ac27f409d8a0e) (w 0x17e61e584e68bd7 0x1792214c00b0851 0xb142f24607859e 0x13e415185c10a02)))) (q (q (q (w 0x1ec03545e58c0e 0x57c092460b8136 0x182c2bc8131025a 0x13f41628501046e) (w 0x96c12c85e50726 0xa8c04e84b5009a 0x12d62f3860709f2 0x179623480f10bf1)) (q (w 0x10a2101c00b0405 0x80a214c29b0a0a 0xc0416d42038a0a 0xc0418282028a0b) (w 0x17e618182da8bcf 0x17d628783c50be9 0x1792303c3050779 0xdb43038501059a))) (q (q (w 0x142c10183c50a1e 0x179617682e505d6 0x3c423e820509cd 0x13f4169846901d6) (w 0x114a102c2dd0bca 0x8241038097056a 0xb342f142078736 0x17fc07884e68413)) (q (w 0x82424582070a1e 0x13240ce82cd08d2 0x81e17d84d9096a 0x81c28083070be9) (w 0xa842fc8428840f 0xe2c28583c50a1e 0x81404e8207063a 0x81e26c84b50992))))) (q (q (q (q (w 0x1324102809d05b5 0x80a04ec4d9096a 0x1324102809d0962 0xb3c27c84d9096a) (w 0x14042f3820709fa 0x27610384fd058a 0xb1428083070c11 0x81c27e82d308d2)) (q (w 0x13e404e829d063a 0x81410384fd059e 0x27626c84b50992 0x141a0eac1d50311) (w 0xa641c1409d813a 0x81612082b88407 0x4b2103c2a304b5 0x13412d4209823a))) (q (q (w 0x28c1f942b58546 0x6c01080be8737 0x10a618383bc8037 0x892229c30b0b45) (w 0x11a612885cd04f6 0x11f612f829b0ba9 0x2c003800d0845 0x7bc1df44238a46)) (q (w 0x58e0ae816283df 0x96c145802f0489 0x53c096448b84a2 0x3422644b18262) (w 0x11ce23980070016 0x2a25ac2e70a09 0x5e2264c297053a 0x7840e841338266)))) (q (q (q (w 0x10b6055842c89b3 0x12aa273c3c50955 0x84c19544f98796 0x12b2109c0fd01ee) (w 0xb4c25044fd8796 0x15da280c4ab0726 0xe3427e450583c2 0x144425144fd8956)) (q (w 0xe561ca8399095e 0x89c11a8563094d 0x3c424e439981f2 0x143e1c584a08a17) (w 0x117a288c367077d 0x1274280852381e2 0x3b423d44fd89fa 0xdb4101450180e2))) (q (q (w 0x158e08481308407 0x12720c5c18b0935 0x12ac1e582cd0a46 0x1e4075847a8a47) (w 0x143c16284aa88f7 0x5ea291c523095a 0x128407b80fb08f6 0x5ee27e84990716)) (q (w 0x84e25583430425 0xe5404880a30315 0x128c07d80f90abe 0x83a07dc4ab0a46) (w 0x129c19f832b0732 0x3f407b82a301f6 0x127c25585230946 0xc4421d84370426)))))) (q (q (q (q (q (w 0x12940bd83ff080a 0x3ee1c584a10712 0x112c09d804d0801 0x47408b81dd0482) (w 0x65c0ca85a50512 0x10b405182bd057e 0x68c24b849b093a 0x126425480fb033a)) (q (w 0x12ac29184a309fa 0x3f604d855e81f7 0x143a0bdc591095d 0xe120c5c4ab05a6) (w 0x117a107c3570542 0x3ee25680fb0316 0x139c07d418b89f2 0x84e0c5850a81f7))) (q (q (w 0x148c25180fb02f5 0x126c280855a82f7 0x3dc07c81cf03c6 0x3de27e84990956) (w 0x5ea07cc35b0709 0x12bc109845f01ee 0x3de0c5849d01f6 0x11f207dc19f0bad)) (q (w 0x9942df417b84d6 0x95c01085ca8317 0xdc418583bc8043 0x95e13d83b08427) (w 0x8ae18f822b065d 0x996015802f0575 0x1662135c2350b15 0x3dc1c342bb81ee)))) (q (q (q (w 0x17607b805c8657 0xd8a1a1c0f707a5 0x3dc000436381ee 0xdc607b83fc8003) (w 0xdfa07bc0f70265 0xa7c1bd413386e6 0x29c15e437f86ae 0xa8c1a88384870f)) (q (w 0x95e13c825686a3 0x6609780190255 0xe5616a82d10a49 0x5dc0bc80130209) (w 0x4d409c81ca8027 0x15e0a58056820b 0x147a0bbc1b30559 0xab62358515059e))) (q (q (w 0xe6610e80870561 0x874158801704a5 0x66c04a818887a7 0x12fa04ac16f074a) (w 0xa8c1bd418982d6 0x65a1d2c3470692 0x176c0ca43fd8146 0x1f410644018326)) (q (w 0x10a61a48428880b 0x145c21482c90a5d 0x13c41e48549074a 0x42c09641898312) (w 0x180410243a58086 0x6260c485468853 0x6241a3834906f9 0xd1e02685a68313))))) (q (q (q (q (w 0x9421a4c38d08ed 0x78409d437d8546 0x10de0c4819503ba 0x117e1e483c509e9) (w 0x7ba235c367066d 0x6240e341ef8312 0x4ee0c4813a838f 0x722215c1890855)) (q (w 0x6240c641c98312 0x104e0c48412831b 0x10620dec1890379 0x62427244198312) (w 0x5060c4814088f7 0x2a003c189000d 0x624006400b8312 0x11f60c485ba801b))) (q (q (w 0x111224bc1890b8d 0x6242d444458312 0x126e0c485b88933 0x13220b1c18902c5) (w 0x1c00741898312 0x12760068426801f 0x3a24fc36f0b41 0x1072007c00d0016)) (q (w 0x106220ec007001a 0x2c24e41f183e2 0x63c1e0449d800e 0xa46148831c8943) (w 0x4ea251c09f0add 0x4ea252c15f02ca 0xef20f3c1ed03ce 0xcd412241ed8516)))) (q (q (q (w 0xf2c1a444a7806a 0x2c20e434988c6 0x12a60ee813a883b 0x64a255c2010b5e) (w 0x122c2d044ad823a 0xf1426a44af82d6 0x12a60f084a8897f 0x1ce242807308e9)) (q (w 0x952264c4d90319 0x39c23a44d9848a 0xa24131831489cb 0xd1c151831d044a) (w 0xbc411244e7856a 0x109a273c2b509ce 0x492278c043007a 0xf1c27944f9806a))) (q (q (w 0x1406075848489fb 0x14fa285c0f109e5 0x2c400d450f89d2 0xc0c18581708163) (w 0x7ae0f584a48a2f 0x148e17382f1001d 0x492297c0790a01 0xf1c2a5414f829e)) (q (w 0x152610182448a8f 0x12122adc3c70a99 0x15de170856f81da 0x5da2c5c29f0709) (w 0x5c22c8c40d0ae6 0x11d22ccc2e705e2 0x6640ea45a38a16 0x14bc23a41d582de)))))))) (q (q (q (q (q (q (q (w 0x16a61c485368a5f 0x12aa2dcc1ff0bc1 0xec4255c16b06b2 0x16fe07884608b77) (w 0x54e0c981530801 0xe0a2e3c22504a9 0x12a40c945cb86d2 0x58e0b1812e8bab)) (q (w 0xd0a2ebc57b08c5 0x108202ac0d900aa 0xd0e00680070016 0x172a210c19d0be1) (w 0x6ac0e545cb8532 0x5de0b781768397 0xb0202bc27f00ad 0xe7c0ea42c1861e))) (q (q (w 0x8ae1d0822a83ab 0x8aa1a8c3510bf5 0x7ac1e1422b8682 0x11ea0f5c36d0406) (w 0x5042c282450066 0x114c02682a3068e 0xc741d781ae8283 0x4ec13482890be6)) (q (w 0x4b42588245031e 0x14001801b0412 0xad427385850046 0x138402685a70546) (w 0x121427981b3091a 0x139424880eb01e2 0x146426082ab0566 0x134c16384750586)))) (q (q (q (w 0x8261c685a90642 0x6cc246814109c1 0x146426082b309a6 0x3ac24284e50922) (w 0xb0c10480f109e6 0x8261c682c708ea 0xa2623f80790999 0x134c10480750a5d)) (q (w 0xe861628209871a 0x108a00fc01f0561 0x4421d7c2e705e2 0x11fe0958019028e) (w 0xe120a8c1510275 0x1202246c16b0956 0x96a258c2ed05ea 0x20428442a5854a))) (q (q (w 0xb2e16682ca89cb 0x123207dc16f01f5 0xec28c44e78532 0x4dc0fa403b88ba) (w 0xc0c27441f5826a 0x15561d485548a5f 0x1c421045a78742 0xb34164846c8b53)) (q (w 0x178e0e480f48bb7 0xc72047c067011d 0x6ec04a45e5853a 0xacc1568524812b) (w 0xf020ddc3a10716 0x80c21183c18606 0xecc0b58565041e 0x1a2b2c2a30b0a))))) (q (q (q (q (w 0x89418e82e30606 0x11ba15ac2a3056a 0xad615a82e3859a 0x1204247c1e9091d) (w 0x12940e481ab0b2a 0x83c1d8836f02b6 0x13b415a835706fe 0xe840dd85a70aca)) (q (w 0x56c24742b58716 0x12c4185820303d6 0x159427682b5075e 0xe2c1d081bb0b4e) (w 0xb340a0846e83d7 0xe8415981eb09ba 0x15a42d381bb0716 0x3c417141418742))) (q (q (w 0x50429483c909da 0xe8429283a10716 0x14f20a0c3890716 0x61a0ddc3450456) (w 0x8ac2bf83d7029a 0x7740c9414d8376 0xbc128416382c6 0xd411f402f84b6)) (q (w 0x520c3c3370672 0x85403b80510072 0xc1c15c40158206 0x14618384e88073) (w 0xcda081c0470ac5 0x100c1d641bb86d2 0x6dc03c82e102f2 0x8561cf85ee83d7)))) (q (q (q (w 0x1a40d680db019d 0xb9c2ab422b81c6 0x12d407182bc856b 0xb8e1f883a10a62) (w 0x38c15e82a30559 0xc74171838b05b6 0x67423240e385ce 0xf64266419d834a)) (q (w 0x13ac1a683d10512 0xce401280ff059e 0xe3402b837504da 0x28c05b80bb0762) (w 0x180404880690456 0x38c25a8429057a 0xe2411080eb01e2 0xb9c134831d01de))) (q (q (w 0xab415a82ab04c6 0x4ea012c2b50556 0x180405682410242 0xec41ac82bd0572) (w 0x9a425a80cd01b6 0x15e17380cb01c6 0x2de16982cf08d9 0xec40ee83790401)) (q (w 0x1a411580ad019e 0xc7425a82bd0c02 0x32e17380ed01c6 0x9615a8025016d) (w 0xc7415480cb01e9 0x15e02b80e305ce 0xa8c01283a10a62 0x752065c2e7063a)))))) (q (q (q (q (q (w 0x13840b781990b22 0x13cc242854d019b 0xaf404880a3083e 0xad4298842909d2) (w 0x9406580f101d6 0xfc2012c2690742 0x13a427685290792 0x15c07884290716)) (q (w 0x147a02bc02504d2 0x94065c38b0282 0xb9c18e82a300ae 0x15e1c4852a804b) (w 0xd92071c38b0a3d 0xc0401240198032 0x69616984708243 0xe8406541d58a3e))) (q (q (w 0xfc2065c38b03aa 0x32c0eac5310412 0x13ea065c0f10242 0x8bc15c42098606) (w 0x108c27382208513 0x99a110c0cb04ae 0x8bc12985d3008e 0x94e1828387052e)) (q (w 0x16ea14bc2d50a25 0x88414b8253075e 0x6f2110c3890a4a 0x8840dec1fb03a2) (w 0x15541c5851f08de 0xe5428c41d18282 0x88615582d303f7 0x1232129c28b0701)))) (q (q (q (w 0x6f425583b10636 0x7441d084bc837b 0xc141444297837a 0xaa60ff83b08513) (w 0x74215ac1bd0981 0xdf20e8c2b5016e 0x1c15ac20b0932 0x83a171c00b001a)) (q (w 0x107417883570552 0x7440de80cb0512 0x108a065c0f1052e 0x2b20dec5ad0742) (w 0x48415a41d181d2 0xc141328258852f 0x126414b81890016 0xac2b841898242))) (q (q (w 0x8dc15f4265846e 0x1c0c4826104ca 0x29c1054189801a 0x6dc2d442658156) (w 0x11ac01a85aa852f 0xad61e4842e8553 0xc6e12f82750265 0x134204ac16f0129)) (q (w 0xa1c12043378282 0x7460e882bc868b 0xd3613483010409 0x74414581e30785) (w 0x109a0e8c3070482 0xc143004359878a 0xde6180860086cb 0x166a1bfc1410a95))))) (q (q (q (q (w 0x14ca1d7c5a50062 0x68c268838d0796 0x6ee11d81ba87a3 0xaf200fc023003d) (w 0x9cc27b43d78602 0x100e11a837c84e7 0xf360e981990799 0x1a20fc35b0b15)) (q (w 0x182117c499045e 0x8bc15f406182b2 0xa6c150800e82b3 0x120605482bc88cb) (w 0x5861bd816106e5 0xe1211ec23d0b65 0xa3c030416182c2 0x93c1c7822280c3))) (q (q (w 0x8fa111c2b104ea 0x8ba11fc46b0552 0xdb4303424f841e 0x94232831c84eb) (w 0xa3e19b8523060e 0x12fa154c0a7032d 0xf2c2bd44658716 0xe2c26a446b89a6)) (q (w 0xbac007446b88d6 0x119623284d2801f 0xd12246c36308a1 0x180418e82a309d2) (w 0x135c247c3070572 0xb94007449988ca 0x119426b81e50932 0x133416a84d2801f)))) (q (q (q (w 0x3e2358463001e 0x50e0d5814302a1 0x5320a8c39508dd 0x117c2a7414d865a) (w 0x176c16a85148357 0x14c20f2c2cb0a62 0x1072231c5250742 0x17f2232c2e505d6)) (q (w 0xbac0b8446b842e 0xc24240449985ca 0x9618180248903 0x17920f2c0b303c9) (w 0x66c04a44a585d6 0xc6e13d831a812b 0x13fa0e8c1d10485 0xf1423b42438546))) (q (q (w 0x11dc1e284788957 0x12b625484ac8963 0x11ca25ac3c50a85 0x104a239c4790406) (w 0x111427f44138b02 0x9ac10c82e2897f 0x13ba10cc4030376 0x9ae27984ed058a)) (q (w 0x18021fcc1b707f1 0xbac1a144cd860e 0xc1414a44dd85ca 0xfa61f48406852b) (w 0x139e12882790b9d 0x10540fc815b0261 0x44c0d881850622 0x21408583a50302))))))) (q (q (q (q (q (q (w 0x13d427181d30342 0xb1429980a30986 0x3c407384930122 0x686162854a830b) (w 0x109a086c10d0261 0x34a050c0a10136 0x36c15e80e505b2 0x2fc278806b035a)) (q (w 0xe4c29381a10a66 0x2ec0c240db8302 0x68429980db0142 0x6aa06dc3930a4e) (w 0x42c05080f107e6 0x149c0d0853301b6 0x9ca050c54b0726 0x684299845f099a))) (q (q (w 0x284042807b084e 0x3c41c985270a96 0x36e04d83f28143 0x58a050c0a10985) (w 0x9fc1ae40e5823a 0x87c15841638296 0x6ae02385c8830b 0xa3a0d6c0370b89)) (q (w 0x135426b833704ea 0x13420fcc3cb0792 0x11c086400f801e 0x1660a58058821b) (w 0x52e26981f9098d 0x133a016c02d0249 0x134c16982cd001e 0x3e0a581f70bae)))) (q (q (q (w 0x16b20a5c2a10b59 0xcfc02b41f986da 0xec40a1838080af 0x17ac25e427f86ae) (w 0x6360c6800e851f 0x69216cc38d001d 0x3a071c0e301e2 0xa8c25f41a58726)) (q (w 0x155c17285ac866f 0x17841b683bb06b6 0x71c0fe81e50b42 0xf1429a82d30a3e) (w 0x14cc0fb857d08e2 0xb940fc436d81c6 0x7e62ab84a50786 0x12ba1c9c391001d))) (q (q (w 0x85c25e83a58546 0x7e4181830b0b5a 0x14d40f282d30a3e 0x7dc2be8471078a) (w 0xcb41b680e30a66 0x143418c828e83f3 0x14d41b681f90a5a 0x7e60718533078a)) (q (w 0x16b418c831704fd 0x14bc1b3821309d2 0xf7421042138a22 0x1144251844309be) (w 0xe242958227048a 0x84c2968057072e 0xf2429a83cb0a66 0xab202bc1f909de))))) (q (q (q (q (w 0x5b407a8057068e 0x7242418079097a 0x1654007835f06de 0x6c40a1838d077e) (w 0xd5c1c583b10a3e 0xf2c299825f05e2 0x7e427783c90a6a 0x17b41e085ac80af)) (q (w 0xec41bb83bc8363 0x7260a1830305ce 0x5bc0d9841702f1 0x16b213fc0790427) (w 0x15c0d881c908a6 0xf2c29983c90a6a 0x16b202bc1f909de 0xc720d8c2e705e2))) (q (q (w 0x114c0d880250296 0xf2c29983c90a6a 0xab2012c1f909de 0xc0c2d683570bc2) (w 0x14cc229838b004a 0x13bc1e485350796 0x16b2012c05703f2 0x23202bc3030616)) (q (w 0xd9400540838106 0xbac0c2408d86f2 0x14cc0d085268297 0x2560ec8094830b) (w 0x9420d8c2eb0acd 0x40c1ae41c98466 0x5ac2f0810d0356 0x126a0d5c2a30196)))) (q (q (q (w 0x7142004233860e 0xa8c15b85cc838b 0x9f41ae428f886e 0xab611a85cc84fb) (w 0xa8c14483730705 0x9f41478556862f 0x712147c0cb0292 0x54c2dc828f0722)) (q (w 0xa8c15680ed0196 0x125c18b41538356 0x164c0a981dd03c2 0x149a0a9c2a3055a) (w 0x107a0e2c47705a6 0xb1425d416782ce 0x39426c428f897a 0x86c12f8003008e))) (q (q (w 0x11bc162847081cb 0x86c0228206862f 0xa8c072828e808b 0x62c12240e582a6) (w 0xbac07483d3062a 0x97c13180e5094a 0x3960a980030546 0xb941588017040d)) (q (w 0xdf20c5c21d000e 0x7f42ef42318462 0x3c407485590706 0x6ac00182a30516) (w 0x173410e818b0462 0xb14294418b8546 0x4341ae41fd8a6a 0x32c0b585e10206)))))) (q (q (q (q (q (w 0x54c072818b051e 0x6141e281fc81cb 0xb1421141038196 0x78c10485ed0b5a) (w 0xe9420e41038206 0x2c00683370416 0x4360f182090bda 0x11ca0a9c2af0aad)) (q (w 0x16fc0b580f10956 0x17da0c5c0cb059a 0x4d40a38373023a 0x5ac2d085e106ba) (w 0xb3423041fd8196 0x3c4134838f03fa 0x436081818b021a 0x8241c781fd0979))) (q (q (w 0xf14299418b84d2 0x17b20fec5350196 0x62c2d681fd03c6 0x40e0728103021a) (w 0x29c132820d04a1 0x82c128410d8156 0x8bc005800d0317 0x7f6144810d07ae)) (q (w 0x29c2c683d7045d 0x40c15181fc8413 0xd6c099410381ca 0x77425481e1092e) (w 0x29c1f9819504be 0xa8c19685b504c2 0x59c08684368267 0x12d42a0410d8546)))) (q (q (q (w 0x157c0b382330196 0x2ac053826083c3 0x1482055c13303c2 0xa3a099c52d058a) (w 0x6c40998167095a 0x16dc09941e180ce 0x984019802b0472 0x2ba099c2a303c2)) (q (w 0x3c40338315075e 0x97c25281b101d2 0x157414740af84c6 0x1782018c0310056) (w 0xa3c0b5835308d2 0x4cc1968031048a 0xc6057825f0546 0x16840b3847b06e5))) (q (q (w 0x97c0b585830a0a 0xc52057c031051e 0x2bc25280e90b4a 0x97c13180ab0062) (w 0x1472018c0e50206 0xb3423640ab878a 0x2be018851501e2 0x33c09b84ad0971)) (q (w 0xd34180838705b6 0x23424084dd0686 0xae40e880aa81cb 0x39418281bb070e) (w 0x3c4065851b011a 0xc1c05540e581da 0x39415082eb063a 0x32c018851b015e))))) (q (q (q (q (w 0xf142c9851c8157 0xb1428a80cb0a36 0xc601880ab0a26 0x48a050c0a108ed) (w 0x166c100856b088a 0x2be0a080e28157 0x38e1b4823b0675 0xfba072c14906b9)) (q (w 0x7b421441038ac2 0x4ce18381238572 0x97c18e80eb05f1 0x29415e414984d2) (w 0x3c416a8460814b 0x11820ddc4b90982 0x74626080f105a6 0xc1c2ab828908c9))) (q (q (w 0x78416684bc83c3 0x3c423081d10976 0x6ee26084c50376 0x74623082d30981) (w 0x12ec0dd838b0b79 0x74607884c103a2 0x10740f0c2a108b1 0x1314090830704ea)) (q (w 0x13041e583c90986 0x7b40e884b283db 0xf140dd84b283a3 0x74425e41bb8796) (w 0x13040dd84c30282 0x74618981f08377 0x3a0f6c0870295 0x43c0074107820e)))) (q (q (q (w 0x70e0e1800e821f 0x3a0c0c181001d 0x1fc00740898112 0x1ee03d800e80ff) (w 0x3a042c085001d 0x5d40e6410b8216 0x6fe0df800e839b 0x3a088c1750221)) (q (w 0x10cc007417f82fe 0x31e063800e83e3 0x3a082c1750209 0x5d40e541fd8992) (w 0x8c60ba847e8397 0x3a047c175011d 0x20c00740a18142 0x20e0128530801f))) (q (q (w 0x9ba0bac2d701a5 0x126211cc079036e 0x22c272423b860a 0x996180855684a3) (w 0x14da134c3070aad 0x14ec1c58539078a 0x982137c269071e 0x13da147c08b0102)) (q (w 0x13d427983c504d2 0x1408642af8716 0x436018854a800b 0xc416bc5930a99) (w 0x91c0864313848e 0xf1418940cb8196 0x6ac26040cb8196 0x32e2da80cb0a12))))))))) (q (q (q (q (q (q (q (q (w 0x32c002c0050411 0x4362a3854c8197 0xe2c1e482690a9d 0xabc1e580cb055e) (w 0xabc134810d0196 0x109a065c0cb0716 0xf142a041ab8716 0x9a42a142098716)) (q (w 0x99417142098412 0x82429f42658bba 0x82613282170806 0x99611b85d1057d) (w 0x31406184410919 0xf64301840f0202 0x121c0ec82150126 0xe5c1e2849308ee))) (q (q (w 0x8c2061c16f067e 0x5ac2c781610226 0x13dc1ff84c50622 0x125424483cb052e) (w 0x5bc061854f08f2 0x138a061c397065a 0x2740ce80c30372 0x3161cc84048187)) (q (w 0x22c0408359085d 0x85c13281b10716 0x982040c269053a 0x23a045c39900fa) (w 0x1292047c2bf07a6 0x23c11380c30612 0x9c412f80cb071e 0x9a403681a50716)))) (q (q (q (w 0x85c132808b04de 0x20410481b1053a 0x8541e385528103 0x5bc1fc83ff0622) (w 0x138412884850336 0x2042a584750a9a 0x9a40d2838b0196 0xa7410b82650116)) (q (w 0xbec25240818362 0xf5c0ac40818102 0x204065808d015a 0xf3c1eb800c8117) (w 0x155a033c08100ce 0x19e033808b0612 0x82c15f80b90835 0xe64040808d018a))) (q (q (w 0x82a033c06700fa 0x19c04682b1043a 0x1a416d40678102 0x19c0068301057a) (w 0x1782033c0810512 0x8bc2c4408182d6 0x19c17582e5001a 0x1c106818a8117)) (q (w 0x22c15182890016 0x19e03382e505d6 0x22e17382f1045d 0x117a046c3a10341) (w 0x23e27b84f30716 0xc1c04740b989d2 0xbac17284b6811f 0x23e04780b88187))))) (q (q (q (q (w 0x23c05cc2d309d9 0xc6c112408f89e6 0x32e22f8272818b 0x56600582990391) (w 0x5660ac829f005d 0x23202cc05900c9 0xbc42ba4161878e 0x67621f84508317)) (q (w 0x2040b5824f08d1 0xe24151812100ce 0x7fc12b40818376 0x68620183570bc2) (w 0x8020c4c1210311 0x2bc0ea41b983ea 0x5740dd40818102 0x11b4167846e815f))) (q (q (w 0x11d4078838b0102 0x2040fd415d81e2 0x5720e4c15d0716 0x7220fac1c905aa) (w 0x2040fa851305a6 0x5c2040c15d0716 0xb3c0a8415d8602 0x54405b851282a3)) (q (w 0x2dc110847482a3 0x119c0d18348816f 0x47608e81ba8347 0x13ba024c0490375) (w 0x42c0dd41c983f2 0x4c609881ba8217 0x6ea083c1070375 0x47c0dd403d807a)))) (q (q (q (w 0x4a609481ba823f 0xd4a0fac1fd0375 0x6ea0fcc1bb02d6 0x924281412d825a) (w 0x15740dd41fd8666 0x826162846e83ff 0x6ea105c42d0375 0xad4212411b8236)) (q (w 0x142410680810072 0x98413681ab037a 0x15a0d5c42704ce 0x6640bb4057860e) (w 0x6f6033835082ef 0x84a046c2390119 0x66413f42138332 0x5960b281ba8443))) (q (q (w 0x6ea084c1090375 0x5ac0dd416982d2 0x5b60b681ba82d7 0x6ea0afc15f0375) (w 0x12c0dd4127824e 0x13602681ba8097 0x6ea021c0430375 0x45c0dd40418082)) (q (w 0x46608c81ba822f 0x6ea023c0470375 0x4bc0dd412b8256 0xacc02b82b8825f) (w 0x6ee1e281aa80af 0x8340dd8057085d 0x47419e405784c2 0x15e02b85088377)))))) (q (q (q (q (q (w 0x6ac1e580f10849 0xb3422341ab8a12 0x14240d5844d00ae 0x5ec122837c841b) (w 0x8e6026812c8463 0x4c2127c2a30b81 0x57c09d425782ca 0x6d4302426182ca)) (q (w 0x9960268258836b 0x7e20aec30502b9 0x32403541f98542 0x99e08e83fc8193) (w 0x9a61ff831101f5 0x4b2136c5d9057d 0x4ba0a7c131029e 0x46c0cb412f823a))) (q (q (w 0x64c0a1812a84df 0xd3c08083288287 0x64e14382528203 0x2ae0f183af0155) (w 0x167a129c1090251 0xd542e34273861e 0xc3c160847d0056 0x24001856d0016)) (q (w 0x46c0ff427f86ea 0x3402b42878082 0xbc417380070016 0x15c2ab842880af) (w 0xa5e183827509d2 0x147214cc141004a 0xdca14ec3c9059e 0x57e2c5837b02be)))) (q (q (q (w 0x1774265829f86ae 0x14a414e81210546 0xa641e48141004a 0xbc404585ce855f) (w 0xa7415182af0563 0x941e485290712 0x178a157c2990282 0xafc1b583090176)) (q (w 0x18c1d8837b03c2 0x11a41c285cf09ce 0xa8c1578235049e 0xa642948389053a) (w 0x50401281f70792 0xb3c04084ec80c7 0x2ee03184eb00c6 0x2ee05d80f102a1))) (q (q (w 0xac212809b08cd 0x93c156808f057e 0xd5c0af82a3046a 0x17740908063096e) (w 0x2ec1518141004a 0x68414f402b8532 0x942ee802b0312 0xa6405d82a30282)) (q (w 0xa8c1c485ce8057 0x9405d808b05e2 0xae1c5802b0282 0x18e1aa81650709) (w 0x812045c29b0291 0x32a047c307099a 0x53a05dc02b0266 0x15e410d82f904e6))))) (q (q (q (q (w 0x13411b856d040e 0x3ac06d82a304ca 0xc1c05d855701b7 0xe205dc02b0196) (w 0x155c17982e9045e 0xf2c0e24039860e 0x119a0a4c0bb0056 0x2e605d81490172)) (q (w 0x2e40c283cb04d5 0x19c09940b98056 0x2ee05c802b0196 0xac1e582c90a35) (w 0x920a4c0bb004a 0x52427580bb0592 0xb940bd849c8293 0xf2c0658557094a))) (q (q (w 0x2e40158149071e 0x11dc05e846a82a3 0xc0c24e81b1059a 0x32c1e581510616) (w 0x2e40a480bb004a 0x5ec06140bd8056 0x5241c780cb0aae 0x30e05e80b90056)) (q (w 0x85c1c781590461 0x30c1858303096e 0x2e405d8149017a 0x13a405cc02b0196) (w 0x8fa05dc02b0196 0x2e405d830b060e 0x121a05dc02b0196 0x1b4147800f0426)))) (q (q (q (w 0x127417581b10206 0xc1c18584e3030a 0x14441de81ef039e 0xa8c12183d502b6) (w 0xd9c29783cb0176 0x3e01580cb0172 0x104c12d81270671 0xef4183826b071e)) (q (w 0x3c05d82a30486 0xac06580b906ce 0x3c07885da801f 0x832036c133004a) (w 0x1e006800b000e 0x13fc13b800b8536 0x361b3852f02d6 0xe02036c00f00da))) (q (q (w 0x14a205cc2a106b6 0x146a05dc02b0b3a 0x1b4015851d078a 0xae01584b0817b) (w 0x3c401582d50179 0x4aa036c06d001e 0x59c0a3827f024a 0x178419b830708fa)) (q (w 0x5ac1c1836f0406 0xb3418b40bd8546 0x91c01880bd004a 0xc600780f100da) (w 0x1c17283030aad 0x80c1c1848b042e 0x19c151833702d6 0xc6036800f0062))))))) (q (q (q (q (q (q (w 0x3c401582d30175 0x9205dc031001e 0xac0368067059a 0x2ec018800f01e2) (w 0xf4021820c801f 0x5140a38130804b 0x36c13a80568057 0x95a018c3070aae)) (q (w 0xd40a7403d820e 0x12c0984035825a 0x127c0c6405782d2 0x144033812280db) (w 0x21e04381aa8177 0x151a061c1e70329 0xc1c05d40cb87e2 0x149406580db8a9a))) (q (q (w 0x704130820e8197 0x48414a817105ee 0x48e2a382dd0207 0x48c2a68039016d) (w 0x72a065c0eb0196 0x5b410741238892 0xc240ae810d01ea 0x1a086c1f7060e)) (q (w 0x1e0f08121052a 0xb8429280bb0ab5 0x43424280070a96 0x882086c2dd0196) (w 0xdcc270838102b6 0xff42704127832a 0xdec0ad83350442 0xd5c15f8127070a)))) (q (q (q (w 0x24405180cc824f 0x48c1f88127019b 0x12440c581d7020a 0xc14184815d0632) (w 0xecc24281f7000e 0x43406582dd000f 0x123c2a640cb8a8e 0x16ba065c2dd0196)) (q (w 0x3540bc40af815e 0x76420686030ae6 0x5bc1cf82150126 0x77410040d580e2) (w 0x1a4067822b015a 0x5c415e860105b6 0x3a418e82950542 0x32c279816b05ba))) (q (q (w 0x32c279806981da 0xd8c0ef8100815b 0x73405a81a907c6 0x12a421b82010122) (w 0xc7c138835f0172 0xc9c12484508173 0xf8c1f081df0876 0xafa067c341063e)) (q (w 0x244082c26d0b2e 0xeac05c80cf016a 0x5ac28380d509c2 0x124416f807105f6) (w 0x1214079803b0612 0x11d412380810a96 0x14fc1a0854d073a 0x2b40ae81f90a6e))))) (q (q (q (q (w 0x205cc0cb09e6 0x38419980c1004e 0xedc1fb843b01be 0x97408084390862) (w 0xc7c1ce836106c6 0xdc402f82848003 0xee4125824903b6 0x77c22d8101064e)) (q (w 0xcc421e8441087e 0x45c09d81a90002 0x4a41a5835b0226 0x52c00e80170502) (w 0x136c008801f043e 0x66c27081050122 0xe7418f83410172 0x5ac28385450a7e))) (q (q (w 0x9c417d854d074e 0x5740fc85370542 0x2b4184849105be 0xb8429280f308ba) (w 0x13cc040854b090a 0x11d412382dd0196 0x9e08e85d48003 0x9c270819b01a9)) (q (w 0x1214000838506b6 0x32c279816b08ea 0xc2424882fb0a9a 0x3b4056815d0542) (w 0x1a2000c0cb09e6 0x32c2798001060e 0x19c2bb85248003 0x1462013c0810a96)))) (q (q (q (w 0x32c27980270002 0x606584f301e2 0x17c2013c04704a5 0x6dc038819b07d2) (w 0x8542a9405f8126 0x5bc1fc83ff0622 0x66c27980810a96 0x2ec1ca406988ea)) (q (w 0x11d4034854d060e 0x1a628c84f30ade 0xa4200cc11d0031 0xc8c0c9824d0932) (w 0x5f41d6834b064a 0xf9c2b9840b0812 0xe3c05a853707c6 0xaf415c8091044e))) (q (q (w 0x1c428c816b0002 0x152c0768485036e 0x13cc079803b0102 0xa4c1ef40ad88ea) (w 0x14c19580f70452 0x3641db81db01ba 0x15cc00a805d01ae 0xf8c1f583e507da)) (q (w 0x560db8071016a 0x5404880f9086d 0xc641c782710a6e 0xec05682fb02ba) (w 0x3a4079849108ba 0x11d428385450002 0x3b4242851902d6 0x152c1d3806909c2)))))) (q (q (q (q (q (w 0x14641ca84f30102 0xed4197401588ea 0x73c1fb843b0576 0x4f41008457089e) (w 0xd2c13e80e5075a 0xd0418e825f0326 0xd14120839d063e 0xe3c00c85370a7e)) (q (w 0x16c404882270022 0x151415e82b90c02 0x3b424285190a0e 0xe9c0b580f308ba) (w 0x3a424880810a96 0x10ec21a81fc8023 0x44c1d6844f08aa 0x5c14081290696))) (q (q (w 0x7c0a5821f003a 0xe7418f834109b6 0x1464000853f020a 0x5e1d38485036e) (w 0x4bc11e8019009d 0xc641c78537002e 0x4008823b02ba 0x3cc040854b036e)) (q (w 0x54076848502d6 0xe54279806909c2 0x138416b84750a32 0x7aa008c4f300d2) (w 0x5bc0cd854d074e 0x152c23a84e1017a 0xd2c03385250102 0x5ac2f080ed090a)))) (q (q (q (w 0x81a00ac4f30022 0x83402381310af2 0x541438005002f 0x16279816b0022) (w 0x152c06d8011878e 0x5605b852507e2 0x484107822f0379 0xc2415885568033)) (q (w 0xe2400c816d01ea 0x19c00281f70546 0xe8c1344019802a 0x7442708491036a) (w 0x442a680630466 0xa8c2a582190a7e 0x19c29280750032 0x4600a800508ea))) (q (q (w 0x7600280190a8d 0x29400fc165002d 0x3ec24885c30832 0x6d41d183ff0622) (w 0x14fc183854b09c2 0x123c273823700a2 0xa8c008801d0a9a 0x19c29280750032)) (q (w 0x6600a800508ea 0x641198387003d 0xc1c24784e7046e 0xa8c008801d0a9a) (w 0x40a008c01500ce 0x15342a3801105ea 0x5400280110072 0x1532008c50b000b))))) (q (q (q (q (w 0x1414b82ed000e 0x152c1e380da802b 0x1542484019802a 0xa0c07780e708ba) (w 0xa5c2a680070b32 0x6cc28385450002 0x23a000c005090a 0xf1c2a683070116)) (q (w 0xf6c08a80010a96 0x5dc1ff84070622 0x121400c852500f2 0x14fc008819902de) (w 0x17a42cc4001800a 0x4414b854d000e 0x1400084e10146 0xf1c1cd854c8033))) (q (q (w 0x138400880190a96 0x151a000c0050002 0x1442a68011002a 0x166400340158002) (w 0x44c2a580e3000f 0xffc1888587078e 0x66400a852502ee 0x144270854d02de)) (q (w 0x44002800104ce 0x3c40024001890a 0x3341e780068023 0x19c2928485000a) (w 0x4427985470002 0x19c00280310a9a 0xab428440078002 0xa8c00380fd007e)))) (q (q (q (w 0x12000c0050002 0xa92000c00101d6 0xb409840058096 0xdfc29840078256) (w 0x40ea40118002 0x4a427c8258802b 0x66270805f006e 0x78c1b9828d02a5)) (q (w 0x4d40a380190402 0x122c10b835d01ca 0x2042a585510922 0x14940768485071e) (w 0x5ac1c185e1058e 0x14c416584f30546 0x4aa00cc4750002 0x51c04a84e1023a))) (q (q (w 0x155c18a826306ba 0xcdc2e5854d0932 0x12440b585e10032 0x6dc038838f0aa2) (w 0xb1c29280ed090a 0x11d400085310596 0x6627980810a96 0x7623a800103c9)) (q (w 0x153400c83c70021 0x59401585e08023 0xbbc2ab401f8936 0xe3c00a817a8057) (w 0x429882c70a4a 0x12016c01108ea 0xc3428b80f5042e 0x4401684990aae)))))))) (q (q (q (q (q (q (w 0x429882c70a4a 0x7423a801903ee 0x6c401782508033 0xbbc0158517042e) (w 0xa8c00882c70a4a 0x7423a80010a62 0x4740cb40118032 0x7603e80868033)) (q (w 0x13cc015c0f10021 0xbe0738010805b 0x8b402d81130051 0x4e19080130256) (w 0x14dc108814d0a1d 0x4c2a685190a0e 0xaec17d82fd05fe 0x141c01b804908ba))) (q (q (w 0x4428c816f0a8a 0x11040ad809703a6 0xf1c20883f5081e 0x3fc0da807700de) (w 0x10342b983fb027e 0x5042a58199079a 0xbc24881e90366 0x429884e1005a)) (q (w 0xfec07f81308027 0x14c41e6840d0ae6 0x138401681990002 0x12440f4815b0026) (w 0x429881b3005e 0x4428084e1005a 0x4a414584a68027 0x5040ad80ff0826)))) (q (q (q (w 0x6640d981e907f6 0x14041e6840d0ae6 0xa8c12d8265071e 0x12440088013009a) (w 0x14c4270802d005e 0x23428040138002 0x12440e980130a4a 0x13840168199005e)) (q (w 0x4e00880010a62 0x4c05f826f0039 0x128409440298022 0x145c24d81650212) (w 0x5cc0f683c70a9a 0x13cc00a854b0052 0x5600880130056 0x5d418182230639))) (q (q (w 0x153423d813701a6 0x1ac2a580eb078e 0x10c03e80990716 0x4c0738015004a) (w 0x5601584f30022 0x146400a82c30a49 0x44200ac0010a62 0x46c11c81910892)) (q (w 0x584292838f003a 0x39c00085310a9a 0x6c05f80f109e6 0x4402682070026) (w 0x5942a4401b802a 0x6400d847b04de 0xa8c13280130002 0x91200cc011002a))))) (q (q (q (q (w 0x4740c7854d0bda 0x8c292812d02c2 0x640b9809f043a 0x81c13280f109e6) (w 0x4c00a82a3009a 0x3c00880010a62 0x2e150800a8003 0x93a008c16b0705)) (q (w 0x45c0f94013809a 0x5615480c9032a 0x69200cc0010725 0x3c292401b8002) (w 0x8e000810e803b 0x602012c0010385 0x403d40298002 0xb600080848057))) (q (q (w 0x6fa017c00105b1 0x40bf40318002 0xee00081f0806f 0x28201fc001018d) (w 0x403f40498002 0x14e0008088809f 0x41a02ac0010215 0x4036405b8002)) (q (w 0xf6000803c80bf 0x832000c00103e9 0x554095405380a6 0x1e0b58011000e) (w 0x82031c00f09e5 0x2fc015802d0ada 0x79a010c019009a 0xfc0ca820d0046)))) (q (q (q (w 0x7fa011c20b0152 0x832016c0410232 0x47c0ff403f80aa 0x13c02940698082) (w 0xb40628254809f 0xc020823700d2 0x162001c01902d6 0xc1c2805500c2)) (q (w 0x12c15380570706 0xf1c024402d82d6 0x14e00785368083 0x8dc01a809b007d) (w 0xa8c132804d0042 0x64029402180ce 0x4e0098020807f 0x861e3802f0091))) (q (q (w 0x6e2008c2a30021 0x3c2d14025804a 0xc401440218042 0x5c106826100aa) (w 0x29c00a4031809e 0x6ea018c04f0062 0xecc0184049846a 0x3c01d40318416)) (q (w 0x14fc0ce805c80a7 0x9c4113823505f6 0x9f41ae84690aae 0x942f0835f08ba) (w 0xecc0b58011005a 0x60c04e839f0752 0x121417082a30a8a 0x764033852501da)))))) (q (q (q (q (q (w 0x15e00c80e90922 0x83202cc3c700a5 0x82c02784db002a 0x14c07684fc802b) (w 0x2bc1b94069801e 0xecc14480010022 0xf1c27980118092 0x146400d83948093)) (q (w 0x172024c04900db 0x9ec17d8207035a 0xb8422e831d04e2 0xb413e835d00e6) (w 0x19c15185e10a4a 0x15141d480b30766 0x5ac24284910a0e 0x5ac012806d0032))) (q (q (w 0x13cc0ec80930766 0x12424884e1078e 0xb407484fc805b 0x14c007802100d2) (w 0x68c23a402d8106 0xea024c0ed01d6 0xbc27a405d834e 0xf1c076804900ba)) (q (w 0x2da024c0ed00c6 0x6c292807300ae 0x24c27980810a96 0x12405984e1033e) (w 0x13f401d40498922 0x4405b85248077 0x124008c03b0036 0xfc01080b3001e)))) (q (q (q (w 0x3c01d4021805a 0x722010c02101d2 0x8401dc53107a2 0x1042d14021805a) (w 0x4740a1402f805e 0x1541a080290a7e 0xc400a804f0a32 0x67c27080230416)) (q (w 0x561d980ed09e6 0x34c100803700d5 0xadc003813902ae 0x155c13182350896) (w 0x178413e835d08d2 0x19c1518003002e 0x5ac1d980250856 0x13cc040806d0032))) (q (q (w 0x4400a84e1033e 0x29400b40038166 0x14fc0b283410a32 0x2a40cb811d0186) (w 0x13cc0cf84e10416 0xbc001830901d2 0x84016803f001e 0x168a001c02d0076)) (q (w 0xacc13580f10412 0x3c16385248023 0x164001801b0022 0x14c400981328007) (w 0xcb4007854d08ea 0x19c29840118006 0x14c401c854c8027 0x19200ac003001e))))) (q (q (q (q (w 0x104c1c2806102c6 0x3d4025800502da 0x9a002c0190546 0x170c2b68165024a) (w 0x8dc00280a503a2 0xc1c151848f09ce 0x7dc00980150032 0x2cc02983a9065a)) (q (w 0x3c298854d0022 0x640bd40058006 0x14c1d4832d011e 0x3c2a68531000a) (w 0x3ac23a40058006 0xc741dd81ae8023 0x9e409d803701a2 0x8941b780bf04c6))) (q (q (w 0x2c420980090066 0xf412d8245006a 0x39c151826502f6 0x741618519009a) (w 0xea419680110036 0x153400282b300a6 0xc00c800f08ea 0x4600d801c8013)) (q (w 0x160028009058e 0x142a6839b08e9 0xfca004c003001e 0x3c2a6808309b6) (w 0x7a009c003000a 0x4c0418047060e 0xc002800f0a9a 0x4c16885188027)))) (q (q (q (w 0x6c00e80830012 0x13405f4009801e 0x5616185188027 0x46c106802b0026) (w 0x6c00e8173032e 0x7c02285168027 0x4c00180430a9a 0x14007800908ea)) (q (w 0x6c00e8009002a 0x7400482c7001e 0x14429f40058036 0x3c298854d000a) (w 0x13410340098006 0x2c0bd8413030e 0x153429f83670a5e 0xacc00d8463000a))) (q (q (w 0x6400784750012 0x6c29282c70006 0x1532002c00f0012 0x71a001c003001e) (w 0x17c003820100b6 0x13cc006816b0546 0x7ec0018005001e 0xaac00780050b46)) (w 0x405540078022 0xc00784f3000e 0xa 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720569 : (runProg 5 (evenMask 217) (s2720569,get4 s2720569 0) p2720569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h64 h80 h81 h92 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123) u128 128)
  have good : Claims4 f s2720569 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1654 u92 92) u128 128),Z3564,(R (R u1 Z18 1) u5 5)⟩,⟨Z492,Z1957,Z3950,Z492⟩,⟨Z901,(R u112 Z2409 112),Z4083,Z901⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R u120 Z2909 120) u128 128),(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1759,Z3670,(R u65 Z70 65)⟩,⟨Z547,(R u120 (R u112 Z2051 112) 120),Z3995,Z547⟩,⟨Z980,Z2541,Z4117,Z980⟩,⟨Z1401,(R u57 Z3013 57),Z1401,Z1401⟩⟩,⟨⟨Z177,Z1814,Z3789,Z177⟩,⟨Z619,(R (R Z2222 u105 105) u123 123),(R (R Z4031 u20 20) u124 124),Z619⟩,⟨(R u85 Z1103 85),Z2650,Z4152,(R u85 Z1103 85)⟩,⟨Z1536,(R (R (R Z3260 u123 123) u125 125) u128 128),Z1536,Z1536⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1890 101),(R Z3922 u20 20),(R Z352 u69 69)⟩,⟨(R Z749 u16 16),Z2348,(R Z4062 u124 124),(R Z749 u16 16)⟩,⟨(R u120 Z1217 120),Z2823,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1584,Z3432,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 (R u1 Z1677 1) 37),Z3570,(R u65 Z25 65)⟩,⟨Z502,(R u101 Z1995 101),Z3960,Z502⟩,⟨Z921,(R u112 Z2415 112),(R Z4098 u124 124),Z921⟩,⟨Z1364,(R u122 (R u121 Z2977 121) 122),Z1364,Z1364⟩⟩,⟨⟨Z113,Z1772,Z3713,Z113⟩,⟨Z557,(R u120 (R u112 Z2057 112) 120),Z4006,Z557⟩,⟨(R Z1036 u92 92),(R Z2563 u58 58),Z4123,(R Z1036 u92 92)⟩,⟨Z1447,Z3158,Z1447,Z1447⟩⟩,⟨⟨Z184,(R u44 Z1820 44),Z3854,Z184⟩,⟨Z650,(R u44 Z2231 44),Z4036,Z650⟩,⟨(R u85 Z1111 85),(R u101 (R u85 Z2742 85) 101),Z4161,(R u85 Z1111 85)⟩,⟨Z1546,(R u64 Z3271 64),Z1546,Z1546⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1895 101),Z3926,(R u65 Z443 65)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 Z2359 112),Z4066,(R u112 (R u80 Z813 80) 112)⟩,⟨Z1225,(R u120 Z2838 120),Z1225,Z1225⟩,⟨Z1592,Z3437,Z1592,Z1592⟩⟩⟩,⟨⟨⟨Z35,Z1724,Z3578,Z35⟩,⟨Z512,Z2011,(R Z3978 u124 124),Z512⟩,⟨(R Z934 u81 81),Z2425,Z4102,(R Z934 u81 81)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u122 (R u121 Z2981 121) 122),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1797,Z3775,(R u65 Z128 65)⟩,⟨Z564,(R (R Z2165 u105 105) u108 108),(R Z4017 u20 20),Z564⟩,⟨(R (R Z1041 u92 92) u116 116),Z2616,(R Z4130 u124 124),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1500,(R (R Z3208 u125 125) u128 128),Z1500,Z1500⟩⟩,⟨⟨Z258,(R (R Z1865 u108 108) u116 116),Z3874,Z258⟩,⟨(R Z666 u69 69),(R u44 Z2238 44),Z4040,(R Z666 u69 69)⟩,⟨(R u85 Z1157 85),(R u120 Z2790 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1558,Z3321,Z1558,Z1558⟩⟩,⟨⟨Z471,Z1905,Z3930,Z471⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z2369 112),Z4074,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u57 Z1242 57),Z2849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1599,Z3456,Z1599,Z1599⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1750,Z3620,(R u65 Z64 65)⟩,⟨Z541,(R u120 Z2043 120),Z3983,Z541⟩,⟨Z968,(R u112 (R u80 Z2470 80) 112),(R Z4111 u124 124),Z968⟩,⟨Z1395,(R u57 Z3002 57),Z1395,Z1395⟩⟩,⟨⟨Z154,Z1801,Z3783,Z154⟩,⟨Z593,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z4022 u20 20),Z593⟩,⟨(R u85 Z1066 85),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4146,(R u85 Z1066 85)⟩,⟨Z1520,Z3237,Z1520,Z1520⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1869 u108 108) u116 116),Z3881,(R Z298 u69 69)⟩,⟨(R Z697 u16 16),(R u101 Z2317 101),Z4051,(R Z697 u16 16)⟩,⟨(R u85 Z1171 85),(R u120 Z2794 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1572,Z3331,Z1572,Z1572⟩⟩,⟨⟨Z478,(R u101 Z1936 101),Z3939,Z478⟩,⟨(R u21 (R u1 Z842 1) 21),Z2380,Z4079,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1311 u58 58),(R u120 Z2901 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R Z1627 u16 16),Z3488,(R Z1627 u16 16),(R Z1627 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1659,Z3566,(R u65 Z19 65)⟩,⟨Z495,Z1958,Z3951,Z495⟩,⟨Z903,(R u112 Z2411 112),Z4084,Z903⟩,⟨Z1341,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z71 65),Z1761,Z3672,(R u65 Z71 65)⟩,⟨Z548,(R u120 (R u112 Z2054 112) 120),Z3997,Z548⟩,⟨(R Z985 u81 81),Z2554,Z4119,(R Z985 u81 81)⟩,⟨Z1407,(R u57 Z3014 57),Z1407,Z1407⟩⟩,⟨⟨Z181,Z1815,Z3792,Z181⟩,⟨Z621,(R u44 Z2225 44),(R Z4032 u20 20),Z621⟩,⟨(R u85 Z1104 85),Z2661,Z4153,(R u85 Z1104 85)⟩,⟨Z1537,(R (R Z3261 u125 125) u128 128),Z1537,Z1537⟩⟩,⟨⟨(R u80 Z396 80),(R u101 Z1891 101),Z3923,(R u80 Z396 80)⟩,⟨(R u80 Z751 80),Z2349,Z4063,(R u80 Z751 80)⟩,⟨Z1219,Z2824,Z1219,Z1219⟩,⟨Z1586,Z3433,Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 (R u65 Z1692 65) 101),Z3572,(R u65 Z27 65)⟩,⟨Z503,(R u101 Z1996 101),Z3967,Z503⟩,⟨Z923,(R u112 Z2416 112),Z4099,Z923⟩,⟨Z1365,(R u122 (R u121 Z2978 121) 122),Z1365,Z1365⟩⟩,⟨⟨(R u65 Z116 65),Z1773,Z3724,(R u65 Z116 65)⟩,⟨Z558,Z2117,(R Z4011 u124 124),Z558⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z2565 u58 58),Z4125,(R (R Z1037 u92 92) u116 116)⟩,⟨(R u85 Z1475 85),(R u64 Z3172 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z186,(R u44 Z1829 44),Z3861,Z186⟩,⟨Z651,(R u44 Z2232 44),Z4037,Z651⟩,⟨(R u85 Z1112 85),Z2753,(R Z4165 u124 124),(R u85 Z1112 85)⟩,⟨Z1547,(R u64 Z3277 64),Z1547,Z1547⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1896 101),Z3927,(R (R Z455 u89 89) u105 105)⟩,⟨(R u112 (R u80 Z816 80) 112),(R u112 Z2366 112),Z4067,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u120 Z1226 120),(R u120 Z2839 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1595,Z3439,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1726,Z3579,(R u1 Z43 1)⟩,⟨Z518,Z2018,Z3979,Z518⟩,⟨Z936,Z2427,Z4103,Z936⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u122 (R u121 Z2982 121) 122),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),Z1798,Z3776,(R u65 Z129 65)⟩,⟨Z565,Z2170,(R Z4019 u20 20),Z565⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2618,Z4131,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1512,Z3211,Z1512,Z1512⟩⟩,⟨⟨Z261,(R Z1866 u108 108),Z3875,Z261⟩,⟨(R Z668 u69 69),(R u44 Z2239 44),(R Z4047 u124 124),(R Z668 u69 69)⟩,⟨(R u85 Z1166 85),(R u120 Z2791 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1559,Z3327,Z1559,Z1559⟩⟩,⟨⟨Z472,Z1931,Z3935,Z472⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z2370 112),(R Z4076 u124 124),(R u112 (R u80 Z823 80) 112)⟩,⟨(R u57 Z1245 57),Z2858,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1603,Z3463,Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1751,Z3656,(R u65 Z65 65)⟩,⟨Z542,(R u120 (R u112 Z2045 112) 120),Z3985,Z542⟩,⟨Z970,(R u112 (R u80 Z2476 80) 112),Z4112,Z970⟩,⟨Z1397,(R u57 Z3003 57),Z1397,Z1397⟩⟩,⟨⟨Z159,Z1808,Z3784,Z159⟩,⟨(R u80 Z596 80),(R (R Z2218 u105 105) u108 108),(R Z4023 u20 20),(R u80 Z596 80)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2643 u113 113) u116 116),Z4147,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1527,Z3257,Z1527,Z1527⟩⟩,⟨⟨Z305,(R (R Z1870 u108 108) u116 116),Z3884,Z305⟩,⟨(R u80 Z700 80),(R (R Z2325 u105 105) u125 125),Z4053,(R u80 Z700 80)⟩,⟨Z1182,(R u120 Z2795 120),Z1182,Z1182⟩,⟨Z1573,Z3337,Z1573,Z1573⟩⟩,⟨⟨Z488,(R u101 Z1937 101),Z3941,Z488⟩,⟨(R u21 (R u1 Z847 1) 21),Z2382,Z4080,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1312 u58 58),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u80 Z1635 80),Z3521,(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 (R u1 Z1666 1) 37),Z3568,(R u65 Z21 65)⟩,⟨Z499,Z1983,(R Z3958 u124 124),Z499⟩,⟨(R Z906 u20 20),(R u112 Z2413 112),Z4092,(R Z906 u20 20)⟩,⟨Z1362,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z1362,Z1362⟩⟩,⟨⟨Z87,Z1763,Z3683,Z87⟩,⟨Z551,(R u112 Z2055 112),Z4001,Z551⟩,⟨(R Z988 u81 81),Z2560,(R Z4121 u124 124),(R Z988 u81 81)⟩,⟨Z1410,(R u57 Z3015 57),Z1410,Z1410⟩⟩,⟨⟨Z182,Z1817,Z3820,Z182⟩,⟨Z622,(R u44 Z2226 44),(R Z4033 u20 20),Z622⟩,⟨(R u85 Z1106 85),(R u37 (R u21 Z2716 21) 37),(R Z4156 u124 124),(R u85 Z1106 85)⟩,⟨Z1541,(R u64 Z3265 64),Z1541,Z1541⟩⟩,⟨⟨Z402,(R u101 Z1892 101),Z3924,Z402⟩,⟨(R u80 Z754 80),(R u112 Z2356 112),Z4064,(R u80 Z754 80)⟩,⟨(R u120 Z1221 120),(R Z2830 u56 56),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1588,Z3434,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u65 Z1698 65) 101),Z3574,(R u65 Z32 65)⟩,⟨Z505,(R u101 Z1998 101),Z3969,Z505⟩,⟨Z925,(R u112 Z2418 112),Z4100,Z925⟩,⟨Z1366,(R u122 (R u121 Z2979 121) 122),Z1366,Z1366⟩⟩,⟨⟨(R u65 Z117 65),Z1774,Z3756,(R u65 Z117 65)⟩,⟨Z559,(R Z2142 u58 58),Z4013,Z559⟩,⟨(R (R Z1039 u92 92) u116 116),Z2594,Z4126,(R (R Z1039 u92 92) u116 116)⟩,⟨(R u85 Z1481 85),(R Z3183 u58 58),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z187,Z1841,Z3868,Z187⟩,⟨Z654,(R u44 Z2233 44),Z4038,Z654⟩,⟨(R u21 Z1142 21),Z2770,(R Z4166 u124 124),(R u21 Z1142 21)⟩,⟨Z1551,Z3317,Z1551,Z1551⟩⟩,⟨⟨Z459,(R u101 Z1898 101),Z3928,Z459⟩,⟨(R u112 (R u80 Z819 80) 112),(R u112 Z2367 112),Z4068,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u120 Z1227 120),(R u120 Z2840 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1596,Z3452,Z1596,Z1596⟩⟩⟩,⟨⟨⟨Z61,Z1728,Z3614,Z61⟩,⟨Z522,Z2024,Z3980,Z522⟩,⟨Z954,Z2434,Z4104,Z954⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z3000 57),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),Z1799,Z3778,(R u65 Z130 65)⟩,⟨(R Z586 u16 16),Z2196,(R Z4020 u20 20),(R Z586 u16 16)⟩,⟨(R u85 Z1060 85),Z2639,Z4132,(R u85 Z1060 85)⟩,⟨Z1513,(R u64 Z3219 64),Z1513,Z1513⟩⟩,⟨⟨Z262,(R Z1867 u116 116),Z3876,Z262⟩,⟨Z681,(R u44 Z2243 44),Z4048,Z681⟩,⟨(R u85 Z1168 85),(R u120 Z2792 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1560,Z3328,Z1560,Z1560⟩⟩,⟨⟨Z475,(R u101 Z1932 101),(R Z3937 u124 124),Z475⟩,⟨(R u80 Z824 80),(R u112 Z2371 112),Z4077,(R u80 Z824 80)⟩,⟨Z1288,(R u120 Z2888 120),Z1288,Z1288⟩,⟨Z1605,Z3465,Z1605,Z1605⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1753,Z3663,(R u65 Z66 65)⟩,⟨Z545,(R u112 Z2048 112),Z3987,Z545⟩,⟨Z971,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z4113,Z971⟩,⟨Z1398,(R u57 Z3010 57),Z1398,Z1398⟩⟩,⟨⟨Z175,Z1811,Z3786,Z175⟩,⟨(R u80 Z602 80),(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z4024 u20 20),(R u80 Z602 80)⟩,⟨Z1076,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4148,Z1076⟩,⟨Z1530,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1530,Z1530⟩⟩,⟨⟨Z308,(R u37 (R Z1888 u5 5) 37),(R Z3915 u124 124),Z308⟩,⟨Z738,Z2329,Z4054,Z738⟩,⟨Z1213,Z2804,Z1213,Z1213⟩,⟨Z1580,Z3339,Z1580,Z1580⟩⟩,⟨⟨Z489,(R u101 Z1939 101),Z3947,Z489⟩,⟨(R u21 (R u1 Z849 1) 21),Z2395,Z4081,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1314 u58 58),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u80 Z1640 80),Z3524,(R u80 Z1640 80),(R u80 Z1640 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u37 (R u1 Z1672 1) 37),Z3569,(R u65 Z23 65)⟩,⟨Z500,(R u101 Z1985 101),Z3959,Z500⟩,⟨Z920,(R u112 Z2414 112),(R Z4097 u124 124),Z920⟩,⟨Z1363,(R u57 Z2922 57),Z1363,Z1363⟩⟩,⟨⟨(R u1 Z101 1),Z1765,Z3688,(R u1 Z101 1)⟩,⟨Z554,(R u120 Z2056 120),Z4003,Z554⟩,⟨Z1021,(R Z2562 u58 58),Z4122,Z1021⟩,⟨Z1413,(R u57 Z3106 57),Z1413,Z1413⟩⟩,⟨⟨Z183,Z1818,Z3830,Z183⟩,⟨Z645,(R u44 Z2227 44),Z4035,Z645⟩,⟨(R u85 Z1109 85),(R u101 (R u85 Z2736 85) 101),(R Z4157 u124 124),(R u85 Z1109 85)⟩,⟨Z1543,(R u64 Z3268 64),Z1543,Z1543⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1894 101),Z3925,(R u65 Z434 65)⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 Z2358 112),Z4065,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u120 Z1223 120),(R u120 Z2837 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1591,Z3436,Z1591,Z1591⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1712,Z3577,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z506,(R u101 Z2000 101),Z3970,Z506⟩,⟨Z926,Z2420,Z4101,Z926⟩,⟨Z1384,(R u122 (R u121 Z2980 121) 122),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z118 65),Z1796,Z3763,(R u65 Z118 65)⟩,⟨Z560,(R u122 Z2160 122),Z4015,Z560⟩,⟨(R (R Z1040 u92 92) u116 116),Z2615,Z4128,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u122 Z3203 122),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z189,Z1857,Z3873,Z189⟩,⟨(R Z665 u69 69),(R u44 Z2237 44),Z4039,(R Z665 u69 69)⟩,⟨(R u85 Z1156 85),Z2771,Z4167,(R u85 Z1156 85)⟩,⟨Z1553,Z3318,Z1553,Z1553⟩⟩,⟨⟨Z465,(R u101 (R Z1904 u69 69) 101),Z3929,Z465⟩,⟨(R u112 (R u80 Z821 80) 112),(R u112 Z2368 112),Z4069,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u57 Z1239 57),(R u120 Z2841 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1597,Z3454,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1749,Z3615,(R u65 Z63 65)⟩,⟨Z531,(R u112 Z2042 112),(R Z3981 u20 20),Z531⟩,⟨Z967,(R u112 (R u80 Z2465 80) 112),Z4109,Z967⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z3001 57),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z141,Z1800,Z3780,Z141⟩,⟨(R u80 Z592 80),Z2214,(R Z4021 u20 20),(R u80 Z592 80)⟩,⟨(R u85 Z1062 85),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z4145 u124 124),(R u85 Z1062 85)⟩,⟨Z1519,(R u64 Z3220 64),Z1519,Z1519⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1868 u108 108) u116 116),Z3879,(R Z297 u69 69)⟩,⟨(R Z694 u16 16),(R u101 Z2311 101),Z4049,(R Z694 u16 16)⟩,⟨(R u85 Z1170 85),(R u120 Z2793 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1563,Z3330,Z1563,Z1563⟩⟩,⟨⟨Z476,(R u101 Z1934 101),Z3938,Z476⟩,⟨(R u21 (R u1 Z836 1) 21),Z2375,Z4078,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1310 u58 58),(R u120 Z2889 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1606,Z3467,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1756,Z3668,(R u65 Z69 65)⟩,⟨Z546,(R u120 Z2049 120),Z3993,Z546⟩,⟨Z972,(R u57 Z2490 57),Z4114,Z972⟩,⟨Z1400,(R u57 Z3012 57),Z1400,Z1400⟩⟩,⟨⟨Z176,Z1813,Z3787,Z176⟩,⟨(R (R Z615 u92 92) u108 108),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z4029 u20 20),(R (R Z615 u92 92) u108 108)⟩,⟨(R u21 Z1077 21),Z2649,(R Z4151 u124 124),(R u21 Z1077 21)⟩,⟨Z1532,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1532,Z1532⟩⟩,⟨⟨Z309,(R u101 Z1889 101),Z3920,Z309⟩,⟨(R Z747 u16 16),Z2339,Z4055,(R Z747 u16 16)⟩,⟨(R u120 Z1215 120),Z2806,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1583,Z3345,Z1583,Z1583⟩⟩,⟨⟨Z491,(R u101 Z1941 101),Z3949,Z491⟩,⟨Z883,Z2400,Z4082,Z883⟩,⟨Z1331,(R u120 (R Z2908 u116 116) 120),Z1331,Z1331⟩,⟨(R u80 Z1646 80),Z3563,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720569 ok2720569)
