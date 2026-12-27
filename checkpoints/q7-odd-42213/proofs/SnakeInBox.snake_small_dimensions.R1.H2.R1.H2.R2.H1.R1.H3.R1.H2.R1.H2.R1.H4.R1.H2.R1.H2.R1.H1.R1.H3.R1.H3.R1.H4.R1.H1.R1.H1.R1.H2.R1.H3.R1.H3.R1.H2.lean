import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723570860085) (lf 62129454243881) (lf 1597603)) (node (lf 1237015) (lf 1597507) (lf 9445818464107210014896) (lf 138551351017536)) (node (lf 15101075617) (lf 16040714439) (lf 141304358772929) (lf 15101075617)) (node (lf 12685025453) (lf 16980353181) (lf 3391869) (lf 12685025453))) (node (node (lf 13221601413) (lf 139101174472877) (lf 16712081641) (lf 16912769148)) (node (lf 7896026205551422750854) (lf 15503843527) (lf 1040471) (lf 126458199326806)) (node (lf 125906229469349) (lf 16174948557) (lf 3350935) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 140202699612375) (lf 117657408552976) (lf 8781505959783715618958))) (node (node (lf 9731907719) (lf 106115691372719) (lf 139104396091621) (lf 100067638165556)) (node (lf 1286173) (lf 127557309087940) (lf 208915598770268) (lf 136354743648356)) (node (lf 127004935774343) (lf 14765670596) (lf 3359031) (lf 127004935774343)) (node (lf 132504104607913) (lf 1153045214564942032) (lf 117658213859356) (lf 132504104607913))) (node (node (lf 112710479093893) (lf 1441187619047702560) (lf 140203907735759) (lf 123157516910646)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 141304358756543) (lf 139654083887216)) (node (lf 792726454291169416) (lf 9224371956933029675162) (lf 3473761) (lf 792726454291169416)) (node (lf 12148162724) (lf 1062977070778040516) (lf 126454441230366) (lf 12148162724)))) (node (node (node (lf 1597573) (lf 68723839311901) (lf 136904835916005) (lf 15033720928)) (node (lf 12282159251) (lf 1728707) (lf 2056419) (lf 15033172035)) (node (lf 303139) (lf 8781650092566125265038) (lf 141304224686305) (lf 303139)) (node (lf 15906218149) (lf 53332690034719) (lf 3506557) (lf 15906218149))) (node (node (lf 2617319431) (lf 9298023808194401632412) (lf 893035) (lf 100066832859176)) (node (lf 1228936) (lf 15503777927) (lf 712759) (lf 138552827412566)) (node (lf 125906229436549) (lf 16174948497) (lf 3522845) (lf 125906229436549)) (node (lf 62126769446957) (lf 140202699579551) (lf 131951059927056) (lf 62126769446957))) (node (node (lf 11342520455) (lf 105015911309471) (lf 132507057627309) (lf 123157382692916)) (node (lf 990895282853224588) (lf 127557309087880) (lf 1711436585126035516) (lf 131956831289446)) (node (lf 6715398561535624495238) (lf 122060220809366) (lf 3440961) (lf 6715398561535624495238)) (node (lf 8855234388183685070992) (lf 1153045214564843680) (lf 131951865233436) (lf 8855234388183685070992))) (node (node (lf 783713206245908614) (lf 106115691421873) (lf 140203773452463) (lf 131953610063926)) (node (lf 53330676293649) (lf 14832771277) (lf 1153061709118423230) (lf 53330676293649)) (node (lf 10994736881380318609442) (lf 139103322218715) (lf 3391845) (lf 10994736881380318609442)) (node (lf 105015642742935) (lf 1892455) (lf 138549069316126) (lf 105015642742935)))) (node (node (node (lf 1335443) (lf 139101174472891) (lf 132506789404841) (lf 15436374118)) (node (lf 14429708439) (lf 1679557) (lf 1859763) (lf 16107724912)) (node (lf 1466531) (lf 62128917192721) (lf 141303956119745) (lf 1466531)) (node (lf 11879702695) (lf 69825498701855) (lf 3506559) (lf 11879702695))) (node (node (lf 10134610055) (lf 35738356211743) (lf 2056427) (lf 123156577386536)) (node (lf 32437673631771) (lf 127008023044231) (lf 2097401) (lf 15772418144)) (node (lf 8412526040113556504708) (lf 1794259) (lf 3522857) (lf 8412526040113556504708)) (node (lf 62126769446929) (lf 9371954918371161129118) (lf 86871887822876) (lf 62126769446929))) (node (node (lf 1122437) (lf 140200551833759) (lf 9298240007368015970476) (lf 131953475846196)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 139104127525053) (lf 16108052592)) (node (lf 10920940892388331929636) (lf 1558297154291458074) (lf 3227973) (lf 10920940892388331929636)) (node (lf 12550856883) (lf 1876069) (lf 10940039198) (lf 12550856883))) (node (node (lf 7674566190327676371080) (lf 106115557105825) (lf 9372026984762365821102) (lf 13087801408)) (node (lf 15100813471) (lf 15906611405) (lf 141304359002353) (lf 15100813471)) (node (lf 1925293) (lf 15101305037) (lf 3375473) (lf 1925293)) (node (lf 104465886920854) (lf 1044962122311188646) (lf 12080021539) (lf 104465886920854)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 136905372803301) (lf 16107462768)) (node (lf 100615985488019) (lf 1613957) (lf 991335) (lf 17046683715)) (node (lf 99517413531813) (lf 14027448465) (lf 3162371) (lf 99517413531813)) (node (lf 12819226791) (lf 140202833862871) (lf 92368640737296) (lf 12819226791))) (node (node (lf 13356032135) (lf 69823216672799) (lf 62129722662957) (lf 131952670539816)) (node (lf 981871590655615122) (lf 15638077639) (lf 16980599003) (lf 139653010145376)) (node (lf 96218610196615) (lf 14698569875) (lf 3326251) (lf 96218610196615)) (node (lf 106114751766697) (lf 123710025212065) (lf 98966515908636) (lf 106114751766697))) (node (node (lf 1384585) (lf 9371806279240076607646) (lf 62129856897071) (lf 105565330604086)) (node (lf 35736342749213) (lf 1794255) (lf 1139548160517701820) (lf 16913358972)) (node (lf 92919941079177) (lf 14832853147) (lf 3342673) (lf 92919941079177)) (node (lf 1387141674136010772) (lf 1603338648727093284) (lf 105563719991326) (lf 1387141674136010772))) (node (node (lf 12013723795) (lf 1153027620231151792) (lf 13577312605488510992432) (lf 126456722931776)) (node (lf 15100813469) (lf 14027448519) (lf 141304358969569) (lf 15100813469)) (node (lf 1053944579064430754) (lf 123709890863261) (lf 3252619) (lf 1053944579064430754)) (node (lf 12685107355) (lf 62129454243941) (lf 12885426211) (lf 12685107355))))) (node (node (node (node (lf 1106053) (lf 35738221977629) (lf 66528037642341) (lf 14362001443)) (node (lf 47830836371463) (lf 565315) (lf 9445818464107209818288) (lf 139650862661696)) (node (lf 123708011454609) (lf 13893165199) (lf 141304224751857) (lf 123708011454609)) (node (lf 15906250925) (lf 139103053652125) (lf 3416479) (lf 15906250925))) (node (node (lf 13221798021) (lf 103915996946589) (lf 16175145129) (lf 17046683683)) (node (lf 10805764233) (lf 13893165191) (lf 1040439) (lf 15772336214)) (node (lf 125905424130181) (lf 132506252353741) (lf 3547567) (lf 125905424130181)) (node (lf 1450033) (lf 122610245099679) (lf 123154966773776) (lf 1450033))) (node (node (lf 9731907719) (lf 140200686117047) (lf 132507057823949) (lf 105565196386356)) (node (lf 85837127663781805736280076) (lf 114362498449544) (lf 208915598770236) (lf 138553766936676)) (node (lf 100617059360903) (lf 1802436) (lf 3350935) (lf 100617059360903)) (node (lf 132503030800529) (lf 1013431976714698912) (lf 123155772080156) (lf 132503030800529))) (node (node (lf 43432789794823) (lf 11806208975238779502624) (lf 140203907735727) (lf 125356540198966)) (node (lf 35736342732817) (lf 7315529805) (lf 140203773386943) (lf 138555109113976)) (node (lf 1044928033423917192) (lf 1810525) (lf 3490145) (lf 1044928033423917192)) (node (lf 12617949348) (lf 1062977070778040484) (lf 15771877406) (lf 12617949348)))) (node (node (node (lf 1204359) (lf 68723570810909) (lf 15638257893) (lf 15301640227)) (node (lf 14429642899) (lf 1859779) (lf 2056403) (lf 15033983072)) (node (lf 319523) (lf 1712209) (lf 141304224555201) (lf 319523)) (node (lf 15906349229) (lf 69825498701911) (lf 3539325) (lf 15906349229))) (node (node (lf 10134560903) (lf 9298010295745849426076) (lf 1941739) (lf 105564391079976)) (node (lf 10738647176) (lf 127008023109831) (lf 2039929) (lf 139652339056726)) (node (lf 6641602578041397330052) (lf 132506252353681) (lf 3408159) (lf 6641602578041397330052)) (node (lf 35737416572945) (lf 140202699514015) (lf 136349106503696) (lf 35737416572945))) (node (node (lf 9731907717) (lf 140200551866551) (lf 139104127590605) (lf 125356405981236)) (node (lf 1302559) (lf 127557309071496) (lf 141304224768189) (lf 136354877866086)) (node (lf 8486285992611741450374) (lf 118211594469526) (lf 3506497) (lf 8486285992611741450374)) (node (lf 12282405043) (lf 1153045214430625952) (lf 136349911810076) (lf 12282405043))) (node (node (lf 927828394321764486) (lf 106115691421857) (lf 140203773255855) (lf 136351656640566)) (node (lf 10805829789) (lf 15906513101) (lf 1153061708313116862) (lf 10805829789)) (node (lf 1433773) (lf 16980353243) (lf 3424613) (lf 1433773)) (node (lf 104465887019174) (lf 128108608413863) (lf 139648580960286) (lf 104465887019174)))) (node (node (node (lf 1597587) (lf 103916399665309) (lf 16712016103) (lf 1925155)) (node (lf 12282159239) (lf 15369609413) (lf 1728691) (lf 16643981379)) (node (lf 1859747) (lf 12396716465226540220432) (lf 141303419248833) (lf 1859747)) (node (lf 12819243183) (lf 123710025195735) (lf 3539327) (lf 12819243183))) (node (node (lf 13355835527) (lf 69823350956087) (lf 1941613) (lf 125355600674856)) (node (lf 50029859676187) (lf 8486466157489704943750) (lf 2040040) (lf 131956428636256)) (node (lf 1368103) (lf 1728659) (lf 3162411) (lf 1368103)) (node (lf 106114751783081) (lf 9371954918370892693662) (lf 10469269532) (lf 106114751783081))) (node (node (lf 11342520453) (lf 140200551768223) (lf 9298226494919463764140) (lf 136351522422836)) (node (lf 8191210140077751713934) (lf 1695949) (lf 1153060609606910172) (lf 16643981419)) (node (lf 10920940892388331929608) (lf 14967087323) (lf 3293515) (lf 10920940892388331929608)) (node (lf 12282388627) (lf 1603340847951945796) (lf 92369580261406) (lf 12282388627))) (node (node (lf 7674638247921714299016) (lf 141300197728433) (lf 9372022478413690945710) (lf 117660629778496)) (node (lf 123708011454623) (lf 14832738445) (lf 141304359002337) (lf 123708011454623)) (node (lf 1433763) (lf 16980386013) (lf 3408241) (lf 1433763)) (node (lf 855784546461073558) (lf 1071984270166769830) (lf 12080930868) (lf 855784546461073558)))) (node (node (node (lf 11074084997) (lf 106115557138589) (lf 16175145189) (lf 16643981347)) (node (lf 118209782145171) (lf 15369543813) (lf 991319) (lf 17047249022)) (node (lf 95119098552453) (lf 132506252353743) (lf 3187075) (lf 95119098552453)) (node (lf 16040452263) (lf 123710025162911) (lf 98965710602256) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 106115691405495) (lf 68727060930637) (lf 136350717116456)) (node (lf 981886983952629915) (lf 15637995657) (lf 17114816731) (lf 126459138850916)) (node (lf 127005338443943) (lf 14765670596) (lf 3391797) (lf 127005338443943)) (node (lf 97318390276241) (lf 123710025113761) (lf 100066027552796) (lf 97318390276241))) (node (node (lf 9887797121270329483268) (lf 1581121) (lf 140203907735783) (lf 12214362166)) (node (lf 53328528793629) (lf 1925327) (lf 1153060608667254972) (lf 17047576702)) (node (lf 128104447402149) (lf 14967070931) (lf 3359067) (lf 128104447402149)) (node (lf 103915996995749) (lf 13134568226422339960868) (lf 13087522846) (lf 103915996995749))) (node (node (lf 945853788618670227) (lf 1153027620231151776) (lf 13577312605488242360368) (lf 15772155968)) (node (lf 123708011454621) (lf 14966989007) (lf 141304358969537) (lf 123708011454621)) (node (lf 4094042157) (lf 139103322218653) (lf 3449251) (lf 4094042157)) (node (lf 16845873339) (lf 66527500755045) (lf 12886237248) (lf 16845873339))))) (node (node (node (node (lf 1204357) (lf 68723839311925) (lf 62129454227497) (lf 14362632278)) (node (lf 47832447049751) (lf 1614019) (lf 9445818464106941382832) (lf 14362001475)) (node (lf 8265006124671624773776) (lf 16040845519) (lf 141304224751841) (lf 8265006124671624773776)) (node (lf 12684992677) (lf 9298167940976811278492) (lf 3441021) (lf 12684992677))) (node (node (lf 882795696314450053) (lf 139100905971885) (lf 16712016041) (lf 17046986878)) (node (lf 10738647176) (lf 15503909063) (lf 843863) (lf 131955757547606)) (node (lf 125906229502117) (lf 123709085556881) (lf 3178761) (lf 125906229502117)) (node (lf 62125695688745) (lf 140202699579599) (lf 126453501706256) (lf 62125695688745))) (node (node (lf 11342520455) (lf 106115691307167) (lf 139104396091597) (lf 13087703092)) (node (lf 121508719763613) (lf 1044949476048404616) (lf 208915598639164) (lf 139653278580836)) (node (lf 127005875364007) (lf 1761367) (lf 3375425) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 1153045214564941984) (lf 125354795368476) (lf 7084346957107568115856))) (node (node (lf 87420906365063) (lf 1441187619047604256) (lf 132507191861423) (lf 126456051843126)) (node (lf 53328528777233) (lf 5436448781) (lf 1153061709118554334) (lf 139654620758136)) (node (lf 1044931881915957384) (lf 68725987057693) (lf 3514795) (lf 1044931881915957384)) (node (lf 1499191) (lf 1044961022799544484) (lf 131951999451166) (lf 1499191)))) (node (node (node (lf 1335431) (lf 106115557187765) (lf 136905372803303) (lf 15302156388)) (node (lf 10671546503) (lf 1613893) (lf 2056371) (lf 15302418532)) (node (lf 1351843) (lf 62128917192783) (lf 141303956250849) (lf 1351843)) (node (lf 15906218125) (lf 53332690001951) (lf 3359103) (lf 15906218125))) (node (node (lf 11208302727) (lf 1564735) (lf 1958123) (lf 13087604776)) (node (lf 1310856) (lf 118211393151111) (lf 17181909224) (lf 125359358771296)) (node (lf 8412490009117514285188) (lf 8855446076609906966672) (lf 3408169) (lf 8412490009117514285188)) (node (lf 62126769446953) (lf 8265145767599913156766) (lf 138548129792016) (lf 62126769446953))) (node (node (lf 9731907717) (lf 140200551866527) (lf 139104127590573) (lf 126455917625396)) (node (lf 86441664234464075638292494) (lf 745549) (lf 141304224653533) (lf 138553901154406)) (node (lf 8486322024707295297670) (lf 122060220711062) (lf 3522881) (lf 8486322024707295297670)) (node (lf 12550840499) (lf 15504023779) (lf 138548935098396) (lf 12550840499))) (node (node (lf 927837191354310790) (lf 106115691323553) (lf 9372026984762366017710) (lf 138550679928886)) (node (lf 10805829777) (lf 14832738501) (lf 1148555359906676926) (lf 10805829777)) (node (lf 1417379) (lf 14832853149) (lf 3457381) (lf 1417379)) (node (lf 104465887019158) (lf 1071984270166999238) (lf 11274616867) (lf 104465887019158)))) (node (node (node (lf 873787397950718084) (lf 139100906021045) (lf 136904835915945) (lf 1925283)) (node (lf 14429642887) (lf 13758931077) (lf 137454121795762) (lf 16644595832)) (node (lf 1351717) (lf 15101206735) (lf 9482770506746634698944) (lf 1351717)) (node (lf 11879702671) (lf 140202833862875) (lf 85771570872336) (lf 11879702671))) (node (node (lf 11208417415) (lf 35738356146207) (lf 68727060930661) (lf 126455112319016)) (node (lf 87421711769747) (lf 15637995717) (lf 17181909224) (lf 136354475212896)) (node (lf 56628540153895) (lf 14698602707) (lf 3244331) (lf 56628540153895)) (node (lf 132503030849705) (lf 1843297) (lf 10940022812) (lf 132503030849705))) (node (node (lf 11342585993) (lf 7084410014100092207262) (lf 1957999) (lf 138550545711156)) (node (lf 1318945) (lf 1679555) (lf 1153060609606910140) (lf 16644923512)) (node (lf 10920940892388331913224) (lf 14832853203) (lf 3342667) (lf 10920940892388331913224)) (node (lf 1482805) (lf 1603340847951945764) (lf 98966650126366) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 141300197728417) (lf 1974385) (lf 123158187999296)) (node (lf 10805813393) (lf 15906480269) (lf 141304359002305) (lf 10805813393)) (node (lf 1532079) (lf 15101304989) (lf 3457393) (lf 1532079)) (node (lf 12819341499) (lf 1071983720075411622) (lf 12214255651) (lf 12819341499)))) (node (node (node (lf 13221568645) (lf 139101174472885) (lf 16712016101) (lf 16644333688)) (node (lf 118209782210711) (lf 13758931077) (lf 991287) (lf 123159664394326)) (node (lf 125905692598437) (lf 123709085573265) (lf 3227907) (lf 125905692598437)) (node (lf 16040583343) (lf 140202833862863) (lf 100065222246416) (lf 16040583343))) (node (node (lf 1122313) (lf 106115691405471) (lf 68727060930605) (lf 138549740404776)) (node (lf 981886983818403986) (lf 15638077637) (lf 17114816699) (lf 15772450916)) (node (lf 100616656707719) (lf 1802450) (lf 3424565) (lf 100616656707719)) (node (lf 132503030833321) (lf 141302345490593) (lf 105563585773596) (lf 132503030833321))) (node (node (lf 86321394720901) (lf 11806208975238779502624) (lf 132507192058063) (lf 13087719478)) (node (lf 35736342749201) (lf 1794243) (lf 2089087) (lf 136355548954736)) (node (lf 97318121808009) (lf 16846151899) (lf 3318163) (lf 97318121808009)) (node (lf 103366241173668) (lf 130307766132933) (lf 117658348077086) (lf 103366241173668))) (node (node (lf 29139004465171) (lf 1153027620231053472) (lf 13577312604388730732592) (lf 131954281152576)) (node (lf 12953329809) (lf 16040730831) (lf 141304358904033) (lf 12953329809)) (node (lf 7315267629) (lf 16980353229) (lf 3187075) (lf 7315267629)) (node (lf 1548349) (lf 57731273498665) (lf 1597475) (lf 1548349))))) (node (node (node (node (lf 1335429) (lf 68723839311917) (lf 66527500738601) (lf 15033172003)) (node (lf 10671546515) (lf 1630403) (lf 9445818463007429755056) (lf 14362894422)) (node (lf 1335331) (lf 16040714383) (lf 141304224751809) (lf 1335331)) (node (lf 11611185293) (lf 1826911) (lf 3473789) (lf 11611185293))) (node (node (lf 1105927) (lf 139100905906333) (lf 9150666052579048063144) (lf 98967321215016)) (node (lf 1310870) (lf 14430036103) (lf 843831) (lf 136353804124246)) (node (lf 125905692565637) (lf 16175079633) (lf 3326221) (lf 125905692565637)) (node (lf 35737416605737) (lf 122609976598687) (lf 15771762704) (lf 35737416605737))) (node (node (lf 1122439) (lf 140200686117039) (lf 139104396091565) (lf 117659824472116)) (node (lf 990879889489084556) (lf 127556637982856) (lf 1711436585126035516) (lf 15772467302)) (node (lf 127005875298439) (lf 122060220809414) (lf 3408193) (lf 127005875298439)) (node (lf 8855301943827497320616) (lf 9445746397716005126304) (lf 126454307012636) (lf 8855301943827497320616))) (node (node (lf 113810124972175) (lf 1441187618913386528) (lf 140203773452495) (lf 15772074038)) (node (lf 53330676293661) (lf 14027432133) (lf 1153061709118554302) (lf 139654889193596)) (node (lf 1044931881915941000) (lf 15101305051) (lf 3539297) (lf 1044931881915941000)) (node (lf 1396149973036613654) (lf 1062975421309026468) (lf 136350046027806) (lf 1396149973036613654)))) (node (node (node (lf 1597575) (lf 106115557187741) (lf 16175145191) (lf 15435874339)) (node (lf 12282224791) (lf 1459208065340948484) (lf 1859795) (lf 15435874371)) (node (lf 1368227) (lf 62128917192781) (lf 141303956250817) (lf 1368227)) (node (lf 4228259887) (lf 53332689936415) (lf 3383707) (lf 4228259887))) (node (node (lf 13355786375) (lf 35738356244511) (lf 1925347) (lf 117659019165736)) (node (lf 1269787) (lf 127007486173319) (lf 17181909224) (lf 126458870415456)) (node (lf 8412526037914533249156) (lf 1761491) (lf 3424553) (lf 8412526037914533249156)) (node (lf 62125695639569) (lf 9371954918371161194654) (lf 139647641436176) (lf 62125695639569))) (node (node (lf 11342520453) (lf 140200551833775) (lf 8855504637150434525356) (lf 15772057652)) (node (lf 105014166282391) (lf 745551) (lf 141304224522429) (lf 139653412798566)) (node (lf 1384489) (lf 8120967255) (lf 3547567) (lf 1384489)) (node (lf 12148170899) (lf 8634112179769926238370) (lf 139648446742556) (lf 12148170899))) (node (node (lf 1187857) (lf 141300197744801) (lf 8855513644349823500462) (lf 139650191573046)) (node (lf 12953329823) (lf 15906480325) (lf 141304359002361) (lf 12953329823)) (node (lf 1532077) (lf 139103053766813) (lf 3539301) (lf 1532077)) (node (lf 100617260679318) (lf 1071984270166999206) (lf 11275624488) (lf 100617260679318)))) (node (node (node (lf 1089541) (lf 139100906021021) (lf 15638257833) (lf 16107044899)) (node (lf 14429905047) (lf 1876165) (lf 1040505) (lf 16913031292)) (node (lf 55528894308389) (lf 16174948559) (lf 9482761497348356702400) (lf 55528894308389)) (node (lf 16040468655) (lf 123710025162959) (lf 86871082516496) (lf 16040468655))) (node (node (lf 13355901063) (lf 69823350956063) (lf 62129722662989) (lf 15771959336)) (node (lf 120407060603027) (lf 13356277897) (lf 17114833147) (lf 138553498501216)) (node (lf 100617059377319) (lf 14430134419) (lf 3309867) (lf 100617059377319)) (node (lf 132504104607919) (lf 12986944728738600452128) (lf 92369446043676) (lf 132504104607919))) (node (node (lf 1187977) (lf 9371810785588751483038) (lf 69826572574823) (lf 139650057355316)) (node (lf 18144022470673) (lf 1794253) (lf 1153060609606779068) (lf 16912449643)) (node (lf 97318121824421) (lf 16846135515) (lf 3178833) (lf 97318121824421)) (node (lf 169328817643556) (lf 13134568226422339960868) (lf 100066161770526) (lf 169328817643556))) (node (node (lf 10403111059) (lf 141300197630113) (lf 13577312605488510992464) (lf 125357211287616)) (node (lf 12953329821) (lf 8707854109071898083468) (lf 141304358969585) (lf 12953329821)) (node (lf 1532067) (lf 139103322218701) (lf 3482023) (lf 1532067)) (node (lf 12685107379) (lf 1908841) (lf 12215148598) (lf 12685107379)))) (node (node (node (lf 11074117765) (lf 106115557073053) (lf 15638241449) (lf 16912449571)) (node (lf 118209782145159) (lf 14430101703) (lf 1040487) (lf 125358687682646)) (node (lf 99517145063557) (lf 15101206733) (lf 3252619) (lf 99517145063557)) (node (lf 16040452239) (lf 140202833862815) (lf 105562780467216) (lf 16040452239))) (node (node (lf 1188959098322862084) (lf 140200686117051) (lf 68726792429613) (lf 139649252048936)) (node (lf 981886983952621714) (lf 15637979273) (lf 2072701) (lf 131956697071716)) (node (lf 127005875314855) (lf 1720516) (lf 3522869) (lf 127005875314855)) (node (lf 132504104607917) (lf 141302345474209) (lf 13087506460) (lf 132504104607917))) (node (node (lf 95117487743109) (lf 1441187619047702576) (lf 132507192058031) (lf 117659958689846)) (node (lf 53328528793617) (lf 1925339) (lf 1720444884026638398) (lf 138554572243056)) (node (lf 128104447385737) (lf 14698569883) (lf 3408225) (lf 128104447385737)) (node (lf 12617949362) (lf 128108474179749) (lf 123155906297886) (lf 12617949362))) (node (node (lf 29139004465157) (lf 1153027620096835744) (lf 9445818464107210014928) (lf 136352327729216)) (node (lf 15100813457) (lf 14966972615) (lf 141304358904001) (lf 15100813457)) (node (lf 11879686309) (lf 14832738461) (lf 3375485) (lf 11879686309)) (node (lf 68723839311931) (lf 66528037642343) (lf 1335363) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ba606c823104c1 0x1bae32f834f0cc1 0x80c26c83810b95 0x72c0f646ed83fa) (w 0x8fc12381788ddf 0x1bc628083ca847f 0x15cc2b4c5830ad1 0x1bd610d81de8de7)) (q (w 0x150237bc3a5068d 0x160c2c045418b1e 0xfba37dc55f0df3 0x122c27246fd8922) (w 0x3240fc80be8dff 0x122c19e40bf818e 0x12dc26940c789a6 0x1c06048834883f3))) (q (q (w 0x1c0e043808d0029 0x1c161cb829f0699 0x122c383c299067d 0x1c2e37c85728e13) (w 0x19d2386c4770982 0x1a02387c5070a0a 0x1c3e38786b70a22 0x8f611e824502f1)) (q (w 0x91625b84f509ad 0x1b82388c5830a8d 0x13bc34047138842 0x141c341471589f6) (w 0xf0238bc7150dce 0x12dc26b4719864e 0x1c7620984b28e37 0x14f238fc5010789)))) (q (q (q (w 0x13d433f453d8af6 0x1c8638b86e30dca 0x12d2391c25103e1 0x9440f64725884a) (w 0x1ca620f83e08e4f 0x14ea2b1c5650ac5 0x158c1db45658e22 0xa941a545918b22)) (q (w 0x1cb61cd83488e57 0x1352397c2910675 0x163c2a24731896e 0x1c6e279871a8e67) (w 0x12d239ac5410a89 0x4640bc47378842 0x1cee0dc81788e73 0xf2a39ec2910685))) (q (q (w 0x163c2b8473f864e 0x1d0621284b28ae3 0xb4429b855d0aa5 0x73c0ef453782d2) (w 0x15760e082788aa7 0x14e23a1c2a70029 0xcf2290c1690a42 0x12843724539865e)) (q (w 0x1c061d487008e8b 0xcf23a3c0eb0149 0xb9c16447498702 0x5fc0bc42e7858e) (w 0x1d362c1853a8e97 0x1a5630e86950029 0xd0a3a7c2a70695 0x5e23a8c29106fe))))) (q (q (q (q (w 0x1ccc2c647538496 0x1d562b282668e67 0x19ca3a1c2870e85 0x58a3abc69d0202) (w 0x2923acc10d021e 0x124c0f7475b81f2 0x1d7e1b9871a8ebb 0x1d86078839f0791)) (q (w 0x5922b8c5710b19 0x11ca2c6c4170282 0x2dc1b047638602 0x4640b340b78672) (w 0x6cc0b243618372 0x7340508179006a 0xd861b0875900f2 0x523b2c0f70159))) (q (q (w 0x22c2e8c5d10bb6 0x17722edc091012a 0x176c30286870e06 0x4440f785f68bb7) (w 0x22400a4703821e 0x7040b247678126 0x1d9c33747698846 0x14f42c247678d36)) (q (w 0x1dae2bd85848a7b 0x76429ec53d0989 0xd5e1ab84948edb 0xeda3b7c0570149) (w 0xcbc1a4477181ca 0x160638885808ee7 0x54429d85830a59 0x45c0d6840503ae)))) (q (q (q (w 0x14bc2bd85488a77 0x1c4614b83e48b07 0x1dd626285230b15 0x99229ec53d03ad) (w 0x13923bbc0e1046e 0x6242284779896e 0x5e23bdc3e107ca 0x15ec297477d844a)) (q (w 0x85610a877c8a5f 0x78239cc73903c1 0x112c1f0477d8396 0x85c11381788eff) (w 0x9240c28178842f 0x72c37781e103be 0x9260e88494844f 0x1e06202811702a1))) (q (q (w 0x9823c1c23b04f5 0x112417047858aca 0xa1c242848105f2 0x12140c1847e8f0f) (w 0x5e23c4c47f08a6 0x1604261478b897a 0x99a3c6c20504ce 0x10d43c6478f8346)) (q (w 0x1474000478d835a 0x64413c451d8a3e 0xbac229451f8332 0x772242c481090a) (w 0x148c29847918396 0x148e291853e8a63 0x5e229ac53502d1 0x84c0bc453f841a)))))) (q (q (q (q (q (w 0x160426442138446 0x12340fd87388447 0x15dc2ba41fb8862 0x13dc36f45618ac2) (w 0x140c370457589de 0x1e0239cc5750dce 0x15a42964781835a 0x1e560c281de8f27)) (q (w 0x628d85190001 0x139a28cc4310f15 0x1dd42a6451b896e 0xccc0e984948eeb) (w 0x2d605a807a8f17 0x1c23cbc33303a6 0x35405340718096 0x1e163c281d68f33))) (q (q (w 0x1c23cdc4350981 0x164056407180ba 0x1e7e0d582668f3b 0x14ea3d0c20b0b79) (w 0x86429f47a3840a 0x1e960c282288a7f 0x1cd6132873503cd 0xcfa3d3c53102a1)) (q (w 0x2cc29b47a9865e 0x15c423d40b18162 0x15c628884b08167 0x1eae0b5816f04ad) (w 0x77a3b5c76b0ad5 0xe4c1a347ad8396 0xcdc1a547af866a 0xcbc1a547b18136)))) (q (q (q (w 0x90c1cc84e88f67 0x83c10f81788f6b 0x87e20e84b2841f 0x1ede01b803903dd) (w 0x11c23dcc11503c5 0x6640a547bb8602 0xd2c0f781ed0f6e 0x6c0f047b7812e)) (q (w 0x90410747bd815a 0x1e0a3dfc27d04fe 0x6fc0db8179041e 0xc7c1e547838f7e) (w 0x15aa3e0c3770f7f 0x1084368456b8af6 0x9fc0df823c8af7 0xc6c1e447c384f6))) (q (q (w 0x1f1e1cd83c88f8b 0x1edc3e4c0970e05 0x1f2e02880ac8f6f 0x15b23e6c4350985) (w 0x7419f456d8aee 0x1f3e1b183428aef 0x12d23e8c4090965 0x1f5628687d3881a)) (q (w 0x7840ef81f50f49 0x1f5e0fe81de8f4b 0x8ec12081bf02f1 0x7aa3ecc27b04fe) (w 0x90c0f547db828a 0x1ed628087b48fbb 0x7823a5c1930e95 0x6dc29f47df8922))))) (q (q (q (q (w 0x1f8e0a381ee8fc3 0x9fc13e82410a7d 0x11de2b984768fcb 0x1f9e37081af0b5d) (w 0x52a3f4c1f504ad 0x139c0f5846308b6 0x1d4e12787528fd7 0x7823f6c1750451)) (q (w 0x66c0f547ef8252 0x12dc12784e70fe3 0x1bbc0cc81ee8fe7 0x1bbc3f487f58396) (w 0x1e563ca81e08fd3 0x1fde00280030141 0x16a23dcc1fd0f71 0x2b23fcc1ad0356))) (q (q (w 0x153c2a647fb877e 0x1ff63a986ee8a9b 0x77c3fa82270fd1 0x90c37742278396) (w 0x19e03383088fd3 0x1fce0e587f30429 0x4b23ffc51909cd 0x20060f0833f052e)) (q (w 0x200e2d681af0dbd 0x8f6079823d04f9 0x1f22402c03503d5 0x4440f047c983ca) (w 0x8440bc4807821a 0x5d411542118442 0x65c28d480982d6 0x88c13141978422)))) (q (q (q (w 0x6bc33e4263886a 0x23c053480b8b3e 0x203e24d8744901b 0x16ee33682090b75) (w 0x13ac27484630a31 0x204e11684e89023 0x72c40ac08f0e4d 0x1f943f087d8902f)) (q (w 0x8640df827e8fc3 0x72c0e780a08fcb 0x7c0c3812c9033 0x10b4239401f821a) (w 0xace14382b2830f 0x11b2237c42d08dd 0xa2c1e7446d885a 0x5260878148879f))) (q (q (w 0x52a0a6c10f0299 0x10b4238414b821e 0x113e215844e88e3 0x114a228c42b08a1) (w 0x43409644538856 0x4ae086812a825b 0x4c2097c10d025d 0x10b43b14131821a)) (q (w 0x1d2e086874a88e7 0xa3a3b1c42d0f75 0x1242c642838506 0xa3e31287668093) (w 0x1e1a038c0f500e1 0x9cc0cb417182e2 0x9ce0f287b6832f 0xb420b4c53302d1))))))) (q (q (q (q (q (q (w 0x156c1a842d18aaa 0x153c29443518b1e 0x5a62be81688a53 0x149a299c5790aa1) (w 0xa2400a45278a86 0xa1614280148513 0x522a1c5fd0029 0xa1c00a42818502)) (q (w 0xa2e1458014850f 0x5216ac2d50029 0x18b400a42dd85ba 0x154634680148a9f) (w 0x522aac6710029 0x1a6c00a455b8d2e 0x15f634880148af3 0x522c6c6870029))) (q (q (w 0x1a2c00a458f8cba 0x18b632280148bfb 0xb8200ac5bf0029 0x180417040138026) (w 0x2600482e08b7f 0x16fa007c00f05c1 0x44c1e742e18c2a 0x150e0838542879f)) (q (w 0xa2a140c5ff0501 0x17bc2a7428b8226 0x154630685508a9f 0x156a2aac5fb0aa9) (w 0x18942bc455b8c42 0x15f630c857c8af3 0x163a2c6c6050b19 0x18242fe458f8bee)))) (q (q (q (w 0x17de2f9862c8b7f 0x65a00ac5b50029 0x72c1b0419784d2 0x3c004828886c3) (w 0xccc37f84610b6b 0x17f608b83da8bf7 0x16d2300c11703ad 0x10ac22285fb073a)) (q (w 0xcf406383330662 0xa64144442b86e6 0xdcc19e83430666 0x80c10285cc8b6b) (w 0x1e5400d812c8bf7 0x1d34300461583c2 0x3c00986948c5b 0xb2a322c6d50012))) (q (q (w 0xa6e20d83270536 0x197604980890509 0x19c604980890d29 0x130c2c5852303ad) (w 0xfc2343c117086a 0x62c26b468b827e 0x122c348c44f0d1b 0x31c19e834305de)) (q (w 0x8a40ef469786e6 0x123425e87950d37 0x4840e781e08ecf 0x1ede3a981ec8f0f) (w 0x1eee32884570c99 0x206e11b82310cdd 0x24c32e8287058d 0x47c0f0481d8112))))) (q (q (q (q (w 0x1b22410c1cb103f 0x16e21fdc3fb0806 0x134a411c2050412 0xccc14246918d22) (w 0x209e1a1833d104b 0x12dc19d82ef0d21 0x17da414c37303f2 0x9f2415c0930112)) (q (w 0x8440cb882d848e 0x1d563aa81d6832f 0x1f320cbc19704f5 0x20c62a3882f8df2) (w 0xf52419c1ad04ce 0x12dc27448358ad2 0x4540998150906f 0xc3418782d09073))) (q (q (w 0x20ee0d6826685a3 0x20f6085810902a1 0x1bda41fc2a30585 0xdf43974841853e) (w 0x17402680748e5f 0x1d627a883680bb 0x42608483d50c15 0xd1a421c4f50e61)) (q (w 0x13c43bc4845854a 0x21261288836908f 0x90c13c82191021 0x10a4260484b89fe) (w 0x5ee0bd84c8909b 0x1eb2427c1ff0989 0xea42f44851843a 0xb3418948538dce)))) (q (q (q (w 0xa941f642cd859e 0x215622d840f059f 0x98242bc0230509 0x5ea0ffc1ff045e) (w 0x116c28b417b82fa 0x215a0bec4e909da 0x149c2ac4857821a 0x16e172805b0626)) (q (w 0xb9619f82ed0709 0xa1a176c4470e61 0x5141f743138026 0x6fc408414588be) (w 0x117e27f82431096 0x4c004800f0b19 0x160c0a945278d46 0x1e54400415384ca))) (q (q (w 0xd2a2acc707039e 0xb0a04fc2a7013e 0xac32283210522 0x21041a3834b0742) (w 0x9822c1c2a7065e 0x1ccc26f48018a9a 0x8fc3ff473384ca 0x1ffe27f81bf036e)) (q (w 0xcfa408c37d0c89 0xcbc422484b8522 0x216615282c8908b 0x216e18b83210c89) (w 0x12c242ec40d0965 0xa841f9485f89ee 0x1cc2431c45d10c3 0x6dc0bc473189de)))))) (q (q (q (q (q (w 0x4340ee41bf837e 0x143c25848658222 0x8fc23484ea90cf 0xc4a434c2190a7e) (w 0x15f2189c29f054e 0x21ae3688013001e 0x11f42b0c561076d 0x21be197870690db)) (q (w 0x99a438c2950595 0x81c21e82238446 0xb24173832c90e7 0xcb621783ce85cf) (w 0xf3e164801d0581 0x10be11881350e69 0x21d619782b5067d 0x1e2243bc3370511))) (q (q (w 0xdf40fc478988c2 0x1fcc3d64879888a 0x84e10981de8fe7 0x1fca43dc5150961) (w 0x8dc39947f389de 0x141c258487d8722 0x21fe09b81ea8a0f 0xfb2440c3a1068d)) (q (w 0x4b2441c45b081e 0xc541e44885852e 0x1c3622b870c910f 0x2b2444c5050961) (w 0x13e4258488b80ae 0x223e17f82b2911b 0x153a448c2a50f61 0xd0a449c087011a)))) (q (q (q (w 0xdcc1a14895877e 0x65e1218196912f 0xcfa44cc3dd0d21 0x1ef400e889b8926) (w 0x227e04b80a6913b 0x1cb23ffc45b0ffd 0x13ec258472d8122 0x16462c884de9143)) (q (w 0x2a237dc6fb076d 0xd22451c1ef005a 0x13d40cb48a5812e 0x229e27a851a832f) (w 0x12c2454c04b0159 0x1d741a548ab8a06 0xc4423e48ad812e 0x22c60238288915f))) (q (q (w 0x104076808d0155 0x8c1ef812c9167 0x22de04a80a8916b 0x2b245cc76b0991) (w 0x78a45dc0a70056 0x7401180ad04ea 0x221614c8884917b 0x22fe0f087950259)) (q (w 0x12be27b8419095d 0xd0a3f8c19d0fe1 0x201437748c1910a 0xd40a548c38396) (w 0x231e14b833a918b 0x52a460c8c103c1 0xc9c24348c98322 0x232e1fc83d4890f))))) (q (q (q (q (w 0x5ee103817b04cd 0xcea466c3270791 0x81434348cf8532 0x77c0e7885691a3) (w 0xd7c19e48d383c6 0x118c275435f86b2 0x235e14c834291ab 0x78a46cc2a107d9)) (q (w 0x116c27248db8242 0x237e197870091bb 0x1184470c39d09d5 0x239614b833e91c7) (w 0x226e0ef88d31135 0x29a473c0ef014d 0x3bc05c48e981ee 0x62409540b981ee))) (q (q (w 0x2b403b80b891d7 0x16405440778152 0x1de02c80768173 0x235a476c46707e9) (w 0x1e9c2b748ef8702 0x148e291856e8f4f 0x14e22b7c29f0695 0x3b43b748f186fa)) (q (w 0x23ce1c085388edf 0x1bda172c2e50679 0x6ac13242ab8556 0x23de27c84ac91eb) (w 0xd1a47cc41d0959 0xdc1a448fb865e 0xab41a648fd868e 0xcbc04a874e855b)))) (q (q (q (w 0x11c618284708e9f 0x12b247fc0350695 0xf76063889707ba 0xd0c24984cf03bd) (w 0xd3c3494897867e 0x240e14b87a89203 0x1da482c49d0d25 0x11c052407786be)) (q (w 0x2b2483c08d06bf 0xa5c1a149098202 0x73c19b807a9217 0xccc19e490d8116) (w 0x2446197872a921f 0x2392156c0950559 0xcc419e49138666 0x245e02882c2922b))) (q (q (w 0x246620b82a507e5 0x245248dc33511f9 0x129c347491586ce 0xcdc395491d8826) (w 0x196c48e84b2866f 0x247e21084b2923b 0xb02490c0590c29 0x39c1304923852e)) (q (w 0x196c48e8904924b 0x241619788408cb7 0x2a248ec3350691 0x25c3b9492780a2) (w 0xf9447583e09253 0xc9c16548eb891e 0x24b618a82ca9257 0x1cf21afc09306bd)))))))) (q (q (q (q (q (q (q (w 0x24c451473d86e2 0x24be24d86849147 0x134a498c6930f52 0x110625b844109e2) (w 0x1d8a499c4ef0961 0x1294347493589f6 0x128434c468f8826 0x240434784b28d33)) (q (w 0x1a3c3d486848d1f 0x240612181f08d1f 0x24de04780f1014d 0x1a3c344888d0d31) (w 0x1a1649887a90d0a 0xcea344c49303d9 0x13cc0fc468f86e6 0x7ba498c3730d33))) (q (q (w 0x740544939827e 0x24f615b80a89277 0x25c49d82810f62 0x22b2140c65b0d0a) (w 0x2a43d8c02d005e 0x24bc32d80970502 0x22b649e834a8503 0xa6415f865d0151)) (q (w 0x1a4c34285ff0966 0x2a2140c65b0502 0x4843be45ff9242 0x13602682c28cb7) (w 0x13f4169831b0f11 0xd2415888768637 0x6cc39d42b1869a 0xfce22d83f28367)))) (q (q (q (w 0x165a033c31900cd 0x3a342c0e901c2 0x146a39dc315063e 0x7d40bc47898ea6) (w 0x135e26b84d30316 0x1b46368800910d5 0x1d1a19ac3351101 0xc1c237486b811a)) (q (w 0x104c307419f833e 0x21de0448542860f 0x188c259849f060d 0xc1e30981070fe6) (w 0xf523f9c24110fd 0x1e543fe487f886a 0x72c3098107012e 0x104c252860e9103))) (q (q (w 0x220625988810c06 0x10d441e87930211 0x10242f6860b035a 0x183a3c9c3f7082a) (w 0x185c3c9883d893e 0x15c425885f90a1a 0x187c44086230966 0x20f43114793860e)) (q (w 0xd94260483d9102 0x15b437a85870b66 0x10d425881090a2a 0x103420486170c16) (w 0x181c41e84b307ee 0xc1c30f88810f26 0x1dac26043078396 0x103630584350212))))) (q (q (q (q (w 0x186a260c0970695 0x7aa2d9c307092e 0x7843ca815b0ea6 0x188c0e58613020e) (w 0x1d4c40247938b66 0x184c08387950ffa 0x22d419f47fd8396 0x150c19981e10f2a)) (q (w 0x16cc31181cb0ffa 0x126c30d45b38f26 0x16cc4378603060e 0x1e4e04988768b67) (w 0x4262b484330211 0x196c3fec1cb0bfd 0x196c40f87928cb7 0x364130465b8396))) (q (q (w 0x40407c869a900b 0xd3c30387cb0b6a 0x24c3c980970c06 0xc1c30d81cb020e) (w 0x41e3fa817502d6 0x52a2dac0970151 0x11c0f785431122 0x196c0e5809700a2)) (q (w 0x22083c5b5020e 0x228c2a18051125a 0xd9c1b8833f0666 0x7843ca88c1110a) (w 0x41c301834f0c0e 0xc1c30d81cb0c26 0x782083c65b0b66 0x116c28d43078926)))) (q (q (q (w 0x25404585428b67 0x12742fa454390de 0x16d6258861b020e 0x188a167c3cd059d) (w 0x1274251861b09de 0x16d608385f50b6a 0x1034303c3630a71 0x185c25987d107ee)) (q (w 0x180c2da861f09ee 0x183c25186230952 0x12c408385f5094e 0x16d6080879c881b) (w 0x12122acc3330ab1 0x186a309c4ff08b6 0x41c2fa840d093a 0x13c08d8166820f))) (q (q (w 0xbd40c6844e881b 0x17d617d83ca85eb 0x188c24d88a10c35 0x13dc3e9465b8942) (w 0x14b408487308d37 0x1e8c3c081fd0c3e 0x105430585ed0a76 0x17c408583f70812)) (q (w 0x185c32d85f9020e 0x188c24d861b0d36 0x12cc252860f0942 0x1312083c49b0c36) (w 0x22c19b41098c0e 0xcbc456833e8217 0x180c2a181070c06 0xcac1e44107820e)))))) (q (q (q (q (q (w 0x13c42d9433781fe 0x14ee25b87668a5b 0xc6a2a1c0110ab1 0x13f421542db85b6) (w 0x10ae27988288637 0x21ca2acc0e110f9 0xb641d941a98352 0x45c1ec43af875e)) (q (w 0x32617a80c88767 0xf6217ac4f30ef1 0x129436545238a46 0x12522f6c49b0b67) (w 0x4f40b145f1896e 0x8c3d445f9808a 0x22c2bc460383c6 0x96413c460b812a))) (q (q (w 0x4b40b5816f02fe 0x15e20bfc7b1008a 0x182c054817f0aa6 0x5fe0f180ef0c06) (w 0x1aac258834f0dc9 0x5fe08086b902fe 0x34406980eb0179 0x14fc11f88d4817b)) (q (w 0x124c38340d18432 0xe141a040d3903e 0x96616a82dd050a 0xb561c8838d0d55) (w 0xb542ee838b0bd5 0x125c24e866e85ab 0x154e24e865e8683 0x12a435346038936)))) (q (q (q (w 0x582307c6030cd6 0x22e41ed41398272 0x21a435983fb086a 0x1a7425086b901a2) (w 0xb9435a890d06a6 0xa3439280770d6e 0x4540fe821d04ea 0x77c19f86ad06c6)) (q (w 0xccc3c3882703c2 0x1824358800b039e 0x1de069879d01ee 0x24c068c4a90cc1) (w 0x11405480950d3a 0x1de06980770b7e 0x1c8230bc2750e49 0x15a41eb84a3086a))) (q (q (w 0x35412d83b70abe 0x8fc251817e87af 0x1b7418883d704f2 0x1a9c3b483f7071a) (w 0xd840d985ab0bce 0x3f40778095006a 0x2a436a86c10cd6 0xd8c02c87410f3a)) (q (w 0xcfc19e828d050a 0x73c0e681150232 0x21943d681e30926 0x232a1ebc8db03be) (w 0x1b2c21a861b9172 0xd9421184170dba 0x185c36086e30b96 0x8740fe815f015a))))) (q (q (q (q (w 0x1dc1eb81150436 0x2b230bc12101a6 0x5920aec27102ba 0xb9a30fc15d00b2) (w 0x121416c82e78566 0x22c0cd813b05ca 0x1b5434a81790666 0x3f413a8035096a)) (q (w 0x187c0ac80ad0152 0x434090861702ba 0x86c106821d0432 0x185e069807707ae) (w 0x1140d9813902f1 0x73c172825905be 0x78409cc1110926 0x874106821b0c2e))) (q (q (w 0x1dc06983d70432 0x83410d813887af 0x78c0f08219043a 0xa2412c413981a6) (w 0x4ec24282e684b3 0xb7c16c81790336 0x964199808b05ca 0x34c10e820d04ea)) (q (w 0x55c08c8121021a 0x2b407e876502b6 0x4e40ac80a9006a 0x234c3d488188277) (w 0x3bc01a813b03be 0x4e40ac80ad0152 0xc4421a870c8277 0x1a9435486a10b42)))) (q (q (q (w 0x8fc0bf834f0d3e 0x11da0abc0fd04f2 0x16841888435106a 0x1aa20acc34f0d4a) (w 0xd3c34f415b869e 0x68422a815b02b2 0x1241fb815704de 0xb7c0d9817906c2)) (q (w 0x46408a807705ca 0x1da419e8363039a 0x3f407b813b0242 0x25401888bb01de) (w 0xcfc14280450152 0x34c0ef81cf0926 0x55e1eb8139021a 0xc4422b82390b21))) (q (q (w 0x177435086ab0b42 0x1241a786eb0d4a 0x210c26a82d504ee 0x2a4227809502ae) (w 0x1da406a80fd01de 0xa141b188bb008a 0x73c425833f067a 0x77c3d6848d0926)) (q (w 0x4341eb807701a6 0x4ec09c81190242 0x56422a81a08093 0x1a7c35186a902f2) (w 0xc43b48157869e 0x4540868077012a 0x8740ae820d0232 0x3f41fb812107ae))))))) (q (q (q (q (q (q (w 0x57c05480ad04d6 0x4e409d80490c3e 0xb64035815682b3 0xccc04582e50ed2) (w 0x3bc135815904b2 0x57c05680a901fa 0x86c0ae861f07ee 0x4ec024821d041a)) (q (w 0x43408a81210232 0x34c03b83d70272 0x1ae2fa83c48093 0x1eba03bc0b309bd) (w 0xa6402640b3854a 0x34e2798848809b 0x2058c1070161 0x41c28e4001820e))) (q (q (w 0x4e608385208243 0x5a209dc1070a69 0x41c29b4157820e 0x56647985c6820f) (w 0xbfc0aec3530761 0xcbc3b9833d0696 0x102c167415f812e 0x5fe37e81ee82d3)) (q (w 0x68631d81170f09 0x1b040d0813f1231 0x1a9c365866b02d2 0x125c251874102d3) (w 0x137c22a84a1093e 0x68611b80e10722 0x1a8408b89030d75 0x6843c2871d0c6a)))) (q (q (q (w 0x127c24b84a302d2 0x8dc26f84550942 0x164a0b4c0e10722 0x38411b81691002) (w 0x6000852482d3 0x4c004800f0b7d 0xba416141a18d62 0x125c24c86ce8367)) (q (w 0x9663a984ec839b 0x226a137c49d0ccd 0x22405342779176 0xb7e24c86c6859f) (w 0x2b2173c43d020d 0x52c0f54353857e 0xf5e24f86da86c3 0x10f60f588c503d9))) (q (q (w 0xd821eac7a707a9 0x24221b0c8c30396 0x16d4024444f80a2 0x15c07e80ac88ab) (w 0x121604580a888ef 0x13b226fc1cb117d 0x8cc2f186db0752 0x10b4218822d0462)) (q (w 0x10c62b2825e885b 0x23fa000c001007d 0x13ec1eb403f8072 0x147638e84b10d8e) (w 0x12ca290c4250c6d 0x148425945258af6 0x3a444585a68a43 0x1294363453581aa))))) (q (q (q (q (w 0xf5229bc4b30826 0x10b409a82630f72 0x1e343278435035a 0x199c04b87fc87ab) (w 0x181c3c6864f07aa 0x1b1c29083f70db2 0x1a8c20e86bd0826 0x14d425985250a6e)) (q (w 0xf5a1eac51d0cf6 0x104c36383d51266 0x223435843d58966 0x104c36343d587aa) (w 0xf5436d84b3093e 0xf5e08b887e87ab 0xccc0e980990169 0x2d600e80ac8133))) (q (q (w 0x10b61ea849b0da9 0x1a8c04b891105bd 0x9bc1ea86d5085a 0x23d2137c3d50daa) (w 0xe7c06942df81d2 0x103c19382c081a7 0xf56023855a873f 0x5e2216c24303d9)) (q (w 0x7bc11d8241021e 0xfca28ec26f03da 0x11341f343f3881e 0xee032803a889b) (w 0x4ea032c0f90e7d 0x1d209dc22f046a 0x43c0f540758486 0x24c2ad45218222)))) (q (q (q (w 0x8fe137823e8a4b 0x85a0bcc26f02f1 0x9bc3bd421784de 0x14de137853e8a6b) (w 0x1f0a107c26f041d 0x9bc3f0453f84de 0x1646137874a8af7 0x1f622c9c26f0ea5)) (q (w 0x9bc11e45a784de 0x8461378210847b 0x89a10ac26f0429 0x9bc3db422784de) (w 0x2613780088b6b 0x4a007c26f001d 0x9bc109401384de 0x6fe13781be8427))) (q (q (w 0x65a2f1c26f0ffd 0x9bc3c1419784de 0xc4e13783128beb 0x1e2226bc26f09ad) (w 0x9bc39d461784de 0x184e13786128c3f 0x156a12cc26f04b1 0x144c2bd426f810e)) (q (w 0x188e00485f68af7 0x163a31bc1ad08f9 0x4c2ad464f8fba 0x140427f86b28cb7) (w 0x4c00786228ccf 0x34087864e8c47 0x193e0088111000e 0x944393848d09d1)))))) (q (q (q (q (q (w 0x4c2a7467b811e 0x94c0bc469b8012 0x1a8e10284c884a7 0x196e004800f0cb5) (w 0x65a1edc43507b5 0xb6405e41978c9e 0xc0427240bd88de 0x1af615982ff0d63)) (q (w 0x24e2292c5250cd9 0x3c34d46c783a6 0x8ee11d81788d37 0x8ea22cc45908f5) (w 0x144c2fa423b8482 0x1b563b183ee8beb 0x89a36cc24f09ad 0x14760e587950a3a))) (q (q (w 0x1b6e0e587f30a6d 0x1912385c70b0f99 0xde61ce839506f2 0x98a386c32b0795) (w 0x21c2c742638362 0xf8c17784508e4b 0x10ec17343e387ca 0x10ee07c80ac85cf)) (q (w 0x191217ac46705e9 0x1b82398c395073a 0x15f239dc6b3111a 0x234137474b810e) (w 0xb2c17c82b284df 0x2343924753858e 0x23404385788e4b 0x58c0c8814c8ec7)))) (q (q (q (w 0xc0c161419182ce 0x1dee19183ca8ecf 0x19923c0c3950c89 0x9fa3c1c4a50952) (w 0x1912107c0f7041e 0x1ad213fc36906ee 0x6c445743778f82 0xdec10b871a8f0f)) (q (w 0xdee44486ae842f 0x12dc2738305106d 0x7ac28f843c860b 0x1204223823e8a3f) (w 0x1c6e2f1845b0a5a 0x229a3c4c0470d29 0x100c356478d88d2 0x1643ac47938d66))) (q (q (w 0x1b5636a83f08eb3 0x1e3238dc40f0e35 0x8461088221047e 0x88635f83ff0d75) (w 0x1202149c2930efd 0x1e221ffc4470302 0x117446c477f80a2 0x1196232847e88bb)) (q (w 0x11fe25c836f09b1 0x292126c24d04a5 0x23c3b74253811e 0x11be237851a8f13) (w 0x3d43e5882b0155 0x1e3617586908157 0x134a237c30508dd 0x1bcc31b44d38f1a))))) (q (q (q (q (w 0x1e063c083c48c6f 0x1fba3c6c0510149 0x23c39247a38396 0x1e9e20788628e4b) (w 0x11721d9c3fd0765 0xa04000445d881e 0xf5e1fc83d68003 0x65a07dc0fb0be9)) (q (w 0x10a4173419783ca 0x89e403822685cf 0x1b12214c0f50159 0x11c16445f5883a) (w 0xeac23380668f5f 0xeae035878080cf 0xeac13f839d110d 0x9fe35a84f306ee))) (q (q (w 0x13521bbc04b0149 0x116c2c9844707fe 0xeae25b84f10a5a 0x1a42110c3fb0441) (w 0x10c01d43fb8972 0x10e12183048077 0xffe25b868d03f1 0x1356088810f03dd)) (q (w 0xee0a382a90075 0xaa61e6840b0e21 0x5e2346c36b1021 0xa1c34541938326) (w 0xb5c1d6428b8516 0x94c05f468b85a6 0x1662010c021003a 0x1b1a05fc1ad0362)))) (q (q (q (w 0xa1434746c78112 0x2400982e10512 0x14241b9873e8d1f 0x10c621886008e7f) (w 0x120a3b4c0590ed1 0x111e17d84470302 0x9560b5816f04a9 0x7e434882ef0685)) (q (w 0x111c3bc41f9896e 0x2372223c4610c2e 0xdf40d04781872a 0x40437847b786d6) (w 0x1ee6080806a8de3 0xa221eec37307b9 0xe7417a47c385c2 0x29419988b085eb))) (q (q (w 0xa123e6c8d7067a 0x1f341a1808d010e 0x235c26f47cd91ae 0x1f361c087cc8fa7) (w 0x1b843f388af0b5d 0x1f8602b82ca8fb3 0x1f323f7c08f0a39 0x43c3b447cd81d6)) (q (w 0x209c04980a88ed3 0x1ff620f87108fe7 0x7e23ffc0090511 0x20120fcc37309e6) (w 0xc8400448018406 0x129c3674805862e 0x80c07387849023 0xff431b88ca8f0b))))))))) (q (q (q (q (q (q (q (q (w 0x15962b2860087fb 0x39c101863784ce 0x18fc1198628903f 0x29c025874a904f) (w 0x1d2e07688b3015a 0x5e2414c0970e55 0x12f40a283ed02e2 0x178c27384890976)) (q (w 0x51612184ff08b6 0x5c6152841707e1 0xa121f6c3991089 0x110c1c244bd879e) (w 0xd0c247833107c2 0xeda221c29711ca 0x143436f438f871e 0x6b440f48378d6e))) (q (q (w 0x210e04b81f2907b 0x14fc11e820d037d 0x231c269423d8fca 0xcc41b484b9064e) (w 0x134e1b483c10973 0xf2a01cc03903e5 0x40428583690972 0xf2e24b86aa86d3)) (q (w 0x1f041b9806b0d1d 0x4041b4850b06be 0xd2c1ad83b080d7 0xd541c2435b869a) (w 0x212a1aac343067e 0x15ac1e943698926 0xec42c284c28763 0x12e610181688763)))) (q (q (q (w 0x6fa0b4c20502d1 0x10f413e81bf83a2 0x17e4027828a8987 0xa2e363813f02c6) (w 0xa94087811307e1 0xe84311453f8c0a 0xfc25e456b874a 0xfe152810b0582)) (q (w 0xfd2160c49b0c8d 0x6421fac113021e 0x17bc212805902e2 0x186440385f711a2) (w 0x24cc42f85510c42 0x43c08687c9043e 0x1c00885550226 0x128c2c74171801a))) (q (q (w 0x3400380110f92 0xf8a0b8c1710c4a 0x12fc468860d0812 0x1864089810d02da) (w 0x1354392825682db 0x1c008858f0a42 0x128c0bb8173001a 0x5de30e885f0c4a)) (q (w 0x18740b884a50c09 0x646102825e82e3 0x1b5212bc4150eb1 0x43c258841309de) (w 0x5b431081730226 0x5c430882570a9e 0x187440385f702ee 0x3400380110aaa))))) (q (q (q (q (w 0x25c271834c82db 0x44424e858f1086 0x4424d858d021e 0x1892088c00d000e) (w 0xa940888171892e 0x1c008849b0b1a 0xfd2088c611001a 0x126c3024177854a)) (q (w 0x1264308811102ee 0xe94170411182da 0xaec1a5416d8742 0x43420d871084af) (w 0xc54170410d8226 0xf141e4836706e2 0xaee1b887be84bf 0x97c1ce839505c2))) (q (q (w 0x127c312425f8a02 0xf8e25381110c9e 0x1a1a1fac8070be5 0x24d425a44098416) (w 0x184420983f107de 0x44c087811107c6 0x1ea42c6441582e6 0x11d420a8695069e)) (q (w 0x12f600680070022 0x5dc422816d08e1 0xf8c2c686110522 0x340038011069e) (w 0x105430e416d82e6 0x5b623a84bd02da 0x10520b9c4570ab1 0xdd41a1417788ea)))) (q (q (q (w 0x11c607987c6882b 0x11e225ec39711f5 0x10d41fc84570e16 0xdc41b382e087f3) (w 0x1824080825e85c3 0x5c4088816d04bf 0x4400381770d2a 0xd9c463416d801a)) (q (w 0x5de14287a882e3 0x11e61448285067d 0x72c2f844d582da 0x154620e853489c7) (w 0x11f618881af08f9 0x134a2aac1010e3d 0x6c16244d389e6 0xf840c482eb0256))) (q (q (w 0xd43ee42c58a6a 0x16322c2c1cb0fd2 0x13522f8c0890126 0x4c2fcc6d10012) (w 0x20ea306c31f0c3e 0x1f6230ec4c70b02 0x1e7a23bc86708ee 0x1be4262462381d2)) (q (w 0xf761ee86968c4b 0x122c17788990959 0x31e19e8343018e 0xbbe24684cb03bd) (w 0x1d8c01883af0611 0x3c23680a90c16 0xaf415a82bf06d6 0x136446983690e3a)))))) (q (q (q (q (q (w 0x5ac11281890f2a 0x12cc44b88b50046 0x1d0425882ef0a06 0x1bcc23b40319112) (w 0x1454362843507b6 0xa341ef86e10d72 0xcfc1fb8421077e 0x77c24984b3067a)) (q (w 0xc4373811504ee 0x1452112c4b10c7e 0x9d41df82bd923e 0x12c401888bf0f7a) (w 0x145215fc22503b6 0x106445d8275077e 0x239419984b30af2 0x12c401882bf0252))) (q (q (w 0x22d42594031844a 0x8940c280310686 0x17d2018c6570e82 0xc4372422587a2) (w 0x8c1ef812e8063 0xbbe41d8738857f 0x12ca1d7c0230685 0x4bc1e883db8bea)) (q (w 0x10d42fa441983aa 0x1b843f3831110da 0xb542d783f70a1e 0x3bc07e84b30962) (w 0x2b41b1832f01aa 0x6c01183af067e 0x1b9c2b886b90832 0x216ac63f0a0e)))) (q (q (q (w 0x61da810500de 0x404784a90cdd 0x5440aa807d0052 0x15243a6852f03b2) (w 0x173c10182ef0a8e 0x6b428a84bf0702 0x5c1da868308ea 0x1aac1fb871301aa)) (q (w 0x2a419784b30962 0x8c1d7833f015a 0x4ba000c1150036 0xb5431f8001044a) (w 0x2472000c4b303aa 0xebc20c40178746 0xa600086b906e6 0x1be00d87fb075d))) (q (q (w 0x3c419d87ab0d11 0x4ac14780a7077e 0x12c425982bf00de 0x1ae416a81d50cde) (w 0x6b40c8412f8002 0x129c36787d50dc2 0x17ac3a6881b0a8e 0x814197872d03ae)) (q (w 0xa425486e70d56 0x435c812f03ca 0x45431f82d50d06 0xc437287410dca) (w 0xa624d86aa8003 0xc61bf836d0011 0xebc1b883670011 0xcbc39581cc825f))))) (q (q (q (q (w 0x1ea400080230c16 0x6461b8877a82a3 0xa20ebc333067d 0x99a000c00102a2) (w 0x15e2014c20901c6 0x20a413981d30e0e 0x25c05c832f013e 0x1b941a786ab0682)) (q (w 0xdb419e409f923e 0x239424783e482a3 0xf0a0ecc297083a 0x223435b422586ea) (w 0x222437342739266 0x2d2147c2730d72 0x2d6467833f077e 0x1b0c3e884a70d99))) (q (q (w 0x1b7c41b8736857f 0xafa16ac889076a 0x209215fc1ad0862 0x22ec056833d003a) (w 0x7607c8375082a 0xb5431e85fb057d 0xa3c1198741003a 0xafe4448621076a)) (q (w 0xcf40a981330eb9 0x29c05483bf007a 0xf625983f70962 0x1aa4252871d0d99) (w 0x18f40d6803d012e 0xa3c11b84b1106e 0x24dc2f480d9076a 0xafc336801d0b9a)))) (q (q (q (w 0xf63a088890c42 0xcf419f83bf06a5 0x22ec45a88948267 0xccc144879503c2) (w 0x2d2099c1330926 0x1be099806f060e 0x19543a084b10966 0xf64448621007a)) (q (w 0xed401e870f0961 0x2d6411861c807b 0x4ce16982d90709 0x220a9c41d1245) (w 0x194a147c313053e 0x129c32042bf8e3a 0x19541b988d685ab 0xbbe446865685b3))) (q (q (w 0x192c0d6882307f2 0x228432b4313843e 0x10ec1898643093e 0x1934212862700a2) (w 0x12cc21086510826 0xef405342d985b2 0xb64320882b0962 0xc4c25182ee8627)) (q (w 0xc4e07f870c85df 0xcee04a808b0bed 0xac41a9c49f0c99 0x191a158c5f30676) (w 0xb6417782b10942 0xac625884f90cae 0x14418c876700e1 0x6ce15981b280e3))))))) (q (q (q (q (q (q (w 0x193216cc7410c4d 0x1952177c4a50e3a 0xa3c1a543bd9266 0xcbc47887730746) (w 0x141c32a409d813a 0x2742ac85d48787 0xb5431381ad0be6 0x19443dd82ef0c8e)) (q (w 0x19341e186431156 0x1954444871d0c92 0xb563a083bd0cae 0x194a177c71d06a5) (w 0x6fc13c43539142 0x3dc416820e837f 0x195c1778652841f 0xac432442ef86a6))) (q (q (w 0x1e603c849486a7 0xcea1dec56b0691 0x15c05543c390de 0xa5c24785508157) (w 0xc443b843e591ca 0xb5424b865287f3 0x12743204413897e 0xb5432982c1012e)) (q (w 0x23c41de4419897e 0xb5432982c1065e 0x104c32b8419097e 0xef602888b085ab) (w 0xbda209c4970cad 0x211a030c29500c2 0x21e214ac461074a 0x26c0f742f789e2)))) (q (q (q (w 0x14419d441983a6 0xd2c15b87a88677 0x195215bc33b065e 0xadc05442d585aa) (w 0x1d1c2dc42b78786 0x135c0ce87788677 0x67627884b709d2 0x64e0fa81810325)) (q (w 0xa0a0fac80f0795 0x8bc0ab40198032 0xce41ab4157846a 0x5b40868618845f) (w 0xa0e26a857c821b 0x1e4219cc16d0c31 0xd5e11d8537024a 0x89a1e1c0930fc5))) (q (q (w 0x89e0e587950b6a 0x202a092c1250899 0x3742ef44318ff2 0xabc476443b8b46) (w 0x2fc31c4147828e 0x11361a78630855f 0x2444236c49b0c5d 0x164223bc71d0c76)) (q (w 0x7c40b2849583a2 0x105c14580591272 0x132e0d580288517 0x99a26bc8170fdd) (w 0x1ad40d583650eea 0x3b407885cb0b56 0x29c10280d501d6 0x1c742f384d70ca6))))) (q (q (q (q (w 0xcec2ea44d98936 0x17da19dc209040a 0x208c19d879700a2 0x103c163433b840a) (w 0x13a614382850506 0xc8614883210595 0x16840d585650051 0x140e323869f0b82)) (q (w 0x1e5c19d876f09b2 0x2444065800b1226 0x96c088808f09ae 0x23c06584d88677) (w 0x140a26cc25b0222 0x1443b780a501d6 0x140a28ac647040a 0x1634023803b10d6))) (q (q (w 0x136432382050a2a 0x44404784d71222 0x110a01dc33b04b6 0x14414d878d01d6) (w 0xbc40c485350256 0xaa414b834307c2 0x53c01d83cd0816 0x44426b808f097e)) (q (w 0x4fc145403b84b6 0x444047803b08ee 0xb8c083403b84b6 0x99c13084c9031e) (w 0x1842083c17b109e 0x186408983e310aa 0xd3c12f411382da 0x44e11f81130c0a)))) (q (q (q (w 0x4ae1b383710c89 0x10a0b6c4ab03e9 0xdcc3db404389ea 0x63e3b4833882f7) (w 0x134a0fac0970be1 0x13c4176423f872a 0x98628283dc84bf 0x1c6a145c24106ad)) (q (w 0x13c4223429b89ea 0xbb648587d285c7 0x8f219dc8070a39 0x43c01f423d8a26) (w 0x89e4038226807f 0x2332083c84d020d 0x1e021abc5130202 0x164a1eec4fd0976))) (q (q (w 0x1fb2089c1130222 0x13f43b0444382d6 0xa24260858e888f 0x3bc0564477850e) (w 0x132611d81ea8983 0x134e04580950b7d 0x5be0b78175038d 0x1aa20b8c33102e1)) (q (w 0x59a0bac34f10de 0x1441ea41238246 0xf560448524838f 0x1b8a26bc66d1042) (w 0x13d63a084d98936 0x1b32281c34f0d6d 0xfdc03b871d08ae 0xc4433684b30472)))))) (q (q (q (q (q (w 0x9d436f88030f5a 0x1b8c258850f0e42 0x40435b825b0c7a 0x3bc2f480fd0b5a) (w 0x8e620782b280ef 0x17a41c6834f00ed 0x13d408080ef0d6e 0xf561ea866c80ef)) (q (w 0x150c3e588bb0ab5 0x1de27a80770a2b 0xf3415482970589 0x254045855a858b) (w 0x3fc28186e28a3b 0x1ba40fe8277123e 0x15042d686df0a8a 0x1cd40f381ab035a))) (q (q (w 0x13d431e80d90462 0x1b3438e84d883cf 0x17a404081e7026a 0x1aa427a863d04de) (w 0x22120f3c3d50a3a 0xd0c0f0879509ea 0x14e4354833d0926 0xf424e86e284ef)) (q (w 0x24a424d86a889b3 0x14541dc84d90cda 0x9dc35b803d0dc6 0x1b9c35886f689b3) (w 0xefc22181fb092e 0xf437186210202 0x1e7427a86a9072e 0xcbc1cb82ad11a6)))) (q (q (q (w 0x136427a86a90f52 0x1cf432d827706ea 0x14520fdc6b7122a 0x150c0e342778f3a) (w 0x1b8a05cc0a90172 0x5bc42e81c782ea 0x10f403682e900e6 0x1e94221822906aa)) (q (w 0x3140998077020a 0x1e5442b801f075e 0x1e8c0ef86a903c2 0x25c0e580890126) (w 0xed433684d707aa 0x9dc05c80a303f6 0x1ea414c851c803f 0x6ac39a406d8172))) (q (q (w 0x1b3407a81350b5a 0x1fdc0f3871d0b9a 0x8c424e86e300da 0x2042f480d50d02) (w 0x7c0f282770172 0x12c40e3401f8c7a 0x1aa43d4851d117a 0x2e40fd801f00ee)) (q (w 0x7ec0ba851c803f 0x1b60fd80b902b6 0x7c03687410dc5 0x4cc0d98354803f) (w 0xed446b82990e3a 0x9bc051808d03f6 0x9dc00f80eb0122 0x7c0fd826f038e))))) (q (q (q (q (w 0x15dc00d8306803f 0x7e00f80b88037 0x7840fe81150c35 0x88a036c43503be) (w 0x1de0d38207087e 0x191a05cc327088d 0xfba0adc34f056e 0x102c1e682a91072)) (q (w 0x5d615b82c082df 0x19220d3c1b10051 0x193416083ed02b6 0xd941a9415b8826) (w 0x39c05a41c78b72 0x56c15f40b58b72 0x1264177415b8c9a 0x71c05a41e782b6))) (q (q (w 0x129c0558640816b 0x1e1c2cd815b016a 0x79c32182d5086a 0x194c1588649080a) (w 0x1f3c3cd40ab82ea 0x15a41e9828d0df2 0xb5421a80ab0ae6 0x194420e864b080a)) (q (w 0x2d614e83428157 0x21c20adc7f10879 0x2bc03d417580a6 0x12cc21080aa80f7) (w 0x146412440ab85b2 0xb0432940af82f2 0x48a055c2b70156 0x102c162405380a6)))) (q (q (q (w 0x1e8c0fa86ee8247 0x79e1ce87c4838f 0x111426d81930905 0x81e29b80aa83f7) (w 0x149c1dd83b903f5 0xf7422d82f511ba 0x7ee25b86050a5a 0x149a10ec21d0155)) (q (w 0x2d2111c395073a 0x14ec055422986e2 0x28e051889c84df 0x1b2213bc8670dc1) (w 0x128c334429d8e3a 0xab604382828553 0x127c14e42b1920e 0x9de43388a104ee))) (q (q (w 0x155214ec3a11239 0x234c3d442b786ce 0xb0614e82e4857f 0xb1613b849d0db9) (w 0x25c48884990d91 0x9dc36e834f0d4a 0xb5635982c50cd2 0xa0a16cc53703bd)) (q (w 0x29c22782ef8112 0x19a416a810106be 0x103422942c5858a 0x108c243805302ea) (w 0xc9c289806b0382 0x8ac0fb843c80a7 0x6fc28f41759012 0xe4c1148008837f)))))))) (q (q (q (q (q (q (q (w 0xbc422941f7872e 0x56c0e581748457 0x9c42438483081e 0xb56193851300d6) (w 0xbd620782a5079d 0x61e0c384730979 0xd4e14f83970611 0x241c983670781)) (q (w 0x61c241844906a6 0x8ec121824100d2 0x169c0df810304da 0x1c28984710006) (w 0x1a6029832705ea 0x9a40c581870905 0xc9c289823b0482 0x6dc13884c28207))) (q (q (w 0xb540b5818684d3 0x144c13e83270906 0x8ac0fb8718830f 0x7de03585130316) (w 0x144c0818269030d 0x12340ad418781f6 0x90c1cc87b509d6 0x7dc3d1817482b7)) (q (w 0x1ac0df81870316 0xbd40ad800701f6 0x1ae2898053064e 0x56c035810300d1) (w 0xbd402980070a26 0xa7c25e4053864e 0x126c24c86a080d3 0x241b388d680d7)))) (q (q (q (w 0x40e150839e81f7 0x40c001888f06ad 0xa6448b829901f6 0xb140298229064e) (w 0xb401581f080a7 0x40e0fa80a681f7 0x14e029849b0202 0xb620adc40f0a7d)) (q (w 0x72c04b87c90fea 0x2ac26e833a82eb 0x59c08f881c830f 0x704211818f00b2) (w 0x6fe4028482831f 0xbb4383822b0662 0x7a43f8858d038e 0x14dc04480930396))) (q (q (w 0x9c4135860503d6 0x1eb410c8275069e 0x16320e3c1750396 0x224049834f0f96) (w 0x5d40c3818f038e 0x137a0bac0ab058a 0xa2c3774187924e 0x61e22a8609030e)) (q (w 0xcc411587f1037d 0x1e5413a82710a6e 0x77c17687070f96 0x2240c785bf0f46) (w 0x18240e581870126 0x2ac02982c502ea 0x15742f188c882eb 0xd74172418784f2))))) (q (q (q (q (w 0x1b6c0c7c7eb0916 0x16143ee81870436 0x1ae4121866708be 0x117a0dfc1cb0c12) (w 0x86c0e584ff031e 0x50c09b82190476 0x6fc04f810f0a6e 0x43c3ee809e821f)) (q (w 0x1e42087c1bf0396 0xb14029810f0002 0x1f742908186831f 0x63c12184ff0b0a) (w 0x14c1628175021e 0x2ac42880ab0396 0x43e24d869c80a7 0x1a7a0bac1b704f1))) (q (q (w 0xf435b41878936 0x235c48784d4831f 0x6fe04885d6836f 0x71e2e288d10b79) (w 0x1f6a0fbc24f0fb5 0x234435442298482 0x12c26a422b8ce6 0x29c05688bb0112)) (q (w 0x94a134c0f50483 0x104144425381da 0xcf2020c0a506ee 0xc405a426b860e) (w 0xab405340b58012 0x9c623388e084db 0x542144c2bf0155 0xa8403341518662)))) (q (q (q (w 0xa2e104883280cf 0x3b445988a904d9 0xc5430f87fe84db 0x243e142ad863e) (w 0xcf41d78306857f 0x4c00785f885ab 0xafe00782be85b3 0xbb61b7838305b1)) (q (w 0xbd61b5837d05b1 0x243a18fc72f0d21 0xa643a9435386ea 0xd761b5833c86af) (w 0xfea10dc21b0155 0x127c31f436f85ae 0x1c7431a88a106eb 0xdbe1b5836e86ef))) (q (q (w 0xe9437b83010ef1 0x24604888e68707 0x21041c9c03111ad 0x77c0554397865e) (w 0xebe245833e873f 0x1a6c1dcc32f1095 0xeee19a832f1082 0x42625481090c5d)) (q (w 0x2fa036c06d0155 0x1ba431c85d304da 0x99c413862909ee 0x110c0738925087a) (w 0xd0c1bf85b70f4a 0x1e543eb84b3116a 0x12c41b481df03c2 0x2ac1bb862b0e3a)))))) (q (q (q (q (q (w 0x10f40848628817f 0xd0c1bf87a50886 0x1e543eb84b3116a 0x1c741b481df03c2) (w 0x1be431e80ab06ee 0xaba05fc0bf0a8e 0xacc019842100e6 0xef417482c30596)) (q (w 0x17bc42583430666 0xb4c1bb862b0e3a 0x18e2019c1a30522 0x99c2108547105e) (w 0xbcc17480330596 0x212c1a18333077a 0x17bc10f82910c66 0xce1bb862b040a))) (q (q (w 0x212c48788930081 0x16dc2cc837f016a 0x38407380e90ba6 0x17bc05f803301aa) (w 0xb4c1bb862b0c7a 0x153a019c3b905ae 0xa9c25d829d00f2 0xa641dd832d0d36)) (q (w 0x1c7419789031082 0x18d41ba87a90066 0x73c05540338e3a 0x12cc1ef88be8083) (w 0xb5419e83430926 0x2aa03cc0ab04d6 0x25448840b58f5a 0x42608c80aa817f)))) (q (q (q (w 0x2aa08cc1dd0155 0x83405541cf83c2 0x77e10c80aa83bb 0x2aa0f0c1e30155) (w 0x72c055411f823e 0x76e0ed80aa8397 0x4c2094c1290155 0x1e44055413183aa)) (q (w 0x8363be80aa83c7 0x2aa10cc8170155 0x1e94055426b8f2a 0x85610a80aa84db) (w 0x2aa153c7bd0155 0x75440442af8fbe 0xb5640c80aa85a7 0x2aa16bc6150155))) (q (q (w 0x150c05542f390a2 0x84e10980aa86d3 0x2aa1bbc8970155 0x2434055437f91a6) (w 0xf4e2ff80aa879b 0x2aa1eac1d511d5 0x22fc05540498092 0xd861b080aa87bb)) (q (w 0x2aa19dc33b0155 0x15ec05543df8dea 0xfee3eb80aa87db 0x2aa11ec23d0155) (w 0x1bc055440d89c6 0x89e11380aa80df 0x2aa092c1250155 0x754091401f803e))))) (q (q (q (q (w 0x75618380aa8247 0x2aa00dc01b0155 0x1f4c05540a38146 0x40c227869c8157) (w 0x1832081c25b0eae 0xd6405d4307862a 0xa2e073828a8177 0xd9c009808b0e09)) (q (w 0x19f218ac53906e2 0x240bb4359858a 0xc54034800f05c2 0x1a629c836706e2) (w 0x3bc3e582b1014d 0xb863e581f48563 0xc5638e849f0d41 0xf9418b82a302a5))) (q (q (w 0x163426682f1001e 0xcc409484ad07c2 0x23940ec8343091e 0x54e14b81d7083a) (w 0x1414286822b0d49 0x1c740b686a683af 0x76626e849f0d42 0xbc61cf849311c9)) (q (w 0x12c20bac4ff02e9 0x96c34f862f03ae 0x12ca0ebc6a70e82 0x18143a084b100de) (w 0x1a9a037c6a703ae 0x15c433941d7862a 0x197a037c6a700de 0x127c35543158946)))) (q (q (q (w 0x1a8447c84f907c3 0x1be353806f0e3a 0x29a1f2c7410d4d 0x22ac35344138fee) (w 0x8dc0d687328843 0xf9431783910ce6 0x1a9c38e86a108ae 0x1a94283806f0d3a)) (q (w 0x8de06a86a70842 0x1aa411b89330d55 0x217c35342378d4e 0x10f645086a68843) (w 0x8ac21fc21f0d3d 0x18bc11b84bf087a 0x1a9a21ec6a707ca 0x129c32f415382a6))) (q (q (w 0x54c34f806d0396 0x1c74350807906c6 0x8dc21e86a707ca 0x54e42f86a480f3) (w 0x1aaa03cc6a700f2 0x54a03cc07903b2 0x1aac2a5856307f2 0x6ac35384a30052)) (q (w 0xf9431780ed0b42 0x17041b280ef0ce6 0x1a7403c85dd01d6 0xfe4352423780de) (w 0x152c34f8563095e 0x6ac10c8029103e 0xf9431780ed0b42 0x17041b280ef0ce6))))))) (q (q (q (q (q (q (w 0x1a7403c85dd01d6 0x1a9c11b865f00de 0x1a9c38e86a107c2 0x67c0cd80bc8053) (w 0x7440e984ed09ee 0x944391867b091a 0x23c0ec86ab102a 0x1e42ee86a70e3a)) (q (w 0x10fa014c029070e 0x128c35581530516 0x1704014865f0d4e 0x19cc1f2862f01d6) (w 0x1a7403c85dd01de 0x24cc1f0402980de 0x1c7435080290d52 0x75c35540298d4e))) (q (q (w 0x1aac0fa831480f3 0x1a9421080a70f96 0x38421740bd8052 0x2040fa85db0cbe) (w 0x1c7435080a70f96 0x1bc34e86a70052 0xf9431780bd035a 0x1be25886a68053)) (q (w 0x1a9c03784fb00f1 0x1274014c0290ce6 0x1e60ea88e480df 0x2f601488a30aa5) (w 0x244c05e81290b19 0x1e6178807903b6 0x1ac302840f0289 0x180c33980290d4a)))) (q (q (q (w 0x3cc11e40bd8052 0x1fdc06780ac81db 0x63401240cf8152 0x33a012c12707ce) (w 0x1b92067c4ed04b2 0x33c03586cb093e 0xbfc143848f004a 0x107420583010546)) (q (w 0xef414b82c30596 0x434245832f1226 0xacc01b80a881e7 0xb2c205832f01e6) (w 0x4341de82970586 0xba41c240f39226 0x3cc156890b024f 0x4a608689130662))) (q (q (w 0x47442d82eb08a1 0xa5c3fe87410e52 0x4760798331091e 0x19fa0a9c7750c45) (w 0x18ec0a9818d8eca 0x54c102818c82a7 0x1b8c35a83190b56 0x1d4410f8363057e)) (q (w 0xef414b81290686 0xcc408680f3055a 0x2208ec11d1226 0x48c035412985f2) (w 0xba415f831705f2 0x244c19880f3065e 0x69422c411d823a 0x47608e890a8247))))) (q (q (q (q (w 0xb1c17582f9057d 0x123c14b841f0e52 0x244c08683bd0662 0xa4c094415381e6) (w 0x4a624782c707aa 0x19aa0c6c2f50685 0x2a4338819f894e 0xe2c2b0847a834b)) (q (w 0x33c37241d188ae 0x6bc0d2802503a2 0x1b2c2d585cb01ca 0xa431d86b50dba) (w 0xd8c247832f00d6 0x9624583430702 0x172c07281af03a1 0x1ad436e86cb0b56))) (q (q (w 0x92067c0290c76 0x63417e831905f6 0xfdc20e841b0816 0xef414b811d0252) (w 0x43407982ad0616 0x960a989130662 0x179c09a80850e69 0x1c84116824d0cd6)) (q (w 0x1b943bc84ed04b2 0xe042e580cf01ca 0xa41b184bf024a 0x16ac0d786cb0d6a) (w 0x1b92042c63b0dba 0x145c07484e503a2 0x21409383df0cfe 0x1ad401483630616)))) (q (q (q (w 0x1b742d581af0d96 0xfdc205806b0c76 0xc6417c82fb058e 0x87c15f831705fa) (w 0x54c012890b05d2 0xcbc1de80f3055a 0x122c249848f0662 0x964898297021a)) (q (w 0xdc430f883f05b1 0x11c463829702e2 0x9438389130506 0x9601288e4810b) (w 0xafa067c373021d 0xe2079c3330662 0x164c2734039806e 0xd840a184c8821b))) (q (q (w 0x119410a411d8396 0x14041e44125899e 0x138436c41278e62 0x13f44714129896e) (w 0x1134034846c826b 0x2dc48d82dc8287 0x2de1b683a10976 0x126431488290c69)) (q (w 0x50c317832f093a 0x54e1ae828e8287 0xcbc39785ef0776 0x18ec38e863506ea) (w 0x1a431841718286 0x50c31d81710066 0xcc252862e8067 0x50c31d871d0c6a)))))) (q (q (q (q (q (w 0x1cfc1b782d88067 0x1f041b980250f72 0x11ba0a1c50b0202 0x185c2c9846b08ce) (w 0x636255802882e3 0x696302821100d5 0x91417a80430c1d 0x2f42558475034a)) (q (w 0x7ec0b641a584b6 0x1cfc014806b0a12 0x75e037865e83a3 0x8ec03687db0d41) (w 0x9ac3548363040e 0x72c17980ab016a 0x183c03c869f0c0a 0x12ac33983b50092))) (q (q (w 0x1f2c2ed40ab8052 0x14c30741d9814e 0xa433984ab0156 0x1e741ee405384b6) (w 0x22ec00d80cb05aa 0x1d5c48481d9014e 0x96c03c80530d3a 0x77405d83cc80a7)) (q (w 0xfd41bf82850436 0x1e604887a90a72 0xca048c8050585 0x6c03c40ab82ce) (w 0x124c1cf401b8e9e 0x59e1f186108177 0x73a00dc01b00a5 0x21bc02941d98082)))) (q (q (q (w 0x14e029809500f2 0x1e6274815b0505 0x6e00d80530151 0x14e04580950d29) (w 0x2a401780bb0695 0x15a41ec402f812a 0x241c3e58694812b 0x3bc1da804906d2)) (q (w 0x56e1a2860e8177 0x22841cf81cb0036 0x4250801a83b7 0x2820edc1db03c2) (w 0x28600d834506d2 0x28605083f501d9 0x29c05083690505 0x4043ce88bb089e))) (q (q (w 0xcf444281d48143 0x9435640ed8686 0x6c258815a83bb 0x10d401286c082b7) (w 0x7ee2af86f9098e 0x6a05dc0bb0d69 0x127c3574211869e 0x34400d42378e3a)) (q (w 0xd3c11ec0a101a3 0x222c2d542458036 0xe341b281fb07f2 0x9142f386dd0b96) (w 0x7f400d84ff09f6 0x9d410e801f0436 0x7ee11e81db02b6 0x22ec209836909a9))))) (q (q (q (q (w 0x6c1a282750092 0x9160ed815b0142 0x914162850f0e89 0xd3c0fd815b0036) (w 0xac40fdc01b047a 0x84405d815b0a1e 0x28406880a103f6 0x47409981b28143)) (q (w 0x3b4442835505ae 0x87400d8345004a 0x8ec10680490436 0xfd4103822903be) (w 0x6e05081cb03b6 0x24c14180a31211 0x4041fa83ed0112 0x404053801b0142))) (q (q (w 0x114019401b8036 0x1260e583c2808b 0x1b9c38e849f0d99 0xbba050c5071142) (w 0x3dc47487cb06be 0xe2c49480288177 0x3f412040d1870e 0x20bc2af83f90b4a)) (q (w 0x2ec2e3820b06ca 0x1abc06880250d76 0x6c255871d0ae2 0x28624f80a108ea) (w 0x2ee3a086870065 0x284068c4a30cc9 0x28613b871d093e 0x1c7405084a50d9d)))) (q (q (q (w 0xd9426340ed9142 0x15dc305411d8416 0x1eca0adc32f04ae 0x12140b3860b0e86) (w 0x228405084b302b6 0x12ac07680290e3a 0x3b443780288143 0x11da050c0a10956)) (q (w 0xca076c58f0f92 0x59c0bb415b82c6 0xd1424288b700f2 0xd14085807882c7) (w 0xe9c1d181a080f3 0xcbc478815282ef 0x5432e841482a7 0x6ce05180890126))) (q (q (w 0x76e07380e10b61 0x1744071804b0b2d 0x12c2ca40e38b62 0x38c06c80dd002a) (w 0x29c45d80ad0112 0x1e6200ac93701aa 0x30412d81110366 0x5606a80ad002a)) (q (w 0x12e2df80e10ba1 0x12c45486850875 0x35404780930112 0x5606a80a7002a) (w 0xca025c49b0b81 0x54c1a340c18e82 0x1a435c40dd865e 0x44624d865e81c7)))))))))) (q (q (q (q (q (w 0x54e1d083a505b1 0x1ba0d9c4230065 0xc9c183406f8952 0x7ee1cc822283bf) (w 0xdea0bbc39b02ed 0x91c0ba42078e3a 0x48e200812282eb 0xfea0bec71d02f9)) (q (w 0x140104211840a 0x862688124800b 0x4960f287030b69 0xca0dcc1b90065) (w 0x6f401941bb8376 0x46e08d8032837b 0xca084c1090065 0x109401941c18382))) (q (q (w 0x86e208803283cb 0xca10ec4170065 0x6d401941c38386 0x15602a8032836b) (w 0xca02cc0590065 0x47c019404f809e 0x4de09b8032823f 0xca0a0c1410065)) (q (w 0x4f4019413f827e 0x5860b08032827b 0x522019c1650065 0x53c0a54149829e) (w 0x4b60a7812c8297 0x7220b2c14f0389 0x53c21341c5829e 0x7260e08032829f)))) (q (q (q (w 0x19da111c059058d 0x12740764229804a 0x11e2076c49b0b1a 0x3b434a871d02ce) (w 0x23c0e1810481db 0xcc49580ad0062 0x72414c88d7124e 0x59e19388588063)) (q (w 0x19e20e1c13d01d9 0x5e20e4c71d0142 0xe3a0dac1bd036a 0xc1ab423b861a) (w 0x1640d982c88007 0x90609f87dc847b 0x3b2122c04f1211 0x3b207dc0ad01f6))) (q (q (w 0x91e0568045808a 0xcf208dc11b02c1 0xe4c05b424d82f6 0x24140d040b7920a) (w 0x3b205bc609016e 0x3b212bc0930112 0x43a043c08d010e 0x52a046c751016e)) (q (w 0x74c20c81ed049e 0x16402380ed0216 0x11e04b80a900a2 0x682028c4990d5d) (w 0xe5c269829d0ea2 0x11205bc32f1082 0x129434e4045809e 0x1ad438e86af016e))))) (q (q (q (w 0x25c160408d811a 0xcbc05bc49d0cc2 0xcbc04680b684eb 0x2dc482824c816f) (w 0x3b205bc10f065e 0x93624983331146 0x13dc35988d103b9 0x28433a84b104e6)) (q (w 0xcd205bc0b70d6a 0x77619782e510ea 0x9b4221814b03d5 0x9b60e580b51146) (w 0x77434e84a90cc2 0x1c7425984b109de 0x6c13641dd8036 0x684152833484db))) (w 0xd0c32f0556 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047003262),(1,1044961571749560453),(2,66498963746530484617977989),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,100609676443681),(11,120410952949910),(12,178125984538633),(13,1581108),(14,15100821661),(15,16912449588),(16,5132046386948660105942762339450932),(18,229),(20,14362280022),(23,118210117558324),(24,596757224233973749362247901224),(25,1044931881714384936),(28,896320791733747847),(29,1040432129907859521),(30,16711950460),(31,8560329699926749085863),(32,12013690932),(33,1148557007093506231),(34,9799016488),(35,17114521783),(36,127005875036212),(37,117658214146076),(38,114362498031749),(39,9195003944),(40,126458870571104),(41,1117010915222388856),(42,9731907624),(44,1122344),(45,33852911673054519103692804),(46,7674638256169058181253),(48,8707854109071897763973),(50,1153054010859290781),(51,1148544912465322129),(52,1843415),(53,15436791929),(54,53801811167832815182774324),(55,1753143),(56,932352885542494341),(58,1148557008100139191),(59,37782658519626953905217568),(60,1040449720550473860),(61,945853788350210075),(66,16108003553),(67,10671546500),(70,140202766213216),(72,8892312537111576248453),(74,1878058225996693540),(76,100615985537171),(78,1139528915506970783),(79,139654150996065),(80,2040001),(81,83022322901044),(85,1044931881580167208),(87,77077359874610465344946338),(88,2150128559605231334346751075393563),(89,127008694296791),(90,12617965620),(91,1148541056724672553),(92,140203907621023),(93,9187041560789963472949),(94,1148535560240545856),(95,15503908999),(96,2039848),(99,1153060609539834076),(100,72544293960510362747142301),(103,1139532216121892960),(104,126456052047974),(105,1148557008301383839),(110,139103120842914),(113,139652406165600),(118,9798992004),(121,14161658060),(125,855784545252950148),(129,963876435411075158),(131,517282369375186869726752533728843304239136),(132,95118829191208),(133,15503909011),(134,77380661420844620061180066),(135,123159664599136),(136,117659958976566),(137,1148522920622260345),(140,103366039732276),(141,6494033127949890265128),(142,14020088505352818434077),(143,90718635196456),(144,1787965337157812228),(145,13577312601638340780073),(146,1148518522240204950),(147,631424381738331741262315782264),(148,77078356057357582922604706),(149,1117016417478754424),(150,1026915284114505769),(151,123708883902597),(152,1026915284114505781),(153,1135030266232430748),(154,1148550411231813822),(155,100617059360808),(156,1842030525603495980),(157,14610298723676822274079),(158,100616522227752),(159,127005875298344),(160,127004801294376),(161,16980385985),(162,77077913376038257987870882),(163,9408879933364500881543),(164,819750800901324841),(165,1035923583015108649),(166,1035927981531652230),(167,9150666052579048063017),(168,1794205),(169,1148549861341847756),(171,14352044306644888551455),(172,1139537163991171100),(173,1044926384022028328),(174,9371954918371362455710),(175,1144037465084321950),(176,792724804889280552),(177,14429520004),(178,7084346957107567919145),(179,8892375605650248097928),(180,4686035998006323879967),(182,17047404665),(183,89469292342119059658506281),(184,633902378470248612377576964258),(185,38387564200849226951163935),(186,1148550409084174511),(187,1004420928095117408),(188,102266259734690),(189,139103053660256),(190,631425591586592153365460287678),(191,8781695141205171814550),(195,125358687854692),(198,16711860310),(199,138555176222816),(200,1153054010859167904),(201,105016045478050),(203,1148557006153900192),(206,9408979020803647176866),(207,136351656640615),(208,9408879932265526296672),(210,9408979005958293233750),(211,11806479219254303629329),(212,4612194975767178092576),(217,16175145000),(218,1085469776657268776),(219,14765047921),(220,106114751766568),(221,97318390079528),(222,132503030833192),(223,968373985576665118),(224,132504104607784),(225,824250550828695592),(226,8855234388183684874281),(227,564558692109422070631152033820),(228,16710942784),(229,12282388532),(230,17047535737),(231,11946721332),(232,1139543211977130070),(234,14161313844),(235,14362787926),(236,11007057972),(237,711654509541597217),(238,77078208487873402125058089),(239,15101280465),(240,12617809972),(241,103366375276596),(242,16712015912),(243,9445881516150522241184),(250,100615448461398),(251,1148544910854865071),(252,1148557009308385505),(253,1148541615004549206),(255,11806479192865621934111),(259,139104931856480),(262,12282265652),(263,9445881489758954471581),(264,97864924012605),(265,801736402056486964),(266,1139514621251829812),(267,9408979012004332454045),(268,140200014766132),(269,132506789404712),(270,15638257704),(271,2040037),(272,1080990369707925609),(273,127556637982760),(274,1013431975908999325),(275,105565398417460),(276,12885721152),(277,623986464415239727803475075113),(279,1017935026518900883),(283,136904231084128),(284,8892380099902751432838),(285,106389641527147772424486943),(286,132505111412776),(287,140204712927451),(288,9408879915220948369448),(290,123708011225128),(291,87970729197608),(292,1126024165750956215),(294,14161469572),(297,100615985438856),(298,864796144030818462),(299,12282159236),(300,77078245444448234050519202),(303,1148557009375166637),(304,139104932987105),(305,2535581005434108737882547497992209),(308,100615851221105),(309,11946795060),(310,9298194941679692578857),(311,1148555906574942260),(312,9445881510652964102334),(314,77078319168370284002484320),(319,9408979024647776305248),(320,67),(324,118210117550132),(330,1148557009375387855),(333,9408979020804250935458),(339,97867273379892),(340,131953610186864),(343,15235055668),(347,1148541614937563329),(349,140752589529248),(350,9482770506747238678720),(358,1513271053555212304),(359,12282232979),(360,123314603042287727034376258),(361,1135011021691519029),(365,77078319244940828349309135),(367,11806353092076256960529),(368,100616052596822),(369,77078356138415229255475362),(370,1135030266031128732),(371,309519165997544756919495245870),(374,1139542661952815261),(378,139104328851662),(379,140204713058509),(386,1153061709319626942),(393,1153054010859290769),(397,1148557009375469730),(399,77380587633869427754893522),(400,132506722082952),(406,15436906723),(410,140202431144134),(411,1153054010859307153),(412,1966243),(413,139650258878516),(416,17047142521),(424,1860038329325281306),(425,15100780691),(426,1135030265091489948),(428,16107044928),(429,76775054655261157344133270),(439,1153060608935755995),(443,141304224317492),(444,77078171598925696362324088),(449,9445881522746920943823),(457,13825712261),(469,77078356138428975969394850),(471,2056388),(472,4612172464368527114300),(473,13134545706772720951337),(476,1761485),(478,116009349562505),(485,139652339015766),(487,127557309087877),(489,125356272173108),(491,107599010140683813456879657),(493,139654687866980),(505,1148550411634393254),(510,279807093676109723846278717476),(511,1153061709319733421),(516,4612194980714175078429),(518,9408979012556504358964),(522,15101100189),(524,118209782268051),(532,10537279624),(533,9408979020254294057170),(534,1148524020133937302),(535,255035295166715117785609134102),(536,1080969473349263401),(544,1148557009375502556),(553,1135037413527748780),(558,132506655146191),(574,111225344855152483302187025),(575,1139540462795194525),(586,860288146155643045),(604,4685909879623765975069),(608,12953313416),(613,11806479192864413949969),(617,1008924524165496928),(643,16980582593),(653,1153061709319880894),(657,1391669466240679972),(659,981902380337037398),(660,3547421),(662,1148557009375518910),(663,3449129),(664,3547433),(665,3252549),(668,1802455),(670,563000534983155748),(678,3547457),(689,3514721),(692,3416421),(694,3481957),(695,118211594543254),(696,16711950529),(698,1157565308677881968),(704,3121473),(705,9408956502805039865976),(713,1148522920622260386),(729,136354877866071),(733,9297978754048064987190),(758,16644882519),(766,107598382910851808959569961),(768,1387164214594281513),(769,14362787961),(771,1761373),(775,16644751542),(777,5172638443557316751253578446143660),(782,309519165960660268824102510624),(785,11806353092076122742801),(786,229256563753020),(790,1878056573977665577),(795,30527775292244086824968224),(824,1116993323036344440),(835,4612194980714644938793),(837,1008928926440464542),(838,1139547059999326328),(842,1116972980930379896),(844,1148557009039925468),(849,14020088505352482988085),(862,77380661420840224095264902),(885,1008923976489967670),(886,626473226892776309469433274421),(888,1148541614803255489),(893,14056855885013754445856),(894,1071984270166614182),(895,1153061708313116883),(896,140202162667679),(899,1720453),(900,2056325),(906,1157565308677881920),(907,1157562001888608320),(910,2040039),(912,1157494381789249600),(913,1148518521434792086),(915,1148518522240098454),(920,9408956494009484279928),(924,1157562001888608368),(925,1121528257067221088),(926,1843405),(929,968383332164452484),(932,16980263069),(933,131952066830448),(934,3416373),(936,1679517),(938,2398346974700163596320),(941,123705595445384),(942,116010759012502),(943,140204712927420),(949,3121509),(950,4612100382582011887636),(955,11806488217657465503775),(959,136349240860792),(961,15436529751),(962,3578961118363849621533),(963,111225344855152483302383633),(964,12282224785),(965,137454121574547),(967,1441249191900184608),(969,8855464099249048592480),(976,7084252354570109820981),(979,132506654990502),(983,127557309087879),(984,118209782030471),(997,1310853),(998,139099093852317),(1008,127557309071505),(1017,990892534208200836),(1024,11806208975238309601309),(1026,132505782591621),(1030,12282232991),(1031,17047683159),(1032,139653412798519),(1033,1153061709118423103),(1038,8560113498003617153156),(1044,127008023134391),(1047,1878069771674361916),(1048,1445724207446794300),(1050,1878060425221546020),(1053,11806425149670160670752),(1054,34155881083301065054822429),(1058,15503966423),(1061,1720525),(1065,9298163434072474353694),(1067,108312969494662),(1068,1044962121573073032),(1069,1117025213370474616),(1071,17114800369),(1072,1071984270166843558),(1073,1085495069048955046),(1079,1761413),(1085,9372081033455855206592),(1089,1148550411634622662),(1092,16980582625),(1094,17114800353),(1103,14429905056),(1104,17114800321),(1106,122060220809399),(1108,10738606213),(1111,111225344855152483302244369),(1115,14429520007),(1117,1310855),(1125,13134590746619634556964),(1126,1153054010859307168),(1128,4612194980714980483113),(1131,1802373),(1135,17114521759),(1143,16979828869),(1144,16980304077),(1147,140204444549345),(1150,122060220809351),(1152,1148524020133838998),(1160,15503909014),(1162,1843419),(1167,2040049),(1170,11806353092076257116189),(1171,1228933),(1172,14899929271),(1173,1085495068646211720),(1176,140204713017569),(1177,17114833145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2040d6842f0cc1 0xe942b786b31252 0x1abc13a817b052a 0x212c2ef80d90342) (w 0x170c19788df0a72 0x77435a801b0cea 0x2dc0ee86b5021e 0xa641114081811a)) (q (w 0x87448882a509a6 0x1ad2028c10f00a2 0x14604080510182 0x206049813d1201) (w 0x1d72046c7b1116d 0x2de04b8829027e 0x43e02884970d71 0x14435c82370d69))) (q (q (w 0x127c35c4051821e 0x5ee0f284b4821f 0x52a0d0c11f03c1 0x26c20c81ed0332) (w 0x1254019409b83a6 0x70a0ccc1f103de 0x70e393872303a6 0x77609f821b0065)) (q (w 0x46a0f6c1d30859 0x2bc07681b9009e 0x4fc248849303a6 0xfba040c2410102) (w 0x4fc2348491043a 0x7b2040c0810482 0x84441d40af8112 0x56a00ac0150396)))) (q (q (q (w 0xb4c0ba411b8332 0x164383816282eb 0x6540b24163865e 0x91405780fa82cb) (w 0x3b20cac2430202 0x260048013001e 0x3e1b38395078d 0x4e19184490905)) (q (w 0x44003800d01d9 0xb3c1228246800f 0xd9c0ef400d8202 0xe740044011878a) (w 0x4600883c88333 0x441ce83950011 0x62405540118576 0x74c02241838306))) (q (q (w 0x6e604482268313 0x7b607c80590159 0x5860f4819302c1 0x64e24c849d0cc9) (w 0x92c02281b503b9 0x1bf40bf81eb0112 0x5fe22d821b027e 0x4340fd81bd0025)) (q (w 0x4fc1f7848909ca 0x4e27e821b08b6 0x52a086c1a50ce5 0xe427681f30336) (w 0x112c34c40398926 0x229401c834c8297 0x8042624039812e 0x696102853c8337))))) (q (q (q (q (w 0x14e4267802f0511 0x23c40a980dc805f 0x81441740dd8672 0x6d61b5800882a7) (w 0xd24045870701d9 0x1e3a045c32f11fa 0x1d4400441bd8a8e 0x77604583a50742)) (q (w 0x7a60d980590641 0x7c608b85230c01 0x17620fdc2050f41 0x36e0ed85bd01b6) (w 0xe941d083b90011 0x15cc3c3408b8116 0x17f407a85690b56 0x10141e884330192))) (q (q (w 0x9436140c98dba 0x1c74005809a83b7 0xc7419280088017 0x8de34386c08403) (w 0x164a0bcc00702f1 0x1c10a4241800e 0x916003881c842b 0x84a123c0070635)) (q (w 0x1c12c4213800e 0x85e00382168497 0xb8a12cc0070535 0x1c3e64273800e) (w 0x9de00387f284eb 0x83a0a2c0070289 0x1c1de420f800e 0x676003819c8507)))) (q (q (q (w 0x7204ec0070139 0x1c094401d800e 0x8600380208253 0x5c2142c0070e85) (w 0x1c0bf4171800e 0xa1e00383aa82ff 0x4a0b0c00702c1 0x1c0404013800e)) (q (w 0xc7c1c182f4800f 0xa262c086a28103 0x944380848b0071 0x67c36540398752) (w 0x249c04d8694833f 0x58c0cf8097011a 0xcbc3838694811b 0x236046810b017e))) (q (q (w 0xcd4247885b007d 0x83a01fc88307e6 0x128c335409b89fe 0xedc1c482e68217) (w 0xc44457823b0246 0x37e20080df035e 0x48e18b829f0479 0xfa0cfc0570851)) (q (w 0x20201fc40f054a 0x1982040c4b7065e 0x1a435941af80d2 0x1a0c24f81c8841f) (w 0x204340423d8142 0x167a040c0a10e2a 0x131c0fd80df01ea 0x20d42af85730336)))))) (q (q (q (q (q (w 0x10d408b84010502 0x19d41eb856d0b0e 0xe444f888d0bb2 0x19dc04084a70cb2) (w 0xd640e4823d004a 0xe606080a10e3a 0x8cc357878502b1 0x1b3408b86cf00d2)) (q (w 0x1b2401c80c111a2 0xc441db40818e3a 0x152c07a85630b4a 0x12e41c887770b8e) (w 0x227c06a809d0bc2 0x1b340408665040e 0x1b3c35d81ad11a2 0x30401c871d0d92))) (q (q (w 0x37e25188108103 0x1c7406f849f0cdd 0x66e24f85ce82b3 0xf5c42941fb81d6) (w 0x15a4494809d0d8a 0x80c1338547093e 0x56444f80d503f6 0x30404081ad0196)) (q (w 0x5cc2eb409d8072 0x180436240cb8cde 0x99c2a3849f0e9a 0xa0c0544159835a) (w 0x18414241fb8ade 0xd6c17680090572 0xff4219847f03f6 0x3d425985af0622)))) (q (q (q (w 0x1b1437385cf022e 0x7f41028203093e 0x227c00580d502b2 0xed404e80cb012e) (w 0x30404080df035a 0x6ba005c0390e3a 0x94005871d01be 0x43a030c607011a)) (q (w 0x564102818f1112 0x2c030889f01aa 0x9404080390182 0x1b82005c607011a) (w 0x234040800b093e 0x1b32005c0250c0e 0x1b2435d88d101ba 0x20625380618e3a))) (q (q (w 0x198c46880dd0cd9 0x30401c80470102 0x129c02386688103 0x9400580610102) (w 0x23430380c10072 0x1c7425386788017 0x45c0d240398142 0x23448f800a808f)) (q (w 0x9da030c06f0017 0x1284353408191ae 0x3bc1d6408d8016 0x65c03a804306de) (w 0x19ac04686e50e42 0x19fc1da802500c2 0x2a2021c00b0dc6 0x9642f640758ce2))))) (q (q (q (q (w 0x1b8c021808d0dca 0x10e33f800b0d4e 0xd9408e83110df5 0x3dc07e85cb0b56) (w 0x10d41c680ad01aa 0x9426086c10bce 0x1b7402c800b0d4e 0x26a046c0430cfe)) (q (w 0x203c353409b8382 0x60c240409d8016 0x13fc0e0845b0c26 0x53401a80a88197) (w 0x4c40c282790486 0x2c01280cb0006 0x70402c80ab0066 0x26c0ba84ff0366))) (q (q (w 0x12fc33f808d013a 0x9411b40358086 0xd601a80430dba 0x23600585b30d4d) (w 0x51404dc4a90cd5 0xd404e808d081e 0xd633f800b0d4e 0x2bc12187cb01f5)) (q (w 0x3dc04e80610cd6 0x19fc021820b0b96 0x62408d4035806a 0x10e10d813f03de) (w 0x1861c088ef04ed 0x23c04c877f0149 0x164054408d81d6 0x1394230868c8133)))) (q (q (q (w 0x2ae27884b7033a 0xffc196824902f1 0x1a3407984630882 0x12dc29683050a36) (w 0x183a057c2f709e2 0x249c0e140cb8016 0x6b431b408f811e 0x172c0738203011e)) (q (w 0x274012808d0d82 0xe342f380cb006a 0x3be36e800b0d4e 0x1ca040c0590101) (w 0xbfc12581bb00be 0x19c402683010606 0x20434683190152 0x41202fc4b700b2))) (q (q (w 0x2b4047805f00c2 0x2c41a8405f80b2 0x8d409c830f05a2 0x20040ff823b076e) (w 0x15fc2c4854d0ac6 0xd9408e81a90b16 0x99c1b1828880c3 0x16ac33881b111ae)) (q (w 0x1842e580f50152 0x179c07786d30d26 0x16405680d5011e 0x17c3718435040a) (w 0xd412d809d0196 0x9436086dd076a 0x7f406486ec80bf 0xd0c070828d0c6e))))))) (q (q (q (q (q (q (w 0x172c13a83810bce 0x234437184b7107a 0x94360805f035a 0x17e36e8035013a) (w 0x5fc0d9800300e9 0x274065800b00b2 0x9cc346406180be 0x2bc120812904be)) (q (w 0x45c3b640738156 0x8e43f040758406 0x235c14c804d0266 0x14a4061404d8652) (w 0x18c083805b0b16 0x19c403d405b819a 0x3b419981d300b6 0x4840138083009a))) (q (q (w 0xb3403a807d00fe 0x4ec0ab83b70aae 0x15c12985e7071a 0x157c26589250b56) (w 0x1dc31285470a56 0x172c073820306ca 0x1a9c1da86d30d26 0x18401a84750016)) (q (w 0x1cc37180250d82 0x9e04e80cb00be 0x184012862d0d81 0x17c03986e3040a) (w 0x16e01a809d0196 0xca402e86710149 0x16ac0d180f500ae 0x16c2a3862304ce)))) (q (q (q (w 0x81404685e701c2 0x18403986e3004e 0x17c0658035013a 0xd62338860804f) (w 0x124c1ff86710249 0xdcc21584f311ae 0x204c131405b810a 0x1cc41b183bf075e)) (q (w 0x19c439e88d70532 0x1b9402d86e30132 0x3fc10185ab0942 0x2b4360867f01aa) (w 0x2c3538085001a 0x7b42e580590dba 0x3606580270d6a 0x24ac04c82990ce1))) (q (q (w 0x32c00680590366 0x1bc2006c0270d6a 0x80202ec371064a 0x1740938731056e) (w 0x1cc419b405d8202 0x16ac07f84fd0322 0x18604286c080bf 0x18e013801d0d69)) (q (w 0x1ad2030c8d100c1 0x18435a405b80b6 0x1b74065805b0dc6 0x1d6013809d001a) (w 0x9ec16981810389 0x404121850104fa 0x32c02d80750cfe 0x27400680270d6a))))) (q (q (q (q (w 0x174030867e80b7 0x16c07f827f0dc6 0x27401386b5001a 0x25202dc0630dba) (w 0x9741d78547051a 0xb6c11684e507ee 0xf04095813508c2 0x45c360832709fa)) (q (w 0x80c06b80250d82 0x19fc0d580cb00e6 0x2e42f3800d0202 0x1ad402d809d0b96) (w 0x1cf4398400d804e 0x9c35a809d001a 0x27402d84fd0022 0x16c02f80270d6a))) (q (q (w 0x3601386b5013a 0x3e403283791199 0x27402d84fd001a 0x2b2006c0270d6a) (w 0x2c014401180aa 0x1560508682804f 0x9a02dc0a10d01 0x176006871d0f06)) (q (w 0x72202fc0a10ced 0x1aea030c00d094a 0x12841ed4063804a 0x1ce060883d00cb) (w 0x1d2c08b84310ea9 0x12e401285e50d7e 0x96c10180730dc2 0x18600680c100c2)))) (q (q (q (w 0x76a039c93300b5 0x15d425840759266 0x1cc03a883d00ef 0x18600680610182) (w 0x141c06d87890b3d 0x18407380e500b6 0x16e013800d00ba 0x10d41eb876b0239)) (q (w 0x724060821f00be 0x18a02ec00d06b2 0x1c7406088d1094a 0x17c25286c880bf) (w 0x9c006871d00ba 0x12942e0405b80b6 0x3438e85c70016 0x17e01281c680bb))) (q (q (w 0x16e028805b00b9 0x4202ec0a10cf9 0x128439d401181fe 0xf40064061876a) (w 0x14440bd407380b6 0x82c05d822880eb 0x1d61ac800d00ea 0x1d405084090451)) (q (w 0x1cc02d8359001a 0x1ee060800c80eb 0x1f636484a70cd1 0x9c44688d100c9) (w 0x1cc03a805b001a 0x14cc00c402780f6 0x9c03086a48033 0x9e02d800d0016)))))) (q (q (q (q (q (w 0x66a030c5710019 0x1c742e381e511ee 0x196013805b001a 0x1cc02d806100bd) (w 0x9e01385c900ca 0x196202dc0a10019 0x31c12687170946 0x1a041c088ef0e92)) (q (w 0x16e013800d00b6 0x34202fc0eb1019 0x1d2438e88ef049a 0x1c7406384ef0d9e) (w 0x1860138381001a 0x1d22032c275004d 0x1942eb8073849a 0x9c251817311de))) (q (q (w 0x1ec0308051035a 0x13bc063406180b6 0xe0438e80df00cb 0x194039866e80eb) (w 0xe0403088ef00ea 0x932030c00d004e 0x4ea032c33d11ae 0xb7c0aa83b30032)) (q (w 0x157c2a685310ad2 0x17a41c683b70ace 0x10e4032836300be 0x3a418883fd086e) (w 0x2c0c682690b5a 0x1b3420086d7035a 0x6608b800d0e3a 0x76c00c84a70cd9)))) (q (q (q (w 0x1ec02880610d9a 0x16c00680270e3a 0x1ce403282a88033 0x6436f8381018e) (w 0x3401e800d004e 0x20d42b988ae8033 0x10d408b859f0862 0x28432c822904d2)) (q (w 0x340e484010072 0x1ec0288019004e 0x2c25280288073 0x6401c88d100c6) (w 0x2e006871d00f6 0x151c311819f0b51 0x9435f80c10c5a 0x144005805d040a))) (q (q (w 0x7400c8027001a 0x247c006400b804e 0x50c339400b8016 0x6609b81ea801b) (w 0x19ba006c00d0d51 0x19ca013c65f0116 0x6d201cc6830116 0x77c42c403d86fa)) (q (w 0x1a7a02ec0b300b7 0xa1a02fc6c50116 0x22c0714061881e 0x7d4431803080e7) (w 0x16405b811b0d4a 0x1d61fb8031827e 0x1ee35780690d41 0x2dc34f407580ea))))) (q (q (q (q (w 0x2c20184750442 0x1fc042805080ff 0x2a03ac07508ea 0x235a03ac0750c06) (w 0x48c03c817702ba 0x22c05f884502ce 0xfdc0f4807500b2 0x1440e886a880eb)) (q (w 0x1d410786a480ff 0x16402e407580f6 0x11d41fb87930d3e 0x1d4012800b0806) (w 0x1d4201806280bb 0xf2a02ec05d0016 0x12ac307800b0026 0x14435286a10016))) (q (q (w 0x16410e805a8027 0x4e034801280b7 0x18e005808b0399 0x2a009c01300a1) (w 0x69c2d04075892e 0xa3420a80110b82 0x54c10285470762 0x7e43544011886a)) (q (w 0x1aac34f84750022 0x75a008c05100ea 0x1aac0088673032a 0x4c02e805100ea) (w 0x18c059805a8023 0x126c01280510022 0x1140ad40118016 0x5fc02180010112)))) (q (q (q (w 0xfc2009c21b027e 0x29a01bc141006e 0xec2ee4043810e 0x6fc488403b8cbe) (w 0x6f201dc03b016e 0x4fc018803302a6 0x5a4070805f004e 0x87402c82050076)) (q (w 0x88c14c80788063 0x87402c82a5017e 0x7d417a88d68067 0x4c355811b006a) (w 0x197c3548075027e 0x16410e80310066 0xd3c1f48011004a 0x4e00583e90022))) (q (q (w 0x2c1f4834f0021 0x2c24e80128023 0xc624e800a8027 0xe400380b70d55) (w 0x4c0188011004e 0x2c035800b092e 0x461a78050800f 0xd02003c163000d)) (q (w 0x57a009c00b0116 0x212c00440278116 0x5c04b832f0ade 0x1a40098097004e) (w 0x2c24d85dc8027 0x940c340178026 0xc6012869e804f 0xce00580130c05)))))))) (q (q (q (q (q (q (q (w 0xd6009807f0d49 0x2c009806100d5 0xcc35280750d56 0x1aa01cc0130d52) (w 0x6dc24780f3028e 0x4c00587490ea2 0x1aac019804b0702 0x2c00986a900ea)) (q (w 0x20f4013403b8072 0x1d4355810d0076 0x2c00380510072 0x85a01cc0130d52) (w 0x7cc03a86ab049e 0x7d4076875b005a 0x1d240a880050926 0xcc07c841506a6))) (q (q (w 0xe400986a906e6 0x1d5408b8186800b 0x5c429380d90296 0x24c411f818b002e) (w 0x1aac3af80d309e6 0x142e0820300ea 0xdcc01a807f035a 0x1c01c83b5001a)) (q (w 0x4c35480330016 0x116c0b7869e800b 0x1ac3a6852f0c02 0x188c2a3854902da) (w 0x4c00580070356 0xe4a006c005040a 0x2940fa829900e2 0x342d080f500ae)))) (q (q (q (w 0x4c35285c10066 0x3dc17080a6801b 0x17043398033002f 0x360288013001a) (w 0x1400388d10061 0x19ca006c00d0026 0x1704019800d002e 0x7c4003400d8026)) (q (w 0x10541468031040a 0x40c33985c1000a 0x4c019800d076a 0x94023869e801b) (w 0x14009800706ca 0xc4c2d04017801a 0x69427e84cb06c6 0x45c316816d0a8e))) (q (q (w 0x1c35280250d3e 0x14006820b0016 0x5e009801700a2 0x96c00b822b0061) (w 0x1425f8013000e 0x2c05e816c802f 0x1a1c018402d8026 0x4c0038017005a)) (q (w 0x126c002800d0416 0x3c00440058016 0xcac27e81e70322 0x4c013400d81fe) (w 0x1c0058005080e 0x1e04b833a800b 0x2e002802f0961 0x762007c0050035))))) (q (q (q (q (w 0x140034013800a 0x1400d8672800f 0x22ec45480ec802f 0x1408c401b81ea) (w 0xb600281ce804f 0x102017c00503c1 0x140e54031800a 0xd600281e28067)) (q (w 0x2d201cc0050419 0x1410c403b800a 0x116002826a8083 0xa9a023c0050429) (w 0x14157404b800a 0x16e002826e80af 0xdda02ec0050425 0x141e94061800a))) (q (q (w 0x1ae002840c80c7 0x1b2038c005044d 0x1400f406d800a 0x1d600281d4803f) (w 0x8203cc0050145 0x140244021800a 0x1ee002811e8093 0x68203fc0050211)) (q (w 0x1400a4081800a 0x20e00281b8802b 0x10a002c00504d9 0x36413240438f96) (w 0x125c08540858462 0x22622e8008810f 0x21a03dc07b0059 0x5b2003c4dd000e)))) (q (q (q (w 0x1e00386a709ba 0x1c26e82bd0961 0x63400780070016 0x5ac0964007800e) (w 0x1ebc0108149004e 0xcc414880888017 0x8619e8343091e 0xc5c24883cf0015)) (q (w 0xf43d382a108ba 0x2e20780250042 0x128400340218d96 0x9e24d867e800f) (w 0xf63e580c511ad 0x1d4043c0450259 0x9446b833d0926 0x236088866a8113))) (q (q (w 0x1a047c49b0db9 0x14c054400780d2 0x125c003802880a7 0x3c402140078942) (w 0x94043802c8087 0x256007867e810f 0x14a04cc3e90325 0x264353805910de)) (q (w 0xb94018822e80a7 0x17b204cc0ed067a 0x1e2a029c05307d2 0x1c202dc0ed00b6) (w 0x96c019807b04ae 0x93c00c405380a6 0x58401a40198066 0x7ac015824100fe)))))) (q (q (q (q (q (w 0x17402d813d03de 0x6600c803300f6 0x1c1c054803701d9 0x1d402b8059043a) (w 0x14c36780010026 0x22c3074013800e 0x64367402b8026 0x660128007065a)) (q (w 0x4c089807f0059 0x96c00c813f03d6 0x4e015803300a6 0x95c02781610101) (w 0x7bc0f5824100fe 0x4c37286cb027e 0x1c029802b0066 0x3c34140138182))) (q (q (w 0xae00380130033 0x232c0fe8115005d 0xb621a8569105e 0x22c00980270ce5) (w 0x4e060800f0056 0x1c35c809f0dc1 0x1a9400586a0804f 0x84047400b8026)) (q (w 0x22c253800b0936 0x2340098027003e 0x2e01380770116 0x262010c1dd0c1d) (w 0xcbc2c1886f065a 0x127436e86a7007e 0x12a40128027097e 0x2e013800b0042)))) (q (q (q (w 0x2c335808b0dd5 0x217c03e400b804e 0x2e013800b0e3a 0xfac02680610d79) (w 0x201404881050596 0x235c3848331018a 0x1a940f587070f96 0x24c04b80790482)) (q (w 0x1c404380450046 0x3c020803b0072 0x44010c0130066 0x412008c00b004e) (w 0x2bc025803d009a 0x24c12080110dba 0xec0388087008a 0xd14019800f0082))) (q (q (w 0x4c013800b0042 0x1401e80868023 0x1c7449980218076 0x9c00580330022) (w 0x247c307400b8026 0x437080690072 0x892008c0070016 0x245439e81df0332)) (q (w 0x594184402381f2 0xcfc22982b50906 0x118416d86ff04aa 0x13f400680b9026a) (w 0x241ce81df001e 0x9400989150e7a 0x3e0458602801b 0xefc13840278022))))) (q (q (q (q (w 0x4bc0258241000a 0x1940438045019e 0x22c01380330072 0x2c00883b50046) (w 0x91c00640278026 0x342078004801b 0x223436e824705b6 0x8c013873d0012)) (q (w 0x4c008800b122a 0x401c4005804a 0x1c00c400b800e 0x12c4267887a801b) (w 0x1423a8089005e 0x1b9400980070002 0x1c12d866f093a 0x1872007c00f0003))) (q (q (w 0x22ec00d80d50b76 0x1c1c23e80ed0b3a 0xb424980310ae6 0x7c1b1843500da) (w 0x1c7449980890cca 0x1bc331866b080a 0x94009808b00a2 0x60008005001e)) (q (w 0xa0c03180030489 0x84441840038f16 0xcc002805f002a 0x3e00380250026) (w 0x374035814f0005 0xcb40198933096e 0x82001c013004a 0xc008c0130066)))) (q (q (q (w 0x1a2c0be400388ea 0x1c24120804706aa 0x1140fb8857007a 0xec024808b010e) (w 0xc01c80410106 0x1400080330016 0xd02000c01304b6 0x940fc40038016)) (q (w 0x180c24d800e802b 0x1423a8015003e 0xc00083b500e6 0x151c0424003800e) (w 0x10c01685cf0bd6 0x1c7400f86cf003a 0x2c33786e504c2 0x140d684750d8a))) (q (q (w 0x2e0098025000e 0x3e01281f9003d 0x12fc44680110135 0xa4005800f07d2) (w 0x11d4000800300d2 0x19c2f34011800a 0x20ec0d380d90b56 0x24104882f0a8e)) (q (w 0x8c36085cb0d96 0x4c48a888d0e7a 0x2c0078011004a 0x400284750006) (w 0x22c24d80168003 0xe000800d012a 0x402a808b002d 0x19e425280070006))))))) (w 0x1600080030e3a 0x12000c0010019 0x80031142 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h74 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1507,Z2654,Z3992⟩,⟨Z512,Z1659,Z2907,Z4077⟩,⟨(R u76 Z822 76),(R u101 Z1996 101),Z3300,(R u76 Z822 76)⟩,⟨(R u85 Z1104 85),(R u106 Z2374 106),Z3874,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1541,(R u100 Z2690 100),Z4014⟩,⟨Z564,(R u100 Z1797 100),(R u59 (R u57 Z3011 57) 59),Z4126⟩,⟨Z924,(R u100 Z2049 100),Z3328,Z924⟩,⟨Z1180,Z2420,Z3908,Z1180⟩⟩,⟨⟨(R u76 Z172 76),Z1584,Z2790,Z4034⟩,⟨Z671,(R (R u100 Z1865 100) u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4145⟩,⟨Z972,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3572,Z972⟩,⟨Z1226,(R Z2482 u108 108),Z3951,Z1226⟩⟩,⟨⟨Z291,(R (R Z1629 u28 28) u64 64),Z2840,Z4056⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),Z3247,Z4164⟩,⟨(R Z1036 u92 92),Z2325,Z3761,(R Z1036 u92 92)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2588 u122 122),Z3974,(R (R (R Z1338 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1516,Z2675,Z4000⟩,⟨(R u76 Z541 76),(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4085⟩,⟨(R u21 (R u1 Z836 1) 21),Z2009,Z3304,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),Z2386,Z3878,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1550,(R u37 (R u21 Z2710 21) 37),Z4018⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R u100 Z1801 100),(R u59 (R u57 Z3015 57) 59),Z4131⟩,⟨Z929,(R u100 Z2056 100),Z3458,Z929⟩,⟨Z1197,Z2427,Z3914,Z1197⟩⟩,⟨⟨(R u100 Z177 100),Z1591,Z2795,Z4041⟩,⟨(R Z723 u74 74),(R (R u100 Z1869 100) u108 108),(R (R Z3184 u58 58) u64 64),Z4150⟩,⟨Z983,(R (R Z2219 u108 108) u123 123),Z3616,Z983⟩,⟨Z1231,(R Z2486 u108 108),Z3957,Z1231⟩⟩,⟨⟨(R Z347 u69 69),Z1634,Z2850,Z4061⟩,⟨Z797,(R u101 Z1933 101),(R Z3260 u123 123),Z797⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2358,Z3776,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1384,Z2594,Z3979,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1530,Z2680,Z4004⟩,⟨(R u76 Z545 76),(R u106 (R u100 Z1749 100) 106),(R u121 Z2943 121),Z4096⟩,⟨(R u85 (R u65 Z873 65) 85),Z2031,Z3309,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1156 85),Z2392,Z3885,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1559,(R u101 (R u85 Z2746 85) 101),Z4025⟩,⟨Z621,Z1811,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4136⟩,⟨Z934,(R u121 (R u106 Z2096 106) 121),Z3515,Z934⟩,⟨Z1202,Z2432,Z3940,Z1202⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1598,Z2803,Z4046⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),Z3204,Z4155⟩,⟨(R Z1011 u28 28),(R (R Z2299 u41 41) u61 61),Z3635,(R Z1011 u28 28)⟩,⟨(R u121 Z1274 121),Z2541,Z3962,(R u121 Z1274 121)⟩⟩,⟨⟨Z401,Z1646,Z2856,Z4066⟩,⟨(R u76 Z810 76),(R u101 Z1939 101),Z3292,(R u76 Z810 76)⟩,⟨(R u85 Z1064 85),(R u106 Z2366 106),Z3826,(R u85 Z1064 85)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z2644 u123 123),Z3983,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,Z2684,Z4010⟩,⟨Z550,(R u106 (R u100 Z1753 100) 106),(R u59 (R u57 Z3001 57) 59),Z4101⟩,⟨Z920,(R u100 Z2044 100),Z3317,Z920⟩,⟨(R u85 Z1166 85),Z2414,Z3900,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1572,Z2766,Z4030⟩,⟨(R Z666 u69 69),(R u100 Z1850 100),(R u121 Z3137 121),Z4140⟩,⟨Z968,(R u121 Z2109 121),Z3525,Z968⟩,⟨Z1219,Z2465,Z3944,Z1219⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1605,Z2813,Z4050⟩,⟨Z780,(R u101 Z1895 101),(R Z3209 u122 122),Z4159⟩,⟨Z1018,(R u101 Z2311 101),Z3696,Z1018⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2565 u49 49) u58 58),Z3966,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1654 u92 92),(R Z2881 u64 64),Z4072⟩,⟨(R u76 Z816 76),(R u101 Z1985 101),Z3296,(R u76 Z816 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2370,Z3854,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1481 85),Z2648,Z3987,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1512,Z2658,Z3997⟩,⟨Z530,(R u37 (R u1 Z1666 1) 37),Z2909,Z4078⟩,⟨Z823,(R u101 Z1997 101),Z3301,Z823⟩,⟨(R u85 Z1106 85),Z2375,Z3875,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1543,(R u100 Z2692 100),Z4015⟩,⟨(R u76 Z596 76),(R u100 Z1798 100),(R u59 (R u57 Z3012 57) 59),Z4128⟩,⟨Z925,Z2051,Z3339,Z925⟩,⟨Z1182,Z2421,Z3909,Z1182⟩⟩,⟨⟨(R u100 Z174 100),Z1586,Z2791,Z4035⟩,⟨Z695,(R (R u100 Z1866 100) u108 108),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4146⟩,⟨Z979,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3613,Z979⟩,⟨Z1227,(R Z2483 u108 108),Z3952,Z1227⟩⟩,⟨⟨Z318,(R Z1630 u64 64),Z2841,Z4057⟩,⟨Z791,(R u37 Z1908 37),Z3257,Z4165⟩,⟨(R Z1039 u92 92),Z2329,Z3762,(R Z1039 u92 92)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2589 u122 122),Z3976,(R (R (R Z1340 u74 74) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1519,(R u100 Z2676 100),Z4001⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4086⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3306,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2388,Z3879,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1551,(R u101 (R u85 Z2736 85) 101),Z4019⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1808,Z3052,Z4132⟩,⟨Z930,Z2057,Z3462,Z930⟩,⟨Z1199,Z2428,Z3915,Z1199⟩⟩,⟨⟨(R u76 Z178 76),Z1592,Z2796,Z4042⟩,⟨Z724,(R (R u100 Z1870 100) u108 108),Z3188,Z4151⟩,⟨Z985,(R (R Z2220 u108 108) u123 123),Z3618,Z985⟩,⟨(R u121 Z1265 121),(R Z2487 u108 108),Z3958,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z348 u69 69),Z1635,Z2852,Z4062⟩,⟨(R u76 Z804 76),(R u101 Z1934 101),(R Z3262 u123 123),(R u76 Z804 76)⟩,⟨(R u85 Z1060 85),(R u106 Z2361 106),Z3778,(R u85 Z1060 85)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2630,Z3980,(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1532,(R u100 Z2681 100),Z4006⟩,⟨(R u76 Z546 76),(R u100 Z1750 100),(R u121 Z2944 121),Z4097⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2034 u36 36),Z3310,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1157 85),Z2409,Z3886,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1560,Z2753,Z4026⟩,⟨Z622,Z1817,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4137⟩,⟨Z936,(R u121 (R u106 Z2100 106) 121),Z3517,Z936⟩,⟨Z1213,Z2433,Z3941,Z1213⟩⟩,⟨⟨(R u100 Z183 100),Z1599,Z2804,Z4047⟩,⟨Z776,(R u101 Z1889 101),(R Z3205 u122 122),Z4156⟩,⟨(R Z1014 u28 28),(R u101 Z2304 101),Z3668,(R Z1014 u28 28)⟩,⟨(R u121 Z1277 121),(R (R Z2562 u49 49) u58 58),Z3963,(R u121 Z1277 121)⟩⟩,⟨⟨Z402,Z1647,Z2858,Z4069⟩,⟨Z813,(R u101 Z1940 101),Z3293,Z813⟩,⟨(R u85 Z1065 85),(R u106 Z2367 106),Z3827,(R u85 Z1065 85)⟩,⟨(R Z1393 u123 123),(R Z2645 u123 123),Z3984,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1538,(R u100 Z2685 100),Z4011⟩,⟨Z554,(R u100 Z1754 100),(R u59 (R u57 Z3002 57) 59),Z4102⟩,⟨Z921,Z2045,Z3318,Z921⟩,⟨(R u85 Z1168 85),Z2415,Z3901,(R u85 Z1168 85)⟩⟩,⟨⟨Z139,Z1580,Z2767,Z4031⟩,⟨(R Z668 u69 69),(R u100 Z1854 100),(R u121 Z3143 121),Z4141⟩,⟨Z969,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3564,Z969⟩,⟨Z1220,Z2470,Z3945,Z1220⟩⟩,⟨⟨(R Z270 u5 5),Z1606,Z2837,Z4051⟩,⟨Z781,(R u101 Z1896 101),(R Z3210 u122 122),Z4161⟩,⟨Z1019,(R u101 Z2313 101),Z3733,Z1019⟩,⟨Z1319,(R Z2567 u58 58),Z3968,Z1319⟩⟩,⟨⟨(R Z455 u74 74),(R Z1655 u92 92),(R Z2884 u64 64),Z4074⟩,⟨Z819,(R u101 Z1986 101),Z3297,Z819⟩,⟨(R u21 Z1078 21),Z2371,Z3861,(R u21 Z1078 21)⟩,⟨(R u85 Z1482 85),Z2649,Z3988,(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1513,Z2660,Z3998⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),Z2910,Z4083⟩,⟨Z827,(R u101 Z1998 101),Z3302,Z827⟩,⟨(R u85 Z1107 85),Z2379,Z3876,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z87 u74 74),Z1544,(R u100 Z2693 100),Z4016⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R u100 Z1799 100),(R u59 (R u57 Z3013 57) 59),Z4129⟩,⟨Z927,Z2052,Z3351,Z927⟩,⟨Z1189,Z2425,Z3911,Z1189⟩⟩,⟨⟨(R u76 Z175 76),Z1587,Z2793,Z4037⟩,⟨Z713,(R u100 Z1867 100),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4147⟩,⟨Z980,Z2170,Z3614,Z980⟩,⟨Z1229,(R Z2484 u108 108),Z3953,Z1229⟩⟩,⟨⟨Z331,(R (R Z1631 u28 28) u64 64),Z2842,Z4058⟩,⟨Z792,(R u37 Z1909 37),(R Z3258 u123 123),Z4166⟩,⟨(R Z1040 u92 92),Z2345,Z3763,(R Z1040 u92 92)⟩,⟨Z1341,(R Z2591 u122 122),Z3977,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1527,Z2678,Z4002⟩,⟨(R u76 Z543 76),Z1712,(R u121 Z2941 121),Z4088⟩,⟨(R u85 (R u65 Z862 65) 85),Z2019,Z3307,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),Z2389,Z3880,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z1809,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4133⟩,⟨Z932,Z2061,Z3509,Z932⟩,⟨Z1200,Z2430,Z3916,Z1200⟩⟩,⟨⟨(R u100 Z180 100),Z1595,Z2797,Z4043⟩,⟨Z746,(R u37 Z1875 37),Z3198,Z4152⟩,⟨Z988,(R (R Z2221 u108 108) u123 123),Z3619,Z988⟩,⟨(R u121 Z1268 121),(R u121 Z2516 121),Z3959,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z352 u69 69),Z1640,Z2854,Z4063⟩,⟨(R u76 Z808 76),(R u101 Z1936 101),(R Z3263 u123 123),(R u76 Z808 76)⟩,⟨(R u85 Z1061 85),(R u106 Z2362 106),Z3780,(R u85 Z1061 85)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z2641 u123 123),Z3981,(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1533,Z2682,Z4008⟩,⟨(R u76 Z547 76),(R u100 Z1751 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4098⟩,⟨Z883,(R u100 Z2042 100),Z3314,Z883⟩,⟨(R u85 Z1158 85),Z2411,Z3896,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1561,Z2764,Z4027⟩,⟨Z645,(R u100 Z1847 100),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4138⟩,⟨Z945,(R u121 Z2102 121),Z3521,Z945⟩,⟨Z1215,Z2435,Z3942,Z1215⟩⟩,⟨⟨(R u76 Z184 76),Z1600,Z2806,Z4048⟩,⟨Z777,(R u101 Z1890 101),(R Z3206 u122 122),Z4157⟩,⟨(R Z1015 u28 28),(R u101 Z2307 101),Z3670,(R Z1015 u28 28)⟩,⟨Z1288,(R (R Z2563 u49 49) u58 58),Z3964,Z1288⟩⟩,⟨⟨Z405,Z1648,Z2859,Z4070⟩,⟨(R u76 Z814 76),(R u101 Z1941 101),Z3294,(R u76 Z814 76)⟩,⟨(R u85 Z1066 85),(R u106 Z2368 106),Z3829,(R u85 Z1066 85)⟩,⟨(R u85 Z1475 85),(R Z2646 u123 123),Z3985,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1539,(R u100 Z2687 100),Z4012⟩,⟨Z557,(R u106 Z1756 106),(R u59 (R u57 Z3003 57) 59),Z4124⟩,⟨Z922,Z2046,Z3321,Z922⟩,⟨(R u85 Z1170 85),Z2416,Z3902,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1582,Z2768,Z4032⟩,⟨(R Z669 u69 69),(R u100 Z1856 100),(R u121 Z3144 121),Z4143⟩,⟨Z970,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3566,Z970⟩,⟨Z1221,Z2471,Z3946,Z1221⟩⟩,⟨⟨Z284,(R Z1627 u28 28),Z2838,Z4052⟩,⟨Z785,(R u101 Z1898 101),Z3211,Z4162⟩,⟨Z1027,(R u101 Z2316 101),Z3756,Z1027⟩,⟨(R (R Z1336 u92 92) u122 122),Z2579,Z3971,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z465,(R Z1657 u92 92),(R Z2885 u64 64),Z4075⟩,⟨(R u76 Z820 76),(R u101 Z1987 101),Z3298,(R u76 Z820 76)⟩,⟨(R u21 Z1080 21),(R u106 Z2372 106),Z3866,(R u21 Z1080 21)⟩,⟨Z1500,Z2651,Z3990,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1515,Z2662,Z3999⟩,⟨(R u76 Z539 76),(R u101 (R u65 Z1698 65) 101),Z2911,Z4084⟩,⟨Z830,(R u101 Z2000 101),Z3303,Z830⟩,⟨(R u85 Z1108 85),Z2382,Z3877,(R u85 Z1108 85)⟩⟩,⟨⟨Z88,Z1546,Z2695,Z4017⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R u100 Z1800 100),(R u59 (R u57 Z3014 57) 59),Z4130⟩,⟨Z928,(R u100 Z2054 100),Z3380,Z928⟩,⟨Z1193,Z2426,Z3913,Z1193⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1588,Z2794,Z4040⟩,⟨(R Z719 u74 74),(R (R u100 Z1868 100) u108 108),(R (R Z3182 u61 61) u64 64),Z4149⟩,⟨Z982,(R (R Z2217 u108 108) u123 123),Z3615,Z982⟩,⟨Z1230,Z2485,Z3954,Z1230⟩⟩,⟨⟨Z335,(R (R Z1632 u28 28) u64 64),Z2849,Z4060⟩,⟨Z793,(R u101 Z1932 101),(R Z3259 u123 123),Z4167⟩,⟨(R Z1041 u92 92),(R u106 Z2356 106),Z3764,(R Z1041 u92 92)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z2592 u122 122),Z3978,(R (R Z1362 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1529,(R u100 Z2679 100),Z4003⟩,⟨(R u76 Z544 76),(R (R Z1734 u36 36) u42 42),(R u121 Z2942 121),Z4089⟩,⟨(R u85 (R u65 Z868 65) 85),Z2025,Z3308,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1131 21),Z2391,Z3881,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1556,(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨Z618,Z1810,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4134⟩,⟨Z933,(R u121 (R u106 Z2093 106) 121),Z3510,Z933⟩,⟨Z1201,Z2431,Z3917,Z1201⟩⟩,⟨⟨(R u76 Z181 76),Z1597,Z2802,Z4045⟩,⟨Z756,(R u37 Z1879 37),Z3200,Z4153⟩,⟨Z989,(R u44 Z2229 44),Z3620,Z989⟩,⟨(R u121 Z1271 121),Z2537,Z3960,(R u121 Z1271 121)⟩⟩,⟨⟨Z353,Z1642,Z2855,Z4064⟩,⟨(R u76 Z809 76),(R u101 Z1937 101),Z3291,(R u76 Z809 76)⟩,⟨(R u85 Z1062 85),Z2365,Z3783,(R u85 Z1062 85)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z2642 u123 123),Z3982,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z1536,(R u100 Z2683 100),Z4009⟩,⟨(R u76 Z548 76),(R u106 (R u100 Z1752 100) 106),(R u59 (R u57 Z3000 57) 59),Z4100⟩,⟨Z898,(R u100 Z2043 100),Z3316,Z898⟩,⟨(R u85 Z1159 85),Z2413,Z3897,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1563,Z2765,Z4029⟩,⟨Z651,(R u100 Z1848 100),(R u121 Z3132 121),Z4139⟩,⟨Z967,(R u121 Z2106 121),Z3524,Z967⟩,⟨Z1217,(R Z2459 u64 64),Z3943,Z1217⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1603,Z2811,Z4049⟩,⟨Z779,(R u101 Z1891 101),(R Z3207 u122 122),Z4158⟩,⟨Z1016,(R u101 Z2310 101),Z3689,Z1016⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2564 u49 49),Z3965,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z443 65),Z1652,(R Z2880 u64 64),Z4071⟩,⟨(R u76 Z815 76),Z1957,Z3295,(R u76 Z815 76)⟩,⟨(R u85 Z1069 85),Z2369,Z3830,(R u85 Z1069 85)⟩,⟨(R u85 Z1478 85),Z2647,Z3986,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1540,(R u100 Z2689 100),Z4013⟩,⟨Z558,(R u100 Z1796 100),(R u59 (R u57 Z3010 57) 59),Z4125⟩,⟨Z923,(R u100 Z2048 100),Z3322,Z923⟩,⟨(R u85 Z1171 85),Z2418,Z3903,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1583,Z2771,Z4033⟩,⟨(R Z670 u69 69),(R u100 Z1860 100),Z3158,Z4144⟩,⟨Z971,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3570,Z971⟩,⟨Z1223,Z2477,Z3948,Z1223⟩⟩,⟨⟨Z285,(R (R Z1628 u28 28) u64 64),Z2839,Z4055⟩,⟨Z786,(R u101 Z1901 101),(R (R Z3235 u61 61) u64 64),Z4163⟩,⟨Z1031,(R u101 Z2320 101),Z3759,Z1031⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z2583,Z3972,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩⟩,⟨⟨Z476,(R Z1658 u92 92),Z2906,Z4076⟩,⟨(R u76 Z821 76),(R u101 Z1995 101),Z3299,(R u76 Z821 76)⟩,⟨(R u85 Z1103 85),(R u106 Z2373 106),Z3873,(R u85 Z1103 85)⟩,⟨Z1504,Z2652,Z3991,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
