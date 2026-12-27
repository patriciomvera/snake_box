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
private def s2506352 : Store4 := (node (node (node (node (node (lf 1335431) (lf 15101305051) (lf 15033172003) (lf 1335431)) (node (lf 303139) (lf 16712016101) (lf 16644595832) (lf 303139)) (node (lf 8855234388183685070992) (lf 2040040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430036103) (lf 3293515) (lf 14430036103) (lf 14430036103))) (node (node (lf 1122439) (lf 140202833862871) (lf 100066832859176) (lf 1122439)) (node (lf 127005875314855) (lf 139104396091597) (lf 138553498501216) (lf 127005875314855)) (node (lf 68723839311931) (lf 2089087) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794255) (lf 3449251) (lf 1794255) (lf 1794255))) (node (node (lf 14429905047) (lf 1153045214430625952) (lf 15435874356) (lf 14429905047)) (node (lf 1532077) (lf 140203773452463) (lf 16913358972) (lf 1532077)) (node (lf 140200686117051) (lf 141304358904033) (lf 140200686117051) (lf 140200686117051)) (node (lf 62128917192783) (lf 11274616860) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 18144022470673) (lf 1071983720075411622) (lf 125357211287616) (lf 18144022470673)) (node (lf 16040583343) (lf 1728691) (lf 16040583343) (lf 16040583343)) (node (lf 141300197728433) (lf 3522845) (lf 141300197728433) (lf 141300197728433)) (node (lf 14698602707) (lf 117658348077086) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 11208302727) (lf 16980386013) (lf 15435874339) (lf 11208302727)) (node (lf 1466531) (lf 136905372803241) (lf 125358687682646) (lf 1466531)) (node (lf 20670021685) (lf 17114816731) (lf 20670021685) (lf 20670021685)) (node (lf 127008023044231) (lf 3408225) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1155085) (lf 122610245099679) (lf 123156577386536) (lf 1155085)) (node (lf 8486322024707362447522) (lf 139104127590573) (lf 131956697071716) (lf 8486322024707362447522)) (node (lf 68723839311901) (lf 1153061709118554334) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832771277) (lf 3441021) (lf 14832771277) (lf 14832771277))) (node (node (lf 963870386419851398) (lf 1603340847951945764) (lf 16912449588) (lf 963870386419851398)) (node (lf 1532067) (lf 1974385) (lf 139654083887216) (lf 1532067)) (node (lf 140200551866551) (lf 141304224751841) (lf 140200551866551) (lf 140200551866551)) (node (lf 16174948559) (lf 14362001436) (lf 16174948559) (lf 16174948559))) (node (node (lf 35736342732817) (lf 62129454227497) (lf 136352327729216) (lf 35736342732817)) (node (lf 35737416572945) (lf 991319) (lf 35737416572945) (lf 35737416572945)) (node (lf 1597507) (lf 3326251) (lf 1597507) (lf 1597507)) (node (lf 1761367) (lf 11274616867) (lf 1761367) (lf 1761367)))) (node (node (node (lf 13355901063) (lf 1826911) (lf 16107462768) (lf 13355901063)) (node (lf 125905692598437) (lf 1958123) (lf 136353804124246) (lf 125905692598437)) (node (lf 1499191) (lf 208915598770236) (lf 1499191) (lf 1499191)) (node (lf 127556637982856) (lf 3539297) (lf 127556637982856) (lf 127556637982856))) (node (node (lf 927837191354318991) (lf 8265145767599913156766) (lf 138549740404776) (lf 927837191354318991)) (node (lf 10920940892388331913224) (lf 69826572574823) (lf 15772467302) (lf 10920940892388331913224)) (node (lf 105565801365676) (lf 1148555359906676926) (lf 105565801365676) (lf 105565801365676)) (node (lf 14027448519) (lf 3383707) (lf 14027448519) (lf 14027448519))) (node (node (lf 50029859676187) (lf 1062977070778040484) (lf 126456051843126) (lf 50029859676187)) (node (lf 15906250925) (lf 9445818464107210014896) (lf 15906250925) (lf 15906250925)) (node (lf 9371810785588751483038) (lf 141303956250849) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16174948557) (lf 16107044892) (lf 16174948557) (lf 16174948557))) (node (node (lf 10805829777) (lf 136905372803303) (lf 14362894422) (lf 10805829777)) (node (lf 106114751783081) (lf 1040439) (lf 106114751783081) (lf 106114751783081)) (node (lf 1859779) (lf 3506485) (lf 1859779) (lf 1859779)) (node (lf 122060220711062) (lf 12214255651) (lf 122060220711062) (lf 122060220711062)))) (node (node (node (lf 9731907719) (lf 69825498701855) (lf 16912769148) (lf 9731907719)) (node (lf 1368103) (lf 68727060930661) (lf 126458870415456) (lf 1368103)) (node (lf 104465886920854) (lf 1153060609606910172) (lf 104465886920854) (lf 104465886920854)) (node (lf 1695949) (lf 3539301) (lf 1695949) (lf 1695949))) (node (node (lf 12282224791) (lf 141302345490593) (lf 1597492) (lf 12282224791)) (node (lf 1044931881915941000) (lf 132507192058031) (lf 139653412798566) (lf 1044931881915941000)) (node (lf 35738356211743) (lf 141304359002305) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040714439) (lf 136349106503696) (lf 16040714439) (lf 16040714439))) (node (node (lf 10478164998020239958028) (lf 1071984270166999238) (lf 138550679928886) (lf 10478164998020239958028)) (node (lf 11879702695) (lf 2056403) (lf 11879702695) (lf 11879702695)) (node (lf 1441187619047604256) (lf 9482761497348356702400) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 132506252353681) (lf 10940039198) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 15100813457) (lf 136904835915945) (lf 15436636262) (lf 15100813457)) (node (lf 132503030833321) (lf 2039929) (lf 132503030833321) (lf 132503030833321)) (node (lf 1876165) (lf 3473729) (lf 1876165) (lf 1876165)) (node (lf 14832853147) (lf 1335363) (lf 14832853147) (lf 14832853147))))) (node (node (node (node (lf 1597575) (lf 139103322218715) (lf 15033720928) (lf 1597575)) (node (lf 319523) (lf 136904835899561) (lf 16913031292) (lf 319523)) (node (lf 12550856883) (lf 17181909224) (lf 12550856883) (lf 12550856883)) (node (lf 15503777927) (lf 3342667) (lf 15503777927) (lf 15503777927))) (node (node (lf 11342585993) (lf 140202833862863) (lf 105564391079976) (lf 11342585993)) (node (lf 127004935774343) (lf 139104396091565) (lf 139653010145376) (lf 127004935774343)) (node (lf 35738221977629) (lf 1720444884026638398) (lf 35738221977629) (lf 35738221977629)) (node (lf 1794243) (lf 3375485) (lf 1794243) (lf 1794243))) (node (node (lf 118208171532423) (lf 15504023779) (lf 1925172) (lf 118208171532423)) (node (lf 1925293) (lf 140203773255855) (lf 17047576702) (lf 1925293)) (node (lf 106115691372719) (lf 141304358904001) (lf 106115691372719) (lf 106115691372719)) (node (lf 62128917192781) (lf 426012) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 35736342749213) (lf 1908841) (lf 126456722931776) (lf 35736342749213)) (node (lf 16040452239) (lf 137454121795762) (lf 16040452239) (lf 16040452239)) (node (lf 1153027620231151792) (lf 3408169) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1810643) (lf 131951999451166) (lf 1810643) (lf 1810643)))) (node (node (node (lf 13355786375) (lf 139103322218701) (lf 15436374118) (lf 13355786375)) (node (lf 1859747) (lf 16175145129) (lf 126458199326806) (lf 1859747)) (node (lf 20669964324) (lf 17114816699) (lf 20669964324) (lf 20669964324)) (node (lf 8486466157489704943750) (lf 3473761) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 24740957921293) (lf 140202699579599) (lf 126455112319016) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 8855504637150434525356) (lf 136354743648356) (lf 8486322024707295297670)) (node (lf 68723570810909) (lf 1153061709118554302) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906513101) (lf 3506557) (lf 15906513101) (lf 15906513101))) (node (node (lf 1319063) (lf 1603338648727093284) (lf 17046683700) (lf 1319063)) (node (lf 1053944579064430754) (lf 13577312605488242360368) (lf 138555109113976) (lf 1053944579064430754)) (node (lf 140200551833775) (lf 141304224751809) (lf 140200551833775) (lf 140200551833775)) (node (lf 14027448465) (lf 15301640220) (lf 14027448465) (lf 14027448465))) (node (node (lf 53328528777233) (lf 132506789404901) (lf 138551351017536) (lf 53328528777233)) (node (lf 62126769446953) (lf 991287) (lf 62126769446953) (lf 62126769446953)) (node (lf 1614019) (lf 3391797) (lf 1614019) (lf 1614019)) (node (lf 122060220809414) (lf 11275624488) (lf 122060220809414) (lf 122060220809414)))) (node (node (node (lf 13356032135) (lf 69825498701911) (lf 16643981347) (lf 13356032135)) (node (lf 94569275629730) (lf 1925347) (lf 138552827412566) (lf 94569275629730)) (node (lf 104465887019174) (lf 208915598639164) (lf 104465887019174) (lf 104465887019174)) (node (lf 127557309087880) (lf 3391845) (lf 127557309087880) (lf 127557309087880))) (node (node (lf 114910844690577) (lf 9371954918371161129118) (lf 139649252048936) (lf 114910844690577)) (node (lf 792726454291169416) (lf 62129856897071) (lf 131956831289446) (lf 792726454291169416)) (node (lf 138551150198956) (lf 141304359002361) (lf 138551150198956) (lf 138551150198956)) (node (lf 14966989007) (lf 105562780467216) (lf 14966989007) (lf 14966989007))) (node (node (lf 12483543195) (lf 1044961022799544484) (lf 15772074038) (lf 12483543195)) (node (lf 12684992677) (lf 9445818464107209818288) (lf 12684992677) (lf 12684992677)) (node (lf 1581121) (lf 141303956250817) (lf 1581121) (lf 1581121)) (node (lf 132506252353741) (lf 16643981340) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 12953329823) (lf 16175145191) (lf 15033983072) (lf 12953329823)) (node (lf 132504104607919) (lf 843863) (lf 132504104607919) (lf 132504104607919)) (node (lf 1613893) (lf 3522869) (lf 1613893) (lf 1613893)) (node (lf 8120967255) (lf 12215148598) (lf 8120967255) (lf 8120967255)))) (node (node (node (lf 92918464454791) (lf 123710025195735) (lf 17046683683) (lf 92918464454791)) (node (lf 100617059377319) (lf 68727060930605) (lf 15772418144) (lf 100617059377319)) (node (lf 855784546461073558) (lf 1153060609606910140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1679555) (lf 3457393) (lf 1679555) (lf 1679555))) (node (node (lf 14429708439) (lf 1153045214564942032) (lf 14362001460) (lf 14429708439)) (node (lf 10994736881380318609442) (lf 140203907735759) (lf 16108052592) (lf 10994736881380318609442)) (node (lf 69823350956087) (lf 141304358969585) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040845519) (lf 10603446300) (lf 16040845519) (lf 16040845519))) (node (node (lf 8191075032088930599054) (lf 1071984270166999206) (lf 13087801408) (lf 8191075032088930599054)) (node (lf 12819243183) (lf 2056371) (lf 12819243183) (lf 12819243183)) (node (lf 1441187618913386528) (lf 3350935) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8855446076609906966672) (lf 92369580261406) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 15101075617) (lf 15638257833) (lf 1925315) (lf 15101075617)) (node (lf 132504104607917) (lf 17181909224) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430101703) (lf 3506497) (lf 14430101703) (lf 14430101703)) (node (lf 9224371956933029675162) (lf 1597603) (lf 9224371956933029675162) (lf 9224371956933029675162))))) (node (node (node (node (lf 13020446854) (lf 16980353243) (lf 15301640227) (lf 13020446854)) (node (lf 1351843) (lf 15638241449) (lf 17047249022) (lf 1351843)) (node (lf 169328817643556) (lf 17114833147) (lf 169328817643556) (lf 169328817643556)) (node (lf 127008023109831) (lf 3359067) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1187977) (lf 140202833862815) (lf 13087604776) (lf 1187977)) (node (lf 127005875364007) (lf 132507057627309) (lf 126459138850916) (lf 127005875364007)) (node (lf 68723839311925) (lf 141304358756543) (lf 68723839311925) (lf 68723839311925)) (node (lf 1053962173398220994) (lf 3391869) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 118209782210711) (lf 8634112179769926238370) (lf 16107044916) (lf 118209782210711)) (node (lf 1433763) (lf 8855513644349823500462) (lf 136355548954736) (lf 1433763)) (node (lf 140200686117047) (lf 141304358772929) (lf 140200686117047) (lf 140200686117047)) (node (lf 62128917192721) (lf 12885426204) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 53328528793629) (lf 62129454243941) (lf 15772155968) (lf 53328528793629)) (node (lf 62125695688745) (lf 1040505) (lf 62125695688745) (lf 62125695688745)) (node (lf 1153027620231151776) (lf 3457321) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1810629) (lf 136350046027806) (lf 1810629) (lf 1810629)))) (node (node (node (lf 10134610055) (lf 16980353229) (lf 1925283) (lf 10134610055)) (node (lf 1351717) (lf 16712016041) (lf 15772336214) (lf 1351717)) (node (lf 169328817643556) (lf 2072701) (lf 169328817643556) (lf 169328817643556)) (node (lf 127557309087940) (lf 3490145) (lf 127557309087940) (lf 127557309087940))) (node (node (lf 42333143965709) (lf 122609976598687) (lf 15771959336) (lf 42333143965709)) (node (lf 1384489) (lf 9298240007368015970476) (lf 138553766936676) (lf 1384489)) (node (lf 139101174472891) (lf 1153061709118423230) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906480325) (lf 3539325) (lf 15906480325) (lf 15906480325))) (node (node (lf 10738647176) (lf 130307766132933) (lf 13087719478) (lf 10738647176)) (node (lf 11879686309) (lf 13577312604388730732592) (lf 139654620758136) (lf 11879686309)) (node (lf 140200551833759) (lf 141304224686305) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709085573265) (lf 15435874332) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 53330676293661) (lf 136904835916005) (lf 139650862661696) (lf 53330676293661)) (node (lf 62125695639569) (lf 1040487) (lf 62125695639569) (lf 62125695639569)) (node (lf 1630403) (lf 3424565) (lf 1630403) (lf 1630403)) (node (lf 122060220809366) (lf 426019) (lf 122060220809366) (lf 122060220809366)))) (node (node (node (lf 7305658333200028598407) (lf 53332690001951) (lf 16644333688) (lf 7305658333200028598407)) (node (lf 125355601207458) (lf 2056427) (lf 139652339056726) (lf 125355601207458)) (node (lf 104465887019158) (lf 1711436585126035516) (lf 104465887019158) (lf 104465887019158)) (node (lf 127557309071496) (lf 3424613) (lf 127557309071496) (lf 127557309071496))) (node (node (lf 7674566190327676371080) (lf 1843297) (lf 12214255668) (lf 7674566190327676371080)) (node (lf 1044928033423917192) (lf 140203907735783) (lf 136354877866086) (lf 1044928033423917192)) (node (lf 1564735) (lf 141304359002353) (lf 1564735) (lf 1564735)) (node (lf 16040730831) (lf 117657408552976) (lf 16040730831) (lf 16040730831))) (node (node (lf 14631256219) (lf 1062975421309026468) (lf 131953610063926) (lf 14631256219)) (node (lf 15906218149) (lf 9445818464106941382832) (lf 15906218149) (lf 15906218149)) (node (lf 11806208975238779502624) (lf 141303956119745) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709085556881) (lf 16912449564) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 15100813471) (lf 132506789404841) (lf 15302418532) (lf 15100813471)) (node (lf 106114751766697) (lf 843831) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679557) (lf 3375425) (lf 1679557) (lf 1679557)) (node (lf 1558297154291458074) (lf 12885426211) (lf 1558297154291458074) (lf 1558297154291458074)))) (node (node (node (lf 9731907719) (lf 140202833862875) (lf 17046986878) (lf 9731907719)) (node (lf 127005338443943) (lf 139104396091621) (lf 131956428636256) (lf 127005338443943)) (node (lf 12819341499) (lf 1153060609606779068) (lf 12819341499) (lf 12819341499)) (node (lf 1794253) (lf 3482023) (lf 1794253) (lf 1794253))) (node (node (lf 12282159239) (lf 1153045214564941984) (lf 15033172020) (lf 12282159239)) (node (lf 1433773) (lf 140203907735727) (lf 16643981419) (lf 1433773)) (node (lf 35738356146207) (lf 141304358969569) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040714383) (lf 286748) (lf 16040714383) (lf 16040714383))) (node (node (lf 8191210140077751713934) (lf 1044962122311188646) (lf 117660629778496) (lf 8191210140077751713934)) (node (lf 16040468655) (lf 1859795) (lf 16040468655) (lf 16040468655)) (node (lf 106115691421873) (lf 3416479) (lf 106115691421873) (lf 106115691421873)) (node (lf 1761491) (lf 105563719991326) (lf 1761491) (lf 1761491))) (node (node (lf 123708011454609) (lf 136905372803301) (lf 16107724912) (lf 123708011454609)) (node (lf 132504104607913) (lf 17181909224) (lf 132504104607913) (lf 132504104607913)) (node (lf 13893165191) (lf 3522881) (lf 13893165191) (lf 13893165191)) (node (lf 1810525) (lf 14362001443) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 10134560903) (lf 15101305037) (lf 15302156388) (lf 10134560903)) (node (lf 1368227) (lf 16712081641) (lf 123159664394326) (lf 1368227)) (node (lf 169328817643556) (lf 16980599003) (lf 169328817643556) (lf 169328817643556)) (node (lf 127007486173319) (lf 3318163) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1384585) (lf 140202699612375) (lf 117659019165736) (lf 1384585)) (node (lf 127005875298439) (lf 139104127590605) (lf 15772450916) (lf 127005875298439)) (node (lf 68723839311917) (lf 140203773386943) (lf 68723839311917) (lf 68723839311917)) (node (lf 14027432133) (lf 3416479) (lf 14027432133) (lf 14027432133))) (node (node (lf 118209782145159) (lf 1876069) (lf 16643981364) (lf 118209782145159)) (node (lf 1532079) (lf 9372026984762365821102) (lf 138554572243056) (lf 1532079)) (node (lf 140200686117039) (lf 141304224751857) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101206735) (lf 1597468) (lf 15101206735) (lf 15101206735))) (node (node (lf 53330676293663) (lf 66527500754985) (lf 131954281152576) (lf 53330676293663)) (node (lf 62126769446957) (lf 991335) (lf 62126769446957) (lf 62126769446957)) (node (lf 1153027620231053472) (lf 3309867) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14765670596) (lf 139648580960286) (lf 14765670596) (lf 14765670596)))) (node (node (node (lf 11208417415) (lf 1135030266232520908) (lf 16107044899) (lf 11208417415)) (node (lf 55528894308389) (lf 1941739) (lf 131955757547606) (lf 55528894308389)) (node (lf 169328817643556) (lf 208915598770268) (lf 169328817643556) (lf 169328817643556)) (node (lf 114362498449544) (lf 3514795) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 87420906365063) (lf 140202699579551) (lf 136350717116456) (lf 87420906365063)) (node (lf 10920940892388331929636) (lf 9298226494919463764140) (lf 139653278580836) (lf 10920940892388331929636)) (node (lf 139101174472877) (lf 1153061708313116862) (lf 139101174472877) (lf 139101174472877)) (node (lf 1695823) (lf 3359103) (lf 1695823) (lf 1695823))) (node (node (lf 32437673631771) (lf 1062977070778040516) (lf 117659958689846) (lf 32437673631771)) (node (lf 12685025453) (lf 9445818464107210014928) (lf 139654889193596) (lf 12685025453)) (node (lf 140200551768223) (lf 141304224555201) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101206733) (lf 1925148) (lf 15101206733) (lf 15101206733))) (node (node (lf 53330676293649) (lf 15638257893) (lf 14362001475) (lf 53330676293649)) (node (lf 62126769446929) (lf 1040471) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 3473717) (lf 1728707) (lf 1728707)) (node (lf 118211594469526) (lf 1335348) (lf 118211594469526) (lf 118211594469526)))) (node (node (node (lf 1122313) (lf 53332689936415) (lf 16912449571) (lf 1122313)) (node (lf 125355869642914) (lf 1941613) (lf 125359358771296) (lf 125355869642914)) (node (lf 100617260679318) (lf 1711436585126035516) (lf 100617260679318) (lf 100617260679318)) (node (lf 12175328519692063703106) (lf 3457381) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10671546503) (lf 12986944728738600452128) (lf 12885426228) (lf 10671546503)) (node (lf 1044931881915957384) (lf 132507192058063) (lf 138553901154406) (lf 1044931881915957384)) (node (lf 35738356244511) (lf 141304359002337) (lf 35738356244511) (lf 35738356244511)) (node (lf 14027448463) (lf 131951059927056) (lf 14027448463) (lf 14027448463))) (node (node (lf 10478164998020239958042) (lf 1892455) (lf 136351656640566) (lf 10478164998020239958042)) (node (lf 15906349229) (lf 2056419) (lf 15906349229) (lf 15906349229)) (node (lf 1441187619047702560) (lf 141303419248833) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16175079633) (lf 17046683676) (lf 16175079633) (lf 16175079633))) (node (node (lf 12953329809) (lf 16712016103) (lf 15435874371) (lf 12953329809)) (node (lf 97318390276241) (lf 712759) (lf 97318390276241) (lf 97318390276241)) (node (lf 15369609413) (lf 3408193) (lf 15369609413) (lf 15369609413)) (node (lf 14967087323) (lf 12886237248) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 11342520455) (lf 123710025162959) (lf 11274715176) (lf 11342520455)) (node (lf 100616656707719) (lf 132507057823949) (lf 136354475212896) (lf 100616656707719)) (node (lf 1548349) (lf 1139548160517701820) (lf 1548349) (lf 1548349)) (node (lf 1695939) (lf 3539313) (lf 1695939) (lf 1695939))) (node (node (lf 14429642887) (lf 1153045214564843680) (lf 15301640244) (lf 14429642887)) (node (lf 1417379) (lf 140203773452495) (lf 16644923512) (lf 1417379)) (node (lf 69823350956063) (lf 141304358969537) (lf 69823350956063) (lf 69823350956063)) (node (lf 1712209) (lf 1335324) (lf 1712209) (lf 1712209))) (node (node (lf 1318945) (lf 1071984270166769830) (lf 123158187999296) (lf 1318945)) (node (lf 16040452263) (lf 1859763) (lf 16040452263) (lf 16040452263)) (node (lf 106115691323553) (lf 3547567) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794259) (lf 13087522846) (lf 1794259) (lf 1794259))) (node (node (lf 1008911880453079184) (lf 16175145189) (lf 16643981379) (lf 1008911880453079184)) (node (lf 132503030800529) (lf 2097401) (lf 132503030800529) (lf 132503030800529)) (node (lf 15503909063) (lf 3547567) (lf 15503909063) (lf 15503909063)) (node (lf 68725987057693) (lf 14362632278) (lf 68725987057693) (lf 68725987057693))))))
set_option maxRecDepth 65536 in
private def p2506352 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1346031813902ad 0x5060a081470195 0xe4a269c3450481 0x8ac0f54393874e) (w 0x135e1d383a489ab 0xc1418c44d98712 0xee01d81ec89b7 0x137610f817b03e1)) (q (w 0x137e1a5834908bd 0x137c250835508d5 0x1386039804c89bf 0x138e18283390639) (w 0x11aa272c3a706ed 0x11b2273c33f0666 0x11b627384cf0696 0xc72273c1d70475))) (q (q (w 0x9dc18044e9860a 0x13b61a2823c89d7 0x11a21b6c3a106d9 0x11b426584cd0672) (w 0x13be0a6811888db 0x93a278c14d0229 0xe3c1c644f3850a 0xe3e272836a871b)) (q (w 0x8da082c10502aa 0xe2411b4155871a 0x13d60bf81ee8713 0xc6a27bc17503cd) (w 0x6040f844f9860a 0xdd61d8837489f7 0xc0a274c33709d1 0x3d406544fd850e)))) (q (q (q (w 0x13fe0eb824081eb 0xe02280c28d0601 0x2ec0cb8367070e 0xe060c0800486cf) (w 0x2ee05d835b06d1 0xea1adc2ef0999 0x69c0c9403b845e 0x33406541a78322)) (q (w 0xda61d3836a819b 0xe1e20a84810009 0x32a240c18103dd 0xdd41d741498292) (w 0xebe1c7815a86eb 0x11721c0c16d0701 0x2d2281c48700f6 0x13ea282c085010e))) (q (q (w 0xb8408b44fb8436 0x13a610484e88a0f 0x142603a8225047d 0xf661ec83df0009) (w 0xfca1efc1ff00b1 0x142e0438089022e 0xea21b6c36d0751 0xdb418943a18742)) (q (w 0xebc087436d821e 0xebe04780eb0753 0x422189c1ff0625 0x1ac11b450d871e) (w 0x1446012804c8a1f 0xd8a1d2c4e50749 0x41c057836b074e 0xe9e04780eb04d2))))) (q (q (q (q (w 0xdb2272c17904a5 0xca2289c12b03fe 0x3541564515860a 0x93a28bc24f04a6) (w 0x40c1714519854e 0x146e04780ae85c7 0x40c065426984d2 0x4241c781568a3b)) (q (w 0x6c415281a48a3f 0x14860b682d505a2 0xc42291c30b0195 0xa64092815b074a) (w 0x6ac157452581d6 0x32a293c2d105aa 0xd7c1b9409d813a 0xc5e1d2831686bf))) (q (q (w 0xe2c1cdc39d0735 0xccc19d84c68a53 0x9a607582688a57 0x148a1b2c39d06c9) (w 0xc141954295852a 0x14b60a683308a47 0xd761ae836b0211 0xc3a1b5c3710211)) (q (w 0x4941d3430f8532 0x14be01c811486e3 0xeb41bf83730215 0x13c028836686e7) (w 0x1461aa82fe809f 0x59406e80cf0201 0xe841ca436782ce 0x78410d81ea872b)))) (q (q (q (w 0x14c60ee81ee8743 0xc0a299c2810601 0x4c08b453586aa 0x6e416345378022) (w 0x14ee0e782408a73 0xa1c25d453d8416 0x1506020850a8a7f 0xe5a2a1c2990621)) (q (w 0x3640b34397873a 0x15160a28112873b 0x902066c0db0199 0xac02740db8356) (w 0xae030805700b2 0x15e0a1839d0225 0x5220a1c0a7022d 0x3a41db41498296))) (q (q (w 0xdfc1be439d81d6 0xa5614a832a86fb 0x32a1dbc1110a81 0x4ca096c12f025a) (w 0x148a05ec0bd018e 0x119a06ec12d01ba 0xd6a099c3b301da 0x21c054435b85d2)) (q (w 0x62e0b6818a8153 0x912162c2910589 0x21c055424582e2 0xb1e14882c68157) (w 0xab2155c28f0555 0xa3c15742ad851e 0x24e0428092851f 0x25a04ac0850129)))))) (q (q (q (q (q (w 0x2140664097810a 0xa461488538819b 0x1482157c35109f9 0x58406e40c38186) (w 0x5861c1819681bb 0x65e1d8838503e9 0x120fac37f06c1 0x67c002436188f6)) (q (w 0x5be0b78004833f 0x120b5c16b0009 0x5b4002416982d2 0x5c60b8800482db) (w 0x120cdc19b0009 0x109400241a38346 0xe0e23a800486ff 0x121c2c45b0009))) (q (q (w 0x121400243b18906 0x116e23e8004884b 0x12238c4710009 0x11e4002444d889a) (w 0x11ce239800488eb 0x1221cc4390009 0xfec0d24005878e 0xe00181a4878f)) (q (w 0xd820d2c40d078d 0x22c1224361881a 0x5a61fc8168848b 0xdfa0b8c08b02e1) (w 0x101c1c1437f87d6 0xe161fb83848707 0x10921d8c4190761 0x104422d43c7883a)))) (q (q (q (w 0xfe61ff847087ef 0x11d21f9c3f30899 0x100c23943fb8816 0x10961f78438881b) (w 0x372002c3bf0009 0xd7c08440dd82ba 0x48c09283d482bb 0x12fc001838687ab)) (q (w 0x113601e83868873 0xc441d6835f020d 0xb3a188c08f0532 0xc7214fc29f03a6) (w 0xaae15582cf81ae 0xf0a22dc1490229 0xc62238c1250252 0x79c0d682ab8556))) (q (q (w 0x11ce10484db060a 0x59a23ac03d0849 0x59409680dd028e 0xddc26b854281bb) (w 0xcb223cc0eb02b6 0x70c0b0447b860a 0xb6c18f41618382 0x120e075815a88fb)) (q (w 0x2be0418081015d 0x1352242c17d031d 0x83427b44d582f6 0x1486001838489af) (w 0x14e62618003078d 0x10122a0c33908f5 0x12022a1c0810492 0xce427c40438086))))) (q (q (q (q (w 0x11602281ee8a8f 0x11ea2a4c17f03d5 0x4dc0ab454b829a 0xc1c141218242) (w 0x14862328520826f 0x13e22a6c2bb0a29 0x29412d454f8546 0xc1fc40a58572)) (q (w 0x11c0f742b9891a 0xdd419145518302 0x50414a432382b2 0x3ee1a180fb01e6) (w 0x152214ac20d0871 0x74421c437583ba 0xcec17f45498392 0x13e619984f88aa7))) (q (q (w 0xfda1a9c35305fd 0x8da25dc4bb0006 0x155616685298a52 0x49c14d831702b5) (w 0x9161498244824f 0x136a149c0e10589 0xbfa14dc2a1041a 0x89c0f543178696)) (q (w 0x155e0e3823e8697 0xbfa2acc34905fd 0x51406e455b867a 0x3ee15a80fa81bb) (w 0x8da2aec33f05fd 0xce406e44d989b2 0x157e19c852281bb 0x7ba2b0c34705fd)))) (q (q (q (w 0x5ba283c0410a0e 0xdc02645638042 0xbf200cc01900e2 0x46217ec33b04fa) (w 0x7740f340998132 0x159e0bc81e68acb 0xc422b4c1d7047d 0xad4194456b824a)) (q (w 0xee0ee803a8adb 0x15be15d8223065d 0x139412780d50125 0xe661af83988ae3) (w 0xbea0acc0e902b1 0xa0417d4573867a 0x9c613882fa8aeb 0x7b22bbc1dd03d5))) (q (q (w 0x15e60ee81eb0022 0x7742bdc03f0901 0xb1a0b4c1690afb 0xd4417d42c78376) (w 0xca4149832c85f7 0x15fe0ee84d68527 0x13ea2c0c1830321 0x77427a44fb807e)) (q (w 0x6cc0da832e8b07 0x1616010818a865f 0x161e10381dd09ed 0x41a2c4c0eb0595) (w 0xa1c180458b824a 0x163e0e482d48b1b 0x63a2c8c06d02ad 0xfc0f880210366))))))) (q (q (q (q (q (q (w 0x165616e85708b27 0x1322cbc1d70329 0x11ba2ccc03d0042 0xc622cdc16905d2) (w 0xa76182829d066a 0xa422cec33305fd 0xbcc23b459f867e 0x79a23bc30104ee)) (q (w 0xcdc26d45a18412 0x141a2d2c2090b47 0x11ba283c0090016 0x166c23f816908ee) (w 0x11be013804c82d3 0x5ba23bc2230a99 0x6260f881ed0312 0x1612078c0f101e9))) (q (q (w 0x3d60c681950372 0xa0dcc0d30125 0x148a2a6c1c7039e 0x47406545858292) (w 0x166e18e831901ae 0xc4a0f0c1e10695 0x81c27b434b8256 0x38c0de82c489ef)) (q (w 0x15e16d80568b4f 0x9222c5c0810b15 0x1040f742498532 0xe4c14b85428b53) (w 0x16ae03181568727 0x148a2d6c0eb015d 0x16b41f445af856a 0x101414c85428b5b)))) (q (q (q (w 0xd0c15a85268b63 0x43409583bc8a4f 0x103a086c3ed0102 0xa2420285430532) (w 0xfb2141c2630506 0xaec2c742898b16 0x162e1b482888a87 0x104a2c7c1b30481)) (q (w 0xbbc20d82e90aba 0x9c619d82708b67 0x105c1b1839309f1 0xe9c1b88269023e) (w 0x9b413c840507d2 0xfd41f6808304c6 0x104c138840f0b66 0x1024177841b05d2))) (q (q (w 0xba4209830105e6 0x100428983bc8107 0x2041a38351082e 0x106a134c4fd07da) (w 0x9e4199840905da 0xdbc087427185fe 0x48c057834786ca 0xfa418b83f501d6)) (q (w 0xfb404083bd04e2 0x2061318269081e 0x2be0408289082d 0xdbc1cb82830b59) (w 0x103c2c58363015e 0x20420b826304d2 0x9b41768408815f 0x103c1b783970b62))))) (q (q (q (q (w 0x106c086826304d2 0x105c05783f50aba 0x1022040c3010102 0xbac1f840af85ce) (w 0x104c04183fd0082 0x2bc209410d8102 0x160c1fe40818102 0x206040810d0106)) (q (w 0x20e03c81d9047d 0x11ca057c3350b5d 0x39c093410d866e 0x42c1cc824a81cf) (w 0xba417984b48217 0x4de2538136824f 0x172125c03f078d 0x85424a405580aa))) (q (q (w 0x84c1f3405d8432 0x113a02ec05d07c2 0x1242134c2e905d6 0x9a422b827185ee) (w 0xa262c7823c8507 0x3e007801303e1 0x2e003800b03e1 0x152a1b1c17f0741)) (q (w 0x2040274371866e 0xae040802a809f 0x109a040c0810175 0x147a05dc489011e) (w 0x10321c9c067027e 0x63a1ccc49b0006 0xb9c25c43a18352 0x21c04e43a785ca)))) (q (q (q (w 0x116c04d851c813b 0xbac22943bd8232 0xfa617684c287cf 0xf3a1f6c1dd0b41) (w 0xcfc1f443cf80da 0xcfe27582ff0962 0xc021f8c28d0859 0x83c0f343f58a7e)) (q (w 0xfc61f8830087fb 0xfc426085250885 0xc041fa8281094e 0xcfe19f8465079e) (w 0x12c419f859d07d1 0x126a19fc30104ee 0x12c219fc33f0ab6 0x130c18082ed04ee))) (q (q (w 0x23c083433f867e 0x9260478248820f 0xf3e19f82e9097d 0xf9c0ee855106c1) (w 0xcfc25f83cf091a 0x1be0378158867f 0x43a0acc22506e1 0x632087c08f0246)) (q (w 0x1502112c27303ae 0x21c0894361828a 0x51419641138112 0x24e154809286e3) (w 0x32a0a0c33f0281 0xcfc28b40cb867e 0x33619f80cc8553 0x4b20a4c33f0291)))))) (q (q (q (q (q (w 0xcfc22d412d867e 0xe19f8002879f 0x37207dc33f01f5 0xcfc2cd40dd867e) (w 0xfa619f858487cf 0x1532078c33f01e1 0xcfc29343f1867e 0x27619f809c87eb)) (q (w 0xfca19fc33f0779 0xc1fd43bd8a8a 0x101600184248803 0x22400080870779) (w 0x13c416d832c877b 0xf02204c039029a 0xef406e440f8252 0xb140d0805481bb))) (q (q (w 0xcfe0a4833e8827 0xdfa20bc0030009 0xacc165441b8006 0xa46148825a8567) (w 0xe1a0a5c14b07cd 0x764120442d806e 0x9440d682ac83b3 0x88c21c41ad84a6)) (q (w 0x156c2644251843a 0xdc1f94443893a 0x2d406c80aa806f 0x74c12040d98172) (w 0x116e10e843888a7 0x114617982f708a1 0x10e2232c14d0a5d 0x127a239c2030416)))) (q (q (q (w 0x6ec23d448d8a7a 0x50223dc3050656 0x24c129449b8546 0x126c1684093849e) (w 0x93e07d82b5015e 0x2da129c021070d 0x157a078c50501e2 0x9c28242c18582)) (q (w 0x9c04e80f08937 0x164016802a813b 0xb6148825c8057 0xb0202cc273049d) (w 0x3c6096812f0282 0xb42096c1770a31 0x148a097c2a3019e 0x36c1554141858a))) (q (q (w 0xe402640db8632 0xa460d582aa849f 0x4c20a0c47b0281 0xa4418c411d823a) (w 0xa4622d823c8263 0x11da01bc039006d 0x99412442c1866e 0x37608880dc8493)) (q (w 0x12ba04ec27b0139 0x840c942658502 0x1560a780548327 0x155a0a7c2890521) (w 0x12340a784730446 0x12e20a7c49f066e 0xc6a133c43304ce 0xad40a482a3025e))))) (q (q (q (q (w 0x4be1828335015e 0xaaa148c18302d9 0x51423d42ab860e 0xc1416784da858b) (w 0x2240438116859f 0x90c13784e48633 0xa5610282948487 0xb6418384d70871)) (q (w 0x9840de80148637 0x48c0844187830e 0x82427f41bd800a 0xd1c058434d869a) (w 0x79a00bc04d002e 0xb4a058c20503be 0x14540d982a3019e 0x15b2151c2bb07d2))) (q (q (w 0x1ec2694347843a 0x11ce0b581e688b7 0x5ba144c07b0511 0x16540f34477834a) (w 0x9c1428194891b 0xb7409644a782f2 0x12c614284e4825b 0x9c0bc82910321)) (q (w 0x135a148c243010a 0x6c40c58003025a 0x9c25380b10322 0x48c2d5412d82f2) (w 0x56c1c78106897f 0xfda1c7c06d0246 0x10427a44c18032 0x96406180ca8987)))) (q (q (q (w 0xb5c184830b014a 0xd0c15a80fb0656 0x9ec12e40a5828a 0x85c11b40c382fe) (w 0x12841a884c681f7 0x9660bc848c842f 0x46a185c0eb071d 0x159c098448d8082)) (q (w 0x77c101830703ae 0xdc2098c2030476 0xba41ff4307843a 0x131e0bd81ea86e3) (w 0x131a269c2e50929 0xe0411244c7843e 0xc25d840102d6 0x5b40b781ea844b))) (q (q (w 0xe4e09183928803 0x5fc043808b04b9 0x89c20244db87fe 0xba421d44058456) (w 0x9f613e857089e3 0x13e6045808704c1 0xa3401380c301b1 0x1044212856b07d6)) (q (w 0x16742a983830832 0x21c04283b70a66 0x30e00083850116 0xedc06cc2f107e5) (w 0x30e061841d0002 0x15ac203826d0359 0x22c04280bf061a 0xdc0a841ad8822)))))))) (q (q (q (q (q (q (q (w 0x41f981130632 0x107417880c9018a 0xeb201bc4150aa6 0xbcc1ff411382ba) (w 0x126a061c4150186 0xccc016415184f2 0x22c04382ff04ee 0xdfc0d68419018a)) (q (w 0xdc061840b02a2 0x41c28415084a 0x10419381f0805b 0x22417583f3091a) (w 0x417483f9010e 0x226172841c806f 0xba41fc817f006e 0x13e201bc40b0002))) (q (q (w 0xdc1b880c382fe 0xb601682e70816 0xde113822b0349 0x22c042827f09c9) (w 0x81c0e381a482a3 0x57611e823f0402 0x6940bfc2070a75 0xd140ae8223043a)) (q (w 0xef4176841c82bb 0xc420d6c2f5005a 0x167c18142278256 0x102c13b825d04b6) (w 0x22c043802d035a 0x4ac1df408b818a 0x10941bf83830622 0x6b4205809d0486)))) (q (q (q (w 0x21400080bf005a 0xb1a042c4190192 0x5d40618375006e 0x7cc0d683f90816) (w 0x22a01bc0c50002 0x6ec1ba408b8592 0x102c2bf81a50186 0xdc1fc81ad0162)) (q (w 0x214045838705d2 0x15da01bc0010592 0x8040d24085843e 0x1ec0ae409d840e) (w 0x22401680370806 0xde000808b070e 0x7aa044c2010acd 0xdc200408b82da))) (q (q (w 0x7bc02080d88187 0x5b40618221078e 0x105a061c03702de 0x68c061839900da) (w 0x30e01b819b033e 0x55c00281230849 0x6f421240c38186 0x30e061837706d2)) (q (w 0x4e41ec822f0801 0xfca061c0c3006e 0x5b406180c58b52 0xaa2061c03702de) (w 0xbc41e340c98502 0x7bc02083f30186 0x30e01b816f02da 0x8ca09cc5a10761))))) (q (q (q (q (w 0x5bc0b68401008a 0x67c061852100a2 0xc8401b81a30336 0xb941c3404581b2) (w 0x15742904045808a 0x66c0d1819f0186 0x11602283c7006e 0x7bc02082eb07e5)) (q (w 0xdc061c16f02da 0xf1a022c045070e 0x5940a280d985de 0xbd418883f3023e) (w 0x9dc14083fb0706 0xae403d853506aa 0x68c0cd819f008a 0x14cc09b4157806e))) (q (q (w 0x68c0ab83850ad6 0x55e01b819b033e 0x67c02282e90571 0x57601b81a30336) (w 0x68c0ae81570871 0x4e401b819b033e 0x4e601b816f02d6 0xe0c0478373061d)) (q (w 0x5c4164830d0192 0x5bc0f381fd0336 0x1482064c03702d6 0x67c0cd830b062e) (w 0x24a0abc0370346 0x140ab81370502 0x5ac0b880c90762 0x67c09c8399015a)))) (q (q (q (w 0x32601b81a30336 0x32409bc1f3070d 0x11415c81390732 0xdc0cd819f0346) (w 0x11417982b88193 0xdc0d1819b033e 0x9ec0138190808b 0x5b40b5804507f6)) (q (w 0x1094064837f006e 0x32603d84ec808b 0xfe2098c3370261 0x11425d4139807a) (w 0x5760e783f102af 0x6ee18a83a50905 0x992083c369020d 0x13341808095048e))) (q (q (w 0x14e204ac4cd0a02 0x13d41d341bd8452 0x73e04a81dd0496 0x12520f5c20708a5) (w 0x25604a81cf05d2 0x56a0e7c021078d 0x42a034c12900d2 0x7240de410b811e)) (q (w 0x3c0c981a700fe 0x92c1e3846f0302 0x3f407f80270516 0xa2c01380b50172) (w 0x7240e88538801f 0x3fe0f3818f03ee 0x5cc0bc810b095d 0x112c0c081f101fe)))))) (q (q (q (q (q (w 0x73c0ee824b078e 0x10cc12584f504ce 0x7cc24a81dd001e 0x8d404a858d099a) (w 0x16742ad84a0801f 0x128c2ac84ce812b 0xebc21840ff812a 0x42e2998501095a)) (q (w 0x5ce2ac85990761 0xf540b9805f0215 0x8d417f821709be 0x3fa085c5590892) (w 0x116207fc23505e2 0x3fe2ac80ff0216 0x83a085c4710375 0x112a0b9c1990342))) (q (q (w 0xd9c19541938ab6 0x69e28384248333 0x69c026823905fd 0xbbc21d41a788ea) (w 0x64c21a81a70377 0x69c1788192834f 0x69e03c81d88327 0x11020dec03f0849)) (q (w 0x6f40c481c985da 0x112c0c981bb07de 0x11220c4c2ff067a 0xe040f741938b3a) (w 0x72627581c88377 0x111a0c9c1930896 0xcbc11f41cf8aba 0x112c0e4844683b3)))) (q (q (q (w 0x10140f641c9839e 0x7b60d4820e839f 0x143a017c02f00b5 0xb94223405b838a) (w 0x13c20f7c30d0326 0xc340c98447037a 0x7742bf81ce837b 0xc340c9844709e2)) (q (w 0x64e0f7844b037a 0x12020dec3350535 0x15f421241cf83ba 0x64e0c9844883df) (w 0x145210bc3090525 0xc1419683e701c2 0xd6c26940e1866a 0xdc0a884108457))) (q (q (w 0x11602283f682a3 0xc7a01bc0370821 0xf40a1422f841a 0x4ce1ce81328287) (w 0x332119c1f30851 0x3a403440cd8206 0x11413981908473 0x652121c16d02d6)) (q (w 0x10e20e8c17503a2 0x8aa123c201040e 0xce4162422b85f2 0x10602081388497) (w 0xa42098c21d0261 0xcd42a74139850a 0x996184830684bb 0x162133c073049d))))) (q (q (q (q (w 0xcd415140598672 0x4b609c812c84db 0xaa09cc1a50449 0x1ec2b4402b80c2) (w 0xc241a3422586ae 0x7dc27f42778682 0x1422112c07b044a 0x5bc06242798682)) (q (w 0xfc20640c582da 0x2260ef80888523 0x33c0cc80570201 0x15e0a2816702ca) (w 0xb4c16a824d051d 0x9360eb82788333 0x1a213cc1ef09e1 0x1dc28840ef81de))) (q (q (w 0xf0c036810a851f 0x72613c81c88217 0x10f41e181ff0215 0x10dc13c84470312) (w 0x10fc0c982990392 0x107c14384450502 0x1642085c3010a02 0x13c4223413b8276)) (q (w 0xa7a085c1ef0216 0x68410b40f581ea 0x64e09581088313 0x726101820b0571) (w 0x7be10e82230571 0x12ca101c3530991 0x157410182ed09d6 0xfc1fb420386a6)))) (q (q (q (w 0x6ee0ee80370376 0x13140dd81f3091d 0x80406441bb8406 0x80c17584c48193) (w 0x6ee0dd849c8417 0x6ec03d859907ed 0x2120ddc20b08aa 0xb9c245408582f6)) (q (w 0x1c08c420b85d2 0x16640cf40098012 0x8961ab8224842f 0xae41ff807b042d) (w 0x85e0dd82e9044a 0x89627d84dd0005 0x4440624047808e 0x86c2734047808e))) (q (q (w 0x77426381a5013a 0x6ec1ab8217008e 0x85e13984da808f 0xd5c023807b02fd) (w 0xba424340478376 0x3ce079816284f3 0xf12149c2e90911 0x124a14dc3cb0ad6)) (q (w 0x93a151c45d0ad6 0x97a012c02500e2 0x11e20c2c2b7030a 0xfc40b741298252) (w 0x108c2078430849f 0x55e001815684bf 0x55a154c00308ed 0x55a15bc205041a))))))) (q (q (q (q (q (q (w 0x90411e81d5043a 0xc4c1e0407d80fa 0x906084835f075a 0x10ca0cec19d0555) (w 0x13ac215855d05da 0x676102819c8557 0x164a102c2e9084d 0x1c1d0417b82f6)) (q (w 0x14c40ba837f03ce 0x7840ee84d50836 0x904186825e800f 0x7861558431083e) (w 0x160a116c22d0835 0xd140ec4241807e 0x15a0ecc223028a 0x81c03e8041067e))) (q (q (w 0x59c13280cf02ae 0x5141a281d902ca 0xffc02382c909a6 0x11e0a98503090e) (w 0x121c02380510921 0x15e2868482808f 0x4a203ec1c702b9 0x6a421c412980da)) (q (w 0x13641a5415d83ee 0x6e412a41c783fe 0x55a0dcc1e705ba 0x11ca09cc1390592) (w 0xd8c10d840b0af2 0x13dc042813903ba 0xfc11241d983ba 0x7740d681e702d6)))) (q (q (q (w 0x67a0ecc58703b2 0x2e0f2818f0016 0x2a0ddc1bb08cd 0x55c03e8381043e) (w 0x7641038201006e 0x91c17381388017 0x81c00582af010a 0xf22005c1d90402)) (q (w 0x48c1e4403780da 0xd44151848e810b 0x8ac24841398692 0xc84176848b09d6) (w 0x3ce1a180f283b3 0x1224213813905fd 0x42c248850102a6 0x13ac17a848a8273))) (q (q (w 0x117402381e7889e 0x11e24882350272 0x15d419e82ed0929 0x124402384eb0916) (w 0x4e62808490808f 0x122a0e3c065038d 0x124210dc4eb05da 0x3ac191421f8ac2)) (q (w 0x109c10c845d027e 0x13ac24582b10272 0x4fe02384870922 0x124410f848f062e) (w 0x167424a421980be 0x12442498219043f 0x8962a984908433 0x1222123c55d0921))))) (q (q (q (q (w 0x91c151825f8a66 0x4e42138219061a 0x123a10cc10b0922 0x124410c82478aa6) (w 0x9960ec84948433 0x16c24742198432 0xdec244838d05fa 0x3a40858069071e)) (q (w 0x4e42138071076a 0xf240ff807308ba 0x11c243821907c2 0x104a034c2650922) (w 0xcc419d85a701be 0x13bc20482db0206 0x76424a8465029a 0xf8424884eb0072))) (q (q (w 0x1a603482110432 0x1254123812904bd 0x1a4227849105e2 0x117409c84270792) (w 0x121c10c83e100e6 0xac42c44069808e 0xe6c2478263038a 0x56c1bc85610602)) (q (w 0x167424a810b0246 0xed407480690926 0x1cc038845d0792 0x122c02f821907c2) (w 0x11c243849109d6 0x5a034c139084e 0x4fc1f08039010a 0x14cc2b080bb091e)))) (q (q (q (w 0x4e40a98069084e 0x158424740178922 0x4e4213801701d6 0x11c24380370922) (w 0x12440f38491043e 0xa8c112848e802f 0x12540a984270912 0x5e09c801703b2)) (q (w 0x5e00b85330921 0x124400b82630601 0x86c24a40178216 0x124400b845d0aba) (w 0x29201bc2eb002f 0x123c10583ff04e6 0x5c134845d002e 0x63c0be819e808f))) (q (q (w 0x1a60bc81510ac6 0x1c614185370315 0x1c2042c1130629 0x63c140826f00d2) (w 0x7741708179032a 0x15a034c1510ac6 0x234289407180da 0x7fc042829704aa)) (q (w 0x132c24f83d30256 0xb740bc85950502 0x77c0a88069049e 0x8540aa836a810b) (w 0x4ac21683e500ca 0x4ac038408d83fe 0x15240d582ac80e3 0x12c428084f30122)))))) (q (q (q (q (q (w 0x1a40ef82dd02f2 0x3941594085810a 0x2ee095835c8123 0x78c12c826f0415) (w 0xaa2042c08503ba 0x13cc0c881ab0362 0x77c16e8179050a 0x37e03481510ac6)) (q (w 0xadc0d581b9045d 0x3960ef82d90552 0xb2a089c1b9063d 0x4a615882130a52) (w 0x44e16c81e30225 0xf4c03580ed0251 0x127c26284b50772 0x1ba094c017085e))) (q (q (w 0x1454198846d026a 0xe7c1be82ed099a 0x12d41dc80ed059a 0x82c217849f098a) (w 0x72c0d98113052e 0x9fc13780e5036a 0xc342ca82630502 0x77416c8179010a)) (q (w 0x544034824f037e 0x1a608580df03be 0x81c1f8848502ad 0x842b381790112) (w 0x1212037c069008a 0x9bc2c040858396 0xadc0fb81ec8113 0x6040bd81f1031e)))) (q (q (q (w 0x82c01fc021007e 0x13401980b681bf 0x6a4008801303b6 0x4b4253819102e6) (w 0x22406f4033850a 0x159c022806f0042 0xca06fc17900d2 0x114037803f0042)) (q (w 0xce0bc80690ace 0x132c1f2805d038d 0x15d40c4849f07a6 0x19410a838880bb) (w 0xf4c26583e50176 0xd6402e40bb893e 0x7dc299828f0032 0x4415b81db02ae))) (q (q (w 0x84044810b0362 0x5e4022806f007e 0x159c0d481bf01be 0xbc05d401180d2) (w 0x1c4046846900ee 0x55c0ae84cb03f2 0x6fc0fe82b703b6 0xf4c262849f0352)) (q (w 0x31c02a4019885e 0x11a2017c52d0152 0xac08f81230a8e 0xa5c0fa839b0122) (w 0x8dc2aa83910716 0x1ac07684bd042a 0x10b401780148057 0x1334182802b07ca))))) (q (q (q (q (w 0x6d40db83b90252 0x6bc0e581b302e6 0xf4c21780190342 0xa0424f84c5096a) (w 0x6fc008819104c6 0x2240fe810b02d2 0xfc06f80170042 0x1a42b3804500de)) (q (w 0x49a008c03302f2 0x5c00881950502 0x1bc044803f01be 0x159c0bc80450042) (w 0x840b6401180d2 0x9f200cc195031a 0xe1c0b88191004e 0x9fc0bc815102da))) (q (q (w 0x49c00b402b8022 0x2240c881810a66 0x5e413f802b0042 0x604105402b8022) (w 0x9fc01080890322 0xae0bc802b0022 0x64410780270125 0xac0b681a302e2)) (q (w 0x9fc00c81a903ae 0x54403485670022 0x82413c401182f2 0xae0ef82a88033) (w 0x212017c1490655 0xd1411f401d803a 0xc940a5403384a2 0xd042b7403f860a)))) (q (q (q (w 0x8cc005820480ab 0x1a6114822c80bb 0xb9c21084c30855 0x17421381dd05d6) (w 0xfac1c0800680bb 0x10c034808a800f 0x10e0ee83eb09ae 0x108c08583930781)) (q (w 0x10cc02e842f0556 0xf6c0058429000e 0x2c21440078086 0x174217800703c2) (w 0x1c1798426800f 0x17421784eb0856 0xd340ce8156800f 0x14f410480110512))) (q (q (w 0x502021c34f00f6 0xfa40a482c3057e 0xffc078820a80bb 0x1c6125828280d3) (w 0xb2403484e3056e 0x1a60a9804705f2 0x72415c82a10b45 0x21613282c10262)) (q (w 0x73a044c037089d 0x2e4003408b8522 0x9840718030811b 0x102a00ac015030e) (w 0x85c0224031835a 0x4424b40918486 0x7e00f80068127 0x133c27582ed096d))))))))) (q (q (q (q (q (q (q (w 0xf32054c3170aba 0x1294003808f0a26 0x14424c8011051a 0x2a408584eb0602) (w 0xc4400340b985da 0x64c1eb40bb8a02 0x157405c80a90216 0x7fc18a40c786de)) (q (w 0x4425740df8256 0x42c05480070492 0x157427580b90972 0x140406383970406) (w 0xfcc1db80c48153 0x2d605a80068173 0xc72048c1e90121 0xeea063c2950636))) (q (q (w 0xf22033c06d00ce 0x140400340e385d2 0xba406183f881cb 0x8fc0af81988187) (w 0x27411180550576 0x5d40b580bf08b6 0x75c021804506ae 0x2c1fc80d9008a)) (q (w 0xc202ac16b005a 0x2760b58045042e 0x5ac01680a9026d 0x15604e8055081a) (w 0x27602282730061 0xdc40c280b10349 0x11401880a9070e 0xdc2043c08700aa)))) (q (q (q (w 0x21c1c3820d0aca 0xec402a809d0152 0xe1c061802d805a 0xec1ec40878152) (w 0xddc09d84d1001e 0x14091810906d2 0x1141f6840d018a 0xe141d8802d00aa)) (q (w 0x158421c4005810e 0x11400283f905d2 0xb40cd81a3033e 0x1a002c10b0762) (w 0xbdc01b400f8516 0xde0eb807c805b 0x3ca01dc22103dd 0x4941ae407d828e))) (q (q (w 0x44428583ce810f 0x2c607b8006813b 0x1a05fc0f9000d 0xa3400340c381fa) (w 0x36613a8006818b 0x1a076c27b000d 0x9c00340238046 0x6e00d8006804f)) (q (w 0x1a04dc09b000d 0x28400340a38146 0x27e04f80068143 0x1a059c0b3000d) (w 0x2b40804007816e 0x2de0088460815b 0x3c6013800f0321 0x2e2079c2fb07f9))))) (q (q (q (q (w 0x2e617483f905d6 0xc3402a80f30089 0x68c0cd816f000a 0x2e41c384eb0062) (w 0x2e41c38045050e 0x118a018c09f000b 0x3ea02ac4eb0152 0xf400240b98382)) (q (w 0x24002403d809a 0x9c01e4009807a 0x9e4045840c81e7 0x12742b580928117) (w 0x117c17f80950676 0x42c045849f0152 0x22c072849e8127 0x31418140938126))) (q (q (w 0x13ac1768498812b 0x24c251808b093e 0x45c06680068117 0x26c06540938232) (w 0xf3c0a481030232 0xc601884ee8137 0x7c049c0930169 0x2f403e401f813e)) (q (w 0x2d6135829e80fb 0x260a2807b0011 0xb4a001c0030009 0x12066c1d3054a) (w 0x80401b40018002 0xa01bc23f047a 0x5fc01b8223043a 0x34406a808c806f)))) (q (q (q (w 0x27c00d80b281a3 0xec05f80cc8037 0x96c16b8329005e 0xd0406c82b50142) (w 0xee034845c805f 0xdb2034c2a70b45 0x2d400140b3824a 0x2d615a834104ee)) (q (w 0x2fe0ee857b0009 0x336007802703a1 0x19c1e2806507b9 0x36600884ac80cf) (w 0xe0e681d50005 0x32a07bc3110955 0x40a440cb8002 0x166000805881f3))) (q (q (w 0x29207dc00104d9 0x407040a58002 0xfe000803e81c3 0x4ba02ec00100b9) (w 0x401740fd8002 0x6000809a805f 0xf5a04dc2ed0969 0x23c059410185da)) (q (w 0x42621684e08207 0x1242016c0bf0059 0x44625a80bf05e6 0x52010c0210089) (w 0x50c0c180a705be 0x1dc00ac44d070e 0x26c0108267007a 0x67403982308043)))))) (q (q (q (q (q (w 0x11b406e83610496 0xb422b8021099a 0x132c23482350022 0xbbc2484021817e) (w 0x164093402d817e 0x132c010802d099a 0x8623480bf0922 0x7fc06f81c509b1)) (q (w 0x17c03b83d30772 0x6fc01a83b8805b 0xf7c11b805b0052 0xeb41d581f5071a) (w 0x340ff806501be 0xf4026804907a6 0xf9414c8215005a 0x124400881090956))) (q (q (w 0x11a42628027017e 0xd6c248400d8042 0x3441684029817e 0xd0c06182b507ea) (w 0x3c40f281fa805b 0xc9c055801300a6 0x34c1688163028a 0xb404b80c101a2)) (q (w 0x33421c802b0612 0x9c04680070022 0xd0c00780c30a86 0x9c084802900fa) (w 0x841868469001a 0x131400880f6800f 0x115a003c0070042 0x44413980a505ee)))) (q (q (q (w 0x2fc24880070052 0x4ac1e9400788d2 0xce403880c6801b 0x47c01484690996) (w 0x1c00680bf000e 0xca415d8294800f 0x3619a830501c2 0xb3c12282e30195)) (q (w 0xa5401582bd053a 0xc14057847b0a46 0x9c2009c1bd066a 0xc2010c457017e) (w 0x48c1d7802b8072 0x4425583d300da 0xf9401080070052 0x131405f8491042a))) (q (q (w 0x354069847c805b 0x2c404f801b022e 0x62268001000a 0xa5400281e50039) (w 0xf4015807f0002 0x13c0cb4001804e 0x4f404081c302c2 0x12fc09080b9046e)) (q (w 0xe8c1d5837d071a 0x7fc06f80e7075a 0xb425e847f07a6 0xf402f802b07ca) (w 0x42658299004e 0x1c0a980290042 0x4425584c5046a 0x418583d28003))))) (q (q (q (q (w 0x131400380110956 0x113400f80048003 0x3e0008021001e 0xfc12e80fb0529) (w 0x36006801301f2 0x7fc091808f06d9 0x12ac007800707a6 0x400684cb0022)) (q (w 0x3ca000c0290042 0x5425a400780ea 0x3601e807905e6 0xb84167844d0139) (w 0x1bc104810d066e 0x1244003800c801f 0x424f8027017e 0x75422d40078042))) (q (q (w 0x324001400d840e 0x1ec006803304a2 0x7ac12880828007 0x361dc80790682) (w 0x4e2b5806f0955 0x127a007c00f093d 0x8400784cb0026 0x40148007098a)) (q (w 0x2f406780ac802b 0x5141a2816702ca 0x3c00a846900f6 0x1c000849f0042) (w 0x4c234400f8052 0x1e40a784cb0006 0x424f8007001e 0x146a001c4c50052)))) (q (q (q (w 0x98c09a83650132 0x43c2cb810506de 0x4425581e5011e 0x11a409180070096) (w 0xd0411d83d300f6 0x127c00181d70052 0x3a401080610002 0xf94003807b08d2)) (q (w 0xc01483d3049a 0x3e1298001093e 0x4d408a82e109ed 0x48c030808f020a) (w 0x840078251089a 0x1c03d846901d2 0xa4001824d07ca 0x1e1e98001093e))) (q (q (w 0x9fc0bb80b501e9 0x94411180070956 0xd040eb80bf001e 0x424f80290006) (w 0xa40018341006e 0xc0068001093e 0x6000849f0052 0x11aa001c0bf002d)) (q (w 0x114400140078152 0x1182006c00109d6 0xbcc02a400f8152 0x14cc25740138002) (w 0x5e00884a4802b 0x39418582ef0029 0x23c09983a88037 0x441f184a90982))))))) (q (q (q (q (q (w 0x48c00d84c90726 0x4072801302a6 0x6e2ce80068027 0xbfa00ec59d01b1) (w 0x6c00e830b0a56 0x4e000801301ca 0x6e03380250765 0x1b40358007062e)) (q (w 0xc000800d0026 0x9241ca80de800f 0x394299800f0532 0x3e00081bb00aa) (w 0x4e095805701c9 0x3c00982f30965 0x1c001800109d6 0x1ac054801a8007))) (q (q (w 0x4006800300da 0x2fc17983c88007 0x1e00084eb079a 0x1a006c0110535) (w 0xf2001c08b0006 0x110a003c0790046 0x2007c23505de 0x252009c00301fe)) (q (w 0x2ec05b401b86aa 0x6ec000801b0256 0x2a411380b68037 0xc0dd80010036) (w 0x394000401b8026 0x15ac2758016803b 0x15ac1768014802f 0xc000855b002e)))) (q (q (q (w 0x5600e80130036 0x2fc00a800f091d 0x2007c0030002 0x15cc080401580a2) (w 0x427583cd018a 0x3200bc00f0006 0x5c0098003002a 0x2001c00f07a2)) (q (w 0x1172000c0030b1a 0x113a001c4930086 0x9cc07e400d817e 0x4e05f83c8801f) (w 0x24a00ac2e50001 0x90404840178082 0x214249401b804e 0xbc269401d8116))) (q (q (w 0x417c82830002 0x2c045848f0916 0x3bc1da400b8116 0xddc14180070792) (w 0x1e00082f9010e 0x28c025811b0019 0x1406d82eb023a 0x13a400c82e101ae)) (q (w 0x169419b8305021a 0xb240a980070926 0x22c0008015092a 0x11740048088800b) (w 0x122c00a8495000a 0x4405f800b0116 0x2002c00105d2 0x28400b400785d6))))) (q (q (q (q (w 0x9c076801b089e 0x412b800503e6 0x2fc000820b000e 0x417483e0800b) (w 0x2fc1344007817e 0x4414940098002 0x405f80e28017 0x5e0088488801b)) (q (w 0x6605f801d091d 0x405f800f0415 0x242478015092a 0x2a007c0bf0926) (w 0x125401d800d0616 0x14045800f002a 0x2e05f84930002 0x1a41d4808f0525))) (q (q (w 0x1c02e82b900c6 0xcdc2d2813101ae 0x5424a84e902b2 0x7407583c90246) (w 0x8d400182090032 0x2400080050016 0x1222001c0bf0926 0x140ff80110206)) (q (w 0x1e0098003017e 0x8e40fe81a70769 0x8ac1bb80b30682 0x44244808f020e) (w 0x4ac0008005091e 0x1c04580030026 0xa8c00b4007817e 0x2fc0028153000e)))) (q (w 0x8aa003c003061a 0x2605f8001008e 0x1c0048311002d 0x4c09580bf000a) (w 0x42c00082e90006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2506352 : (runProg 5 (evenMask 217) (s2506352,get4 s2506352 0) p2506352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2506352 := ⟨⟨⟨⟨⟨(R u65 Z26 65),(R u106 Z2356 106),Z3999,(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2687 100),Z4098,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1231,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z1231,Z1231⟩,⟨(R u100 Z1800 100),Z3668,(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z2414,Z4018,(R u100 (R u76 Z176 76) 100)⟩,⟨Z971,Z2793,Z4139,Z971⟩,⟨Z1504,Z3211,Z1504,Z1504⟩,⟨(R u101 Z1895 101),Z3861,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u76 Z548 76),(R Z2487 u108 108),(R Z4043 u90 90),(R u76 Z548 76)⟩,⟨(R u85 Z1062 85),Z2850,Z4159,(R u85 Z1062 85)⟩,⟨Z1583,Z3298,Z1583,Z1583⟩,⟨Z2019,(R Z3943 u78 78),Z2019,Z2019⟩⟩,⟨⟨Z779,(R Z2646 u123 123),Z4071,Z779⟩,⟨(R u85 Z1170 85),(R u121 Z2944 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1647,Z3458,Z1647,Z1647⟩,⟨(R u121 Z2102 121),Z3971,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u106 Z2367 106),Z4003,(R u65 Z117 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2691,Z4125,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),(R u121 Z3143 121),(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58)⟩,⟨Z1811,Z3759,Z1811,Z1811⟩⟩,⟨⟨Z247,Z2421,Z4025,Z247⟩,⟨Z984,Z2797,Z4144,Z984⟩,⟨Z1516,(R Z3258 u123 123),Z1516,Z1516⟩,⟨(R u101 Z1933 101),Z3876,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R Z564 u73 73),(R (R Z2563 u49 49) u58 58),(R Z4048 u90 90),(R Z564 u73 73)⟩,⟨(R u85 Z1069 85),Z2859,Z4164,(R u85 Z1069 85)⟩,⟨Z1592,Z3302,Z1592,Z1592⟩,⟨(R u100 Z2043 100),(R Z3951 u78 78),(R u100 Z2043 100),(R u100 Z2043 100)⟩⟩,⟨⟨Z791,Z2660,Z4076,Z791⟩,⟨Z1199,(R u59 (R u57 Z3002 57) 59),Z1199,Z1199⟩,⟨Z1659,Z3525,Z1659,Z1659⟩,⟨Z2170,Z3981,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2382,Z4010,(R u65 Z129 65)⟩,⟨Z922,(R u101 (R u85 Z2742 85) 101),Z4130,Z922⟩,⟨Z1341,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1341,Z1341⟩,⟨(R (R u100 Z1868 100) u108 108),Z3764,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩⟩,⟨⟨(R Z350 u69 69),Z2430,Z4032,(R Z350 u69 69)⟩,⟨(R Z1015 u28 28),Z2811,Z4149,(R Z1015 u28 28)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z3263 u123 123),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u101 Z1985 101),Z3881,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z622,(R Z2589 u122 122),Z4058,Z622⟩,⟨(R u85 Z1106 85),Z2907,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1603,Z3307,Z1603,Z1603⟩,⟨(R u100 Z2049 100),(R Z3957 u78 78),(R u100 Z2049 100),(R u100 Z2049 100)⟩⟩,⟨⟨(R u76 Z808 76),Z2678,Z4084,(R u76 Z808 76)⟩,⟨Z1213,(R u59 (R u57 Z3012 57) 59),Z1213,Z1213⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3569,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2221 u108 108) u123 123),Z3985,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z2392,Z4014,(R u76 Z172 76)⟩,⟨Z936,Z2764,Z4134,Z936⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z3205 u122 122),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u101 Z1889 101),Z3783,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u76 Z544 76),Z2471,(R Z4037 u90 90),(R u76 Z544 76)⟩,⟨(R Z1041 u92 92),Z2839,Z4153,(R Z1041 u92 92)⟩,⟨Z1559,Z3294,Z1559,Z1559⟩,⟨(R u101 Z1996 101),Z3915,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R Z697 u10 10),(R Z2641 u123 123),Z4063,(R Z697 u10 10)⟩,⟨(R u85 Z1156 85),(R u121 Z2940 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3316,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2057,Z3962,Z2057,Z2057⟩⟩,⟨⟨(R u76 Z821 76),Z2682,Z4090,(R u76 Z821 76)⟩,⟨Z1221,Z3052,Z1221,Z1221⟩,⟨(R u106 (R u100 Z1752 100) 106),Z3617,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u101 Z2311 101),Z3991,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2358,Z4000,(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2688,Z4100,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1274 121),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z1801 100),Z3670,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨(R u76 Z184 76),Z2416,Z4019,(R u76 Z184 76)⟩,⟨Z972,Z2794,Z4140,Z972⟩,⟨Z1512,(R (R Z3235 u61 61) u64 64),Z1512,Z1512⟩,⟨(R u101 Z1898 101),Z3873,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z556,(R u121 Z2516 121),(R Z4045 u90 90),Z556⟩,⟨(R u85 Z1064 85),Z2852,Z4161,(R u85 Z1064 85)⟩,⟨Z1584,Z3299,Z1584,Z1584⟩,⟨Z2025,(R (R Z3944 u78 78) u90 90),Z2025,Z2025⟩⟩,⟨⟨Z780,Z2647,Z4072,Z780⟩,⟨(R u85 Z1171 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z1654 u92 92),Z3509,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u106 (R u74 Z2150 74) 106),Z3977,(R u106 (R u74 Z2150 74) 106),(R u106 (R u74 Z2150 74) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2369,Z4004,(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2692 100),Z4126,(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R u121 Z3144 121),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58)⟩,⟨Z1817,Z3761,Z1817,Z1817⟩⟩,⟨⟨Z261,Z2425,Z4027,Z261⟩,⟨Z988,Z2802,Z4145,Z988⟩,⟨Z1519,(R Z3259 u123 123),Z1519,Z1519⟩,⟨(R u101 Z1934 101),Z3878,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u76 (R u74 Z592 74) 76),(R (R Z2565 u49 49) u58 58),(R Z4049 u90 90),(R u76 (R u74 Z592 74) 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2884 u64 64),Z4165,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1597,Z3303,Z1597,Z1597⟩,⟨(R u100 Z2044 100),(R Z3953 u78 78),(R u100 Z2044 100),(R u100 Z2044 100)⟩⟩,⟨⟨Z792,Z2674,Z4077,Z792⟩,⟨Z1200,(R u59 (R u57 Z3003 57) 59),Z1200,Z1200⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3564,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2217 u108 108) u123 123),Z3982,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2388,Z4011,(R u65 Z130 65)⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 (R u85 Z2745 85) 101),Z4131,(R (R Z930 u66 66) u90 90)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R u100 Z1869 100) u108 108),Z3776,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩,⟨⟨Z399,Z2432,Z4033,Z399⟩,⟨(R Z1036 u92 92),Z2813,Z4150,(R Z1036 u92 92)⟩,⟨(R (R Z1551 u78 78) u90 90),Z3291,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u101 Z1986 101),Z3903,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z2591 u122 122),Z4060,(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨(R u85 Z1107 85),Z2909,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1606,Z3308,Z1606,Z1606⟩,⟨Z2051,(R Z3958 u78 78),Z2051,Z2051⟩⟩,⟨⟨(R u76 Z809 76),(R u100 Z2679 100),Z4086,(R u76 Z809 76)⟩,⟨Z1217,(R u59 (R u57 Z3013 57) 59),Z1217,Z1217⟩,⟨Z1712,Z3570,Z1712,Z1712⟩,⟨(R u44 Z2229 44),Z3986,(R u44 Z2229 44),(R u44 Z2229 44)⟩⟩⟩,⟨⟨⟨Z173,Z2409,Z4015,Z173⟩,⟨Z967,Z2768,Z4136,Z967⟩,⟨(R Z1393 u123 123),(R Z3206 u122 122),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1890 101),Z3829,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u76 Z545 76),(R Z2482 u108 108),(R Z4040 u90 90),(R u76 Z545 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2840,Z4155,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1560,Z3295,Z1560,Z1560⟩,⟨(R u101 Z1998 101),(R Z3940 u78 78),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨Z772,(R Z2642 u123 123),Z4066,Z772⟩,⟨(R u85 Z1157 85),(R u121 Z2941 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3328,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2061,Z3963,Z2061,Z2061⟩⟩,⟨⟨(R u76 Z822 76),(R u100 Z2683 100),Z4094,(R u76 Z822 76)⟩,⟨Z1223,(R (R (R Z3099 u108 108) u122 122) u123 123),Z1223,Z1223⟩,⟨(R u100 Z1796 100),Z3618,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2325,Z3992,Z2325,Z2325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u106 Z2361 106),Z4001,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2689 100),Z4102,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1309 u10 10) u25 25) u28 28),(R u121 Z3132 121),(R (R (R Z1309 u10 10) u25 25) u28 28),(R (R (R Z1309 u10 10) u25 25) u28 28)⟩,⟨Z1808,Z3733,Z1808,Z1808⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z2418,Z4021,(R u100 (R u76 Z185 76) 100)⟩,⟨Z980,Z2795,Z4141,Z980⟩,⟨Z1513,Z3247,Z1513,Z1513⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3874,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z557,Z2537,(R Z4046 u90 90),Z557⟩,⟨(R u85 Z1065 85),Z2855,Z4162,(R u85 Z1065 85)⟩,⟨Z1586,Z3300,Z1586,Z1586⟩,⟨Z2031,(R Z3946 u78 78),Z2031,Z2031⟩⟩,⟨⟨Z781,Z2648,Z4074,Z781⟩,⟨Z1189,(R u59 (R u57 Z3000 57) 59),Z1189,Z1189⟩,⟨(R Z1655 u92 92),Z3512,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u106 (R u74 Z2161 74) 106),Z3978,(R u106 (R u74 Z2161 74) 106),(R u106 (R u74 Z2161 74) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u106 Z2372 106),Z4008,(R u65 Z125 65)⟩,⟨Z883,(R u100 Z2693 100),Z4128,Z883⟩,⟨(R (R (R Z1313 u10 10) u25 25) u58 58),Z3158,(R (R (R Z1313 u10 10) u25 25) u58 58),(R (R (R Z1313 u10 10) u25 25) u58 58)⟩,⟨(R (R u100 Z1865 100) u108 108),Z3762,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩,⟨⟨Z262,Z2426,Z4029,Z262⟩,⟨Z989,Z2803,Z4146,Z989⟩,⟨Z1530,(R Z3260 u123 123),Z1530,Z1530⟩,⟨(R u101 Z1937 101),Z3879,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z2579,Z4052,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u85 Z1103 85),(R Z2885 u64 64),Z4166,(R u85 Z1103 85)⟩,⟨Z1598,Z3304,Z1598,Z1598⟩,⟨Z2046,(R Z3954 u78 78),Z2046,Z2046⟩⟩,⟨⟨Z793,Z2675,Z4078,Z793⟩,⟨Z1201,(R u59 (R u57 Z3010 57) 59),Z1201,Z1201⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3566,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z3983 u90 90),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨Z139,Z2389,Z4012,Z139⟩,⟨(R (R Z933 u66 66) u90 90),(R u101 (R u85 Z2746 85) 101),Z4132,(R (R Z933 u66 66) u90 90)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z3182 u61 61) u64 64),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R u100 Z1870 100) u108 108),Z3778,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩⟩,⟨⟨Z401,Z2435,(R Z4034 u90 90),Z401⟩,⟨(R Z1039 u92 92),Z2837,Z4151,(R Z1039 u92 92)⟩,⟨Z1553,Z3292,Z1553,Z1553⟩,⟨(R u101 Z1987 101),Z3908,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R Z2592 u122 122),Z4061,(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨(R u85 Z1109 85),Z2910,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1627 u28 28),Z3309,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2052,(R Z3959 u78 78),Z2052,Z2052⟩⟩,⟨⟨(R u76 Z810 76),Z2680,Z4088,(R u76 Z810 76)⟩,⟨Z1219,(R u59 (R u57 Z3014 57) 59),Z1219,Z1219⟩,⟨(R u106 (R u100 Z1749 100) 106),Z3614,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R (R Z2299 u41 41) u61 61),Z3987,(R (R Z2299 u41 41) u61 61),(R (R Z2299 u41 41) u61 61)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z2411,Z4016,(R u100 Z174 100)⟩,⟨Z969,Z2790,Z4137,Z969⟩,⟨(R u85 Z1475 85),(R Z3207 u122 122),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1891 101),Z3830,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u76 Z546 76),(R Z2484 u108 108),(R Z4041 u90 90),(R u76 Z546 76)⟩,⟨(R u85 Z1060 85),Z2841,Z4156,(R u85 Z1060 85)⟩,⟨Z1561,Z3296,Z1561,Z1561⟩,⟨(R u101 Z2000 101),(R Z3941 u78 78),(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨Z776,(R Z2644 u123 123),Z4069,Z776⟩,⟨(R u85 Z1159 85),(R u121 Z2942 121),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1634,Z3331,Z1634,Z1634⟩,⟨(R u121 (R u106 Z2093 106) 121),Z3966,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩,⟨⟨Z823,Z2684,Z4096,Z823⟩,⟨Z1226,(R (R (R Z3100 u92 92) u122 122) u123 123),Z1226,Z1226⟩,⟨(R u100 Z1798 100),Z3619,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2329,Z3997,Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R u106 Z2366 106),Z4002,(R u65 Z116 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2690 100),Z4124,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z3137 121),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1810,Z3756,Z1810,Z1810⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z2420,Z4024,(R u100 (R u76 Z187 76) 100)⟩,⟨Z982,Z2796,Z4143,Z982⟩,⟨Z1515,Z3257,Z1515,Z1515⟩,⟨(R u101 Z1932 101),Z3875,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z558,Z2541,(R Z4047 u90 90),Z558⟩,⟨(R u85 Z1066 85),Z2856,Z4163,(R u85 Z1066 85)⟩,⟨Z1588,Z3301,Z1588,Z1588⟩,⟨(R u100 Z2042 100),(R Z3948 u78 78),(R u100 Z2042 100),(R u100 Z2042 100)⟩⟩,⟨⟨Z787,Z2656,Z4075,Z787⟩,⟨Z1197,(R u59 (R u57 Z3001 57) 59),Z1197,Z1197⟩,⟨(R Z1657 u92 92),Z3524,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R (R u106 Z2164 106) u108 108) u122 122),Z3980,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2379 u78 78),Z4009,(R u65 Z128 65)⟩,⟨Z898,(R u101 (R u85 Z2736 85) 101),Z4129,Z898⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R (R Z1314 u10 10) u28 28) u58 58)⟩,⟨(R (R u100 Z1866 100) u108 108),Z3763,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩⟩,⟨⟨Z331,Z2427,Z4031,Z331⟩,⟨(R Z1011 u28 28),Z2804,Z4147,(R Z1011 u28 28)⟩,⟨Z1541,(R Z3262 u123 123),Z1541,Z1541⟩,⟨Z1958,Z3880,Z1958,Z1958⟩⟩,⟨⟨Z621,(R Z2588 u122 122),Z4055,Z621⟩,⟨(R u85 Z1104 85),Z2906,Z4167,(R u85 Z1104 85)⟩,⟨Z1599,Z3306,Z1599,Z1599⟩,⟨(R u100 Z2048 100),(R Z3956 u78 78),(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨Z797,(R u100 Z2676 100),Z4083,Z797⟩,⟨Z1202,(R u59 (R u57 Z3011 57) 59),Z1202,Z1202⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3568,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z3984 u90 90),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z2391,Z4013,Z141⟩,⟨(R (R Z934 u66 66) u90 90),Z2753,Z4133,(R (R Z934 u66 66) u90 90)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z3184 u58 58) u64 64),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3780,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u76 Z543 76),(R Z2459 u64 64),(R Z4035 u90 90),(R u76 Z543 76)⟩,⟨(R Z1040 u92 92),Z2838,Z4152,(R Z1040 u92 92)⟩,⟨Z1556,Z3293,Z1556,Z1556⟩,⟨(R u101 Z1988 101),Z3914,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨(R Z694 u10 10),Z2594,Z4062,(R Z694 u10 10)⟩,⟨(R u85 Z1111 85),(R u121 Z2939 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3310,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u100 Z2054 100),(R Z3960 u78 78),(R u100 Z2054 100),(R u100 Z2054 100)⟩⟩,⟨⟨(R u76 Z820 76),(R u100 Z2681 100),Z4089,(R u76 Z820 76)⟩,⟨Z1220,(R u59 (R u57 Z3015 57) 59),Z1220,Z1220⟩,⟨(R u100 Z1750 100),Z3615,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u101 Z2304 101),Z3988,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z2413,(R Z4017 u90 90),(R u76 Z175 76)⟩,⟨Z970,Z2791,Z4138,Z970⟩,⟨Z1500,(R Z3209 u122 122),Z1500,Z1500⟩,⟨(R u101 Z1894 101),Z3832,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R u76 Z547 76),(R Z2486 u108 108),(R Z4042 u90 90),(R u76 Z547 76)⟩,⟨(R u85 Z1061 85),Z2849,Z4157,(R u85 Z1061 85)⟩,⟨Z1563,Z3297,Z1563,Z1563⟩,⟨Z2011,(R Z3942 u78 78),Z2011,Z2011⟩⟩,⟨⟨Z777,(R Z2645 u123 123),Z4070,Z777⟩,⟨(R u85 Z1168 85),(R u121 Z2943 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1640,Z3339,Z1640,Z1640⟩,⟨(R u121 (R u106 Z2096 106) 121),Z3968,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨(R Z827 u78 78),(R u100 Z2685 100),Z4097,(R Z827 u78 78)⟩,⟨Z1227,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z1227,Z1227⟩,⟨(R u100 Z1799 100),Z3620,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2345,Z3998,Z2345,Z2345⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2506352 ok2506352)
