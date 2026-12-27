import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2742580 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12684992653) (lf 9224371956933029675162) (lf 3514795)) (node (lf 918828892453732493) (lf 12685107355) (lf 108203214782563847118798918) (lf 13422362659)) (node (lf 118208171532423) (lf 8486430125394151096454) (lf 1957999) (lf 138552827412566)) (node (lf 15100813457) (lf 62127843385361) (lf 16779165918) (lf 15100813457))) (node (node (lf 13221666949) (lf 62125695688721) (lf 139103053652125) (lf 3408241)) (node (lf 7674638256168252850312) (lf 16980091037) (lf 57731273498665) (lf 131952670539816)) (node (lf 87971199107220) (lf 1044949476249747592) (lf 132507192107217) (lf 16913358972)) (node (lf 125905692565637) (lf 8855446076609906966672) (lf 3522821) (lf 125905692565637))) (node (node (lf 40133852209159) (lf 3691405331) (lf 15101321375) (lf 9664659472)) (node (lf 10537312403) (lf 680003) (lf 132506789404873) (lf 13087719478)) (node (lf 121506840682645) (lf 100344827939109294114897932) (lf 2056371) (lf 121506840682645)) (node (lf 127005875364007) (lf 1761367) (lf 3326251) (lf 127005875364007))) (node (node (lf 110511187370117) (lf 12282380438) (lf 123709823778976) (lf 15771828248)) (node (lf 47830836371475) (lf 15369543813) (lf 68727060930661) (lf 983107)) (node (lf 18144022470673) (lf 14027448519) (lf 8389615675) (lf 18144022470673)) (node (lf 1044928033423917192) (lf 53332287348761) (lf 3293515) (lf 1044928033423917192)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 68725718491165) (lf 3424613)) (node (lf 43432789811215) (lf 68723570810909) (lf 108203214782563297027211302) (lf 15435874339)) (node (lf 7895918115861830975622) (lf 99135164195684672269221896) (lf 16175194343) (lf 15772418144)) (node (lf 55528894308389) (lf 123709085573265) (lf 1949918) (lf 55528894308389))) (node (node (lf 79187223900077411688054791) (lf 16174686383) (lf 53332690001999) (lf 3252619)) (node (lf 10403094675) (lf 34638576148511) (lf 66527500754985) (lf 12080144436)) (node (lf 17044376608787) (lf 1679555) (lf 1085498367919587504) (lf 17044376608787)) (node (lf 1026919682631049348) (lf 1761491) (lf 3490067) (lf 1026919682631049348))) (node (node (lf 40133852274697) (lf 12550856883) (lf 14967038111) (lf 10200834072)) (node (lf 99516071190661) (lf 1859779) (lf 132506789388457) (lf 126456051843126)) (node (lf 1302559) (lf 14832738501) (lf 137454121795762) (lf 1302559)) (node (lf 1035927981531652230) (lf 103367511405016791359471638) (lf 3359035) (lf 1035927981531652230))) (node (node (lf 110512261243017) (lf 3691421721) (lf 107598678076773038304280644) (lf 98966515908636)) (node (lf 87421443301523) (lf 56630687899719) (lf 110016382146554406048989228) (lf 117661166649416)) (node (lf 53328528777241) (lf 16040714439) (lf 2056411) (lf 53328528777241)) (node (lf 1433773) (lf 66526963769417) (lf 3440975) (lf 1433773)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 14832853149) (lf 3408231)) (node (lf 927837190414786694) (lf 16980091067) (lf 1071984270166999206) (lf 16912449571)) (node (lf 1253401) (lf 110514274869385) (lf 16175194287) (lf 126459138850916)) (node (lf 88253503491431971867082756) (lf 132506252353741) (lf 8389533793) (lf 88253503491431971867082756))) (node (node (lf 10134610055) (lf 11879686289) (lf 123710025195735) (lf 3391869)) (node (lf 7748434236364146507923) (lf 1540272) (lf 66527500738633) (lf 123157382692916)) (node (lf 837756402579759250) (lf 1925327) (lf 1085497268139327664) (lf 837756402579759250)) (node (lf 56628540137479) (lf 14430134419) (lf 3522841) (lf 56628540137479))) (node (node (lf 110510650499207) (lf 93091568025196665124454420) (lf 106389051217826615441096736) (lf 10201096216)) (node (lf 12147990677) (lf 11953832472922519257092) (lf 1049465172316979368) (lf 138550679928886)) (node (lf 122606352326807) (lf 14832738445) (lf 8121147495) (lf 122606352326807)) (node (lf 128104447402149) (lf 122609976533143) (lf 3375433) (lf 128104447402149))) (node (node (lf 1155085) (lf 8120623129) (lf 128108474179749) (lf 100066161770526)) (node (lf 100615985504407) (lf 127007486189767) (lf 139104396091597) (lf 131954818023496)) (node (lf 123705863954577) (lf 1712209) (lf 8389501021) (lf 123705863954577)) (node (lf 128655344124076) (lf 1794139) (lf 3490135) (lf 128655344124076)))) (node (node (node (lf 13221568645) (lf 16040452263) (lf 139103322218701) (lf 3539303)) (node (lf 97317584773257) (lf 12685058205) (lf 1908841) (lf 13087604776)) (node (lf 84122774184073) (lf 1044949476249747652) (lf 16040714415) (lf 138553901154406)) (node (lf 99517145063557) (lf 132505178546321) (lf 3293443) (lf 99517145063557))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 15101321431) (lf 83572547584016)) (node (lf 29139004497941) (lf 12617908384) (lf 66527500509225) (lf 131953475846196)) (node (lf 85835946946058649289785356) (lf 1679437) (lf 1007699) (lf 85835946946058649289785356)) (node (lf 100616656707719) (lf 14765670548) (lf 3178789) (lf 100616656707719))) (node (node (lf 84122371432581) (lf 99517749035156) (lf 123709958095056) (lf 123155503644696)) (node (lf 47830433718291) (lf 13490495621) (lf 1958123) (lf 15033983072)) (node (lf 999887088878043278) (lf 7449747535) (lf 7986798647) (lf 999887088878043278)) (node (lf 128104447385737) (lf 122060220711062) (lf 3490121) (lf 128104447385737))) (node (node (lf 112709673787525) (lf 8120508441) (lf 1044961022799544484) (lf 11274616867)) (node (lf 118209782161559) (lf 127007083520135) (lf 139104127590573) (lf 126458199326806)) (node (lf 10805813393) (lf 44535388905489) (lf 139105000063164) (lf 10805813393)) (node (lf 15906250925) (lf 16846135515) (lf 3318163) (lf 15906250925))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 1810525) (lf 3539297)) (node (lf 918828892453707908) (lf 16845873339) (lf 108203214782563847118798886) (lf 14362001443)) (node (lf 118209782210711) (lf 8486466157489704943750) (lf 62129856897103) (lf 125359358771296)) (node (lf 8264866511433774596240) (lf 123709085573321) (lf 2048238) (lf 8264866511433774596240))) (node (node (lf 13221798021) (lf 11879702697) (lf 9298167940976811278492) (lf 3482023)) (node (lf 1204243) (lf 139100905971885) (lf 66528037642343) (lf 11275272232)) (node (lf 84122707067016) (lf 1044949476249731208) (lf 132507192107185) (lf 16107110512)) (node (lf 125906229436549) (lf 1728595) (lf 3547567) (lf 125906229436549))) (node (node (lf 13745036271621) (lf 12282405043) (lf 14967070935) (lf 138548129792016)) (node (lf 12147925139) (lf 1614019) (lf 132506789404841) (lf 109963377180726)) (node (lf 121508719730837) (lf 14027432133) (lf 1859795) (lf 121508719730837)) (node (lf 819750800968704134) (lf 103367511432038939215151174) (lf 3440943) (lf 819750800968704134))) (node (node (lf 110512261111941) (lf 100617260679318) (lf 6913040483) (lf 131951596797976)) (node (lf 47830836371463) (lf 8412634141899923931268) (lf 62129722662989) (lf 1597560)) (node (lf 53328528793629) (lf 14966989007) (lf 2072827) (lf 53328528793629)) (node (lf 1044931881915957384) (lf 66526426882121) (lf 3342667) (lf 1044931881915957384)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 15101305051) (lf 3457381)) (node (lf 96216999387271) (lf 68723570745373) (lf 131407277777095) (lf 1925155)) (node (lf 7896026205551489900690) (lf 99135754527523827993837576) (lf 132507192058063) (lf 131956428636256)) (node (lf 55528894341157) (lf 132505178595473) (lf 16779165918) (lf 55528894341157))) (node (node (lf 10134560903) (lf 11879686313) (lf 53332690001951) (lf 3449251)) (node (lf 12013707411) (lf 34638307647519) (lf 57731273269289) (lf 13087703092)) (node (lf 32437673631771) (lf 1794253) (lf 8892402629997261095088) (lf 32437673631771)) (node (lf 1368103) (lf 1794259) (lf 3375385) (lf 1368103))) (node (node (lf 40134926016521) (lf 12282388627) (lf 14966972575) (lf 92369177608216)) (node (lf 10268876933) (lf 1613893) (lf 128108474212521) (lf 15772074038)) (node (lf 34636696870935) (lf 15906480325) (lf 8389599349) (lf 34636696870935)) (node (lf 1384489) (lf 103367511432038939215052822) (lf 3473723) (lf 1384489))) (node (node (lf 6198790635083801870468) (lf 8120623157) (lf 107598678076773038304280612) (lf 123155772080156)) (node (lf 100615582834835) (lf 47833655336967) (lf 139104396091621) (lf 123158724870216)) (node (lf 10805829789) (lf 16040845519) (lf 2056379) (lf 10805829789)) (node (lf 1532077) (lf 53332287234073) (lf 3359063) (lf 1532077)))) (node (node (node (lf 78582687194285503361908741) (lf 11879702671) (lf 15101305037) (lf 3424615)) (node (lf 927837191354318991) (lf 139100906021045) (lf 1044962122311188646) (lf 98967321215016)) (node (lf 1677910025) (lf 114912455614601) (lf 132507191861423) (lf 15301804132)) (node (lf 99517413531813) (lf 123709085556881) (lf 8121098337) (lf 99517413531813))) (node (node (lf 11208351879) (lf 16174686381) (lf 15101321435) (lf 3416479)) (node (lf 1220629) (lf 1540256) (lf 66527500738601) (lf 125356405981236)) (node (lf 981886983952629915) (lf 1794243) (lf 958547) (lf 981886983952629915)) (node (lf 100617059377319) (lf 14698569875) (lf 3391773) (lf 100617059377319))) (node (node (lf 92919001325703) (lf 103915996995749) (lf 123710025212065) (lf 13087473688)) (node (lf 12147925125) (lf 13758963909) (lf 893035) (lf 13423370312)) (node (lf 122606218043535) (lf 15906480269) (lf 8121147479) (lf 122606218043535)) (node (lf 128104447402121) (lf 122060220809414) (lf 3408201) (lf 128104447402121))) (node (node (lf 15944059559941) (lf 3557105689) (lf 130307497435301) (lf 123155906297886)) (node (lf 118208171548823) (lf 113812943986823) (lf 139104396091565) (lf 13422755912)) (node (lf 15100813471) (lf 53331750412361) (lf 114852565098911132447113276) (lf 15100813471)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3539287) (lf 1417261)))) (node (node (node (lf 11074117765) (lf 16040452239) (lf 16980353229) (lf 3309933)) (node (lf 6493974569610265067656) (lf 16980091061) (lf 62129454243941) (lf 109962437656616)) (node (lf 88520954929289) (lf 936859236700815496) (lf 8855513644349823500462) (lf 16108052592)) (node (lf 125906229469349) (lf 132506252353681) (lf 3326211) (lf 125906229469349))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 123710025162911) (lf 98965710602256)) (node (lf 29139004465157) (lf 1597507) (lf 132506789404901) (lf 12080578612)) (node (lf 85837127663781805736280084) (lf 5436448837) (lf 811091) (lf 85837127663781805736280084)) (node (lf 127005875314855) (lf 14094467220) (lf 3162411) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 103366241058964) (lf 123709958095008) (lf 125354526933016)) (node (lf 30238650343447) (lf 125907571875973) (lf 1925347) (lf 1925187)) (node (lf 999887088878010510) (lf 6375989319) (lf 7986667575) (lf 999887088878010510)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 3539273) (lf 792726454291169416))) (node (node (lf 112711552868493) (lf 1531963) (lf 1062975421309026468) (lf 12080021539)) (node (lf 100615985488019) (lf 127008023109831) (lf 8855504637150434525356) (lf 15772336214)) (node (lf 15100813469) (lf 62127843418129) (lf 139104999932092) (lf 15100813469)) (node (lf 12684992677) (lf 14832853147) (lf 3375457) (lf 12684992677))))) (node (node (node (node (lf 1204357) (lf 15906218125) (lf 68725718605853) (lf 3375461)) (node (lf 17043571204103) (lf 1548349) (lf 108203214755541699262988326) (lf 15033172003)) (node (lf 118209782145159) (lf 1646665) (lf 62129856897071) (lf 126458870415456)) (node (lf 303139) (lf 132505178595529) (lf 2048222) (lf 303139))) (node (node (lf 7231862348606289805445) (lf 132503030849705) (lf 1826911) (lf 3506545)) (node (lf 82814444134824463330082835) (lf 139100905906333) (lf 62129454243913) (lf 138549740404776)) (node (lf 87971199107208) (lf 12175328519692063703106) (lf 132507057660081) (lf 138554572243056)) (node (lf 810742502202318980) (lf 6107619411) (lf 3490055) (lf 810742502202318980))) (node (node (lf 40133315338245) (lf 12550840499) (lf 14967070879) (lf 85772107743256)) (node (lf 99516339658901) (lf 1630403) (lf 128108608430249) (lf 117659958689846)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 1859763) (lf 6936696433977169445004)) (node (lf 1035923583082487942) (lf 103366625961301253300994070) (lf 3522863) (lf 1035923583082487942))) (node (node (lf 92919001391241) (lf 12282282134) (lf 15504023779) (lf 10201530392)) (node (lf 47832447049751) (lf 1630279) (lf 68727060930637) (lf 16912449603)) (node (lf 53328528793625) (lf 16040730831) (lf 16980599003) (lf 53328528793625)) (node (lf 1044931881915941000) (lf 48934106505241) (lf 3391821) (lf 1044931881915941000)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 139103322218715) (lf 3539301)) (node (lf 113811198713999) (lf 12685107381) (lf 131407277777063) (lf 16107044899)) (node (lf 7896026205551489900678) (lf 99135754527527676485877768) (lf 132507192058031) (lf 15033368672)) (node (lf 55528357404677) (lf 123709085556937) (lf 8389599345) (lf 55528357404677))) (node (node (lf 11208302727) (lf 97318390276241) (lf 52232909938719) (lf 3187075)) (node (lf 12013723795) (lf 12685025441) (lf 66528037642341) (lf 109963242962996)) (node (lf 50029859676187) (lf 1695939) (lf 1085498367919390896) (lf 50029859676187)) (node (lf 56628540153895) (lf 1728659) (lf 3408153) (lf 56628540153895))) (node (node (lf 84122371432583) (lf 1482805) (lf 8265145767599913156766) (lf 98966247473176)) (node (lf 12147957909) (lf 55530505183301) (lf 132506789159081) (lf 131953610063926)) (node (lf 86441664369572614550798358) (lf 13758931085) (lf 8389566565) (lf 86441664369572614550798358)) (node (lf 97318121824421) (lf 103367511432038389123694614) (lf 3547567) (lf 97318121824421))) (node (node (lf 7379382255801213173892) (lf 3691323417) (lf 107598678058756990325784612) (lf 10469965852)) (node (lf 118207768879251) (lf 56630687948871) (lf 132507057823949) (lf 125357748158536)) (node (lf 10805829785) (lf 14966972559) (lf 2072701) (lf 10805829785)) (node (lf 1925293) (lf 66526963769369) (lf 3408215) (lf 1925293)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 16980386013) (lf 3457383)) (node (lf 927837191354310790) (lf 139100906021021) (lf 1071984270166769830) (lf 100066832859176)) (node (lf 84628054144109948558278664) (lf 128106595147913) (lf 16040911055) (lf 15435915366)) (node (lf 95119098552453) (lf 132505178579089) (lf 3227907) (lf 95119098552453))) (node (node (lf 11208417415) (lf 16174686377) (lf 123710025195679) (lf 3473789)) (node (lf 15944596496403) (lf 12617908384) (lf 66528037642313) (lf 126455917625396)) (node (lf 981886983818403986) (lf 1925339) (lf 1007735) (lf 981886983818403986)) (node (lf 96218610196615) (lf 14832787605) (lf 3522845) (lf 96218610196615))) (node (node (lf 110511187370119) (lf 103366241173668) (lf 123710025113761) (lf 109961363914776)) (node (lf 6641530511650192507012) (lf 125907840344261) (lf 909419) (lf 14362894422)) (node (lf 720663361889681550) (lf 8707854109071898083468) (lf 8121147447) (lf 720663361889681550)) (node (lf 97318121808009) (lf 122060220809366) (lf 3424585) (lf 97318121808009))) (node (node (lf 24740957921293) (lf 8120606761) (lf 1062977070778040516) (lf 10604183582)) (node (lf 100615582834823) (lf 127008023060679) (lf 132507057627309) (lf 138551887888456)) (node (lf 10805813401) (lf 44535523123217) (lf 139104127525053) (lf 10805813401)) (node (lf 11879686309) (lf 14967087323) (lf 3359067) (lf 11879686309)))) (node (node (node (lf 13221601413) (lf 1071953480082833550) (lf 14832738461) (lf 3211631)) (node (lf 7674638247921714299016) (lf 12684992669) (lf 66527500755045) (lf 123156577386536)) (node (lf 88520954912905) (lf 8560226109437932765320) (lf 1974385) (lf 983147)) (node (lf 125905424130181) (lf 8265082710607389065360) (lf 3350935) (lf 125905424130181))) (node (node (lf 1122313) (lf 3691421747) (lf 15101321423) (lf 100065222246416)) (node (lf 99516071190675) (lf 565315) (lf 128108608659657) (lf 138550545711156)) (node (lf 85837127663781805736230924) (lf 5436448781) (lf 2056419) (lf 85837127663781805736230924)) (node (lf 127004935774343) (lf 120960373522580) (lf 3244331) (lf 127004935774343))) (node (node (lf 110510650499205) (lf 3691307031) (lf 1013431976714698912) (lf 126454038577176)) (node (lf 47830836387863) (lf 15369609413) (lf 2056427) (lf 16107044931)) (node (lf 1318945) (lf 7449862223) (lf 2056315) (lf 1318945)) (node (lf 1044931881915957412) (lf 53332287348809) (lf 3195211) (lf 1044931881915957412))) (node (node (lf 95118293049477) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 12214255651)) (node (lf 118209782145171) (lf 127008023044231) (lf 9298240007368015970476) (lf 131955757547606)) (node (lf 10805780625) (lf 62128917192777) (lf 139104060407996) (lf 10805780625)) (node (lf 11611185293) (lf 14967070931) (lf 3408225) (lf 11611185293))))) (node (node (node (node (lf 1597573) (lf 1433647) (lf 68725987057693) (lf 3391845)) (node (lf 25840603766799) (lf 68723570860061) (lf 108203214782563847118569510) (lf 15301640227)) (node (lf 6715326495144419672198) (lf 99135754527527676485877828) (lf 13503521126143666798638) (lf 15033262176)) (node (lf 319523) (lf 132506252353743) (lf 16779165918) (lf 319523))) (node (node (lf 1105927) (lf 11879702673) (lf 53332690034775) (lf 3539313)) (node (lf 10134659219) (lf 9298010295745849426076) (lf 66527500755017) (lf 100067638165556)) (node (lf 87971199090824) (lf 1695949) (lf 1085498367919587536) (lf 16912449656)) (node (lf 1026915284316102788) (lf 5839151123) (lf 3358995) (lf 1026915284316102788))) (node (node (lf 40133852209157) (lf 12148170899) (lf 14967038159) (lf 86871619387416)) (node (lf 10537345173) (lf 1728707) (lf 132506789388489) (lf 123157516910646)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 1728691) (lf 8117414157133615890572)) (node (lf 1035927981128999046) (lf 103367511432038939215151126) (lf 3522869) (lf 1035927981128999046))) (node (node (lf 110512261177481) (lf 3691421737) (lf 1053968771944571074) (lf 138548666662936)) (node (lf 47832446984199) (lf 47834058006599) (lf 68726792429645) (lf 16913031292)) (node (lf 18143888220177) (lf 14966972615) (lf 16980598971) (lf 18143888220177)) (node (lf 10994736881380318609442) (lf 66526426882073) (lf 3440973) (lf 10994736881380318609442)))) (node (node (node (lf 106662426886276) (lf 91277957943850287122137102) (lf 16980353243) (lf 3359079)) (node (lf 927828394321764486) (lf 12685107357) (lf 1071984270166999238) (lf 983075)) (node (lf 7896026205551422750854) (lf 99135754527527676485861384) (lf 16175194319) (lf 138553498501216)) (node (lf 55528894275589) (lf 132505178579145) (lf 8389599329) (lf 55528894275589))) (node (node (lf 13355786375) (lf 132503030833321) (lf 52232641437727) (lf 3219847)) (node (lf 14161207443) (lf 12617908384) (lf 62129454227529) (lf 117659824472116)) (node (lf 120407060603027) (lf 1794255) (lf 1085498367650955440) (lf 120407060603027)) (node (lf 56628540203047) (lf 14698602707) (lf 3473689) (lf 56628540203047))) (node (node (lf 92918464454791) (lf 3557072917) (lf 1843297) (lf 100065759117336)) (node (lf 10537312389) (lf 55530236715013) (lf 1080992019110461640) (lf 12214796342)) (node (lf 86441664369572614550765582) (lf 15906611405) (lf 8389566517) (lf 86441664369572614550765582)) (node (lf 92919941079177) (lf 122609976631447) (lf 3227973) (lf 92919941079177))) (node (node (lf 7379454313395251101828) (lf 8120623145) (lf 130307766132901) (lf 98966650126366)) (node (lf 87421443301511) (lf 118211393167559) (lf 132507057823917) (lf 126457259802696)) (node (lf 10805829777) (lf 16040714383) (lf 8389615709) (lf 10805829777)) (node (lf 1532079) (lf 66526426767385) (lf 3473751) (lf 1532079)))) (node (node (node (lf 11074084997) (lf 11745419407) (lf 15101304989) (lf 3506535)) (node (lf 44533509398537) (lf 12685058221) (lf 1071983720075411622) (lf 11274838056)) (node (lf 88520954929301) (lf 128107132035209) (lf 16040911023) (lf 15436021862)) (node (lf 125905692598437) (lf 132506252353737) (lf 3252619) (lf 125905692598437))) (node (node (lf 13355901063) (lf 16174686353) (lf 123710025162959) (lf 3383707)) (node (lf 15944596496389) (lf 1441952) (lf 62129453998121) (lf 15772057652)) (node (lf 981886983952621714) (lf 1053962173398220994) (lf 974931) (lf 981886983952621714)) (node (lf 127005338443943) (lf 14765670596) (lf 3522847) (lf 127005338443943))) (node (node (lf 110512261111943) (lf 103366241173652) (lf 123709890896033) (lf 117657945423896)) (node (lf 1237015) (lf 15369576645) (lf 1941739) (lf 15033172035)) (node (lf 999887088878043286) (lf 5436465223) (lf 7986798679) (lf 999887088878043286)) (node (lf 128104984289445) (lf 118211594469526) (lf 3457353) (lf 128104984289445))) (node (node (lf 42333143965709) (lf 8120606745) (lf 1062977070778040484) (lf 138549069316126)) (node (lf 118207768879239) (lf 118210990497927) (lf 139104127590605) (lf 123159664394326)) (node (lf 123705863938201) (lf 62127843434513) (lf 139105000063196) (lf 123705863938201)) (node (lf 12685025453) (lf 14832853203) (lf 3391835) (lf 12685025453)))) (node (node (node (lf 11074183301) (lf 1450033) (lf 16980353181) (lf 3244399)) (node (lf 7674638256168252850316) (lf 16980091053) (lf 57731273498697) (lf 15771959336)) (node (lf 720660063086346376) (lf 1044945627757707400) (lf 111225344864161882050265136) (lf 1925240)) (node (lf 125906229502117) (lf 8855378520966094717072) (lf 3391749) (lf 125906229502117))) (node (node (lf 40133315338247) (lf 3959873587) (lf 123710025097375) (lf 123154966773776)) (node (lf 10268876947) (lf 581699) (lf 128108608659625) (lf 12214362166)) (node (lf 88521223397525) (lf 5167947789) (lf 2056403) (lf 88521223397525)) (node (lf 100617059360903) (lf 14765555860) (lf 3309867) (lf 100617059360903))) (node (node (lf 92919001325701) (lf 12282380454) (lf 123709957996704) (lf 10201423896)) (node (lf 47832447000599) (lf 13758931077) (lf 1941613) (lf 16107724912)) (node (lf 18144022470681) (lf 100949364644900102929432590) (lf 8389615707) (lf 18144022470681)) (node (lf 8560081976655523119240) (lf 66526963769431) (lf 3244363) (lf 8560081976655523119240))) (node (node (lf 774704907479523460) (lf 12685107379) (lf 1892455) (lf 1597475)) (node (lf 100615985488007) (lf 7896134315035445444742) (lf 9298226494919463764140) (lf 14362280022)) (node (lf 15100813465) (lf 53331750363153) (lf 16846282975) (lf 15100813465)) (node (lf 15906218149) (lf 16846151899) (lf 3440993) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ca617483dd0785 0x1cae0268059001d 0x181a396c24304c1 0x14dc1e246078c66) (w 0x10ac1f083c58796 0x14de14c82568797 0x17aa397c44707a5 0x1cc62e885eb8c6e)) (q (w 0x1602318c6330c61 0x8417147338a7e 0x15dc1db83b909d6 0x4c239ac3ab0aca) (w 0xee2054c13f0152 0x15da098c5770a7e 0xbbc1ec413f8ac6 0xb641dd4737886e))) (q (q (w 0x3741e5473981a6 0x1cee0b681248797 0x16ca39ec4630901 0x158c2bd45b38c66) (w 0x1d0606683b88e7f 0x1d0e38681730ce9 0x1d160bf816d0ce5 0x1cfa3a3c39708b1)) (q (w 0x188c2f747498536 0x14242c1474b8c2a 0x11d23a7c5630e9b 0xbd41eb47518996) (w 0x5560b681548ea7 0x15e23aac2d3076d 0xbdc1ec47578ac6 0x1d6e24e87028eb3)))) (q (q (q (w 0xefa3aec22b03e1 0xe5c230475f85a6 0x1d8e06686a68ec3 0x17823b2c0cd0d71) (w 0x79c19285bf0bf2 0x136428881f08ecf 0x95a3b4c291053e 0x3a3b5c0c3048e)) (q (w 0x8d4158476d8186 0x1dc617b800e8edf 0x17023b9c16d056d 0xee22e0c1e70b3a) (w 0xd0c1904775883e 0x1b8c0074777863e 0x1dee06083be8ef3 0x1ac23bec1b304c9))) (q (q (w 0xb143b8477f82fe 0x1e060bf86f68ee3 0x98a307c6370c1d 0x16fc0f347838a8e) (w 0x1e1620a873e8b7f 0x1e1e26281bd03c5 0x1e261fa8349066d 0x1e2e22f846106ce)) (q (w 0x4be1d9812f0801 0x56a1d9c235056d 0x49a0adc1730882 0x14a23c6c175018a) (w 0x3ac007478f83fe 0x8d40f1479181ea 0x34c3b64793899a 0x1e5620e875e8edb))))) (q (q (q (q (w 0xee23cbc3a907a9 0xaba3c4c3bb0f12 0xb5c23c42af8422 0x17fc31585d48f33) (w 0x17fe2b185808bab 0x11d423c81ff09f9 0xa4c15181f08f37 0x1e7627b84748527)) (q (w 0xa5614a82a503e1 0x17c2152c59d0b35 0x9240f8459b8c02 0xd8427a83368b3b) (w 0x17c6162852f0a52 0x1e7e29781f90a4d 0x7c23d0c52709fe 0x18042ec47a38ad6))) (q (q (w 0x16c62d185b08bb3 0xada3d2c4df0a51 0x165400047a782d6 0x84415845958b2e) (w 0x14bc1a384fe8b2f 0x90c12a47a98a52 0x1eb60db81f08f57 0x79a2d1c5a30b8d)) (q (w 0x177c19245bd8b7a 0x177e14681f08b8f 0x175a3d7c1fb04ad 0x1ec62d785d78c46) (w 0x160a3d1c4dd0f45 0x37433847b38ac6 0x1ed600c800e8ce3 0x2823dbc2e108f1)))) (q (q (q (w 0xb841df40a1807a 0x1eee03481268f73 0x177a3dec5d1060d 0x1efe12b85df852e) (w 0xeea3e0c2cb077d 0xd1c29447c38752 0x85c04a47c58a5e 0x29c00f800e8f8f)) (q (w 0x90c2ef87ab04ae 0x1f2601c82c50382 0x12023e5c1f5034d 0x177a3e6c3c90a76) (w 0x1f3e15b82b3044e 0x4523e8c3810619 0x4b43b347d38166 0x90c12f47d58256))) (q (q (w 0x1aec13686cf0faf 0x4223ecc27904e6 0x7c23edc0050006 0x7dc11c47dd8a2e) (w 0x1f7e15b82b3042a 0x1f0a3f0c43707a5 0x98407e87790046 0x96412b85df037e)) (q (w 0xf4a3f1c2430e3e 0x1f8a3f2c3af0862 0xf5a3f1c6bb01a6 0x1fa607e87e78762) (w 0x1de23f5c3a907ad 0x1fac01a87ed81fa 0x7d412d47e38fc6 0x10e42c247ef8572)))))) (q (q (q (q (q (w 0x9cc3f186fe8fe3 0x1e223f1c7d904f2 0x4241d68589087a 0x1c7c1e0811102e6) (w 0xeb43bc47f38dc6 0x8443f982b68feb 0x1db412b85df0432 0x1b8c38f8261006a)) (q (w 0x9e413986bb0486 0x177a3ecc7e30fb2 0x7c23f1c29b0e42 0x16123f9c28f053a) (w 0x69c12a47f78882 0xae23fcc1eb048a 0x1f6436747fb82f6 0x1b3a3ecc26d04f2))) (q (q (w 0xc0a3fec26d04f2 0x7042c483670872 0x1cb412f80350432 0xa5c146871f03e2) (w 0x1ff416282790486 0x1f6413c82730d76 0x9e413986ba8ffb 0x8443e481c48fff)) (q (w 0x1cb4158825f006a 0x72c3ff82430e3e 0x1f263fe87d904f2 0x1ec618687b10229) (w 0x9b413c87c90d9d 0xeec0d187f48f93 0x1f663b682d704b2 0x1db23fac53b0909)))) (q (q (q (w 0xb4092476d858a 0x49c00b82588ffb 0x33409047ff8192 0x8a43f982b29003) (w 0x33412c4803856e 0x201e1c68460900b 0x18ac30448098832 0x185631186148c13)) (q (w 0x117a405c38708bd 0x712406c387086e 0x97c130821101ea 0x204604387d4901f) (w 0x12362c1848d04bd 0x482305c6230c15 0xeea311c125002a 0x100c1df48138032))) (q (q (w 0x205e0668256902b 0x98240cc211056d 0x6043e7481b81ae 0x207e0e0825e903b) (w 0x10e408480a70f11 0x162429f843d0882 0x97c10c81bf0b06 0x198432985df0e5a)) (q (w 0x1934137864f0486 0x15f23c4c66504ea 0x1f5c3274821882a 0x208e13a864d04de) (w 0x209600a801704b5 0x209e00780a70e59 0x209c414c0350e59 0x208c3d58257003e))))) (q (q (q (q (w 0x193432782430f12 0x194c332827504de 0x90c40b47898f92 0x1ff601a87fc8f93) (w 0x72c15787c90386 0x5fc09041c382fe 0x1e8c26c8582855f 0x5fc15b82110bbe)) (q (w 0x1ed41dd4823852e 0x70a3dac547048e 0x13ac2bc41c39046 0x1c7c13786ca9047) (w 0x209e01784928d97 0xeea3f7c2970fdd 0x1ffc0d3482b819a 0x160a416c7b504b2))) (q (q (w 0x49a417c4970a7a 0x20ce0bf8831819a 0xc3a3e5c7cb04b5 0x151412c48358702) (w 0x20e61d4882a906f 0x5642c383f90269 0x854109844108b6 0x6441c810f056e)) (q (w 0xa64015817f000a 0x160a109c5df051a 0x91c12c4587842a 0x84c00781a71077) (w 0x46437181cb052e 0x20943e542138056 0x5fc0e582130572 0xd1c23042138232)))) (q (q (q (w 0x1ed63da87fe8f97 0x209626383970a5d 0x1f52152c2a50001 0x58409d813d00ea) (w 0x1f6637187d8907b 0x91c3ec881d00dd 0xac10987b5001e 0x1b2c0bf81cb0232)) (q (w 0x5fc40088330dc6 0x84e025830e8233 0x4843f7802b1059 0x5fc12681cb0ec6) (w 0x20aa3ecc8330d82 0x2bc40e806f05ae 0x48401587b5001e 0x20cc360817f0396))) (q (q (w 0x8a42ef47b58fb2 0x9343b187b48fb3 0x466365811904de 0x1f5a365c81904bd) (w 0x121a08cc1190386 0x14240e241c385d2 0x1d8e2c1825f0a22 0x68c12c47b58506)) (q (w 0x200628085828fdf 0x160c40cc21904bd 0x118c241481d8ac6 0x1ebe3d78258905b) (w 0x43a419c43907a9 0x99241fc0050006 0x118c24248418422 0x1e22421c55705d2))))))) (q (q (q (q (q (q (w 0x1e8c2c141198232 0x211616b81a68f13 0x1bca423c2590776 0x9b4367484987ca) (w 0x42a426c6651097 0xada085c10d0012 0x18ac309410d82e6 0x18ae20a83b88c27)) (q (w 0x9243da80f504c1 0x1ed60fb822903e2 0x1b2a427c2150f45 0x6411c83bb0a8e) (w 0x1e4406581270e56 0xb4007472b81d6 0x4943118265017e 0x7dc3da872b0242))) (q (q (w 0x72c35b86ab056e 0x9d408c844f0efe 0xa7c14881f08d6f 0x113c3bf82b28e57) (w 0x1ade35b811904ea 0x7be0f481ef054d 0x214639582150f65 0x854429c5410b05)) (q (w 0x123a10ac2b70d96 0x1ed411c485588ca 0x85415982b703ee 0x1e44065812700b2) (w 0x5fc371871f0396 0x210415b40598d6e 0x7dc12482a6842b 0xadc13087f30e56)))) (q (q (q (w 0x5fc38f82150566 0x16602c86b70232 0xf0a10ac7310619 0x17342db46b785d2) (w 0x1aec13786a68b6f 0x1e4613386ce8dc7 0x16437187b584ea 0x9e435d40598232)) (q (w 0x9cc33246e38c9a 0x1b8e371884184ea 0xc6a02cc11900b2 0x14443d1411985ca) (w 0xaca42bc5890b0a 0xae23ecc2b70fb2 0x91c08748598466 0xcc3e3485b8486))) (q (q (w 0xc0e16283028f8f 0xc0228dc4d90a35 0xb242334301858a 0xbfe16282fe88cf) (w 0x13ea171c2c305c5 0x135c27e44fb89ae 0x135e26b84fe89fb 0x13a2062c0c50a6d)) (q (w 0x6140c844e989a6 0x64626a8506830b 0x1e1a168c2bd05a1 0x127c42144ff80ae) (w 0x14de2ab87288a0f 0x17c2394c2c30f15 0xccc39a41ed83da 0x62cc80008be3))))) (q (q (q (q (w 0x4a2ccc59f0025 0x169401440138b42 0x167e2d380a48053 0x79a052c5a90149) (w 0x170c10741e78b76 0x83e2e2820e8b43 0x9f22d2c5c904f9 0x1774192427d8b96)) (q (w 0x16a62f083248b4f 0xd02192c5e30649 0x179c1a045bb8bca 0xd7e2f4835e8683) (w 0xfca2e1c5f507e5 0x18dc2cf43f38bee 0x169631b85a48b3f 0x16622e1c6370b85))) (q (q (w 0x18cc2dd45998c66 0xfce31983f28b77 0x292014c6010051 0x17342da40a58c02) (w 0x4e2e680128b6b 0x79a107c5cd041d 0x18bc2d341e78c5a 0x171631485ce8b4f)) (q (w 0x16a2000c5f90001 0xcb400745a98bf2 0xb1e163800e865b 0x3a161c2c3001d) (w 0xaec00745c98cfe 0xb16162800e8577 0x3a164c2c9001d 0xccc00743298652)))) (q (q (q (w 0x172e34c800e8667 0x3a2e6c6d3001d 0x1b7c00745cf8dce 0x178636a800e8bbb) (w 0x3a2f1c6c1001d 0x1b6400745e58ca6 0x3e355800e8bcf 0xcda006c00d066d)) (q (w 0x2c19b4007800e 0xcde19585f08017 0xe5c26382d70645 0x1ebc00b81a68bd3) (w 0x343bc45f184b2 0x17d638f80070016 0x17de07a80eb0585 0x17e607a80eb0ef1))) (q (q (w 0x2a300c1bb0925 0x15ea314c433087a 0x14fc316c4fb0406 0x4c41dc83bf0696) (w 0x6a2317c4150263 0x13fc319c1e103ea 0x20ea27fc1bd098a 0x133419046378336)) (q (w 0xba435a4653872e 0xbac2ca467f8d5a 0x1a661e383c5074e 0xb3403b83790b75) (w 0xc7a1bcc4e70812 0x3ac07a85f7058a 0x1aae0cc82588b77 0x12b635c84ad0d65)))))) (q (q (q (q (q (w 0xb0a316c62d0aed 0x1b061df8741075a 0x1b4e1db834b0c59 0x1b5620a813f0ac6) (w 0x1b6635684b10d65 0x53a2cfc1290b3d 0x53c044814d1022 0x53e0fb884e829b)) (q (w 0xacc2c286df8b12 0xada373c449056e 0xb2c1de473590a2 0x1cd639a82b28f0f) (w 0x9143c5c01f04a9 0x7fc27d47f98ff2 0x158c2c24811869e 0x9143fc82569077))) (q (q (w 0x8c411381f08ff3 0x210e29f83d68463 0x17d2427c10304c1 0x20ec1b588518886) (w 0x159c2bd485d8f66 0xd361a6808290bf 0x15ea430c2f30635 0xbbc3974863869e)) (q (w 0xd3c20785f490cb 0x219e2b187570af6 0x1d62434c41b0ea9 0x138423441018202) (w 0x21ae1fa84228eb3 0x1c9a3f6c1050fd9 0x13cc3ab486d8b22 0x21c617a83d290df)))) (q (q (q (w 0x215a439c24304ad 0x14ba43ac2b1052e 0x118c23448778a12 0x21ee14d87aa90f3) (w 0x1a4243ec5090b11 0x1d24372487f8e92 0x220e1d483bc9103 0xb0a442c3990639)) (q (w 0x154441648878046 0x222e06985ce9113 0x1612446c5090929 0xd24211488f8a82) (w 0x143c2ff48918776 0xa8c4374893888e 0x21be1a787568547 0x215a44ac00d0589))) (q (q (w 0x13a242cc16b10b2 0x1242274c5a90c36 0x215a2d4c50d0382 0x178230dc8750466) (w 0x1bec00680070016 0x1bee3f683d48bc3 0x91c06187af108d 0x4141eb48478e72)) (q (w 0xb4c18d487585ee 0x110c01585f5071e 0xea443283d307ae 0x8a43c4489785ee) (w 0xb3c18547898466 0xa6406888729133 0x227620d85f49137 0x1e2426085090f89))))) (q (q (q (q (w 0xea4438489f8a12 0xe141c785f49143 0xeec1a482e29147 0x1406188a58772) (w 0x22a62b38578914f 0x7c2455c2cb0615 0x962456c2330452 0x22b415848af8a82)) (q (w 0x177c28b85889163 0x22d622488569167 0x225617782f71129 0x1c6c006800b0bb9) (w 0x22e61d48738916f 0xc8619087770741 0xeea233c4db08cd 0x1e2c12b44db8186))) (q (q (w 0x218e43187568f17 0x1e8245dc3b1058d 0x14442c147a18a1e 0x13c420d813e917b) (w 0x22c63fc88b0917f 0x153416684e708d1 0x23061a582e289cf 0xd5e1ac83570901)) (q (w 0x97a1acc61d0321 0x110c1e948c38366 0x231e1b48300918b 0xf4417f448b8916) (w 0x117a464c03706ce 0x2fc09048cb8706 0xdb40188094919b 0x233e1b3830286db)))) (q (q (q (w 0x234603080c9024d 0xacc14888ad056d 0x23560bf873491a7 0x151c41548d78d3e) (w 0x236e3ff801911b3 0x1a8a3c4c5090f11 0x9fc407869504d6 0x22b415985df0d26)) (q (w 0x1a7c3c4822902fe 0x237e017830091bb 0x14c2413c02d104d 0x163435048e189da) (w 0x1a940bf82b711ba 0x94246bc6a311ae 0x97424248dd8b46 0x183c1e183c50a76))) (q (q (w 0x148c3ab425d8bd6 0x1ecc288872b0562 0x164c35286a1090b 0x992291c69f0b1e) (w 0xcfc09e48e3837e 0x148e29186a2867f 0xf5a46bc8d70d3a 0xb1a3c1c0f90f06)) (q (w 0xd9c18048e580aa 0x23a61eb83d511cf 0x49a475c0ef0249 0x2112476c1210056) (w 0x1ebc0d3484585b2 0x10942c248ef84b2 0x14de3fa853691e3 0xf123fac09d0305)))))))) (q (q (q (q (q (q (q (w 0x214c12f48f385d2 0x23d60e0851710a7 0x1cfa47bc0350389 0x172a47cc2a1083e) (w 0x98412f80a7006a 0x23f60fc82b091f7 0x23fe1e2874b0901 0x1d66231854d0eb1)) (q (w 0x166c18681130789 0xea41db41138bb2 0x161440c87a29203 0x23ec43949038b12) (w 0xee247dc2430f16 0x42429f8905814e 0x5cc22984390b06 0x1b2c4818819037e))) (q (q (w 0x148c34e872d04be 0x9c434a8243052e 0x1a7c2ef88d70c96 0x1a7616b83b68a47) (w 0x1f3234fc0491069 0x1a8a3e6c5eb0c1e 0x9c435145238a46 0x235c32588fb0d2a)) (q (w 0x8440e245238a46 0x20d62e8830c8d2b 0x1f4247dc3970a61 0x9dc35149038092) (w 0x235c32585230d26 0x118c24d846a8a47 0x192e1c1845888d7 0x152246bc39708bd)))) (q (q (q (w 0x841dc490788ca 0x5fc22d4021876e 0x95c12388869213 0x14442c4490b84b6) (w 0x33c16c83be921b 0x2446178848e921f 0x1622489c5090b01 0x245e2878915887a)) (q (w 0xaee00680070575 0x236612b890b11b1 0x1b9248cc16d0241 0x1d5a48dc6d70b1e) (w 0x7fc0d2491d89d6 0x24860348122923f 0x1942491c2d70775 0x1e2443b492584e2))) (q (q (w 0x24a62208588924f 0x1622495c1730565 0x1caa225c50f0896 0xa7c2bc492d917a) (w 0x1fc2497c4f90ac6 0xd9c1eb49318ac6 0xd241dd493387aa 0x22441dc49358772)) (q (w 0x24de17d872e9123 0xf4a49cc413077d 0x14fc2c2493b8752 0xf4c01b83d4927b) (w 0xf5a4a0c3a9127f 0x5ec22d4943806a 0x13ac27882e2928b 0x252602981e2928f))))) (q (q (q (q (w 0x1dd2434c3a910d1 0xc8a4a5c3a9018e 0x143c2c4494d870a 0x254629f893e929f) (w 0x4023e5c7cb0af9 0x9bc34b41018876 0x254e1d488328d2f 0x24924aac44108b9)) (q (w 0x1a72492c6bf02fe 0xea43a049578752 0x256e16b83be92b3 0x5fc230495d819a) (w 0x91c1d880b092bf 0x11624b0c0ed017a 0xeb41dc496386ce 0x1d4e1d4875292cb))) (q (q (w 0x22a215dc00b0575 0xecc34b48a989d6 0xaea34bc6bf124a 0x1a441842bb8db6) (w 0x249610284fc9063 0x22024b3c3ad1245 0x163437248818b1a 0x1b7420a888092d3)) (q (w 0x1a5c36e89690d2e 0x2206219845a8d2f 0x25a61b183650b11 0x1a5c354826b0d7d) (w 0x1aa649f82c48d2f 0x15da35fc3a90fc1 0xd1c1db896b8a7e 0x105c230496d8686)))) (q (q (q (w 0x1a5c370496f82f6 0x25b61a2896c8d2f 0x103c15d850f0f65 0x14ba15dc73f0836) (w 0xb5c18c4971870a 0x25ce1778385098e 0xc6a4bac1cb09a1 0x3dc1ec805506c6)) (q (w 0x25e618083d292ef 0x24d4211832f07ea 0x25f61d4886492f7 0x246e37086971235) (w 0x1b5c2c986dd0576 0x158c49686e10d2e 0x1b5c36d85930dba 0xaee48d86e10d2e))) (q (q (w 0x1a5e39585631179 0x48a48dc3af07a9 0x3e43cb492d8196 0x26062a1847492ff) (w 0x11d24c1c24b04c5 0x247e2a18479123e 0x7824c2c3970645 0x235437249878376)) (q (w 0x203a4c4c6db0b1a 0x1e2445682350492 0x203e15d86db056e 0x4924c5c0bf12cd) (w 0x1b5a4c6c0f500aa 0x203c36e85931312 0x164c370480f82fe 0x163c24286e49313)))))) (q (q (q (q (q (w 0x262437086dd0db6 0x1b6c40786d68db7 0x10541db46d78dc2 0x1b7620a813e8db7) (w 0x1e0a372c1bb04c5 0x1d5a3c1c02d005e 0x2f412c480f91fa 0x7f40d240bd8336)) (q (w 0x12260d5848883fb 0x23f6262806303c1 0x1e824c4c05d0635 0x22ea3d0c327070e) (w 0x22ee1ec83d505fa 0x263e0cd824504a9 0xc0a3aec2230eb9 0xc641918369005e))) (q (q (w 0x264e23286009323 0x1792373c1730dcd 0x1984003800b001a 0xe0c1c6800a8cc3) (w 0x1c6c00388b6932b 0x7c00a81da8e37 0x23161d788c4916f 0x1d524c9c4bf1325)) (q (w 0xdbc28d47558826 0x150436549978436 0x141c3a583c49333 0x3243f7474b85d2) (w 0x3d407585c91337 0x3e41eb499d8486 0x1aae06986aa933f 0x20a6121882904bd)))) (q (q (q (w 0x17224d0c5930d19 0x17224d1c0f501d6 0x6e406185c98d56 0x17224d2c24304c6) (w 0x2694053825f006a 0x90c35545c98486 0x90c34587be934b 0x172612188c30b92)) (q (w 0x61c3a587390d01 0x97c0e086891346 0x3e4341899d0d0e 0x61e121872d01ae) (w 0x61c0e0c4250b11 0x61e32482431032 0x61c343c53f0b05 0x23420c3c2431032))) (q (q (w 0xf8c342868102fe 0x3e4341818707be 0x1cb434786491346 0x1a3c2e4867904f2) (w 0x1a060bf82b2830f 0x1f240c3868b0bbd 0x61c13c8648830f 0x61e34785c90cf2)) (q (w 0x21fa2e4c54704b1 0x248a341c56d082a 0x8d445846898752 0x1a2c14d82b11046) (w 0x1a1434789a10ac6 0x14040e046838d06 0x1efe0bf82b68383 0x1a3c341858d0d21))))) (q (q (q (q (w 0x20660bf88308f93 0x1ea2411c3ad108d 0xa344c748318a12 0x61c138867c908f) (w 0x5fc3ec41878d1e 0x1f24346858f0d0a 0x1a3c34186910d16 0xeca0c3c1870c92)) (q (w 0x1634342868d02fe 0x1a3c13a86790b1e 0xbfa33cc1870cf6 0x19ea33ec49106d2) (w 0x1924347818704ee 0x1e1c23646798cf2 0x1a0e0bd846088db 0x25c23c3c39712dd))) (q (q (w 0x92412f47c98a1e 0x1f0605987c090ff 0x1a32458c17d056d 0x1a363458593090a) (w 0x23524b7c36308c1 0x1a34342468b8d16 0x1a3c13b86490d16 0x61c33d86790d22)) (q (w 0x13c41c88530830f 0x19e620c87ca8c93 0x194233dc0cb1121 0x54c1b646518dae) (w 0xdb61a9892482a7 0xcda342c49d1111 0x158c4314337881e 0xcc619887a08d17)))) (q (q (q (w 0x1b0227fc00309fd 0x88c15b468d819a 0x1a462ab87cc8d1f 0x44a12ec55904b9) (w 0x91c05e411387ca 0x1b061d688a6817b 0x1de227fc05709fd 0x1f9a36bc6a300ae)) (q (w 0x64c43d47a1814e 0x171c2e282d08f97 0x17161a5857c85a3 0xf941d380d90791) (w 0xb8a06cc55705d2 0x24d41f2c02308e2 0xb1a238c0cd1056 0x151c00b85f100a6))) (q (q (w 0x154c2ab87168f9b 0x118c17484808fcf 0x14c0dc81e08903 0x155c17483c890c7) (w 0xb3427184689113 0xf6a271c53b0a66 0x24342ef48a7875e 0x24960bf812691ab)) (q (w 0x76c2ef81b712f5 0x5b41568335107e 0x49c01081231122 0xa6c121805f0006) (w 0x3340cc825b0532 0x1aae35585470e72 0xb0c4b8c4230779 0xef24bdc3290666))))))) (q (q (q (q (q (q (w 0x164c392498f85c6 0x26864368722933b 0x1f624cec58f1339 0xfd44c749a38e42) (w 0x25ea4c7c44d0656 0x25c23e6c0cd0f9a 0x145c24a497185c6 0x154c2aa86c4934f)) (q (w 0x1b3c2ad86fe8aab 0xcbc4b845558aaa 0x14642264971864e 0x15242c185850756) (w 0x22cc42b84ce9353 0x25c44c748b3852e 0x14fc2a189a892e3 0xa6414d88b312e2))) (q (q (w 0x6d40ed48b38bbe 0x263e07585e692e3 0x1eec2f380bd0d81 0x1c2a05ec0cd11da) (w 0xfd446a89ab8b1a 0xa6c38788910e1a 0x91c1d6868d04ae 0x5d438480cd0012)) (q (w 0x26aa46ac6ab017a 0xab4387821d0a22 0x26b6384829b0bbe 0x9144d7c75d0561) (w 0x2f438489ad04ae 0x14c09180350062 0x1aac46a85e7019a 0x1c7c4d740318e1a)))) (q (q (q (w 0x2f60668257048a 0x133446ac5910e45 0x150c1d489a8935b 0x7c44d684710a7e) (w 0x49c0b6871f0e4e 0xa6c14b80cd03b2 0xc405e8253051a 0x78c4a487cc88e3)) (q (w 0x66c14c829b0d56 0xab40ea81268f9b 0x1f3403486c09293 0x3344a4819b03c6) (w 0xc8618183208f9b 0x6dc44887a9065e 0xeb436080ed0432 0xd438f877903e2))) (q (q (w 0x73c093812302fa 0x66c23889490f9a 0xa3414d8297019a 0x11c635580bd0532) (w 0x14c3ae897103e1 0x91c448897b066a 0x11c412c871f8a8e 0xa5c14d828d0532)) (q (w 0x2f635580cd017a 0xa6c14682990e3d 0x33412d8259052e 0xb1c4bd44718d56) (w 0x6dc3d483208e3f 0xcd419781f10432 0xeb436080ed1122 0x1aac14d828d0e3e))))) (q (q (q (q (w 0x7440e681930336 0xd4093817d0f1a 0x33423881cf0246 0x242c41c885a836f) (w 0x5b401a81b704ae 0x3340e781270246 0xcd44d741b788e2 0x23b40ba82451122)) (q (w 0x91c2a383bb0586 0x15e406686ab04ae 0xb8c029879309f6 0x91c49a83bb0586) (w 0x33412b85410a8e 0x11c40c9819b0d56 0x1c8445941cf836e 0x3dc4ce87930b1e))) (q (q (w 0xa6c12980310d56 0x49c0b6819b017a 0x73c3e681d90246 0xc860668471036e) (w 0x1c7c36087931339 0xa643e681d90642 0x66c0db81cf0536 0x1aac01880bd08e2)) (q (w 0x13643ee4031819a 0x25bc22d40bd892e 0x73e0dd825e836f 0x76606186370d81) (w 0xc86015802f07b1 0x262219ac2f50fc9 0x10b41e3447185b2 0xe24003449781ba)))) (q (q (q (w 0x61c3ea45798726 0x1aae0c3883c8c6f 0x1652152c1870549 0x61c0004595830e) (w 0x16fe0c385be8003 0x17020a6c1870299 0x61c2de45c1830e 0x79e0c381e68b7b)) (q (w 0x1d9a34cc1870d31 0xfd42264187830e 0x1c861b885308e3f 0x1d9e37a837f0c85) (w 0x14ae0ff81f50a55 0x34003800b0bcd 0xa9419247098e12 0x1f563f987fa8f9b))) (q (q (w 0x1ecc1fa836b0cc1 0x1d5c3a4834f10ae 0x1962151c2a30536 0x198c3a484150b26) (w 0xf52151c6650546 0x17121d8c3b101fa 0xd1418d45c58692 0x1b8e37185228fbb)) (q (w 0x1f962a380f904c1 0x124a0d0c1a108f9 0x16723fdc1bd05fa 0x167613282610366) (w 0xb6441ec0cb077d 0xefc00a831a9167 0x12ec248494985b2 0x33447688d892df)))))) (q (q (q (q (q (w 0x25c607c826291b3 0x25ee09280a7024d 0x26260bf843908bd 0x26a64a083a912f1) (w 0x136626c84dd0b05 0x137612f88f704c1 0x90c39688f704bd 0x26b6065892491ef)) (q (w 0x164c38449af80c2 0x206640c80309363 0x11823e0c4030f81 0x16429149b38302) (w 0x3b405f8122936b 0x20161218804936f 0x824dcc3a90db5 0x14da4ddc4150752))) (q (q (w 0x3e4132453785d2 0xf5c46f811e937b 0x250e01c894291bf 0x14de2f5860f0a6d) (w 0x1ee240ac2cb1029 0xc4423e49bf819e 0x12c18649c1862a 0x216414e88569387)) (q (w 0x13041cb831890b3 0x271e02a85ce938b 0xa8e32682a30ccd 0x272625d850910a9) (w 0x272e27584c708f9 0x15862b082870ae5 0x273635887490e1d 0x6e23d801b03f9)))) (q (q (q (w 0x7f6232850912dd 0x29609480e10149 0x6924b7c4bb08e9 0x11944b744f989f2) (w 0x7c626c81f092df 0x1ea2394c4d90e51 0x136414a47a989b2 0x1e6e26c879a852b)) (q (w 0x1fca2efc4d90bbd 0x13643ec47f389b2 0x1cae26c872a8fb3 0x1f3a149c4d90525) (w 0x136400347cf89b2 0x8c626c8230800f 0x32005c4d90015 0x1364314400d89b2))) (q (q (w 0x121626c84848c53 0x234a456c4d91159 0x136439a48d389b2 0x200e26c88028e6b) (w 0x1d7244ac4d91129 0x13644ca475d89b2 0x15e626c8578932b 0x1f52418c4d91061)) (q (w 0x13643d647d589b2 0x1a5e26c86968f5b 0x173a26cc4d90b39 0x5cc323459d81d2) (w 0x13723a2c7450cb2 0x19aa365c2430d96 0x3a4e7c17502fe 0x342f149d1800e))))) (q (q (q (q (w 0x342e749d3800e 0x275e262831893ab 0xadc11185df0565 0x1a4266898493b3) (w 0x3400589d0930b 0x65c277847693b7 0x13bc23e49dd8992 0x9824efc4c9032e)) (q (w 0x2786078888f911e 0x172e003800d0b95 0xa444f1c75d056d 0xa6c3b749e58566) (w 0x1c00589d493cf 0x194e034865293ab 0x27a607382eb0791 0x278a4f5c4cd11f5))) (q (q (w 0x7c2147c2b3051e 0x1eaa4f1c225045e 0xda42c049ed8336 0x11324f7c30306ce) (w 0x27c641d87b306d6 0x14ba1f9c55f07e5 0x1b924f9c397099a 0x2c2e546e58496)) (q (w 0x274e00589d28b97 0x8d4266899113e5 0x132c3ae81e493eb 0x432423c19b108e) (w 0x14c0ed49f78eba 0x13240d449f9836a 0x11724fdc1db03c6 0x3ec3bc445d870e)))) (q (q (q (w 0x19f424940ff81fe 0x27f62fc872c8cfb 0x177a147c17b051d 0x1de2461c2431186) (w 0x17d2074c0e901de 0x14b24ffc3890726 0xb43bc45138a26 0x280e17283cc9403)) (q (w 0x281602f80530b9d 0x96c122819303e1 0x6bc2414a0784ae 0xb5423e44838a0a) (w 0x10f42fa4a0989da 0x14443d44a0b8866 0x1672506c7f3053a 0xd8418140ef81de))) (q (q (w 0x1f322cec31f0646 0x12fc4c34a0f85d6 0x20063d18800930f 0xe5c32987291309) (w 0x1ca61c884608ca7 0xae24c2c38f0a61 0x1c82508c1750fe6 0x10642fa44df89be)) (q (w 0x5b44f24721881a 0x1b3a50ac6651427 0x20ea50bc67501ca 0xdae2b1858306d6) (w 0x1372139c2730a45 0x146a26ec25f0b2e 0xfd42fa45978432 0x1d5c39f834f1433))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc1b585170e56 0x13e423c4a1b9076 0x12bc39144f988ea 0x68c23c4a1d8e26) (w 0x88c15842db85b6 0x288613a8522943f 0x1eca511c75d03c5 0xfd44f84a258a2e)) (q (w 0x1242513c73f1076 0x12cc3494a298a2e 0x1dc35544b38d66 0xbc424a46ab827a) (w 0x2896512872a892b 0x2076121881d11ed 0x34003800b0b99 0x22a645488ac8b9b))) (q (q (w 0x1eb60f887ad1451 0x7c23cec2d50f39 0x13043794a2989e6 0x244628589109457) (w 0x1ecc2878a190b09 0x158c3ab857b09e2 0x28b628d87b29433 0x108627b84210aed)) (q (w 0x28b2517c3470c59 0x155c35b4a2d86d6 0x28be51785768d6f 0x229a00ec01d0699) (w 0x90c4cd434d8886 0x266e2638a08914f 0x2442257c4af09c5 0xe9424b44e38982)))) (q (q (q (w 0x12062ab8480892f 0x200a052c3a70149 0x156c4f4491182f6 0x120e2ac84828ab7) (w 0x23fa29bc5570a6d 0x5840a648ff8aae 0x120624f8480829b 0x28a24f4c2a11419)) (q (w 0x159e2bd857d0ace 0x229c4fe4295852a 0x18a400689d093fb 0x20ea4e8c43d0866) (w 0x15141304a098866 0x278c0f687ac941b 0x1acc24e86b49453 0x1d6e3ad87049463))) (q (q (w 0x217e149885f03e1 0x1276258849d0ddd 0x127437684a70e21 0x3400382c8893b) (w 0x9243d644b18016 0x1bb60dd825f0a8a 0x128e35c84a30d69 0x1bbe207841b0b95)) (q (w 0x1c4606083ad0ee9 0xefa3baca250e7d 0xb843db87ad803e 0x119425e8798944b) (w 0x2276207889c9467 0x28d6232819d0f6d 0x180616482c50c01 0x171a51bc34b076d))))) (q (q (q (q (w 0xf1c34c83a5095e 0x171e1a182e2895f 0x1de2501c4251405 0xf9c4244a398182) (w 0x2c00682c29093 0x283a51dc2e105ba 0xc3e187830d059a 0x18ba19dc33b0615)) (q (w 0x19c2317c41512b6 0xcac226467181be 0x106c4ed4a0f864e 0xe941e34a3d881e) (w 0x16540718698947f 0x1b9607586e481c7 0x290605f80cb0bcd 0x1b6a045c08b0135))) (q (q (w 0x1c00682c70586 0xcdc1c8809b8016 0x10543b08461036e 0xb8e17186da9487) (w 0xee2522c36b10cd 0x238c3954a478756 0x1de40da8a2291c7 0x288e034898b0996)) (q (w 0x288c316832b13e1 0x22cc39f82910e56 0xc8a511ca130ac6 0x292616b84cb12d2) (w 0x1a8c511836b1139 0x18b2511c6650782 0xdac0b68a0f113a 0x158c1e087351076)))) (q (q (q (w 0x13dc1d5800a9497 0x22cc09f83b70ef2 0xb5c4c5836b113a 0x1bcc2428a4b149b) (w 0xf7c1f0844f0cca 0xa6c5224a4b87ba 0x131c4c08922948b 0x1aea4c0c4eb05ae)) (q (w 0x113c5114a45948a 0x103c3164a238222 0x158c41d8a0f13e2 0x113c1e084cb149f) (w 0xf045274a519426 0xe82529c44f149f 0xb5c524832312da 0x1a40be8a5114a6))) (q (q (w 0x164c3508a1313ca 0x1cd2350c44f1446 0x29345298a2382da 0x103c1d583b69493) (w 0x113c1e089f0949b 0x106c1b5871a94a3 0x9d45244a55881e 0x29344f846a18d42)) (q (w 0x175c18382cb1493 0x1b3a52bc44f0bde 0xf1406b80e509b2 0xba4529892f14ae) (w 0x292c1e08717094a 0x1c8c35086f306fa 0x1a8c50a86750856 0x28b226cca1b0222)))))) (q (q (q (q (q (w 0x1ecc132892f8432 0xf1406b80e50d9e 0xf0433a842b14ae 0x1c5c174872306fa) (w 0x136425b8a4b1446 0x286c35086f30e46 0x136613586cc896f 0x238c350c0bf0bb9)) (q (w 0x1cfc1dc80210bee 0x136420783ab149a 0x12dc2c98a2314a2 0x293c16b8a48896f) (w 0x1df2471c44f0782 0x279441d8a2d02a2 0x285613486ce93cb 0x238e47189e593ca))) (q (q (w 0xf0433a8a570795 0xba439184a506fa 0x238c37989e50e2e 0x19921bec6651436) (w 0x292c25b837d04e6 0x164c13b866284e7 0x2862139c4b704e6 0x1da42c4437d8d2e)) (q (w 0x172c37784450e7e 0x289a25bc44b117e 0x172e22783c10d2e 0x1e4a139c48504e5) (w 0x151c12f46ef80d2 0x6b60d685368ed3 0x11b61d1853b08d9 0x1ae43a4840f14a1)))) (q (q (q (w 0x172e2c982730b96 0x276c0f884451219 0x112c14d829f0522 0x9bc40e85e291c7) (w 0x3400389e7096e 0x1cfc207800b13b6 0x22fc3a7844b11c6 0x207652a8748896f)) (q (w 0x95225bc4b70d72 0x9cc25b48e38326 0x1bca25bc5cb0b26 0x29122e5c6410092) (w 0x148a139c4b704e6 0x37c32344b784ce 0x3541de464781ca 0x34003800b058e))) (q (q (w 0xeda1dec4f71476 0x27962bb80211182 0x9840d580d70e95 0x1a5c39f4a1984be) (w 0x288e1b587089437 0x22fc50d8415081e 0x28b60bf8a42944f 0x1baa513c273144d)) (q (w 0x22b42894a4587c6 0x244a289c2910e56 0xb1c36d4a498866 0x11b6299846c9497) (w 0x1c22299c72b0acd 0x19522b3c40f0836 0xb8a1f1c3e707c6 0x2732171c4150042))))) (q (q (q (q (w 0x1c342b68a4f9442 0x294e13b865894a3 0xcac52889f11426 0xf042b6862d139a) (w 0x159a4f8c70d0ac6 0x9cc51389f106d6 0x15b42b38a4e93e3 0x29041dc4a1386d6)) (q (w 0x1964526847313f2 0x1c2411183ab04ee 0x4fc39f84f70e56 0x284c2b68567139a) (w 0x9cc38689f106d6 0x292a239c9b504e7 0x18a451d8007001a 0x13dc20a89090866))) (q (q (w 0x28241de49cd8dba 0xccc026808a93e3 0x22e28c8914809b 0x146620a873f0e56) (w 0x10544af89cd145d 0x86445b49cd8ac6 0x1b541d687b301aa 0x23e4395875d0262)) (q (w 0x10543a4873f0522 0x23e43a489cd13e2 0x9cc51384150dba 0x4c6139851908e6) (w 0x2082139c0a701a9 0x150414d88e309f6 0x1162239c4150c5a 0x14fc17144fb871a)))) (q (q (q (w 0x146620a8a2f12da 0x28ec1de896b0db5 0x2c16343bd882a 0x1c444df853f0842) (w 0x105451d83bd0db6 0x10860bf8652877b 0x1c22316c3df1489 0xb041e1465385a6)) (q (w 0x38407142bf857e 0xbb439e40e18d32 0x12f419140e38a06 0x1a662a1847a8583) (w 0x48a350c0cb0d41 0x12ba2fbc3bf0bee 0x132c19144af85ce 0x1c5236dc2d700d2))) (q (q (w 0xd62388c4d50902 0x120428385a70416 0xb5c18e420b8e22 0x66c43d43598996) (w 0x1c5600382c68e23 0x1cf635a84a70d59 0xc6239fc0cb123d 0x48a3aec323005e)) (q (w 0xe3c003487b8b76 0x11c44c48b7870a 0x2c61d680b09133 0x1f5a257c4af0789) (w 0xf74379496b8376 0x1142cc43dd8e1a 0x63c16780bb00e6 0x2ee21c83d2808b))))))) (q (q (q (q (q (q (w 0x16a424781ed03e1 0x160c29e85690ad6 0x2ea0c7c5090f12 0x1fba0f6c7f10a7e) (w 0x142c42a459981a6 0x7360e682b08a17 0x16a61df873f076d 0xacc086828d1159)) (q (w 0x1cfe3d28572821b 0xcac1978337073d 0xe5c34e8a2e866f 0xeac2068565066e) (w 0x103422d817108b2 0x9dc135864e82e3 0x100414080a8866f 0x10342b283ab0c56))) (q (q (w 0x103422d85650af6 0xa7c2be40a982e2 0x10c4054417189e6 0x100621985848153) (w 0x103612580fd04c1 0xea44dd80d50c55 0x1bec21b83bc89e7 0x1bee37f83a91376)) (q (w 0x10dc49d83b10d51 0xec61d489bb077a 0x1c44354c2770d5d 0x1c4437d83b10cae) (w 0xec64da81311412 0x1aa637f86a90cad 0x287c42f46fb8262 0x26d437d829b0f96)))) (q (q (q (w 0x171423946fb882a 0x13ca239c29b13ce 0x26e4239828f081a 0xec64da83b10df6) (w 0x1cd2206c4371195 0x26e21d8c3b102fe 0x15e4005800d0586 0x25b41cf44738726)) (q (w 0x6dc21884731486 0x5fc20a895f08b6 0x2a4404809a88e7 0x26e0bf8473081a) (w 0x1c32206c8430aed 0x13ce39384738b22 0x15e628a82fb091d 0xefc1dd83f70845))) (q (q (w 0x272401c81fc87ef 0x28ec20983b683fb 0x1bee2a389348b8b 0x1c460d188370f6d) (w 0x26d4495828d13ed 0x1e8c13f848c8f4b 0xadc15981f703e2 0x924456448d91ea)) (q (w 0x1fbe29b85fa8f97 0x20260bd87f30565 0xeca41bc0a70211 0x17c300484382e6) (w 0x1b940dd81e110c6 0x1b962ef8a068c03 0x2156223844313b5 0xf5a42fc1310d5d))))) (q (q (q (q (w 0xea407c897f11ce 0x143c18083da90c7 0xf6e2c285890a7e 0x201a465c3610601) (w 0x102c22d48078826 0x1622495c43111cf 0xb140f6497f86d2 0x97c0e687aa83db)) (q (w 0x26c20e6c2431186 0xccc194832d0872 0xb1c16283d30ef2 0x173c2c685f48f57) (w 0xcb43d585e10262 0x24fa3d5c3330652 0x10c449f4437886e 0x15ac514848e9363))) (q (q (w 0x1424261853d0ad2 0x14e41e4448f9226 0x4c439345358a6a 0x69400b831c939b) (w 0x1e6c23a81ff068e 0xe6e1cd89b2863b 0x16824d9c0cb0775 0x1c3d545a18c26)) (q (w 0x265400689f18e36 0xf941dd49f7871a 0xbec28543e5926a 0x1eb601187ac8a17) (w 0x1fca4fcc2d7123d 0x27e44914a07844e 0x98412481f093f3 0xfd41b38a3a9427)))) (q (q (q (w 0x22ee1d488bb07ae 0x287e20e8411000d 0x1ca23f0c2fb0fc1 0xfec09b4a278826) (w 0x136e1d684da826f 0x2712514c4311235 0xb644d949c585ea 0x28be20883b89367)) (q (w 0x290e1d680c30771 0x291600f80ab0589 0xc03082c10605 0x261627a89848583) (w 0x292e27684c90a61 0x293e193832f0845 0x225644a82ef000d 0x12d425188a10d59))) (q (q (w 0xd144ed4a518a3a 0x24e252ac3f506c6 0x102c4ed42dd85ba 0x86e10d80949273) (w 0x276a3efc7df0b05 0x3b40074a578826 0xc0c3ee4a5981ee 0x276c20d83b68fbb)) (q (w 0x20ec1b584431476 0x279252dc3a90d7a 0x110c4ed88690836 0xea452d883b06d6) (w 0x1af442f86bd0ac6 0x296e00180d493cb 0x29761c3839113b5 0x297e08280fd001d)))))) (q (q (q (q (q (w 0x116c230843114b9 0x29844068a5694c3 0x2512530ca610816 0x17541094945882e) (w 0x126c43c45d588a2 0x29964b4845e94c7 0x112442c4a67887a 0x1f2e3e582b090b3)) (q (w 0x1fca534c175056d 0x1e9c0b582b30452 0xadc50382b294d7 0x23861c788e0940f) (w 0x22a6114872b1151 0x2986358877f14c1 0x271419a82d313b5 0x24e219ac3a90fc2))) (q (q (w 0x28c44ab89730eaa 0x276a19ac3a9066a 0x241451445c58b8a 0x28d400785c50816) (w 0x11943f086930ff6 0x1ab439e86d90972 0xcd624c83a9066a 0x2ac1ea83ff0a91)) (q (w 0x2b42a44905814e 0xee41dd83f91176 0x2b623283a9120a 0x28ec45dc4ed12dd) (w 0x3c056850b13b6 0x1a4c35c87fb146a 0x1cf425c84b508ca 0xc62056c4990d5a)))) (q (q (q (w 0x142e45082f514aa 0x25cc51e858f0d79 0xb5c4ab850b0946 0x2152056c499015a) (w 0xbd445089d705a6 0x142c1c788548a17 0x12b451884b31142 0x1712056c0ad0db2)) (q (w 0x12b452887e10862 0x1ac419a86b90946 0xf52056c3a9015a 0xdbc10d433590aa) (w 0x11c02085948437 0x163c2ff86bc86df 0xd9452a84150d62 0x7f417f4431947a))) (q (q (w 0x163435e42ff9392 0x1ae2251c6b90862 0x102c52e44ad8b1a 0x163c35844a38946) (w 0x10c435e84a30967 0x128e399872e8863 0x1aea285c36506c2 0x18447244318862)) (q (w 0x20e10080828b2b 0x116a2e2c63303c5 0xf5a218c45f0862 0x3f413142fd85fa) (w 0xbcc1ac42638496 0xb5c3bd435980ae 0x18ce065881288b7 0x10c236cc58f0efd))))) (q (q (q (q (w 0x298435c47338872 0x1dee35d858f0b1a 0x1f862c988930d71 0x26ec01086b1147a) (w 0x29641d4877b0d7a 0x20cc358477b8d76 0x1fea409c5930ff7 0xcd23fdc3a90ef6)) (q (w 0x1fec2c786bd117e 0x1dec1d488130d72 0x29c16243358d76 0x1dee49d89410f2e) (w 0x12b23fdc00914b5 0x23e435e86bb10b2 0x1ccc35881650cde 0x19a419a864d02ba))) (q (q (w 0x57439986b102d2 0xe7a334c3350c9a 0x1b8c1df848f0686 0xfbc02487b10166) (w 0xb9432686ad1196 0xd0e31d837106c2 0x276c247c5690b09 0xd840c08343071a)) (q (w 0x10c449f80d708b2 0xea441984391276 0x19a435d80ad066a 0xcd62058a56815b) (w 0x14bc2c0856b13c5 0x6e00d83548687 0x82a334c58d0cc5 0x1edc161420b88fe)))) (q (q (q (w 0x1eac2ee473388f2 0x1cce39981a30bbb 0x1bfc1f183ef0dd1 0x163438747b79092) (w 0x2674419c70b1027 0x13ce279872290ab 0x1fea450ca3b08e9 0xeac1dd83b70822)) (q (w 0xb4c1c783229197 0xc0618083d691cb 0x241620584130be9 0xf722b3c4150acd) (w 0x4443db43dd8c5a 0x238e14b88e28f6f 0x1c4227dc41309f5 0x15a4200471181a6))) (q (q (w 0x24e61d789b08803 0x142a470c4c711c1 0x155c071450b888e 0x128e22384a281c7) (w 0x237a070c2bf01c1 0x58435545579266 0xafe15f84ae82c3 0x562257c6690ccd)) (q (w 0xb5445d46698502 0x22ee2b48a488d57 0x14f43d182110921 0x1bd425c86a48423) (w 0xb1c4cf85e28923 0x3dc2f344b9858a 0x10e449f48df81da 0x2596060896492df)))))))) (q (q (q (q (q (q (q (w 0x151412489dd03e1 0x10d621a88e6933f 0x1a72473c43909f5 0x28124d8c3ab0816) (w 0x7924e2c06903b2 0x1844e3419d833a 0x1f7c4cc8238938f 0x7de15b82b303ee)) (q (w 0x8e62b484450b09 0x1f7e01889c51249 0x1b424ccca050245 0x2716016826504de) (w 0x27142e7898b00dd 0x48c35285f10b32 0x17524e2c12102fa 0x15437a84910ece))) (q (q (w 0x1d042e782cb0806 0x151c12386331056 0x190c33b842b138a 0x48c0ae817d02da) (w 0x1c3c1ef86a50242 0x1c92157c7df055e 0x1c9a392c5931346 0xfd42c242af855e)) (q (w 0x151c3a088911347 0x27160bf88170a82 0x22441fa83f90b09 0xc0a4eec74113af) (w 0xc8c4ce80370982 0xefc19383450636 0x151c12c884507ee 0xf044e2829713ba)))) (q (q (q (w 0x1f7c15787270236 0x11424e2c17f0e1e 0x175c2fd8213102a 0x1752109c5ef0bd6) (w 0x20ac3a082cb0806 0x1d9c10983c70746 0xf7c4e286f50922 0x19dc21587270aa6)) (q (w 0x5f40b6870f0c86 0x1f7c352815d02fe 0x27a109c2af01ae 0x102c51d8389011a) (w 0x234392870e811b 0x1a3426d8227003a 0x17c43ff85cf00de 0xabc1e0814910b6))) (q (q (w 0xa5c3f188ed0fbe 0x236109812711b2 0x23433b88db01dd 0x23610982af024e) (w 0x208c46888ed0b9d 0x27c0468726813f 0x199a046c7df0426 0x3b42e7409f84f2)) (q (w 0x102c3a0414981ee 0x1f7c47742138756 0x1bec16e83bf05be 0x2992113c0cd0826) (w 0x89c4ea843d02fe 0x232109c70f0426 0x3bc380885b018a 0x23b409388db0292))))) (q (q (q (q (w 0x271a062c0cd0242 0x33409189211046 0x1bc1fa832081df 0x20e41d480191122) (w 0x5d4157870112b2 0x314109844f02fa 0x52607780cd0246 0x52406681d91331)) (q (w 0xea44eb40ef81de 0x1e34046870112b2 0x46c109844f019a 0x1722046c0c501de) (w 0x3160668633002e 0x135a077c29f101d 0x1aea0a4c20506a6 0x28f450d41d98b1e))) (q (q (w 0x1af42c987e10d72 0xc320ecc6bb03b2 0x187c2d3836f0676 0x10c20c8c1910c3a) (w 0x217a102ca2713a2 0x1aea0ecc6bd03b2 0xefa109c9e50b1a 0x14083422785be)) (q (w 0xea43bd88a4800b 0x247c00b8798853f 0x65447e42af8a86 0xc860b9876085bb) (w 0xcee25f81970c01 0x6821a9c1bb04c9 0x7e44e0806d0032 0xcec0ee8987045a)))) (q (q (q (w 0x12fc01b86ed032e 0x1af200cc1bb1326 0x130c35c858d01de 0x6ec35d822b03ba) (w 0x3c125825e81df 0x7ec0fa82b0801f 0x23242c540ef81de 0x9240f880bd0a2e)) (q (w 0x3bc0e785410a8a 0x3a05ec3530376 0x131427f86ed05ba 0x6ec1a98019017a) (w 0x1af436c848c801f 0x63c37186bb10be 0x3e00782130d72 0x1aec2c484390965))) (q (q (w 0x1ae4284874f0d7a 0x270a007c00f0426 0x24ec357401986fe 0x98205ec2e50cfe) (w 0x672077c77d133e 0x2bc491419d80c6 0x297c13980350212 0x210c21080ef04be)) (q (w 0xac40f7899f033a 0xa3c11a84990e7a 0x12a43498a310762 0x2be35d800f0d6a) (w 0x7da077c0dd0789 0x1ae20cec28f140e 0xec435e858d040a 0x143c19a41cf8d76)))))) (q (q (q (q (q (w 0x1ae40e784530b12 0x1aec1d886bd0b1a 0x17444558354839f 0x143c024869113b6) (w 0x2f410182010a02 0x1d1c42b85890d5a 0x2974057800f0d6a 0xac40c0863b0802)) (q (w 0x1af42c686b9046a 0x37435d83e70762 0x19340e780ad0d5e 0x2f60b9866f02fe) (w 0x19fc16984cd1321 0x1abc35a850111fe 0x160c27a87a283ef 0x1acc23181f70a5a))) (q (q (w 0x109421e89db1496 0x1abc1f380dd017a 0x8d415881ef015a 0x2974057800f0d6a) (w 0x1af42c686b90802 0x5ec0e786bb0762 0x5cc337817f0c9a 0x29740e78461136a)) (q (w 0x1af42c686b90802 0x762007c6bb0762 0x3c056c6b10b1e 0x2b435d400f8d76) (w 0x1aea057c205015b 0x3e00786a704e2 0x3c326877f015d 0x1aec25680ad089e)))) (q (q (q (w 0x1fe4456400f93ca 0x2b611a829b1152 0x1782057c43d1015 0x2f622f840b087a) (w 0x6dc1a38a090bc1 0x73e20a86dd08c2 0x164c2c687010dee 0x10f422e41d98dfa)) (q (w 0x8163ec800e83ef 0x762109c3b31369 0x22042f0422d8e52 0x7de0ec822d03ee) (w 0xe1c1a2840b0bc1 0x8b420980bc845b 0x242205ec1d903ee 0x7de20581d98866))) (q (q (w 0x1c02116c5df001d 0x2f437b858f0e6a 0xfd420d85e0817b 0xa3e50d836b1076) (w 0xb763c082710cad 0x1bdc1d886c5017a 0xa3e14786fd0b26 0xcd61cb84c1124d)) (q (w 0xb7219dc39713e9 0x2f414787010b1e 0xac446186a885bb 0xb7436289b5046a) (w 0x1bdc3c0858d0dfa 0x2f414787010b1e 0xb7614d800e817b 0x4c404682710ccd))))) (q (q (q (q (w 0x1b943b5888a86a7 0x1f5c368436f8bbe 0xdba1efc13106a6 0xd4c36881b30372) (w 0x27a1a9c13107be 0x222a04fc6a5011a 0x27c393436f8186 0x24e421b800a813f)) (q (w 0xa0e14181f087bf 0x2142218c1310dd1 0x104c1134437888e 0x124607b82fc88bb) (w 0x23aa254c11b11b5 0x110c24744ad80aa 0x110c09787708967 0x9ac391412f8ad2))) (q (q (w 0x162e221871a89ff 0x162a2d3c99d0e45 0x21a41d4879710ca 0x1756221891a8b17) (w 0x169c098858b0df9 0x21a437e458b8de2 0x25f438d45e18262 0x4c437e88c50bc2)) (q (w 0x17841e885848bc3 0x4c437e85630b16 0x1d7a1e8c6f10b4e 0x23b42ee458b8826) (w 0x23443b288191046 0xc622d3c00f02fe 0x9c433145e185e6 0x1c8c37884ff0b4e)))) (q (q (q (w 0x180648587c28b4f 0x3c391881d1339 0x13fe2d3870b09fe 0x1d5c3a4881104b5) (w 0xf4438545a78536 0x2634350812087a3 0x187e41485dc8c3b 0x18ee01c802d0635)) (q (w 0x1772321c0370635 0x1772326c10501fa 0x263430e89af01d6 0x230c3b5461d82fe) (w 0x9dc00789a50c3e 0xf4430e8663136a 0x1c8c37884ff0d9a 0x13763e584dc87a3))) (q (q (w 0x1afa27fc34f09ad 0x13ec003461d85de 0x13ee30e84390802 0x15462a985510df1) (w 0xc0a119c2331309 0xc9c2098949113e 0x13ee27d8003072e 0x13ec2008917000d)) (q (w 0xac13244fb87a2 0xb5c19d461d805a 0x90c471896b09ae 0xcee11a89eb0762) (w 0xc644c882f10cc1 0xac230fc2d71362 0x9dc30f84d70406 0xe5c1d8833b001e))))))) (q (q (q (q (q (q (w 0x27ac4f984cd0842 0xcee1e889b5046a 0x3f43f48a291129 0x24e439b800a8843) (w 0x7b2331c1050c3f 0x13ec19d86630842 0x3f607e83288677 0x29c13988290211)) (q (w 0x201c2c5832102fe 0x3a190c7870826 0xeb43aa46638c36 0x162c0bf872d01aa) (w 0x239c1908787100e 0xc861e884fb0676 0x26d413b81cd001d 0x736513817f0caa))) (q (q (w 0x73219dc17312a9 0x17320e6c3d10642 0xf440e68401122e 0x12340c741cd8642) (w 0x12362c786f48643 0x3ac13044fb8e9e 0x13ec1e845cd8496 0x99227dc1cd0dd6)) (q (w 0xea407c88631286 0x19bc218848c8cdf 0x13443d444318dd6 0x73427d84308cff) (w 0x13ee44d800e8863 0x9dc34d89e7001d 0x10c4246865504f2 0x10c60e686eb07a2)))) (q (q (q (w 0x27e3808353013d 0x1a521a9c08d0ccd 0x1236158876f0f12 0x3f232ac1171121) (w 0x135c04e8a0f00ba 0x14bc29684c70292 0xffc32a81830732 0x1cb43b181510a7e)) (q (w 0xa6412187d90c36 0x6cc14688ad052e 0x177c10c8217037e 0x97a02ec24304be) (w 0x17441480fd891a 0x90c21881cd07a2 0x2b4158405d801e 0xf44007805d0536))) (q (q (w 0x2b6098828e80bb 0x1bda10bc8ad0a59 0xbec251428f8262 0x5ec0ce429b8a2a) (w 0x4de09b8144833b 0x28fa0a2c78f0f51 0x287c11342fb884e 0xbac1e24227800e)) (q (w 0x145448a40e781ce 0x105428c846085d7 0x10c6300800e87ff 0x3a246c3ab145d) (w 0x265438a40cd819a 0xe821c6c38d0706 0xc6418f834500a2 0x3400589f08947))))) (q (q (q (q (w 0x346068800e8a33 0x14622efc00b0e29 0x1dd420dc40f0836 0xbac28c429b8536) (w 0xe32300c4130816 0x26c434e8323075a 0xb642ce461b85ae 0xa7c4a080048d1b)) (q (w 0xa6400740058f2e 0xa7e1c585128533 0x952289c9ef1291 0x1d6212ac19f052e) (w 0x28ec48046938936 0x1a56259836b0836 0x111c39783690bfd 0x14fc2b488908bff))) (q (q (w 0x3ce07989188d37 0xeea350c78b001d 0xbbc4bb46a58a7e 0x16a616b85a885df) (w 0x26a22d2c12b0b49 0x3a197c32f0886 0x32c22e4247848e 0x142e285898888bb)) (q (w 0x3a0c9c193001d 0x95c007425984b2 0xa36146800e84af 0x3a14bc297001d) (w 0x93406a425b84b6 0x30e061800e81ab 0x3a064c0c9001d 0x66400740d381a6)))) (q (q (q (w 0x90e121800e8333 0x3a153c24d054d 0x914007425384a6 0x66e0cd800e848b) (w 0x3a0cfc19f001d 0x9340d241a38346 0x6a612681a8834b 0x3a353c741001d)) (q (w 0x1cb400746a98f1a 0x1abe415800e8d5b 0x3a358c839001d 0xa4c00746b38f5e) (w 0x1ad63e7800e8527 0x3a0f7c24d03dd 0x21cc00745f18be2 0x1aee360800e8d73))) (q (q (w 0x3a35ec823001d 0x1d2400746bf8e72 0x1b664ae800e8d83 0x3a36ec90b001d) (w 0x93448f46e992c2 0x1bc645c800e8ddb 0x3a37cc959001d 0x1db400740318062)) (q (w 0x1c0640c800e8dfb 0x3a38ac8d1001d 0x934371471b91ee 0x1c96453800e8dc7) (w 0x3a365c6cb001d 0x9344fd4729908e 0x1cbe4f6800e8e5b 0x13e239ac9d9001d)))))) (q (q (q (q (q (w 0x27f400744f9849a 0xb6e16d800e8e73 0xef239ec817001d 0x1c4400743bd849a) (w 0x1d063d2800e8e23 0x3a086c10d001d 0x93413946e58dca 0x1d26521800e84e7)) (q (w 0x3a18ec24d0639 0x1dac00744db89b6 0x1d66414800e8eaf 0x1712399c733001d) (w 0x93400d45c5849a 0x1d7e12688ca8037 0x3a3b0c24d0ff5 0x23400745998b32))) (q (q (w 0x1d8e457800e811b 0x3a157c24d055d 0x31400745c98b92 0x1d96402800e818b) (w 0x3a1a9c353001d 0x12a4007409f813e 0xdbe1b7800e8953 0x3a3b5c24d13f1)) (q (w 0x95400745a78b4e 0x93612685a8801f 0x956208841d0a31 0x16a633c81b70a31) (w 0x1de2317c62f0e4d 0x24f2028c05108e2 0x11c62c589231416 0x162c4828a470be9)))) (q (q (q (w 0x9a437289b48cf3 0xa2435c46e58116 0x182c31a8573050a 0xbac2ae871714c6) (w 0xb2c37286cf0b0a 0x192c201866d09c2 0x2514389854d0cf2 0x1612201c58b1416)) (q (w 0x282c39184030d4a 0x11c431786650b16 0x15ac12285488807 0xe0e1c189f688e3) (w 0xe0a1fdc3fb0265 0x123e22f88d7091e 0x1bf439985431245 0x136c18c8323005e))) (q (q (w 0xeec1b686988abb 0x1de40d180d3004a 0xab410e436d89b6 0xfd41a285f4843b) (w 0x18be4878a388c17 0x1ee231ac17f0e29 0x5416246798196 0xeb41c683190ec2)) (q (w 0x1a7416b861b12b6 0x304194461b9362 0x843d54699921e 0x843bc46a5839a) (w 0x21d418286a50752 0x239c21046a58752 0x1d1c2ee44218d4a 0x28a444a83d68d4b))))) (q (q (q (q (w 0x10841d483df020e 0x28a4006410791ce 0xf5e47380a70e6e 0x4041d480210d49) (w 0x4061eb81070876 0xedc16180f70c3d 0x239c1d488b3017e 0x4061d483b90202)) (q (w 0x104c205897d0019 0xb1405d41078202 0x41c4be800b000e 0xea4080840b0826) (w 0x4060be82048177 0x41e2b484430b01 0x26e21ebc9c107a5 0x2ec41089bb128e))) (q (q (w 0xa7409b814687bf 0xd14484413783d6 0x11d20a3c4391312 0xa7616a84ed098e) (w 0xac216ac2290561 0xc8a210c1f10b0e 0x188a21dc4c7116e 0x2f437f4587907e)) (q (w 0x13763b784dc8c3f 0x248a086c1730219 0x4c437f4623818e 0x12f417989ee8d4b) (w 0x165416b831b0646 0xbce29f83a91316 0x48a372c131149d 0xbcc1818037019a)))) (q (q (q (w 0xc6c19184bd0752 0x1c564c5859505ae 0xea40b6871f0b11 0x7a428d83b5023e) (w 0x104c1a7847b034a 0xc0c01b82c1098e 0xc6c19184bd0752 0x177c38a859505ae)) (q (w 0x150c4c583ab05e6 0x257c387411f8db6 0xc141e8899d0b1a 0x1c340bf880683d3) (w 0xf440f487270b22 0x1c5408f801b09ee 0xc8c26382f30bbe 0x150c16b83050db6))) (q (q (w 0x47e4c585950756 0x1c320f4c3450845 0xd1c27e42c191aa 0xe3445184f285e7) (w 0xed64c583ab023e 0x2152279c58f1355 0xd142ef8385071a 0xed408f898b0756)) (q (w 0x93426388548a37 0xeac08f838d0a36 0x177a126c3b51316 0x1d4418f834706c2) (w 0xeac2a182d70996 0xd1e08f898b0b2a 0x9341d480ad0d49 0xd8c2c0424d868e)))))))))) (q (q (q (q (q (q (w 0x1b641a285df06ca 0x14fc1d5811f049a 0x218428c411f9316 0xb5c4d88413132a) (w 0x262c2ee80550d3a 0x7a2126c11f1366 0xf6418d841b07ea 0x15407b82f705de)) (q (w 0x2f4098885485df 0x262c2ee824d05de 0x47c311869d1366 0x106c436434785ae) (w 0x1bfc37287230e1a 0x177412682ef068e 0x188c34e89b31316 0xb12126c2d7023e))) (q (q (w 0xbbe191831900aa 0x47c4d9898b0ef1 0x1a8c13287b4868f 0xc7c01b80390dde) (w 0x131c357834700aa 0xd1e12682d7023e 0x131c18f80390ddd 0xd9616b8055049a)) (q (w 0x28821c6c26b0d8d 0x47c357834706ca 0x1a427c434785ae 0xccc164831f0846) (w 0xd141cb8347058a 0x26cc12684c705de 0x47c35786230d3a 0x228208fc2d71316)))) (q (q (q (w 0x93621184b109d6 0x1ac16b89df10ad 0xeac1fa8923002a 0xe5c1cc8385049a) (w 0xb5c18f8319068a 0x241a177c4c7023e 0xeac1fc8923148a 0x28cc3558423068f)) (q (w 0x4c41b2ca4f0606 0xed622782ef0782 0xb5c4348a4d0499 0x692258c973098e) (w 0x2384119801f046a 0x682119c4c71336 0x175442b827309de 0x12c4119842307ea))) (q (q (w 0x131c08f82d70d12 0x6861da80bd089e 0xbba1dac415051d 0x6860d083b506ca) (w 0x138c00b800d0589 0xd0a1b2c4651466 0x26429743b5872e 0xed4035809988be)) (q (w 0xe5c4c888cf023e 0x104c1b282d7098e 0xbbc0d085e91362 0x54157892286cb) (w 0xd94157c2d700c6 0x68626381a10bd2 0x23840fa81d50349 0x1e5c1fa84231336))))) (q (q (q (q (w 0x1a2426382af04e6 0x68405d811f0962 0x1a24053879683eb 0x11f4290810686cb) (w 0xd94199801f076b 0x7d419181e907ea 0x68434480bb0962 0xc8a0d0c4c705ae)) (q (w 0x5400f843b076a 0x7d634484c705ae 0x47c0fa827307a9 0x1a220fac3a90d12) (w 0x12c41fa84230466 0xc0a0fac1f50176 0x27ca119c3270d56 0xda429581a503aa))) (q (q (w 0xc0c18982af149e 0xbbc26382d70b3a 0xd1c12641a583ea 0x131c0d282f1120a) (w 0x7d40d082ef0466 0x7d40d086ff0262 0x2641a1806a8343 0xc4c1578a4f06d2)) (q (w 0x272c2ce88cf0606 0x47c16b81a11466 0x2660fa82ef098e 0x15c14e85e90845) (w 0x248c4c0876b0a86 0x26400187610ebe 0x266263811f05ae 0x150c1d68a2501a9)))) (q (q (q (w 0xb5c04c83b7077e 0x2a04cc4c7023e 0xb1c14e8057129a 0x25942a183ab0dda) (w 0x131c16b83b7137e 0xe141ac41a18132 0xeb42ef86ed058e 0x17820d2c4c705ae)) (q (w 0xae20fac00b070a 0xb2418c84750a4a 0x3040a18141058a 0x10440fa81a51246) (w 0x131c04c81a1083a 0xabc21d414385ae 0x2640d084110286 0xcb204cc4c705ae))) (q (q (w 0x150c2ef81f505b6 0x3443ca8923091a 0xb5c04c84db098e 0xedc1cb824c8287) (w 0xca419682c70632 0x26426d84c7058a 0x1d720a1c14305ae 0x1afa0d0c1f5071e)) (q (w 0x50a0d2c2db0a86 0x2640d282d70342 0x67c42b4143898e 0xfd42c0852108fa) (w 0x1d741d583b707f2 0x136c0d281430666 0x26616b84c70132 0x50e1d683ab0bbd)))))) (q (q (w 0x90c38d81bf04bd 0x1c8c20f886c8343 0x69620b870d0132 0x1c320dfc5911399) (w 0x26439181bf036e 0x6960d289570dfe 0x256a0fac1bf0dfd 0x8ce04c81a504aa)) (q (w 0xb5c3ce831d0f31 0x1184386424d8132 0x6c27b87270b22 0xbc16b824d062e) (w 0x33c391877900ae 0x2640d2825508b6 0xdc23301a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,68916963040786473261711512),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,125906028175412),(9,130868728892618215167950853),(12,812120101421584147896101838865),(13,567044849865582774169654861944),(14,108313439338637),(16,14765670533),(20,129659876868988179732037639),(24,123156644962356),(34,126034243265919892595023877),(38,4442283510989952532075843041722500),(40,62871559102871348624564344),(44,1843241),(46,824225259779063860),(65,918838238302544004),(69,15101190319),(70,138548733771828),(76,16175112393),(77,139103322169497),(79,1135024762164027444),(80,7674638256168252850185),(82,129660504112334830194294803),(84,139103322202327),(86,16980295801),(87,132506252337312),(88,801725406134829203),(93,15101255881),(94,14362288214),(97,10000425012),(98,84121834528820),(100,84122639835188),(102,10268876852),(104,10537312308),(105,10000310324),(106,5756068780064155664437),(108,12618036865012607426579),(112,8052963399303364421297108674666500),(113,108203030288100962368938063),(115,103366625961301252696891399),(116,716156463525953656),(119,103366625961301252495368217),(121,118208171548820),(126,1085470876571680902),(127,824246153117728888),(128,132501419991092),(131,15973703895),(133,963870386419859607),(134,132506251943988),(137,1062183989246545999232332513305),(140,936859236566106183),(143,15369576601),(151,66499000721093323551645828),(152,2072663),(155,52291945368091361583186060),(159,16980476124),(161,14161658060),(162,76171219038349435975631013),(163,123709488210073),(164,138554371768461),(166,389300641935232441916208542080267184160785),(167,138004749852849),(169,122607224676495),(170,716157013416132750),(173,123705729663118),(176,386578382959305066761281567924922548912145),(184,139104395952301),(194,10773132750418941878276),(195,262470492037476332793191841836),(199,132506722295991),(200,245448970716099484315695084093870213472595122262843410),(201,95119098552372),(204,92919806599220),(205,125905424130100),(206,131956496326813),(207,125905692565556),(208,1035928530884550708),(209,125905155432500),(210,8449541141393497628792),(212,1026915284114505781),(214,8376892688969730191000593328693289),(219,123709823770784),(223,65978281762903),(224,909407),(225,886400735498763035596462563366),(230,1013410529593393224),(231,1139534415145467990),(236,123709823869081),(243,1751958533056086060),(244,9298167940976811319452),(246,1013428123457339524),(247,1135011021691519029),(248,12483674284),(250,117655798161505),(251,15101288601),(254,132506655170695),(258,16174546996),(261,59485224696296771090072243376925253698),(263,130870278536229392593764366),(264,9261337509272361509036),(265,16175079584),(266,103669226351082535891025928),(267,1085498367919390906),(269,131402243891334),(270,8781501455633728413838),(275,981897979001733253),(278,12685000756),(280,12483698833),(281,8449514097255543636088),(284,1794207),(289,12282388532),(290,12550823988),(291,12013690932),(297,103915862663220),(298,131956228079773),(299,103366039601204),(300,97867541938228),(301,103365100077108),(302,1022569908321486753358710095927),(305,118209782268051),(313,5756068781163868618805),(318,128150638163960843855085594),(321,138001394286764),(326,12685107252),(327,139103255052384),(329,139100905914420),(330,1139543211641258141),(331,12684992564),(332,12684861492),(333,139104328933591),(335,9335137998563494568081),(337,83571205636120),(338,1842008532686258180),(339,9298010295745312423989),(349,1491011),(351,3969998171224803875597914686913573309043097604),(352,131956428742776),(353,108311694327940),(355,116008275722372),(360,262470492037476336092465086468),(362,16174776495),(366,16980090932),(369,9335079445721226248392),(373,15503990991),(377,1135039063399211180),(381,103367511445551387431854102),(382,1040449725516660871),(383,8892371100950370828488),(384,69521167673662057521266822),(385,1035945575865442438),(391,245448422574926069058715598029328151317532899547348996),(400,132506654793888),(402,15053020595190753755202),(404,112709740839044),(407,126458535796936),(408,9298244508218461790415),(410,132506655137993),(411,100065759666229),(413,123709823778975),(415,703177750449056501326776868884),(416,126941195970631135958433804),(422,120410953269398),(425,138546787024920),(427,108203214755541699263078479),(431,126941269766614630185615374),(437,2072783),(438,623994323798500102361364496436),(439,1134989028707237940),(444,126035128835749417312296977),(446,16980516984),(449,1080987620258488521),(454,1008906380210077749),(461,132506252443793),(472,16980385975),(473,16174620832),(478,76473007712840831026266165),(482,12617996333166656798742),(485,12618009843414641926169),(488,16107044936),(491,584376917737195185381775278217),(493,72846267133972642369028230),(494,123158724812887),(495,1139543211977138364),(497,900803496478711895),(498,1049454175321366676),(505,126035128804232467466305562),(507,9298167931629485654164),(509,995397782834741403),(511,9335133490567028736160),(512,1843419),(513,8855450575807863488632),(518,9335115471769801638038),(525,139104328851662),(528,137451571462316),(536,968377283910877236),(538,123709756276895),(539,122609976574072),(549,16174932127),(557,1031445274437066899),(558,123708816695429),(563,15436906723),(565,107598678099293235598630948),(566,107602515179684354985713700),(568,124258908332084),(569,123153691902065),(576,13208364209366677250121),(577,108203030288100962167349295),(578,2072817),(580,108205022599515166208704582),(581,1076488417469587590),(583,123709957939360),(584,1040449725516685447),(586,8781695141206782714022),(587,103367511418528140332621849),(590,1035953272043544681),(593,4868352776762629605346744353718407),(596,689133765310586932),(598,905311496703254663),(599,1135039057694236696),(601,1794263),(603,11274739765),(604,7932789082711437377590),(619,1135037413527748780),(620,1080963974248136757),(621,13154541620),(622,132506587726007),(623,1085495065357164625),(627,107599010100150317097787465),(628,2271899778577775274351287710793772),(633,131956428742777),(637,12282208308),(638,1135039063399170220),(639,1135037413527888044),(643,13208332683068834390054),(645,123709488226457),(649,619039540994849255742266982533),(652,131956026753228),(657,1376296),(665,139104395952302),(666,12618126937555850543126),(667,1022569908321500267456127115302),(680,126458199482487),(682,14362787959),(683,569517405582612531626422485140),(685,103366404595866019775832071),(686,72544109497566629081940020),(688,114852565071885135562367005),(691,139103053660256),(700,1044962122311327951),(707,7896026206651404198021),(709,123708817088660),(715,1080995317645164711),(716,125906027847732),(717,3514711),(719,1022563257273840241868556894227),(720,108505150873358752861700110),(721,3547445),(722,1022575346974888866813080494109),(723,1139542662422102068),(724,76473413541211552953630880),(728,3547417),(729,3416349),(730,3547421),(731,3547423),(733,70125113953008977955586180),(734,1783483730447679532),(735,1819512527466643500),(736,1842030525603495980),(737,124826092304153396034289690),(738,70126110014145709307101237),(739,1026935627428962436),(740,116009483796532),(741,900799098364567561),(742,12282175635),(743,1134987379439861884),(746,14698602646),(747,3481929),(748,3514697),(750,131951194325124),(753,819735405523927094),(754,684627416702812184),(755,1008886589873487968),(757,3383639),(760,8412517030714137452596),(762,119860593524856),(763,8117391635286584262788),(764,824242854582845560),(767,139102651039951),(768,131956899324125),(771,3416421),(772,3449189),(773,1004424226965930104),(775,3383655),(777,3449191),(778,3481959),(781,574473397533615120672154124341),(782,12282044551),(783,1753174),(788,123710025072775),(789,139103322128532),(790,1008916275814670423),(791,8117472702278967279736),(792,3416445),(793,115458989695109),(794,1013420427345698868),(795,2150128559605231334346751075393563),(797,936859236566360199),(801,7674750865950549016711),(803,711652309847171095),(804,9335137996365679403184),(805,1013431976714690761),(806,1080982120351064196),(808,548888),(809,8265123243003834048608),(810,623989487689456338363210735767),(816,981897982155882520),(817,16175054900),(820,8191205651871689859214),(823,1035946125218472089),(824,819741999438700567),(828,125908846583941),(829,76170591758966837843533957),(830,70126220951341722898841734),(831,5111763979158729296402229006532776),(832,15101034649),(833,123709823778973),(834,13208413752811003355174),(835,1949907),(836,125908511432852),(837,16980222140),(838,70126184003803228830482565),(839,11745435808),(840,1022571721747150195846537592854),(841,13134644792563942072388),(842,139104328917207),(843,16980517053),(844,8117490740867269566598),(845,1135045109840314516),(846,125908847050953),(847,812122821762932697843544301585),(848,103366039478324),(850,16980295800),(851,120960373170228),(852,86321931550772),(854,12282150964),(856,118210654576692),(857,97868145918004),(858,10738606132),(859,103366958029716727928602697),(860,103366375145524),(861,125357748543540),(862,110512194084916),(863,115462210887732),(864,16980344884),(869,1035928530884755508),(873,76473782543656368075407570),(874,1139542662422733010),(875,7416248718502241697832),(878,887312490618208308),(879,138003609002161),(881,11275534389),(883,15101255839),(884,968358592548855860),(888,118210989957172),(892,120960708714548),(893,13758783636),(894,109411407282228),(896,110512261242932),(900,1008926177124515936),(904,127558717841460),(911,8265145769249180598430),(912,1139534415615606904),(914,1031424930250530868),(916,1031434826928947252),(917,16980091054),(918,596740298018057497146769309749),(919,1031427681043161140),(920,2810185),(921,72544109497576520995094580),(922,11342708788),(924,1031424930250424372),(925,87421443293320),(926,103366039642164),(927,63143218449827566906698596972170543164),(928,15100796980),(929,88518739886110),(930,88517128732696),(931,1085491220154384585),(932,14765154356),(933,255046176938117856474140295190),(934,16779190503),(935,16980517095),(937,127008023060630),(938,123709152665801),(939,12617670708),(940,12282028084),(941,8486529217774857560160),(942,1044949476249731207),(943,986396080735313973),(944,702645114753835061),(945,137999716352052),(946,100616321048628),(947,9298059812248247607377),(948,14161469606),(951,16174776489),(952,968384434159108228),(953,11812462745),(954,16980435164),(955,1044947826982305928),(956,80273342496888),(958,100617059377302),(960,963858841211764822),(961,968374535467376775),(962,16980385980),(964,16175128753),(968,100063611625513),(969,1085478022457639048),(970,112713432014996),(971,14899929238),(972,1044961022799585444),(973,76171182117838041390874820),(975,1085498367650955437),(976,118210788761747),(977,16845750444),(979,11812462749),(980,76171219038349435975631020),(982,14765301893),(984,17281748995341499459303909360840900616),(985,2072814),(986,12214247465),(987,117661166673945),(989,905316444572688532),(990,124523196739434889154707524),(991,15100936345),(992,6241689621),(994,1085498367650930864),(995,113260906135695),(996,1085495067438293168),(998,262470492037476332790507159556),(1000,812122821762932697843678453768),(1001,84630304899092368748363784),(1002,123706870710429),(1005,963857191877664901),(1006,4665501443022380666878840074731654),(1010,118211661455513),(1011,15436013655),(1013,14430027926),(1014,968374535333118072),(1015,874017103607254634468232208422),(1016,16779059415),(1017,12685000861),(1018,37222603058978762911321896711393214600),(1019,16779059359),(1022,91819959591047),(1024,11678351471),(1025,16174547101),(1027,123708817088672),(1028,15100919965),(1030,1085491219684516000),(1033,1135030259520774240),(1037,12282380311),(1039,127005875388591),(1042,8892402626148500578480),(1043,1044962122310688903),(1046,108203214782563847118823462),(1047,130857387475110),(1048,76171219011327288455594156),(1049,1135039062526074976),(1050,124523196739434889154707464),(1051,7895918115861831000198),(1053,2072798),(1054,120959433646213),(1056,10200981545),(1058,905331838540906661),(1060,109957136179225),(1061,100063611527193),(1062,100065759658025),(1063,118209782366367),(1065,15973408934),(1067,16175055020),(1068,132505580855453),(1070,139102650990712),(1072,7674777890300112208007),(1073,8486470657789723353222),(1074,118211594543305),(1075,139102046879864),(1076,139102650998985),(1077,9298167942076524232860),(1078,138546519089249),(1079,139103053652156),(1080,1040453574143393993),(1082,968389382095954055),(1083,1085495069048963248),(1084,107598678076773038438522948),(1085,70125113953008977754259588),(1086,16175128798),(1087,12550856870),(1089,120960709066900),(1090,72846340826363998915141768),(1091,108312969494662),(1092,103366958002694580072947734),(1094,1085495069048881318),(1095,14899667094),(1096,9298167939327006572692),(1097,139104395911375),(1099,1085485721186263160),(1100,812120101569158100485778120709),(1102,139103053660280),(1103,132506654974153),(1104,8707908163813708087502),(1105,1085487370991116408),(1106,1026936177184374916),(1110,16174760113),(1112,11812413585),(1113,120959769190533),(1114,132505580961951),(1117,132506655138011),(1118,16779190447),(1119,16980517069),(1120,1067478469435760772),(1122,14698602694),(1123,1076486768202145926),(1124,122608969900183),(1126,87971199107219),(1129,16980517024),(1130,131949784924257),(1134,130870499888153826834022420),(1135,8265109703064537825376),(1136,1085493418036633776),(1138,1085495067304075400),(1140,8486470663288422318214),(1142,87971199090823),(1144,2048095),(1145,103366958029716727928528918),(1146,15503646895),(1148,2072733),(1149,8892393620598513279152),(1153,812122821762932697843678519313),(1154,123709890871416),(1156,123709958095001),(1158,16175055023),(1159,120959769223301),(1160,16175079581),(1161,137455128600798),(1163,16175079631),(1166,139104396026044),(1169,125908175888532),(1170,123705326993544),(1172,15973752991),(1173,123709756727456),(1174,84122706968709),(1175,1139542663160971431),(1176,16980386007),(1177,118211594543254),(1178,14094540948),(1179,127008023134415),(1181,14899929286),(1183,122060220809351),(1185,118211594215559),(1186,15101313181),(1189,139102650605721),(1191,16175055055),(1192,138003609215111),(1193,15101255830),(1195,125908847091913),(1197,125908846977172),(1199,123709823778969),(1201,1013430876397756615),(1203,125907571474579),(1204,1712335),(1206,16980254925),(1207,123709488251015),(1208,968374537145335961),(1210,1049465172316979241),(1212,69521425950599287018160262),(1213,87971199082632),(1214,14430101705),(1215,14899863751),(1217,100616455241875),(1218,8892375591354986004653),(1223,67706598095883976588689504),(1224,72241878047169870420320452),(1227,131957436235919),(1230,138554572218465),(1232,138554572210273),(1233,16779026651),(1235,1044962120431952038),(1237,1080987064260829280),(1238,123705326895237),(1240,125909182669001),(1241,115462211051653),(1242,1843368),(1243,118207768846472),(1244,139103322169540),(1245,139103322169477),(1246,118209782268057),(1252,132506655170758),(1254,8322482263),(1255,88520954478620),(1257,981897982156128310),(1264,122058072907929),(1268,8892375603998564417693),(1279,1013429776952729720),(1280,752181411314696312),(1281,103371385721188871769309206),(1283,10738704529),(1284,16980386011),(1285,123710025072760),(1286,15235211414),(1287,1008928926440464542),(1288,96768701472921),(1289,100616992293014),(1290,100063611625497),(1291,819742001653800983),(1292,453139855377906226040838742089),(1294,1080989262948409417),(1295,121509860581509),(1296,11275280437),(1297,1139533865658450016),(1299,132506252320928),(1301,1085495618804056136),(1302,139104395993241),(1307,130306893562061),(1309,125908712800453),(1312,1008890439170834528),(1317,8892362082205639770281),(1319,1135030266232430748),(1321,1008889887535661109),(1331,15101190304),(1332,11812446361),(1333,16174538909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742580,get4 s2742580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c00d875f0a31 0x33c3bc80d1023e 0x69412a845b0466 0x6fc386401b8132) (w 0x6c2a1869c8467 0x6e04c81a504aa 0x264391868903e9 0x69600d817b0e1a)) (q (w 0x6940a0895703e9 0x1c8c00d817b0e1a 0x6fc391401b8132 0x696505845e8283) (w 0x104c20a8a0d0f35 0x186c4b380a70d9e 0x18c2ae86d704d2 0xe0c4da80590996))) (q (q (w 0x199404c82d71362 0xc62126c01b023e 0x1e5c03383030742 0x2426d80a70dc6) (w 0x1de401784a28013 0x1de2004c0150012 0x1b8c42680c30c3a 0xfd400484cb0d46)) (q (w 0xedc00a8423149e 0xb5c2a184651246 0x93400d811f0132 0x95630e806a8013) (w 0x136c1fb8051002a 0xc5435186e3109a 0x243cd83170996 0x6c08f809905ae)))) (q (q (q (w 0x166412a4009849a 0x213426d824300a2 0x132c18a86a30dc6 0x6e08f82d7062e) (w 0x1b5c3bc861d1099 0x7541584051823e 0x136c1db86e30aea 0x11d400b8051075a)) (q (w 0x47c16b801b0f32 0x9a413086ce8037 0x5402884db014e 0x6c2a285431246) (w 0x47c33282d70012 0x1df40cb8a128013 0xd3c26586cf08fa 0x29c1db86e304d2))) (q (q (w 0xb5c1d684db12ce 0x248a00dc11f0cca 0x5c00a86e30b92 0x2400d805100c6) (w 0x8cc37f4009823e 0x14632686ac8037 0xe0c31d83b106d9 0x9940df870d1362)) (q (w 0x166402886ff05ae 0x26439180090486 0xec4321836c83ab 0x26416b89b10706) (w 0x1bfc0ea82330012 0x1c8c121859900a2 0x1ca4351884d0132 0x1d82028c009023e))))) (q (q (q (q (w 0x75619383030d06 0x256c0ea89630285 0x2ec028811f0d3a 0xe0c19184bd0636) (w 0x2404c870d1362 0xd9c4bf41d585ae 0xe0c18d81d5120a 0x26416b870d1362)) (q (w 0x26446a40098012 0x22720eac7270012 0x7d40ea895712fa 0x2604c87230012) (w 0x1d841d68513058d 0x17d44b6858b0eaa 0x1dd43958a090116 0x10543c288f90d82))) (q (q (w 0x2ec05681110ac6 0x195c3c081ce83ab 0x75405d844f0262 0x1bcc47986fe839f) (w 0x14b4245840c83ab 0x9cc4b684f10c92 0xa8411485f50ec2 0xf7c29980a90c56)) (q (w 0x73c39089bb0752 0x26e352809b06d6 0x14b4268850d0e55 0xe4423082ad0c92) (w 0x93620c84f10afa 0x289c150800d01a9 0xea41ef892b0c56 0x1cb212aca2d1376)))) (q (q (q (w 0x7c4036852d0432 0xb8c12685c71182 0xa4415082ad0ec2 0x18ac05483bd0736) (w 0x26ec1d483df04aa 0x5c451680bd1372 0x73c04d84150262 0xef436a406d86d6)) (q (w 0xdac04dc3a90152 0x26c35280ad00da 0x16a204dc06d06d6 0x1b40bf857b0aca) (w 0x132054c09b082a 0x50c118862b017e 0x25b41cf80830a32 0x1cac1ff84610cf2))) (q (q (w 0x105405482910542 0xdac036809b02fe 0xb743c2404d839e 0x1cbc291404d809a) (w 0x237c17b87ea80db 0x1af435f80bb0586 0x20e1d486b10e02 0x1d8c16e89a30845)) (q (w 0x8c36e89250d52 0x33445280030c66 0x1be435883490752 0x1ba2041c61f0106) (w 0xb0c14c828d07f6 0x3cc35886f90dba 0xbc3f5409b819a 0x2a606680f70246)))))) (q (q (q (q (q (w 0x2a404d82e10105 0x169a041c61f0d62 0x79429140f3890a 0x79614c825a839f) (w 0x93616e886f0d81 0x148a12ac7630b05 0x8a415c419b8336 0xa7607c86ac8523)) (q (w 0x10c2156c58f0105 0xb74157c0cd0152 0xab630f82ad011a 0x1de204dc0a90135) (w 0x2352054c0ed01ee 0xb74046829710ae 0x1842e483008573 0x3240018123002e))) (q (q (w 0x160c28888d4802f 0x15fc10e42c38ec6 0x94c0e384670a92 0x23c16181990346) (w 0xf3c254812702fa 0x26c00180c9002e 0xa7415c8449088e 0x5e16e808d045a)) (q (w 0xa64227869b0b05 0x8b400b851705ba 0x1a1c17e408f8192 0x1ba404780a90652) (w 0x112422184370266 0x5c28b828d0532 0x5c28b8589045a 0xab430f8083045a)))) (q (q (q (w 0x95a00bc61f055e 0x8cc00b40838a82 0x22b4158408f8d02 0x91404787230137) (w 0xd8c1ce408f8e7a 0x3262c0852d141e 0x26a099c58f0119 0x108204dc73d048a)) (q (w 0x68e39e82450106 0x3cc0e3c4f30119 0x96c34081a3033e 0x43a047c09b011e) (w 0x43400b83c10d7a 0x26c35e85dc8137 0x1eec47686350242 0x5fc35a409b82fe))) (q (q (w 0x314476806e81e7 0x26c079817f124a 0x5fc347822c80df 0xe72037c08f00de) (w 0x1f1429789690132 0x8b408085110f52 0x1bc04782dd052e 0x26e047828d115a)) (q (w 0x1c7c22683fd0d4d 0x11bc12a40c592d2 0x283c062852d09ae 0xf041168511121a) (w 0x23c16e8297002e 0x22b43b9809b00de 0x172204dc08f051a 0x3161df83b9108a))))) (q (q (q (q (w 0x23c04d82dd038d 0xb7404682c100de 0x1be047809b00de 0x4ca04dc0090e25) (w 0x1ab2079c08f05ba 0x26aa080c759131e 0x23c16e808d01e6 0x436121825e81e7)) (q (w 0x8643d4410f80de 0xb7414b84d1021e 0xc1414688ad0062 0x90c047822d103e) (w 0x1bc079851d00ba 0x174392810080bb 0xb74046858f00de 0x293c3ee405d811e))) (q (q (w 0x21141fb85f10342 0xf04379811f018a 0xc414c82dd002e 0x8b440f82970eca) (w 0x1740378243011e 0x144439c867e811b 0x5c0df8723115a 0xc4146829705ba)) (q (w 0x90c047822d103e 0x234182805d00de 0x1b2a00bc05d0e1a 0x12a449240318e6a) (w 0x81407580f50bba 0x48400b806f02fe 0x12b200bc01702fe 0x14c291405d82da)))) (q (q (q (w 0x5e066801680a7 0x1b42037c6d30aed 0x164c2c786cd117e 0x2c13286cf0d8e) (w 0x3dc2ea89431266 0x3dc092817f0972 0x1dba046c9b70972 0x8d439681db03f6)) (q (w 0x99c29185c5099e 0x8d4525408f802e 0x182c2c88723096e 0x10dc0478a3b076e) (w 0x23424880170baa 0x3dc092817f0e1a 0x4fa047c03906ce 0xedc221800b0696))) (q (q (w 0xd9c0478727113a 0x148a047c0f70fd6 0x23c1ea40c583c2 0x28dc09f408f81ee) (w 0x175422387090ace 0x234135808e819b 0x1e4c291408d802e 0x2343b887ea811f)) (q (w 0x1c2a046c9b701ee 0x9d42c685230766 0x14ba079c70d002e 0x142417f878906c2) (w 0x244a07bc4bb1392 0x40622385790a7a 0x1c34291826f0d8d 0xac440f822c821f))))))) (q (q (q (q (q (q (w 0x98407c81828243 0x28840904133856e 0x1e242c1810f0a82 0x21dc4b48708821f) (w 0x160c2b487890f8a 0x142408741218a12 0x43e09084c30e1a 0x48625284b50e2d)) (q (w 0x177209fc58f0bcd 0x148a0cfc5cf090a 0xe5c1c141a1899a 0x71e00b82a28347) (w 0x38a0dfc593037d 0x33c11340e38936 0x5e60bc8a06819f 0x13a20d6c4ab0359))) (q (q (w 0xaf416841e189a6 0x1acc14180828433 0x8ac29140838a82 0x89e1178522843b) (w 0x148a0cac1950a45 0x88c29141938326 0x8ae11a85228447 0x148a117c4c90a45)) (q (w 0x130c2914233897e 0x94e2628522846b 0x148a112c2250a45 0x19429141d783ae) (w 0x19e033852280cb 0x148a034c0690a45 0x16c291405f80be 0x13e027852280b7)))) (q (q (q (w 0x148a02bc0570a45 0x74c29141998332 0x6ce0d9852283a7 0x148a0dac1b50a45) (w 0x6ec29141bd837a 0x65e0cb85228377 0x148a031c0630a45 0x6e429141d183a2)) (q (w 0x7760ee85228373 0x148a0edc1db0a45 0x77c29141e383c6 0x7160e581c483bf) (w 0x1aa0d3c1cb034d 0x13540c8406b8396 0x72e2c7819e8323 0x72e0e581ed0bcd))) (q (q (w 0x78a0f6c19b08f1 0x6ec24942558456 0x68403388848507 0xa8e1178478853b) (w 0x29a208ec11d039d 0x1efc09f42ad8456 0xabe0cf85dd0456 0x4fe0cf817f027d)) (q (w 0x1de400b8275055d 0xae60dd8264855f 0x1de215ec22b056d 0xb0615785e504ee) (w 0x1de2161c1510211 0x5cc10941cb8396 0x1ab43a081088427 0x9c42f1858f0bce))))) (q (q (q (q (w 0xb0415785e5033e 0xbca0cfc1cb0ef2 0x6e40cf41cb8a4a 0x73c1138722858b) (w 0x7c2163c4990936 0x1a32112c227044a 0x260c0cf42278006 0x74e02f805303a6)) (q (w 0x1bfc3db82e901dd 0x6ec12f42c98de6 0x8ac117853085a3 0x19042e587d085af) (w 0x70434842db8de6 0x17ac17480dd01de 0xe4427682d681df 0x1b2447986c28383))) (q (q (w 0x3440f242d78d8a 0xb8602f89ac83cb 0x25ec09280f5033d 0xbbe07588cc85c7) (w 0xb8e171861d033d 0xbc607c805f1259 0xbce20584130cc1 0xbc417ec0530119)) (q (w 0x992178c3a910c6 0xefa082c1b9020a 0x1c242f383f5014e 0xe3c1c2805700c6) (w 0x1c22053c319063e 0xbd4169897d118a 0x541fa83be85ff 0xe64015806b0e12)))) (q (q (q (w 0xc7c053838f070a 0x21c417a82ff0632 0x1ae1d484c10ea6 0x1fac3d0802b033d) (w 0xfd438483450636 0x1bdc1d483b70776 0x15fc10b42f58dd6 0x108c0f4834f0ad6)) (q (w 0xfd405580c10a92 0xac1c2831a8157 0x1dc40cf87eb05ea 0x1bac37b83a90156) (w 0x1ac23383a9076e 0x26408883e70dee 0xae1f683ef0dd6 0x1ae37884db0bcd))) (q (q (w 0x1c2a055ca1f121d 0x1a6449f858d0056 0xea41698795083a 0xf9c37b897d0156) (w 0xae2b683ef0dd6 0x2ac4628411025d 0x21a438740ab92fa 0x25f405587090056)) (q (w 0xf9c1f786f70dd6 0x2ac4be87088057 0x1634087870a8183 0x1634401870a825f) (w 0x304147870f02ea 0xac32c80c70f2a 0x1f603e81368183 0x4de37b8447129d)))))) (q (q (q (q (q (w 0x4dc384810f065d 0x5d42ab41378dee 0x237c4a5870f025e 0xea41958327019e) (w 0x196437b8137018e 0x33c4a58832819f 0x1964060862d0dee 0x237a015c70d0056)) (q (w 0x20ec06685670cf2 0x1c32060c3a906d6 0x4bc38740cd84d6 0x9d438640cf851e) (w 0x15a432a8260826f 0x97a0f4c53f0a82 0x4dc00b4217838a 0xbd608f86ea826f))) (q (q (w 0x27217fc75b094e 0x6e41324301872a 0xa3c41940f581ea 0x7ec15843138e1a) (w 0x89c0e783158352 0xc4c087822b0342 0x1bdc1ee811f00d2 0x72218bc137002e)) (q (w 0x1c24099877705ee 0x215c153844304fe 0x1a5c0fd817d03de 0x78c0e782b1056e) (w 0x5c03481a10f92 0x4ce1158773021e 0xac09982f10719 0x5c0878317026e)))) (q (q (q (w 0x159c037402b8e1a 0xea42b185ff0182 0xc5c015870b1026 0x12cc384402b8e1a) (w 0x163438788690183 0x1bac386813392fa 0x68447280c085e3 0x1bac4be82f10e16)) (q (w 0xbc60158a528183 0x1fac1e98653014d 0x6844be83a9118a 0xc44178806a814f) (w 0x1bac02b870b014e 0xac32c870d07de 0xfbc37580c10266 0x1ae01586590e1a))) (q (q (w 0x196403582790e19 0xf9c386406b8056 0xac32c806b0dee 0x1ae27a852c8057) (w 0xea400187830119 0xc1d482fc811b 0x78c1248224814f 0xea447440c192e2)) (q (w 0x9940d981f08267 0x1de2178c2610492 0x984132824b0372 0xbf6135801685ef) (w 0x78a188c22303e1 0x33a18bc1bb046a 0x1c0a067c70d0782 0x154c34281c305ea))))) (q (q (q (q (w 0x15c409d42f58e1a 0xb2c0a5824f10f2 0x943a583c308da 0x4fc28784250e3e) (w 0x150412580c90b0a 0x74c10181fb0402 0x154c1e082f104c2 0x68407a84990a96)) (q (w 0x57400b82750456 0xba4142817d02da 0xf140f488f08193 0xba4064814b81ae) (w 0x1d140ba89cf0e06 0x8bc26e8a410dd6 0x1c2c07a81a1057a 0x9ac363858d04ea))) (q (q (w 0x185c2da86070b36 0x1c1417a86190c22 0x4440158499019e 0x1c341e0828f0e1e) (w 0x74e1068209002e 0x92c0e7805f027d 0x52c178826103f6 0x21ea09fc0f505d2)) (q (w 0x4fc3758069044e 0x8ac26e8a4102ea 0x9d438580f5057a 0x166c13586c70b1a) (w 0xac38186850c2e 0x1c341e0828f0e1e 0x1372101c705002e 0x1c2c0ba822b027e)))) (q (q (q (w 0x9d42c680f30d8e 0x70c30b859b04d6 0xac08f86eb094e 0xf04147870f0aa6) (w 0x80c38280170e1a 0x74c106820901e7 0xf04147870f025e 0x7a415b411f8e1a)) (q (w 0x1c2c11585831422 0x4fe10385010a0a 0x16ea0e9c2ff0e09 0xc4c09181a1044e) (w 0x48e07a8a4100d2 0x4fc07981ab04a9 0x1c1400b826b0d8e 0xf04386828f026e))) (q (q (w 0xc2c04b83068407 0x67c10780250596 0x7ec100824b0356 0x52c178826104ca) (w 0x186430b85d90b36 0x80c11787030902 0x3d4520811f0056 0x48c37582e9027e)) (q (w 0x1c141e0828f03a6 0xadc1038a1109ba 0x1b1c458863f010e 0x19cc386801704d6) (w 0x25e09b822b0ee6 0x46c2f3824b04c1 0x8ac15b809700be 0x5c13586c701ea)))))))) (q (q (q (q (q (q (q (w 0x1c3c4d581370e1a 0x4bc1e0870d051e 0xf04386828f0e1e 0xf241ad83c6812f) (w 0xf041478812823f 0xf940ed412f8e1a 0x1634385822b04aa 0x290407585e700be)) (q (w 0x3d413287690246 0x33c1e0828f0e1e 0x5a075c70d026e 0x8ac3b940cd819a) (w 0x1b1a0e9c70b027f 0x6ac07580cd819a 0x48c17e86c681d7 0x33c38683c10dd6))) (q (q (w 0x7ec4004123826e 0x1b1c26e81b301e6 0x3ac0f181cf04d6 0x1c3400b8137019e) (w 0x16f4095827c81e7 0x109435b80e10a72 0x7cc11d85410b0a 0xbc413080c9008a)) (q (w 0x22c40a58a410c7e 0x1b1c15e80f509ba 0x16d4303859b04d6 0x186430886170c2a) (w 0x1c1c11787030a0e 0x3ac04b85530056 0x33c382812305d2 0xa2428e81d30ce6)))) (q (q (q (w 0x5c09b8a690cd6 0xf04386828f0e1e 0x67c2e680cc8057 0xac079805300be) (w 0x4bc385822b026e 0xa6c147402b826e 0x25e385858d0e1e 0x9ac064c24d1445)) (q (w 0x1634387828f0966 0x24bc4de40cd8e16 0xa3c06686c70f66 0x25c385858d0e1e) (w 0xa3c25980c914a6 0x25e385858d0e1e 0x17c0e781a110c5 0x7ec13a80f50bce))) (q (q (w 0x92445e88ad03e2 0x173407c82610a82 0x43c00b82fd0d8e 0x6ca066ca530193) (w 0x334116810d04f2 0x1b1a066c0c90cb2 0x196406680cf84e2 0x9c432c40c98192)) (q (w 0x3861358017019b 0x3ae121875901f9 0x1b1c079c10f09b9 0x33a064c0c901c2) (w 0x33e015865901e6 0x432066c02b0199 0x9dc070c22d0366 0x1b1c067802b0cb2))))) (q (q (q (q (w 0x25c06486f7019a 0x1bdc015865904f2 0xa4a015c0970192 0x25e2b1868b117a) (w 0x5c2064c4431075 0x342218857081e 0x336449819f117e 0x215c1158195039d)) (q (w 0x32445f8006819f 0x4c405e80cd1126 0x20ec221800a8193 0x2f40648893117e) (w 0x6e412a40c98262 0x1b42066c0570342 0x64c0e740f384d6 0xb60da802d03e2))) (q (q (w 0x1d64368827106a5 0x6e430e81e281eb 0x8ac07a826b0da2 0x29c33340f58b1e) (w 0x3f608286d104e2 0x18740ed81fb0351 0x9ac36884dd0372 0x8ac00180fd013e)) (q (w 0x163c07a822f08fe 0x7fc01781de81eb 0x6f44188529111a 0x1c6428481fd046a) (w 0xbe2c7822b01ea 0x9bc36882750eb1 0x71a017c02f0b1e 0xba07ac27904ea)))) (q (q (q (w 0x2242017c02b0192 0x163c07a40fd8886 0x14240e240f58056 0x9842a088bd0b06) (w 0xac207cc9bd01f2 0x214a086c22b045a 0x215a087c5110366 0xac414c829701fa)) (q (w 0x9dc1b7809f0752 0x3d4115802f0b1e 0xb52091c02b0192 0x8ac158412b83de) (w 0x3ca09bc0f5025f 0x163c02f819f0b9a 0xb2c29b87bc8297 0x32c012842b05d2))) (q (q (w 0x218c0cf87670c3e 0x6ac0e485cd1162 0x1bd41f4814b03b6 0x126411a81a10e32) (w 0x29a409587730cee 0x73a012c58f0456 0x8ac10080250296 0x46c058819e82e3)) (q (w 0x2c60e7811d00be 0x741a8883d00fd 0x5f405880250102 0x7c415b828104fe) (w 0x8ac534812b02e2 0x74443f80f2803b 0x45c38f83be804b 0x160c17888870a1e)))))) (q (q (q (q (q (w 0x17340c7886310ae 0x78a03fc22b0ee6 0xadc03f814b0392 0x1e8c3a681f1004a) (w 0x7ec1158a690256 0x48c0e38667003a 0x32409b802f01ea 0x33a03fc02b0b1e)) (q (w 0x6a43d688e510d6 0x9403f809900d2 0x4dc00e81fb03e2 0x199c534812b005e) (w 0x48c0e380f50456 0x76064802b0b1e 0x158c1b5841b00dd 0x2b4012c6950752))) (q (q (w 0x76015801d133a 0x149c29689750449 0x4c449880bc8057 0x25bc4bc402f803a) (w 0x1e7c108406f8872 0x146203fc50910ee 0x72040c4b3028e 0x8740f840ad80b2)) (q (w 0x162415a856b0a2e 0x60435a40b18b0a 0x8b410e82b08193 0x16242b5851703e2) (w 0x100428c40cf8b0a 0x206285808081eb 0x3ca08bc02f095d 0x163426c40f3805e)))) (q (q (q (w 0x9dc08b40f381e6 0x22c04185808237 0x1bc4b783690dfa 0x20e21c83a91276) (w 0x27c2c682710d99 0x3cc00b81170106 0x1ba045c02f003a 0x10e41d4893b12fe)) (q (w 0xb8a08ec01d00df 0x48e0bf82e10b9a 0x1d6435c8173106d 0x9dc07080310d5a) (w 0xc600e8123022e 0x299c171845d0a31 0x4de200817f0b9a 0x22c03780590061))) (q (q (w 0x20408d4031803a 0x7421c80cf003a 0x9c408b408b8062 0x27c2c686cd002e) (w 0x22e017808b01e6 0x22a067c2eb01e9 0x1bea045c01d00b2 0x1fdc3f881090ec2)) (q (w 0x67413285410496 0x33c09b81bb05a2 0x254c010864c819f 0x4dc08d40218752) (w 0x67a079c01d0116 0x23d411687570d42 0x22c07987590486 0x2c16040318062))))) (q (q (q (q (w 0xcbc045c007001a 0x22a079c1470a16 0x5fc51381f7015e 0xc419b80af802e) (w 0x1f4c1df40f5803a 0x14b42f9834b0b62 0x114c22a82d713a6 0x144448684250866)) (q (w 0x18f4338822d0092 0x57448b864f0d86 0x22f208bc18102e6 0x14b41a583b70a7e) (w 0x243421984550cc2 0x245c179822d0a22 0xac415b811704e2 0xc405783e30456))) (q (q (w 0x47407a80bd003a 0xb601681dc81eb 0x5fc51381f70115 0x2b605680f48117) (w 0x340058007033d 0x21dc3e28387000f 0x142445d82350456 0x361c8806a8017)) (q (w 0x104c1c88a370a59 0x14fc2b58007115a 0x142445d874d05d6 0xc400e80ad00d7) (w 0x14b42768974815b 0x8b445685110f8a 0x3ae075828d01c2 0xc94185803f0549)))) (q (q (q (w 0x10b421785d1008a 0x70c50c86910c22 0x18e43a2865b05d2 0x194432f865d0c8a) (w 0xfe08480a304ee 0x6ac0dc83bf0596 0x1f6c124887f04e6 0x113c17882a701ae)) (q (w 0x6042a880bd005e 0x35437d40a3803a 0x6e401f40d58496 0x98412f80d70356) (w 0xd5416582df01aa 0x113c05184f50402 0xcec19c851d039a 0x24442a880bd0722))) (q (q (w 0x104c04581c10302 0x742008917000e 0x160c00687a2807f 0xadc24e803f0a02) (w 0xf8c0e0810f0562 0x3ac03780bd0116 0x100448b80070722 0x9d400e80ad0062)) (q (w 0x245c003839101d6 0x7405680310802 0x3402c822a801b 0x740358031003a) (w 0x289c003400d8062 0xc12482168063 0xadc171822b115a 0x24ac018400385de))))))) (q (q (q (q (q (q (w 0x10fc0034031901a 0x10cc003403f886a 0x1ae403848f087a 0x46a045c00d003a) (w 0x22e00e808b02fe 0x1c20584330e8d 0x1f24297899105a6 0xcd40d080a38456)) (q (w 0x7405d808b072e 0x22e00e8059001a 0xe5c29785110219 0x16341e881a10456) (w 0xbc00e80bb013e 0x16400683050116 0x17c160400d803a 0x7fc0e7401d80a6))) (q (q (w 0x654162402f83f2 0x231c1e9405384ca 0x16142c4853f12a2 0x137408787f280bf) (w 0x15ac10e83108117 0x202204fc585056a 0x2b60bd82b70446 0x65c27783d7039d)) (q (w 0x1c22183af10ae 0x68411587c911c2 0x8e44c28006817b 0x14c206ac7c9116a) (w 0xe64033809d0292 0x35405e80950306 0x2f60d0822b0f92 0x1c1cc84450305)))) (q (q (q (w 0x1ea43e2852f104a 0x8141168511121a 0xa6416e80170f92 0xe4400340d5852e) (w 0x244c29e807f0af2 0xa0a03fc8bb0872 0x19f2075c2d10a8a 0x6ec13280eb006e)) (q (w 0x1a01bc2d10a8a 0x3ae28481070202 0x224c04b8107000d 0x8d43e280ea812f) (w 0x2c2075c22b0a12 0x11043fb87730dbe 0x25c28882928163 0x1f9443a4097923a))) (q (q (w 0x8d403f40f581f2 0x40602d809c80ff 0x1fe05d807f00dd 0xaba02fc87d00bd) (w 0x31c49a41098196 0x304131801c821b 0x1caa060c2350376 0x22fc21b410f8366)) (q (w 0x26c37941179076 0x26e38b81210936 0x2ac31787950be9 0x46e1d4889710ca) (w 0x1a08ec23308ed 0xc209bc3890726 0x165c2c1414782ee 0x52613082650a82))))) (q (q (q (q (w 0x73a0a5c2230561 0x944d0406380c6 0x21a442e40258e1a 0x43e08782b082e3) (w 0x5f6081817784ca 0xa7a0bbc22b02ed 0x8c441889d0aea 0x1cac0d981db003e)) (q (w 0x5dc3f6805b0456 0x5f40c1822b0562 0x95200fc8d30456 0x8ac0d08067021e) (w 0x17e224805e8047 0x65402f81a100c5 0x9240d9877903e2 0x41442782650496))) (q (q (w 0x40202fc22b0206 0x111c3bc8395012a 0xf6c1258201086e 0x272031c26105e2) (w 0x10dc0a9839500f2 0x86c18085f480cf 0x16242b482010a1e 0x16c033858510ae)) (q (w 0x2f40c180630fda 0xadc26e81050256 0x1b3c00f822b00be 0x3ac012866504d2) (w 0x1074003401f804a 0x16e08d897d0156 0x22a02fc2690cc9 0x7c02f86cf01d6)))) (q (q (q (w 0x1ba00fc841004a 0x9a436780210c02 0x7c05d8665003e 0x18e0c082b68043) (w 0x7e010807f003d 0x7a010c05f0d9d 0x19ec054401f9082 0x19e1d48133065e)) (q (w 0x29c4db89b3033d 0x7a03cc0690752 0x19a03fc0250102 0x7c03f8117014e) (w 0x3ac03f40678f6a 0x7a033c0670f6a 0x23407c40818cde 0x7c040807f0182))) (q (q (w 0x5fc018406780ce 0xc603f801f00ce 0x1ed2033c01f00f2 0xc403f806701ea) (w 0x1f442b4031803e 0x155c21b80ed0152 0x5d406383a9021a 0x94018801f10b2)) (q (w 0x19c02d803080cf 0x7c079805b804a 0x17d202dc05b0176 0x142449b810d020e) (w 0x7c018805b0752 0x51c03f4025804a 0x7e018801f004a 0x1a012c16b0565)))))) (q (q (q (q (q (w 0x59c08a40318826 0x1bfa02dc6410b96 0x1e600f8067939a 0x33a03ec0110431) (w 0x1c5c3328a151082 0x7c37f81bf0e1a 0x7c00d407f8e46 0x3ec09a401b8e46)) (q (w 0x19d43a1815b02b2 0x16142b58401089e 0x4dc11880a08103 0x16ac02d81150302) (w 0x20406e815f0d22 0xba43db866d0172 0x1004379801f0dfe 0x162428085850ad6))) (q (q (w 0x19942c48997128a 0x1bcc39184a508fe 0x206010807f0036 0xb6c0c0813708c1) (w 0x241416485ef0bae 0x1094220843d0cea 0x1edc00d84010102 0x7c37f82e90cca)) (q (w 0x1bcc391807f094a 0x7c0a086fe8037 0x22e00f81f48103 0x10bc044837706bd) (w 0x522044c50305da 0x1d8441b888f087a 0x1ac201817302f6 0x6c00f80810e1a)))) (q (q (q (w 0x17c367807f08fe 0x1fe232811c8037 0x15ca046c01f0d49 0x14d403a842903c2) (w 0x127c09e82fb03aa 0x1ec42d986310bd6 0x16c1bf85ad0b56 0x1edc37086410b96)) (q (w 0x101c37986ff05d2 0x5bc15b409582d2 0x7c28e8095046e 0x8e42fa83390a9e) (w 0x199405c801b0896 0xe4419d40958512 0x19b2050c44b120a 0x284386809514d6))) (q (q (w 0x1c9c22582390bea 0x1bfc38b87e7011a 0x8d2046c01f0036 0x6c010818f1082) (w 0x185c243408d811a 0x140438982c70226 0xa8c00a837f084a 0x1bec32085850b06)) (q (w 0x5bc2a082df032a 0x206c17b82f10bea 0x6ac2258239056e 0x6c1158265141a) (w 0x23406f86cf01ae 0x1c5c17487e70cca 0x2104379801f0dfe 0x5442082b8802b))))) (q (q (q (q (w 0x23406f86cf01ae 0x5600f86ff0cca 0x6c00a82130e19 0x17d41698318802b) (w 0x112c11c83031146 0x6c06681a1003e 0x2364208021002a 0x2341828a2b031d)) (q (w 0x5600d80150042 0x4a419e83730f99 0x4ec09e8451025a 0x4c43938289080e) (w 0x2e408a8041008e 0xf8406e871d0dc2 0x19d4215866502ca 0x10600f86ff002a))) (q (q (w 0xa8420f814b0529 0x11443e08308808f 0x19042e5837f022a 0x5e4336408d8de6) (w 0x175c2fd808d0082 0x17bc2f585b10b6a 0x1c5c17482c90be6 0x19940b283e101ba)) (q (w 0x1bfc00a86750856 0x82020c01f0de6 0x10400d8235006e 0x60a010c841003e) (w 0x1c9c02388d30046 0x15cc26f84508047 0xde2a78289080e 0x19b4020c9e90561)))) (q (q (q (w 0x180c1e38539006e 0x16ac2d886310bd6 0x5941f080dd0b5a 0x68433a842b0cca) (w 0x8c37f87e70456 0x113c010805f0d9e 0xde00f801b002a 0x7ec14e82d90351)) (q (w 0xf415b81cf0306 0x19b405c81150562 0x19940b283e101ba 0x8ac0d086ff0cea) (w 0x26400f8015089e 0xb94020801b0042 0x68433a86650796 0x7c00a86ff0456))) (q (q (w 0x6c0108099006e 0x9543e387f4808f 0x1f2415b807106e2 0x45409e8451007a) (w 0x19b405c8289080e 0x19940b283e101ba 0x68437f86750856 0x113c01080230456)) (q (w 0x10400f801b002a 0x17cc2f585b50bf6 0x68404c8037008e 0x8402f86cf0456) (w 0x15a43a640238036 0xde44f87c90bea 0x6c11580210342 0x97a010c8410046))))))))) (q (q (q (q (q (q (q (w 0x16242a085010912 0x75429d84250b0a 0x16ac2f5860f1112 0x18c33680b900b6) (w 0xba402f86cf1222 0x19d406e87170fce 0x199400f86ff002a 0x8ac37980210e1a)) (q (w 0x1c3400d800b0036 0xc6200ac8410042 0x1f2418185f50696 0x8ac06688fb0802) (w 0x541cb801f0342 0x1b3c00d80210e1a 0x5419a884100be 0x56010870d0036))) (q (q (w 0x8438683970145 0x54424801b0342 0xcd4332801f0dfe 0x1bfc00a88490036) (w 0x843868665003e 0x32c07440159082 0x6e0b6873b024e 0x1fca010c69709b9)) (q (w 0x8e3d380250446 0x265c10e8669054d 0x16243b980230566 0x4fc00a402382da) (w 0x3dc0a281ce804b 0xf611582350a12 0x11441bf88b10c81 0x1c5c0ea85eb0bf6)))) (q (q (q (w 0xf74379822b007a 0x1cfa01ec44f0dfe 0x1c5c29c82350a12 0x18c42f581d5078e) (w 0xdfc22885fd0bf6 0x1942e686410aaa 0x101c0b1803d003a 0x8ac2a7856d002a)) (q (w 0x10ac22783dd0de6 0x7c37f80250cea 0x94156866c804b 0xbc2944025802a) (w 0xbe11585091062 0x2401782270629 0x8ac03481cf003e 0x20401280150342))) (q (q (w 0x1e42012c0790ada 0xbe00a842513c2 0xba4255821503a9 0x190438b804b06fe) (w 0xbc3b982370f12 0x1bfc1ee86f3002a 0x22c2017c44f003e 0x64320403d846e)) (q (w 0x7542f785d7007a 0x1bcc00a82e90956 0x113c00f86ff07ba 0xc840f4874c8033) (w 0x1e2453482670d9e 0x19d421580190e2e 0x1bfc2b68015005e 0x20d200cc44f003e))))) (q (q (q (q (w 0xbe17484ab0a6e 0x982020c1751005 0x9fc13386cf01e2 0x5b41598773115a) (w 0x1e2401b4047802a 0x237430c40379456 0x6ac2fb882d0166 0x98413280550476)) (q (w 0x1c7c45985f90ef2 0x160c2c285010a1e 0x1c4c0f481890942 0x1f9c38b80090006) (w 0x542e6801f0dfe 0x15b422780038256 0x11c13386cf0a9e 0xdc00a80410032))) (q (q (w 0x1de2004c019060a 0x17403080e9119a 0x20200cc16d0036 0x2603c80250012) (w 0x9600a813f0101 0x73c22884990fdd 0x19040fd840706fe 0x19b40ae801d0356)) (q (w 0x99417888b109ba 0x1c5c15682b70b9a 0x1b3c21580d7002a 0x8ac00f86ff01ca) (w 0x6ec4c1801c806f 0x2041158037062e 0x9433a80e50d9e 0x1bfc37983dd00f2)))) (q (q (q (w 0x2406b844f003e 0x6c00a4025802a 0x173402982f08037 0x6c33a80e50d9e) (w 0x1c8c11581a1039e 0x1bfc01280690116 0x2406b8015003e 0x12ac0d688348037)) (q (w 0x10941bf804b05d2 0x1904140871702ae 0xacc11b88ad0f12 0x39433a816d0ee6) (w 0xf7437980d7002a 0x96227801f0dfe 0x1c5c025837f005d 0x16143a68641084a))) (q (q (w 0x99401e85410356 0x20401286cf04c2 0x7c37f86f307ba 0x2406b844f002a) (w 0x6450b40258036 0x1bfc393874f0042 0x55425680908033 0x8dc45682290502)) (q (w 0x5b43b9844b0566 0x22b453480028043 0x9842a082490e9a 0x8433a80e50d9e) (w 0x20400c856d0a9e 0x2406b801b004a 0x113c00a801f0dfe 0x5d440180808007)))))) (q (q (q (q (q (w 0x5403c82890cda 0x2fc08440038006 0x11ec0eb88a08013 0x8a00cc3b70a86) (w 0x6e0bf80b10882 0x86216812d07e5 0xc38687bf0029 0x72c51d80188047)) (q (w 0x5fc4af81d9036e 0x25a40d24019843a 0x64012c9050826 0x13400a817f0046) (w 0x53200cc0030e1a 0x40c585bf0556 0x168c02280a504a2 0x189c31086250b6e))) (q (q (w 0x133c41785010a3e 0x7c446480c504f6 0x88c10e81250352 0x7401387fd043e) (w 0x2cc05f80090f7e 0x282c32083bf0672 0xdc44ff85c7084a 0x1b844af81d91212)) (q (w 0x153c0bf823d0e3a 0x5400d867501ca 0x2874144801f0dfe 0x1c9c38984e10de6) (w 0x1c8c001870d009a 0x161c3678019004a 0x13400d801f02fe 0x19b400a80030e1a)))) (q (q (q (w 0xc386817f00d6 0xc38680ad002a 0xc3868015015e 0x2628a84948003) (w 0x1c3400081230029 0xc38680590006 0xe02687268003 0x73c23b821d09f9)) (q (w 0x1e1ca8006802b 0x6621384290415 0x6e18c875d0605 0x5cc2478807007d) (w 0x60068000803b 0x1d1c198840b0061 0xcfa00fc1a10132 0x404b40238812))) (q (q (w 0x5e0008016804b 0x1a52017c00d0e4d 0x19a012c02f004a 0x1992012c025001a) (w 0x1014010402f801a 0x5c0174021874a 0xc9405b82a4805f 0x30c12c4031816a)) (q (w 0x40f24037848e 0xde0008036807b 0x1c440e78a0103b9 0x66c01b822f0456) (w 0x209c00a403f8002 0x1fc0f687330696 0x942b684650466 0x56000819b006e))))) (q (q (q (q (w 0x54012808308e5 0x144136803f0e46 0x106000802f04e2 0x19d416d80ef0ba1) (w 0x164438687410192 0x11600086f305d2 0x112023c0010191 0x1c5c02086ff0f6e)) (q (w 0xfc00a87230242 0x9c413680510de6 0x560008025005e 0x8b430e822303b5) (w 0x40dc806d0336 0x66c01b85990ef2 0x3400a86cf0486 0x16643f640378002))) (q (q (w 0x34367824304c2 0x215a01fc001002a 0x1d243918a4f0e3e 0x1d6407f87790b22) (w 0xdc02c870d0d5a 0x166401f84fb001e 0x5400686cf0486 0x3e00080250ada)) (q (w 0x95a00ac00104b1 0x414b40258002 0xfe000825a806f 0x30a020c00101a1) (w 0x4069404b8002 0x1460008184809b 0x912029c0010485 0x416e40558002)))) (q (q (q (w 0x17e000822c80bb 0x812030c0010d59 0x435940638002 0x19e00086ba80cb) (w 0x1bc2034c0010cc5 0x43ab406d8002 0x1e6000875880e3 0xa6203fc00109f5)) (q (w 0x423840818002 0x22e00081988107 0x352046c0010325 0x401640918002) (w 0x600080e0805b 0x1e8a012c0810049 0x2562c485850a2e 0x1e04e838b000d))) (q (q (w 0x12e025804d033d 0x25e026808b0029 0x26610e808d03b5 0xfa04ec05d025d) (w 0x2860cf803f8116 0x23e02b81b5011d 0xfe0cf804d007d 0x92026c0710141)) (q (w 0x1c401f40258082 0x15404781f0807f 0x204012804d011a 0x1702026c041007a) (w 0x69a02ac28b050e 0x151c452406580ca 0xf402080250116 0x3c0024041801e))))))) (q (q (q (q (q (q (w 0x20414887d4800b 0x1992038c22b02f6 0x19400a4017802e 0x343914015801e) (w 0x79c2dc805080cb 0x6e169801a80a3 0x11aa000c001007d 0x138434980e300fa)) (q (w 0x106026804080fb 0x8ac0d080910561 0x1361e8800d0de6 0x1bcc0fa817110d9) (w 0x1082026c04d001a 0x20401e8541011a 0xdc1584025804a 0x10da01ec22b116a))) (q (q (w 0xd341ec800700f6 0x26401c80350066 0xfc16a804f03e2 0x3ac23380830456) (w 0xeda003c00f0752 0xe5401588c109fe 0x215c2a08437012e 0x17c01b8511117a)) (q (w 0x9401e8183000e 0x45c07584670106 0x18c00b81110752 0x6412e4007801e) (w 0x174c2e883790c1e 0x19042e5837f061a 0x1c4c24f83eb060a 0x82a00cc00f05d2)))) (q (q (q (w 0x17ec273845106e6 0x17ac30380210c2a 0x10ac1e585ed0bde 0xba400c816f0cea) (w 0xfac3898463093e 0x66007840702ba 0xdc046802d007d 0x1c5c11a883103d6)) (q (w 0x19b404e87270032 0x8ac00386ff0082 0x5c367872300c6 0xc1422782bb001a) (w 0x17fc4334007801e 0x16441d4872700ba 0x1c006801983ea 0x10f400d4007809a))) (q (q (w 0x7c0d083971416 0x82a00dc09d0176 0x183c348825d06ba 0xa200fc2e9093e) (w 0x185c15281b1010a 0x2d41ba820b064a 0x174402d8899061a 0x841bc801f0b56)) (q (w 0x172c06d86410e3a 0x1bcc1748713093e 0x6bc0c8401f801e 0x364283848106ae) (w 0x17b4308830d092e 0x1edc174801f0ba6 0x172c037849f0dfe 0x118c2ac801b0de6))))) (q (q (q (q (w 0x2c3a1866d0e2e 0x18c023800300e2 0x5c36787230e1a 0x1c15d800d0e26) (w 0xdec1a0400b801e 0x6e272840900ee 0x2401d89a70125 0x50a004c1bd05f2)) (q (w 0xce41db86290c96 0x7e349807d0596 0x1fdc15b814f013d 0x2412012c4411252) (w 0x4e2014c45710c2 0xa2c03a82a50252 0x22015c187064a 0x142004c05704a6))) (q (q (w 0x102401185610516 0x184c04440238022 0x11ac008807d0432 0x4634984e10a9a) (w 0x88415580870b41 0xb624181af0a0a 0x1a4c23580230021 0x16cc30386310042)) (q (w 0xf32008c4e10a9a 0xe9421681a30232 0xb2c014801f07e2 0x1c4c2a6871d0d26) (w 0x3c37980bb0dfe 0x4e40c68636803f 0x59c03980430026 0x8fc2d240138b6a)))) (q (q (q (w 0x15bc009802b0552 0x6c192805502c2 0xc6a009c5b502ce 0xeac0d184591406) (w 0x1bfc01483b70746 0x10b42e1401b8176 0xe942af812d080a 0x182400d82cb0026)) (q (w 0x38c00f860d0c0a 0xb400885ed0c22 0x2438b809b08c6 0x2cc025802700ae) (w 0x155437f810b0c8e 0x2ec00e84030e86 0x147415d86f300d6 0x1b3c389871d0016))) (q (q (w 0x19040b380030222 0x2b43368017008e 0x3c00680070e1a 0x10e437380048013) (w 0x28741828044800b 0x452008c00f0a3a 0x17ac2ad811f0062 0x176c2e8853b0b62)) (q (w 0x1240b3869f08d2 0xe9c2cf401381be 0xb9c2eb830f0482 0x16c3d885ab0b5e) (w 0xc140b387130e3a 0x3c06f86410092 0x109401b80948037 0x17ac01380e7007e)))))) (q (q (q (q (w 0xc3c19285d1054a 0xafc39882da803b 0x2d400e842f05ce 0x8400982cf0036) (w 0xc14270854d0e3a 0x1241c0851d143a 0x5c06f80110e2e 0x190438983790c0e)) (q (w 0x1d0c0124013801e 0x7200dc70d0cea 0x2d405b82cd05ce 0x45434f8903092e) (w 0x4c2d685d30bda 0x37c00887170036 0x142aa86ff0f6e 0xc1450e83810092))) (q (q (w 0x190433681670012 0x4440238003015a 0x1c4c00b86cf0e1a 0x2c28e800d0e3a) (w 0xe00782bb000e 0x600180790001 0xe006802f1096 0x54400a806d0fb5)) (q (w 0x1e403480630096 0x402983d100c2 0x1601781110006 0x16002800d0de5) (w 0x1e4034804b01f9 0x1e1be83a900fe 0x1a403180670585 0x3c003806100f2)))) (q (q (w 0xc0178111001a 0x160328005060a 0x12c21c87db0029 0x18403c80690426) (w 0xc00080530222 0xe0328005005e 0xc00680190e19 0x100b2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h64 h81 h95 h96 h106 h108 h122 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) u128 128)
  have good : Claims4 f s2742580 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1110 85),Z2325,Z3763⟩,⟨(R Z297 u69 69),(R u85 Z1481 85),Z2615,Z3993⟩,⟨Z556,Z1814,Z2806,Z4131⟩,⟨(R u96 Z823 96),Z2030,(R (R u127 (R Z3258 u123 123) 127) u128 128),(R u96 Z823 96)⟩⟩,⟨⟨(R u65 Z70 65),Z1192,Z2375,Z3827⟩,⟨Z404,(R u96 Z1542 96),Z2651,Z4030⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1869 u108 108),Z2888,Z4159⟩,⟨Z928,Z2061,Z3338,Z928⟩⟩,⟨⟨Z150,(R u57 Z1251 57),(R u127 Z2418 127),(R Z3915 u124 124)⟩,⟨(R u106 Z492 106),(R u37 (R u1 Z1677 1) 37),Z2679,Z4052⟩,⟨Z710,Z1931,(R u121 Z2941 121),Z710⟩,⟨Z980,Z2170,Z3525,Z980⟩⟩,⟨⟨Z182,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2487 u108 108) u128 128),Z3935⟩,⟨Z525,(R u106 Z1758 106),Z2764,(R Z4097 u124 124)⟩,⟨Z779,(R u101 Z1985 101),(R u57 Z3112 57),Z779⟩,⟨(R Z1039 u92 92),Z2230,Z3668,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1140 21),Z2349,Z3778⟩,⟨Z309,Z1519,Z2620,Z4003⟩,⟨Z560,Z1840,(R u127 Z2837 127),Z4136⟩,⟨Z898,Z2046,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),Z898⟩⟩,⟨⟨Z113,(R u96 Z1217 96),Z2387,Z3854⟩,⟨(R u65 Z437 65),Z1565,Z2656,Z4036⟩,⟨Z619,(R u101 Z1890 101),(R Z2907 u128 128),Z619⟩,⟨(R Z934 u81 81),(R u121 (R u106 Z2093 106) 121),Z3408,(R Z934 u81 81)⟩⟩,⟨⟨Z159,(R u121 Z1274 121),(R u127 Z2427 127),Z3920⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),Z2686,Z4058⟩,⟨Z724,(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z724⟩,⟨(R Z988 u81 81),Z2194,Z3589,(R Z988 u81 81)⟩⟩,⟨⟨Z187,(R u28 Z1397 28),Z2562,Z3944⟩,⟨Z539,Z1773,Z2776,Z4104⟩,⟨Z790,(R u101 Z1996 101),(R u127 (R u121 Z3143 121) 127),Z790⟩,⟨(R u85 Z1060 85),Z2240,Z3683,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R u106 Z2362 106),Z3786⟩,⟨(R Z349 u69 69),(R u96 Z1530 96),(R Z2642 u123 123),Z4013⟩,⟨Z565,Z1848,(R u127 Z2841 127),Z4141⟩,⟨Z904,Z2051,(R u64 Z3278 64),Z904⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1222 96),Z2409,Z3874⟩,⟨Z455,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2661,Z4041⟩,⟨(R Z665 u69 69),(R u101 Z1896 101),(R Z2911 u128 128),(R Z665 u69 69)⟩,⟨Z956,(R u121 Z2106 121),Z3439,Z956⟩⟩,⟨⟨Z174,Z1313,Z2457,Z3926⟩,⟨(R u106 Z504 106),(R Z1734 u42 42),(R Z2697 u124 124),Z4063⟩,⟨Z757,(R u101 Z1940 101),(R u57 Z3001 57),Z757⟩,⟨Z1019,Z2214,Z3652,Z1019⟩⟩,⟨⟨Z247,(R u28 Z1404 28),Z2583,Z3965⟩,⟨Z544,Z1797,Z2793,Z4110⟩,⟨Z812,Z2011,(R u64 Z3172 64),Z812⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2276,Z3722,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1168 85),Z2369,Z3792⟩,⟨Z396,(R u96 Z1538 96),Z2647,Z4021⟩,⟨Z593,(R Z1865 u108 108),(R u127 Z2852 127),Z4152⟩,⟨Z923,Z2056,Z3325,Z923⟩⟩,⟨⟨(R u65 Z130 65),Z1231,(R u127 Z2414 127),Z3895⟩,⟨Z471,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2667,Z4046⟩,⟨Z692,Z1905,(R u57 Z2924 57),Z692⟩,⟨Z970,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3488,Z970⟩⟩,⟨⟨Z178,(R (R Z1338 u92 92) u122 122),(R (R Z2482 u108 108) u128 128),Z3931⟩,⟨Z516,(R u106 Z1753 106),(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨(R Z774 u95 95),(R u37 Z1961 37),(R u57 Z3014 57),(R Z774 u95 95)⟩,⟨Z1031,(R (R Z2221 u108 108) u123 123),Z3658,Z1031⟩⟩,⟨⟨Z286,(R u28 Z1414 28),(R Z2591 u122 122),Z3981⟩,⟨Z548,Z1801,Z2797,Z4126⟩,⟨(R u96 Z817 96),Z2024,(R (R Z3206 u122 122) u128 128),(R u96 Z817 96)⟩,⟨(R u85 Z1106 85),(R u101 Z2310 101),Z3756,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2329,Z3764⟩,⟨(R Z298 u69 69),(R u85 Z1482 85),Z2616,Z3997⟩,⟨Z557,Z1817,Z2812,Z4133⟩,⟨Z825,Z2042,(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),Z825⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1213 96),Z2379,Z3830⟩,⟨Z406,Z1544,Z2652,(R Z4031 u124 124)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1870 u108 108),Z2889,(R Z4162 u124 124)⟩,⟨Z929,Z2064,Z3339,Z929⟩⟩,⟨⟨Z152,(R u121 Z1265 121),(R u127 Z2420 127),Z3916⟩,⟨(R u106 Z495 106),(R u101 (R u65 Z1692 65) 101),Z2680,Z4053⟩,⟨Z716,(R u101 Z1932 101),(R u121 Z2942 121),Z716⟩,⟨(R Z983 u81 81),Z2191,Z3539,(R Z983 u81 81)⟩⟩,⟨⟨Z183,(R (R Z1391 u92 92) u123 123),(R u57 Z2490 57),Z3936⟩,⟨Z530,Z1761,Z2765,(R Z4098 u124 124)⟩,⟨Z781,(R u101 Z1986 101),(R u127 (R u121 Z3132 121) 127),Z781⟩,⟨(R Z1040 u92 92),Z2231,Z3670,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1142 21),(R u106 Z2356 106),Z3780⟩,⟨Z332,Z1520,Z2626,Z4006⟩,⟨Z561,Z1842,Z2838,Z4137⟩,⟨Z901,Z2047,(R u127 (R (R Z3263 u95 95) u123 123) 127),Z901⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1219 96),Z2389,Z3861⟩,⟨(R u65 Z440 65),Z1570,Z2657,Z4037⟩,⟨Z621,(R u101 Z1891 101),Z2908,Z621⟩,⟨Z936,(R u121 (R u106 Z2096 106) 121),Z3432,Z936⟩⟩,⟨⟨Z160,(R u121 Z1277 121),(R u127 Z2428 127),Z3922⟩,⟨(R u106 Z500 106),Z1712,Z2689,Z4060⟩,⟨Z736,(R u101 Z1937 101),(R u57 Z2947 57),Z736⟩,⟨Z989,Z2195,Z3594,Z989⟩⟩,⟨⟨Z188,(R u28 Z1398 28),Z2563,Z3952⟩,⟨Z541,Z1774,Z2790,Z4105⟩,⟨(R u96 Z806 96),(R u101 Z1998 101),(R u127 (R u121 Z3144 121) 127),(R u96 Z806 96)⟩,⟨(R u85 Z1062 85),Z2241,Z3716,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1158 85),(R u106 Z2366 106),Z3787⟩,⟨(R Z350 u69 69),Z1533,(R Z2644 u123 123),Z4017⟩,⟨(R u28 Z573 28),Z1851,Z2842,(R Z4145 u124 124)⟩,⟨Z920,Z2052,(R u64 Z3281 64),Z920⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1223 96),(R u127 Z2411 127),Z3875⟩,⟨Z459,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2662,Z4042⟩,⟨(R Z668 u69 69),(R u101 Z1898 101),(R u57 Z2917 57),(R Z668 u69 69)⟩,⟨Z967,(R u121 Z2109 121),Z3452,Z967⟩⟩,⟨⟨Z175,Z1319,Z2465,Z3927⟩,⟨(R u106 Z505 106),(R u106 Z1749 106),(R u37 (R u21 Z2710 21) 37),Z4080⟩,⟨Z768,(R u101 Z1941 101),(R u57 Z3002 57),Z768⟩,⟨Z1025,(R (R Z2217 u108 108) u123 123),Z3653,Z1025⟩⟩,⟨⟨Z258,(R u28 Z1408 28),Z2586,Z3972⟩,⟨Z545,Z1798,Z2794,(R Z4111 u124 124)⟩,⟨(R u96 Z813 96),Z2016,Z3183,(R u96 Z813 96)⟩,⟨Z1076,Z2299,Z3724,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R u106 Z2372 106),Z3816⟩,⟨Z400,(R u96 Z1539 96),Z2648,Z4022⟩,⟨Z596,(R Z1866 u108 108),Z2855,Z4155⟩,⟨Z924,Z2057,Z3327,Z924⟩⟩,⟨⟨Z139,Z1235,Z2415,Z3901⟩,⟨Z476,Z1659,Z2674,(R Z4047 u124 124)⟩,⟨Z694,(R u37 Z1906 37),(R u57 Z2926 57),Z694⟩,⟨Z971,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3517,Z971⟩⟩,⟨⟨Z179,(R (R Z1340 u92 92) u122 122),(R (R Z2484 u108 108) u128 128),Z3932⟩,⟨Z518,Z1754,(R u101 (R u85 Z2745 85) 101),Z4092⟩,⟨(R Z775 u95 95),(R u37 Z1969 37),(R u57 Z3015 57),(R Z775 u95 95)⟩,⟨(R Z1036 u92 92),(R Z2222 u123 123),Z3660,(R Z1036 u92 92)⟩⟩,⟨⟨Z289,Z1447,(R Z2592 u122 122),Z3983⟩,⟨Z550,Z1808,Z2802,Z4128⟩,⟨(R u96 Z819 96),Z2027,(R (R Z3207 u122 122) u128 128),(R u96 Z819 96)⟩,⟨(R u85 Z1107 85),(R u101 Z2311 101),Z3758,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),Z2339,Z3775⟩,⟨Z305,Z1500,Z2618,Z3999⟩,⟨Z558,Z1818,Z2813,Z4134⟩,⟨(R u21 (R u1 Z836 1) 21),Z2043,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z87,Z1215,Z2382,Z3831⟩,⟨Z429,Z1546,Z2653,Z4032⟩,⟨(R (R Z616 u92 92) u108 108),(R u37 (R Z1888 u5 5) 37),Z2901,Z4163⟩,⟨(R Z930 u81 81),(R u57 Z2076 57),Z3347,(R Z930 u81 81)⟩⟩,⟨⟨Z154,(R u121 Z1268 121),(R u127 Z2424 127),Z3918⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),Z2683,Z4055⟩,⟨Z718,(R u101 Z1933 101),(R u121 Z2943 121),Z718⟩,⟨(R Z985 u81 81),Z2192,Z3543,(R Z985 u81 81)⟩⟩,⟨⟨Z184,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u121 Z2516 121),(R Z3937 u124 124)⟩,⟨Z531,Z1765,Z2767,Z4099⟩,⟨Z784,(R u101 Z1987 101),(R u121 Z3137 121),Z784⟩,⟨(R Z1041 u92 92),Z2232,Z3672,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1144 21),Z2358,Z3783⟩,⟨Z336,(R u96 Z1527 96),Z2627,Z4009⟩,⟨Z563,Z1843,Z2839,(R Z4138 u124 124)⟩,⟨Z902,Z2048,(R u64 Z3275 64),Z902⟩⟩,⟨⟨(R u65 Z117 65),Z1220,Z2395,Z3866⟩,⟨(R u65 Z446 65),(R u96 Z1646 96),Z2658,Z4038⟩,⟨Z622,(R u101 Z1894 101),(R Z2909 u128 128),Z622⟩,⟨Z945,(R u121 (R u106 Z2100 106) 121),Z3433,Z945⟩⟩,⟨⟨Z172,Z1288,Z2430,Z3923⟩,⟨(R u106 Z501 106),Z1724,Z2692,Z4061⟩,⟨Z747,(R u101 Z1938 101),(R u57 Z2951 57),Z747⟩,⟨Z1016,Z2196,Z3620,Z1016⟩⟩,⟨⟨Z189,(R u28 Z1402 28),Z2565,(R Z3958 u124 124)⟩,⟨Z542,Z1782,Z2791,Z4106⟩,⟨(R u96 Z809 96),(R u101 Z1999 101),Z3158,(R u96 Z809 96)⟩,⟨(R u85 Z1064 85),Z2242,Z3718,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1159 85),(R u106 Z2367 106),Z3789⟩,⟨(R Z352 u69 69),Z1536,(R Z2645 u123 123),Z4018⟩,⟨Z587,Z1854,(R u127 Z2849 127),Z4148⟩,⟨Z921,Z2053,Z3321,Z921⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1226 96),Z2412,Z3877⟩,⟨Z460,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2664,Z4043⟩,⟨(R Z669 u69 69),(R u101 Z1901 101),(R u57 Z2919 57),(R Z669 u69 69)⟩,⟨Z968,(R u106 Z2150 106),Z3458,Z968⟩⟩,⟨⟨Z176,(R (R Z1336 u92 92) u122 122),Z2470,Z3928⟩,⟨Z506,Z1750,(R u37 (R u21 Z2716 21) 37),Z4084⟩,⟨(R Z771 u95 95),Z1957,(R u57 Z3003 57),(R Z771 u95 95)⟩,⟨Z1027,(R (R Z2219 u108 108) u123 123),Z3654,Z1027⟩⟩,⟨⟨Z261,(R u28 Z1409 28),(R Z2588 u122 122),(R Z3978 u124 124)⟩,⟨Z546,Z1799,Z2795,Z4112⟩,⟨(R u96 Z815 96),Z2018,Z3204,(R u96 Z815 96)⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3733,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1180 u95 95),(R u106 Z2373 106),Z3820⟩,⟨Z402,(R u96 Z1540 96),Z2649,Z4025⟩,⟨Z602,Z1867,Z2859,(R Z4156 u124 124)⟩,⟨Z925,Z2059,Z3328,Z925⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u127 Z2416 127),Z3902⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),Z2676,Z4048⟩,⟨Z697,(R u37 Z1909 37),(R u121 Z2939 121),Z697⟩,⟨Z972,(R (R u106 Z2168 106) u122 122),Z3521,Z972⟩⟩,⟨⟨Z180,(R u28 Z1349 28),(R Z2485 u128 128),Z3933⟩,⟨Z519,(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z4095⟩,⟨Z777,(R u37 Z1972 37),Z3105,Z777⟩,⟨(R Z1037 u92 92),Z2228,Z3663,(R Z1037 u92 92)⟩⟩,⟨⟨Z290,Z1470,(R Z2593 u122 122),Z3985⟩,⟨Z554,Z1811,Z2803,Z4129⟩,⟨(R u96 Z820 96),Z2028,(R (R Z3210 u122 122) u128 128),(R u96 Z820 96)⟩,⟨(R u85 Z1108 85),(R u101 Z2313 101),Z3759,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1129,Z2345,Z3776⟩,⟨Z308,Z1510,Z2619,Z4001⟩,⟨Z559,Z1839,(R Z2830 u63 63),Z4135⟩,⟨(R u21 (R u1 Z842 1) 21),Z2045,(R (R u127 (R Z3261 u95 95) 127) u128 128),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z88,(R u96 Z1216 96),Z2383,Z3832⟩,⟨(R u65 Z434 65),Z1551,Z2655,Z4034⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1889 101),(R Z2906 u128 128),(R Z4165 u124 124)⟩,⟨(R Z932 u81 81),(R u57 Z2080 57),Z3401,(R Z932 u81 81)⟩⟩,⟨⟨Z156,(R u121 Z1271 121),(R u127 Z2425 127),Z3919⟩,⟨(R u106 Z498 106),(R u101 (R u65 Z1703 65) 101),Z2685,Z4056⟩,⟨Z723,(R u101 Z1934 101),(R u121 Z2944 121),Z723⟩,⟨(R Z986 u81 81),Z2193,Z3570,(R Z986 u81 81)⟩⟩,⟨⟨Z186,(R u28 Z1396 28),(R Z2537 u81 81),Z3938⟩,⟨Z532,Z1770,Z2770,Z4100⟩,⟨Z788,(R u101 Z1995 101),(R u121 Z3138 121),Z788⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2233,Z3674,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1154,(R u106 Z2361 106),Z3784⟩,⟨(R Z348 u69 69),(R u96 Z1529 96),(R Z2641 u123 123),(R Z4011 u124 124)⟩,⟨Z564,Z1844,(R u127 Z2840 127),Z4139⟩,⟨Z903,Z2049,(R u64 Z3276 64),Z903⟩⟩,⟨⟨(R u65 Z118 65),Z1221,Z2400,Z3868⟩,⟨(R u65 Z447 65),(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2659,Z4040⟩,⟨Z651,(R u101 Z1895 101),(R Z2910 u128 128),Z651⟩,⟨Z954,(R u121 Z2102 121),Z3436,Z954⟩⟩,⟨⟨Z173,(R u28 Z1302 28),Z2435,Z3924⟩,⟨(R u106 Z503 106),Z1728,(R Z2694 u124 124),(R Z4062 u124 124)⟩,⟨Z749,(R u101 Z1939 101),(R u57 Z2953 57),Z749⟩,⟨Z1018,Z2209,Z3635,Z1018⟩⟩,⟨⟨Z190,(R u28 Z1403 28),Z2580,Z3964⟩,⟨Z543,Z1796,Z2792,Z4107⟩,⟨(R u96 Z811 96),(R u101 Z2000 101),(R u64 Z3161 64),(R u96 Z811 96)⟩,⟨(R u85 Z1066 85),Z2243,Z3721,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1167 85),(R u106 Z2368 106),Z3791⟩,⟨Z372,(R u96 Z1537 96),(R Z2646 u123 123),Z4020⟩,⟨Z592,Z1863,(R u127 Z2850 127),(R Z4151 u124 124)⟩,⟨Z922,Z2054,Z3322,Z922⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1228 96),Z2413,Z3881⟩,⟨Z470,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2666,Z4045⟩,⟨(R Z670 u69 69),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57),(R Z670 u69 69)⟩,⟨Z969,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3467,Z969⟩⟩,⟨⟨Z177,(R (R Z1337 u92 92) u122 122),Z2476,Z3930⟩,⟨Z512,(R u106 Z1752 106),(R u101 (R u85 Z2736 85) 101),Z4085⟩,⟨(R Z773 u95 95),(R u37 Z1959 37),(R u57 Z3013 57),(R Z773 u95 95)⟩,⟨Z1028,(R (R Z2220 u108 108) u123 123),Z3656,Z1028⟩⟩,⟨⟨Z262,(R u28 Z1410 28),(R Z2589 u122 122),Z3979⟩,⟨Z547,Z1800,Z2796,Z4124⟩,⟨Z816,Z2021,(R (R Z3205 u122 122) u128 128),Z816⟩,⟨(R u85 Z1104 85),(R u101 Z2307 101),Z3735,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1182,(R u106 Z2374 106),Z3821⟩,⟨Z403,(R u96 Z1541 96),Z2650,Z4029⟩,⟨(R Z613 u108 108),(R Z1868 u108 108),Z2882,(R Z4157 u124 124)⟩,⟨Z927,Z2060,Z3330,Z927⟩⟩,⟨⟨Z148,(R u57 Z1248 57),Z2417,Z3909⟩,⟨(R u106 Z489 106),(R u37 (R u1 Z1672 1) 37),Z2677,Z4051⟩,⟨Z698,(R u37 Z1912 37),(R u121 Z2940 121),Z698⟩,⟨Z979,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3524,Z979⟩⟩,⟨⟨Z181,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2486 u108 108) u128 128),Z3934⟩,⟨Z522,(R u106 Z1756 106),Z2753,Z4096⟩,⟨Z778,Z1983,(R u57 Z3111 57),Z778⟩,⟨Z1038,Z2229,Z3665,Z1038⟩⟩,⟨⟨(R Z294 u69 69),(R u85 Z1478 85),Z2594,Z3990⟩,⟨Z555,Z1813,Z2804,(R Z4130 u124 124)⟩,⟨(R u96 Z822 96),Z2029,(R u127 Z3251 127),(R u96 Z822 96)⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),Z3760,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
