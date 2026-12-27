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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 16107724912) (lf 123705863905425) (lf 123705863905425)) (lf 99135754527523827993837576) (lf 108203214782563847118798918)) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289417) (lf 14966989007) (lf 1925347)) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337380) (lf 52232775721031) (lf 811059)) (node (node (lf 101715094446217) (lf 442403) (lf 101715094446217) (lf 101715094446217)) (lf 1548473) (lf 16980353229) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 126458199326806) (lf 55528894275589) (lf 55528894275589)) (lf 745549) (lf 57731273498665)) (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 44535388905489) (lf 139104127590605)) (node (node (lf 10268876947) (lf 92369177608216) (lf 10268876947) (lf 10268876947)) (lf 11437512781245968695334) (lf 66526963769431) (lf 8121147495)) (node (node (lf 119857237680274) (lf 117659019165736) (lf 119857237680274) (lf 119857237680274)) (lf 1728707) (lf 123710025162959) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3424585) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (lf 1053962173398220994) (lf 66527500509225)) (node (node (lf 918820095555379332) (lf 3309935) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 123709085556937) (lf 1080995317913796814)) (node (node (lf 47830433718291) (lf 10469269532) (lf 47830433718291) (lf 47830433718291)) (lf 12416622761) (lf 6376087579) (lf 8389615707)) (node (node (lf 121508719730843) (lf 126455917625396) (lf 121508719730843) (lf 121508719730843)) (lf 8412634141899923931268) (lf 123709890896033) (lf 3375385))) (node (node (node (lf 1122313) (lf 3293521) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 13758931085) (lf 128108474212521)) (node (node (lf 97317584773257) (lf 3539321) (lf 97317584773257) (lf 97317584773257)) (lf 16174686381) (lf 1761491) (lf 8892402629997261095088)) (node (node (lf 83573018345606) (lf 11274616862) (lf 83573018345606) (lf 83573018345606)) (lf 68723570860061) (lf 68725987057741) (lf 139105000063164)) (node (node (lf 18144022470681) (lf 16643981366) (lf 18144022470681) (lf 18144022470681)) (lf 118210990497927) (lf 107598678058756990325784612) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (lf 110514274869385) (lf 131407277777095)) (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (lf 8560118005452542083208) (lf 16040714439) (lf 62129722662989)) (node (node (lf 7748434236364146507923) (lf 109960827043856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93091568025198314593222676) (lf 103367511432038939215151126) (lf 2056403)) (node (node (lf 828746454143238280) (lf 15033172003) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515681) (lf 9298167940976811278492) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 3178821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 95119098552453) (lf 136353804124246) (lf 95119098552453) (lf 95119098552453)) (lf 745539) (lf 66527500755017)) (node (node (lf 15944059559941) (lf 3539303) (lf 15944059559941) (lf 15944059559941)) (lf 7315365933) (lf 62128917192777) (lf 9298240007368016167116)) (node (node (lf 10537345173) (lf 13087473688) (lf 10537345173) (lf 10537345173)) (lf 11437512780695877238806) (lf 66526426882073) (lf 7986798647)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 55530236715013) (lf 14967038159) (lf 3244303))) (node (node (node (lf 79187223900077411688054791) (lf 3162443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 25840603766799) (lf 3359091) (lf 25840603766799) (lf 25840603766799)) (lf 11142328842871013425166) (lf 132505178579089) (lf 7584211025)) (node (node (lf 30238247673863) (lf 10469531676) (lf 30238247673863) (lf 30238247673863)) (lf 136901614280873) (lf 16846135515) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 136351522422836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630687899719) (lf 123709957996704) (lf 3490073))) (node (node (node (lf 40133852209159) (lf 3473751) (lf 40133852209159) (lf 40133852209159)) (lf 89464347826477860678582308) (lf 1695823) (lf 136904835670185)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16174686353) (lf 14430134419) (lf 974965)) (node (node (lf 1253401) (lf 1597470) (lf 1253401) (lf 1253401)) (lf 68723570745373) (lf 12839492372788972978204) (lf 16846282975)) (node (node (lf 53328528793625) (lf 14362001475) (lf 53328528793625) (lf 53328528793625)) (lf 127008023044231) (lf 130307497681061) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (lf 1044949476249747652) (lf 1071984270166999206)) (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (lf 876589) (lf 16040714383) (lf 68726792429613)) (node (node (lf 29139004465171) (lf 126453501706256) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571364) (lf 122609976631447) (lf 1728691)) (node (node (lf 17044376608787) (lf 16107044899) (lf 17044376608787) (lf 17044376608787)) (lf 103366442483872) (lf 53332690001999) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130181) (lf 15033262176) (lf 125905424130181) (lf 125905424130181)) (lf 1679555) (lf 62129454227529)) (node (node (lf 9887797121271134789636) (lf 3260781) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 99516339626117) (lf 125354526933016) (lf 99516339626117) (lf 99516339626117)) (lf 66524279136309) (lf 66526426767385) (lf 8121032761)) (node (node (lf 51129237020685) (lf 138549740404776) (lf 51129237020685) (lf 51129237020685)) (lf 13758963909) (lf 6510338129) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 16108052592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7315496973) (lf 136904835915977)) (node (node (lf 113809185431687) (lf 3539315) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 132506252353681) (lf 7583965233)) (node (node (lf 47830836371475) (lf 123155772080156) (lf 47830836371475) (lf 47830836371475)) (lf 16711622809) (lf 14967070875) (lf 8389615709)) (node (node (lf 8117414157133615890572) (lf 13422362678) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3359067) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824421) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 1812111379) (lf 3178881) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 14765670596) (lf 1007735)) (node (node (lf 84628054252200188107210772) (lf 15301640222) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091061) (lf 16980353243) (lf 16779165918)) (node (node (lf 53328528777233) (lf 15301640259) (lf 53328528777233) (lf 53328528777233)) (lf 8486466157489704943750) (lf 130307497435301) (lf 3522857)))) (node (node (node (node (lf 1409359877) (lf 3473719) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 136352864600136) (lf 55528894308389) (lf 55528894308389)) (lf 1044949476249747592) (lf 1908841)) (node (node (lf 92919001391241) (lf 3457381) (lf 92919001391241) (lf 92919001391241)) (lf 1925293) (lf 44535523123217) (lf 132507057823917)) (node (node (lf 29139004465157) (lf 138548129792016) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163456660) (lf 118211594469526) (lf 8121131061)) (node (node (lf 50031738740763) (lf 11274731560) (lf 50031738740763) (lf 50031738740763)) (lf 680003) (lf 52232641437727) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 810742502202318980) (lf 138553498501216) (lf 810742502202318980) (lf 810742502202318980)) (lf 1794255) (lf 57731139051561)) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 114912858284177) (lf 16175194343)) (node (node (lf 6641530511650192507012) (lf 131951596797976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638497305) (lf 8255152219) (lf 2039992)) (node (node (lf 85837127663781805736230924) (lf 109963242962996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 125907571875973) (lf 6510288929) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 11275657350) (lf 16913358972) (lf 11275657350) (lf 11275657350)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (lf 11216124826914795126800) (lf 6107619411) (lf 132507057856689)) (node (node (lf 47832446984199) (lf 131951865233436) (lf 47832446984199) (lf 47832446984199)) (lf 11585104750433446281242) (lf 1810525) (lf 8389500989)) (node (node (lf 10551681742394114621454) (lf 15435874358) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 118211393167559) (lf 55531981545509) (lf 3359007))) (node (node (node (lf 40134926016521) (lf 3162463) (lf 40134926016521) (lf 40134926016521)) (lf 97318121808009) (lf 6375989263) (lf 909419)) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (lf 12081062034) (lf 14765555860) (lf 1007715)) (node (node (lf 84122774184073) (lf 16643981342) (lf 84122774184073) (lf 84122774184073)) (lf 103915996946589) (lf 15101304989) (lf 8121098337)) (node (node (lf 10805813393) (lf 1925187) (lf 10805813393) (lf 10805813393)) (lf 44535120437257) (lf 1062975421309026468) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 16643981379) (lf 15100813465) (lf 15100813465)) (lf 99135754527527676485877768) (lf 108203214782563847118798886)) (node (node (lf 92918464454791) (lf 3342687) (lf 92918464454791) (lf 92918464454791)) (lf 6789194545579406164104) (lf 16040730831) (lf 2056427)) (node (node (lf 14161207443) (lf 9664118800) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 48934106488855) (lf 679987)) (node (node (lf 6789122479188201341064) (lf 1597475) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548465) (lf 14832738461) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3326269) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 14362173526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 647235) (lf 66528037642343)) (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288702989) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 10537312403) (lf 98966247473176) (lf 10537312403) (lf 10537312403)) (lf 11437512781245968695318) (lf 53332287348761) (lf 8121147479)) (node (node (lf 14631010459) (lf 123156577386536) (lf 14631010459) (lf 14631010459)) (lf 1859779) (lf 15101321431) (lf 3178765))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (node (lf 30239724216359) (lf 138553766936676) (lf 30239724216359) (lf 30239724216359)) (lf 1679437) (lf 132506789404901)) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719375) (lf 132505178579145) (lf 1974385)) (node (node (lf 17044108140551) (lf 92369446043676) (lf 17044108140551) (lf 17044108140551)) (lf 12416622745) (lf 8255135771) (lf 8389615675)) (node (node (lf 121506840682645) (lf 12080472116) (lf 121506840682645) (lf 121506840682645)) (lf 1630279) (lf 123709958095056) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663433) (lf 15906611405) (lf 136905372803273)) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 1794259) (lf 1085498367919390896)) (node (node (lf 117657945956498) (lf 12080021534) (lf 117657945956498) (lf 117657945956498)) (lf 33538661785629) (lf 53332555702301) (lf 139104999932092)) (node (node (lf 18144022470673) (lf 16912449590) (lf 18144022470673) (lf 18144022470673)) (lf 127007083520135) (lf 107598678076771388835266596) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 117661166649416) (lf 319523) (lf 319523)) (lf 114912455614601) (lf 128108608413863)) (node (node (lf 110512261111943) (lf 3490145) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123400) (lf 13893165199) (lf 68727060930637)) (node (node (lf 1220629) (lf 117657408552976) (lf 1220629) (lf 1220629)) (lf 101716973740181) (lf 103367511405016791359471638) (lf 2056371)) (node (node (lf 828750302635278472) (lf 15301640227) (lf 828750302635278472) (lf 828750302635278472)) (lf 1450145) (lf 1826911) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 138552827412566) (lf 125905692598437) (lf 125905692598437)) (lf 876635) (lf 66527500754985)) (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 53331750363153) (lf 8855504637150434525356)) (node (node (lf 99516071190661) (lf 109961363914776) (lf 99516071190661) (lf 99516071190661)) (lf 1515577) (lf 66526963769417) (lf 7986667575)) (node (node (lf 33537051025429) (lf 15771959336) (lf 33537051025429) (lf 33537051025429)) (lf 55530505150469) (lf 1008928926708973774) (lf 3260687))) (node (node (node (lf 9597689991) (lf 3195211) (lf 9597689991) (lf 9597689991)) (node (lf 56627600613383) (lf 136354877866086) (lf 56627600613383) (lf 56627600613383)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 43432789811215) (lf 3391859) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 132506252353737) (lf 7584210993)) (node (node (lf 47830433718279) (lf 13087506460) (lf 47830433718279) (lf 47830433718279)) (lf 136901614280857) (lf 14832853147) (lf 2056411)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 47833655336967) (lf 123709823778976) (lf 3522841))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (lf 89464347826474012186542088) (lf 5436465223) (lf 9150666052579048063176)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14698569875) (lf 958563)) (node (node (lf 18143619768341) (lf 13422362654) (lf 18143619768341) (lf 18143619768341)) (lf 11658900734476825231388) (lf 15101305051) (lf 2056431)) (node (node (lf 53328528793617) (lf 14362894422) (lf 53328528793617) (lf 53328528793617)) (lf 7896134315035445444742) (lf 130307766132933) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 13422649416) (lf 29140078370853) (lf 29140078370853)) (lf 936859236700815496) (lf 1044962122311188646)) (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (lf 385059) (lf 8781650092566125265038) (lf 110016824881924623630434348)) (node (node (lf 15944596496389) (lf 15771762704) (lf 15944596496389) (lf 15944596496389)) (lf 846777897163571348) (lf 122609976533143) (lf 137454121795762)) (node (node (lf 32437673631771) (lf 16643981347) (lf 32437673631771) (lf 32437673631771)) (lf 1597507) (lf 53332690001951) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 15772418144) (lf 125906229502117) (lf 125906229502117)) (lf 1794253) (lf 62129454227497)) (node (node (lf 86321394720901) (lf 3309933) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 101553901350691461298487312) (lf 62129856897103)) (node (node (lf 10537312389) (lf 126454038577176) (lf 10537312389) (lf 10537312389)) (lf 31339772715033) (lf 12691792317210438467608) (lf 113643491687329514818043960)) (node (node (lf 85835946946058649289785356) (lf 12080037940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 125907840344261) (lf 6510338081) (lf 3358995))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 16643981419) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100344827939109294114897932) (lf 136904835915945)) (node (node (lf 13825605775) (lf 3252619) (lf 13825605775) (lf 13825605775)) (lf 26941055115281) (lf 8265082710607389065360) (lf 111225344864161882050265136)) (node (node (lf 47832446984211) (lf 125354795368476) (lf 47832446984211) (lf 47832446984211)) (lf 136901614182553) (lf 14698569883) (lf 8389615677)) (node (node (lf 52229017165851) (lf 14362001462) (lf 52229017165851) (lf 52229017165851)) (lf 98530627489893313900199942) (lf 15504023779) (lf 3440925))) (node (node (node (lf 40134925950981) (lf 3391835) (lf 40134925950981) (lf 40134925950981)) (lf 101716168335525) (lf 7449731143) (lf 9150666052579047833768)) (node (node (lf 1812127763) (lf 3211649) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 14765670548) (lf 974947)) (node (node (lf 84628054252196339615170568) (lf 15435874334) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12684992669) (lf 14832853149) (lf 8389599345)) (node (node (lf 53328528744465) (lf 15302418532) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 1062977070778040516) (lf 3162411)))) (node (node (node (node (lf 2483101701) (lf 3506487) (lf 2483101701) (lf 2483101701)) (node (lf 55528088969221) (lf 138551887888456) (lf 55528088969221) (lf 55528088969221)) (lf 1044949476249731208) (lf 62129454243941)) (node (node (lf 110512261177481) (lf 3506533) (lf 110512261177481) (lf 110512261177481)) (lf 1917100) (lf 62127843434513) (lf 139104396091597)) (node (node (lf 10182728842672787832836) (lf 85772107743256) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 31339772698647) (lf 122060220711062) (lf 8389566565)) (node (node (lf 10404369013426501148690) (lf 11274838056) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 811075) (lf 12913148743045081579550) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284316102788) (lf 126459138850916) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1925327) (lf 66528037642313)) (node (node (lf 112711552868493) (lf 3244399) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 6241869851) (lf 16712007864)) (node (node (lf 88521223397525) (lf 117659824472116) (lf 88521223397525) (lf 88521223397525)) (lf 15369609413) (lf 106389051217826615441096736) (lf 3211543))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 15436406918) (lf 136355548954736) (lf 15436406918) (lf 15436406918)) (lf 14027432077) (lf 132506789388457)) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879686313) (lf 5839151123) (lf 132507057660081)) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548349) (lf 68725987057755) (lf 8389369917)) (node (node (lf 10551960966121102983190) (lf 876598) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 127007486189767) (lf 59930162274341) (lf 3440927))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 7449731087) (lf 876643)) (node (node (lf 12013707411) (lf 9663922192) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 1761367) (lf 1007699)) (node (node (lf 88520954929289) (lf 16912449566) (lf 88520954929289) (lf 88520954929289)) (lf 139100905971885) (lf 139103322218701) (lf 211114555015280)) (node (node (lf 123705863938193) (lf 1597547) (lf 123705863938193) (lf 123705863938193)) (lf 99135754527527676485877828) (lf 1062977070777794724) (lf 3440943))))) (node (node (node (node (node (lf 286739) (lf 3326257) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 16644595832) (lf 15100813457) (lf 15100813457)) (lf 99135754527527676485861384) (lf 108203214755541699262988326)) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123428) (lf 14027448463) (lf 1941613)) (node (node (lf 12013756563) (lf 9664225296) (lf 12013756563) (lf 12013756563)) (lf 93091568007182266614972436) (lf 103367511432038939215151174) (lf 111830139851395718072385586)) (node (node (lf 720660063086346376) (lf 13422362659) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548449) (lf 16980353181) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 15772336214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 745551) (lf 62129454243913)) (node (node (lf 7379454317793297612932) (lf 3457383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315267629) (lf 53331750395921) (lf 130307497500845)) (node (node (lf 12147925139) (lf 10200989720) (lf 12147925139) (lf 12147925139)) (lf 93696104703966975552176150) (lf 66526426882121) (lf 8121147447)) (node (node (lf 119857237680274) (lf 125355600674856) (lf 119857237680274) (lf 119857237680274)) (lf 1613893) (lf 15101321423) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3490121) (lf 4764917767) (lf 4764917767)) (node (lf 56628003282983) (lf 15435915366) (lf 56628003282983) (lf 56628003282983)) (lf 5436448837) (lf 136904835916005)) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (lf 7449485359) (lf 132506252353741) (lf 7584211053)) (node (node (lf 30238650343447) (lf 98966515908636) (lf 30238650343447) (lf 30238650343447)) (lf 16711622837) (lf 104576584825608357357961242) (lf 8255135803)) (node (node (lf 121508719730837) (lf 15772057652) (lf 121508719730837) (lf 121508719730837)) (lf 47834058006599) (lf 123709958095008) (lf 3424537))) (node (node (node (lf 22541129293831) (lf 3359063) (lf 22541129293831) (lf 22541129293831)) (lf 57727112241161) (lf 15906480269) (lf 136905372803241)) (node (node (lf 7674638247921714299016) (lf 3219847) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879653521) (lf 1728659) (lf 1085498367650955440)) (node (node (lf 117657945956486) (lf 442398) (lf 117657945956486) (lf 117657945956486)) (lf 68723570810925) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 53328528793629) (lf 13422362691) (lf 53328528793629) (lf 53328528793629)) (lf 127008023109831) (lf 107598678076773038304034852) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 123158724870216) (lf 417827) (lf 417827)) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 84122371432581) (lf 3514795) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 16040845519) (lf 68727060930605)) (node (node (lf 15944596496403) (lf 123154966773776) (lf 15944596496403) (lf 15944596496403)) (lf 99517816152213) (lf 103367511432038939215052822) (lf 1859795)) (node (node (lf 828750302635262088) (lf 15435874339) (lf 828750302635262088) (lf 828750302635262088)) (lf 12685090977) (lf 53332690034775) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 125359358771296) (lf 99517145063557) (lf 99517145063557)) (lf 12175328519692063703106) (lf 57731273269289)) (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 62127843385361) (lf 9298240007368015970476)) (node (node (lf 10268876933) (lf 117657945423896) (lf 10268876933) (lf 10268876933)) (lf 31339772813353) (lf 53332287234073) (lf 2039929)) (node (node (lf 33537319477269) (lf 131952670539816) (lf 33537319477269) (lf 33537319477269)) (lf 11953832472922519257092) (lf 1843297) (lf 3326223))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 5167947789) (lf 132506789404873)) (node (node (lf 9961593105863934074886) (lf 3473779) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941189333009) (lf 123709085524113) (lf 7584194665)) (node (node (lf 47832447000599) (lf 109961632350236) (lf 47832447000599) (lf 47832447000599)) (lf 12416524441) (lf 14967070931) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 548918) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 56629748359175) (lf 1859683) (lf 3244315))) (node (node (node (lf 40133315338245) (lf 3539287) (lf 40133315338245) (lf 40133315338245)) (lf 89464347826477860678582280) (lf 6376005711) (lf 9150666052579048063144)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 14832787605) (lf 958547)) (node (node (lf 84626873552489231146975240) (lf 14362001438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685058221) (lf 139103322218715) (lf 2056415)) (node (node (lf 18143888220177) (lf 15033172035) (lf 18143888220177) (lf 18143888220177)) (lf 8486430125394151096454) (lf 130307766132901) (lf 3408169)))) (node (node (node (node (lf 106662426886276) (lf 3408183) (lf 106662426886276) (lf 106662426886276)) (node (lf 55528357437477) (lf 15772221512) (lf 55528357437477) (lf 55528357437477)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 110511187370117) (lf 3391845) (lf 110511187370117) (lf 110511187370117)) (lf 876591) (lf 1712209) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 131951059927056) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 122060220809414) (lf 8389599349)) (node (node (lf 50029859676187) (lf 16912449571) (lf 50029859676187) (lf 50029859676187)) (lf 565315) (lf 53332689936415) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 131956428636256) (lf 125905692565637) (lf 125905692565637)) (lf 1925325) (lf 66527500738633)) (node (node (lf 95117487743109) (lf 3342701) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 123709085573321) (lf 62129856897071)) (node (node (lf 12147990677) (lf 10201423896) (lf 12147990677) (lf 12147990677)) (lf 66524279136297) (lf 1794139) (lf 2040040)) (node (node (lf 85837127663781805736280084) (lf 12080144436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 15369576645) (lf 6510321697) (lf 3490067))) (node (node (node (lf 11208351879) (lf 3440973) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 16644923512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027432133) (lf 128108608430249)) (node (node (lf 13825597574) (lf 3375481) (lf 13825597574) (lf 13825597574)) (lf 62125695672361) (lf 8855378520966094717072) (lf 132507192107241)) (node (node (lf 30238650327047) (lf 126454307012636) (lf 30238650327047) (lf 30238650327047)) (lf 1116994424494424216) (lf 16846119067) (lf 68727732019261)) (node (node (lf 17044242358287) (lf 15033172022) (lf 17044242358287) (lf 17044242358287)) (lf 98531217785703672605851654) (lf 1053968771944571074) (lf 3490077))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 5302181903) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 3309953) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 14094467220) (lf 974931)) (node (node (lf 84628054252200188107210760) (lf 1925150) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16980091053) (lf 15101305037) (lf 8389599329)) (node (node (lf 10805813401) (lf 15435874371) (lf 10805813401) (lf 10805813401)) (lf 48933166964805) (lf 1062977070778040484) (lf 3244331)))) (node (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (lf 647245) (lf 66527500755045)) (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 10182836931262867980292) (lf 10200793112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 30239992635415) (lf 999917328870719638) (lf 8389566517)) (node (node (lf 120407060603027) (lf 13087604776) (lf 120407060603027) (lf 120407060603027)) (lf 1614019) (lf 123710025195735) (lf 3490055))) (node (node (node (lf 1105927) (lf 3375433) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613892) (lf 15772450916) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1794243) (lf 66528037642281)) (node (node (lf 95118293049477) (lf 3260783) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 123709085573265) (lf 16175194319)) (node (node (lf 17044108140563) (lf 138548666662936) (lf 17044108140563) (lf 17044108140563)) (lf 66524279119897) (lf 6376087635) (lf 16712007864)) (node (node (lf 103914654638235) (lf 123157382692916) (lf 103914654638235) (lf 103914654638235)) (lf 13758931077) (lf 123710025212113) (lf 3227927))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 14832738501) (lf 136904835899593)) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833321) (lf 6107586579) (lf 1085498367919587536)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 33539064504349) (lf 53332555816989) (lf 114852565098911132447113276)) (node (node (lf 10551960966121102950414) (lf 1925174) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 113812943986823) (lf 107598678076773038304280644) (lf 3490079))) (node (node (node (lf 79790579942186610048679940) (lf 3244383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716168319113) (lf 100949364644900102929432590) (lf 1941739)) (node (node (lf 14161191059) (lf 9663963152) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 52232775721043) (lf 1007667)) (node (node (lf 101715631349911) (lf 11274616867) (lf 101715631349911) (lf 101715631349911)) (lf 139100905971869) (lf 123709890863261) (lf 3162371)) (node (node (lf 15100813469) (lf 1925315) (lf 15100813469) (lf 15100813469)) (lf 99135164195684672269221896) (lf 1892455) (lf 3178801))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008894837687255184) (lf 16912449603) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 128106595147973) (lf 108203214782563847118569510)) (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 14966972615) (lf 68727060930661)) (node (node (lf 14161240211) (lf 13087408144) (lf 14161240211) (lf 14161240211)) (lf 93091568025196665124454420) (lf 103366625961301253300994070) (lf 2056419)) (node (node (lf 828750302635278484) (lf 14362001443) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515697) (lf 139103053652125) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (lf 876623) (lf 62129454243881)) (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 62127843418129) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 10201096216) (lf 99516339658901) (lf 99516339658901)) (lf 11437512781245968597014) (lf 48934106505241) (lf 7986798679)) (node (node (lf 14631002258) (lf 126455112319016) (lf 14631002258) (lf 14631002258)) (lf 55530505183301) (lf 14967070935) (lf 3162383))) (node (node (node (lf 4765048839) (lf 3539273) (lf 4765048839) (lf 4765048839)) (node (lf 30239321546759) (lf 15772467302) (lf 30239321546759) (lf 30239321546759)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 17043571204103) (lf 3539313) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 123709085556881) (lf 62129856946225)) (node (node (lf 47830836387863) (lf 10469425180) (lf 47830836387863) (lf 47830836387863)) (lf 101716973658265) (lf 14967087323) (lf 2072827)) (node (node (lf 6936696433977169445004) (lf 131953475846196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 56630151028807) (lf 1013431976714698912) (lf 3473689))) (node (node (node (lf 22541666164743) (lf 3408215) (lf 22541666164743) (lf 22541666164743)) (lf 26940786647049) (lf 8707854109071898083468) (lf 132506789159081)) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686377) (lf 14698602707) (lf 1085497268139327664)) (node (node (lf 117657878806662) (lf 548894) (lf 117657878806662) (lf 117657878806662)) (lf 68723570810909) (lf 68725718491165) (lf 139104060407996)) (node (node (lf 18144022437905) (lf 13423370312) (lf 18144022437905) (lf 18144022437905)) (lf 118211393151111) (lf 130307497681093) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 811043) (lf 125357748158536) (lf 811043) (lf 811043)) (lf 128107132035209) (lf 1071984270166999238)) (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (lf 483373) (lf 14966972559) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 125353990062096) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 103367511432038389123694614) (lf 1859763)) (node (node (lf 1269787) (lf 1925155) (lf 1269787) (lf 1269787)) (lf 12685025441) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 126458870415456) (lf 125906229469349) (lf 125906229469349)) (lf 1695949) (lf 66528037642341)) (node (node (lf 9887797121270329483268) (lf 3244397) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 62128917192721) (lf 9298226494919463764140)) (node (node (lf 12147957909) (lf 123155503644696) (lf 12147957909) (lf 12147957909)) (lf 31339772813337) (lf 66526963769369) (lf 8121032793)) (node (node (lf 33537050976269) (lf 136350717116456) (lf 33537050976269) (lf 33537050976269)) (lf 11953940561512599404548) (lf 6510338137) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 56628540137479) (lf 16107044971) (lf 56628540137479) (lf 56628540137479)) (lf 7315628109) (lf 132506789404841)) (node (node (lf 9961593105864873598982) (lf 3506547) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695688745) (lf 132505178546321) (lf 7584194609)) (node (node (lf 30238650327059) (lf 117658213859356) (lf 30238650327059) (lf 30238650327059)) (lf 16711622825) (lf 16846151899) (lf 8389615725)) (node (node (lf 8117414155484147122316) (lf 1597494) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 56630687948871) (lf 6913040483) (lf 3277083))) (node (node (node (lf 22541666164741) (lf 3178841) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678565896) (lf 7449747535) (lf 8855486620552901755048)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 14832672917) (lf 958515)) (node (node (lf 84628054144109948558278664) (lf 15033171998) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685058205) (lf 123709890977949) (lf 1958111)) (node (node (lf 53328528777241) (lf 15033983072) (lf 53328528777241) (lf 53328528777241)) (lf 8486466154191170060422) (lf 128108474179749) (lf 3457321)))) (node (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 29139809902597) (lf 131954818023496) (lf 29139809902597) (lf 29139809902597)) (lf 1044945627757707400) (lf 1071983720075411622)) (node (node (lf 110512261111941) (lf 3424613) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 53331750412361) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 136349106503696) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 122060220809366) (lf 8121131109)) (node (node (lf 50029859659795) (lf 98967321215016) (lf 50029859659795) (lf 50029859659795)) (lf 581699) (lf 52232909938719) (lf 3522821))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 136354475212896) (lf 125906229436549) (lf 125906229436549)) (lf 1695939) (lf 66527500738601)) (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 132505178595529) (lf 13503521126143666798638)) (node (node (lf 12147925125) (lf 15771828248) (lf 12147925125) (lf 12147925125)) (lf 66524279136281) (lf 6376104027) (lf 16712007864)) (node (node (lf 85837127663781805736280076) (lf 13087703092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 13490495621) (lf 6510288977) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3539277) (lf 13355835527) (lf 13355835527)) (node (lf 127004935774343) (lf 16912449643) (lf 127004935774343) (lf 127004935774343)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 1728595) (lf 132507192107217)) (node (node (lf 47832447049751) (lf 15771861020) (lf 47832447049751) (lf 47832447049751)) (lf 8254873627) (lf 9224371956933029675162) (lf 8389501021)) (node (node (lf 52228882882575) (lf 15301640246) (lf 52228882882575) (lf 52228882882575)) (lf 98531217821735768159698950) (lf 1876069) (lf 3522845))) (node (node (node (lf 40133852274697) (lf 3277149) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289447) (lf 7449862223) (lf 893035)) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 120960373522580) (lf 974899)) (node (node (lf 84628054252200188107194376) (lf 16107044894) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16980091037) (lf 16980386013) (lf 8389533793)) (node (node (lf 123705863938201) (lf 15436636262) (lf 123705863938201) (lf 123705863938201)) (lf 40136939708425) (lf 1044961022799544484) (lf 3309867)))) (node (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404677) (lf 125358687682646) (lf 55528357404677) (lf 55528357404677)) (lf 630851) (lf 57731273498697)) (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 62127843418185) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 10200834072) (lf 99516071190675) (lf 99516071190675)) (lf 11437233557518980268054) (lf 53332287348809) (lf 7852564533)) (node (node (lf 10470252690) (lf 109962437656616) (lf 10470252690) (lf 10470252690)) (lf 1630403) (lf 15101321435) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3408201) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682631049348) (lf 131956697071716) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1925339) (lf 62129453998121)) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488437388) (lf 132505178595473) (lf 16040911055)) (node (node (lf 30238247673875) (lf 10469228572) (lf 30238247673875) (lf 30238247673875)) (lf 66524279021593) (lf 8255168603) (lf 2056315)) (node (node (lf 121506840682651) (lf 125356405981236) (lf 121506840682651) (lf 121506840682651)) (lf 15369543813) (lf 123710025212065) (lf 3277079))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686289) (lf 12470404365078690807826) (lf 1085498367919587504)) (node (node (lf 118207768879239) (lf 286750) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 68725718605853) (lf 139105000063196)) (node (node (lf 1318945) (lf 16107044918) (lf 1318945) (lf 1318945)) (lf 127008023060679) (lf 107598678076773038304280612) (lf 3522847))) (node (node (node (lf 79791760605864921497911300) (lf 3277151) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447385737) (lf 14027448519) (lf 1958123)) (node (node (lf 10403111059) (lf 92368640737296) (lf 10403111059) (lf 10403111059)) (lf 93089501971846011145191444) (lf 48934106587207) (lf 811091)) (node (node (lf 101715631349909) (lf 12080021539) (lf 101715631349909) (lf 101715631349909)) (lf 1135011022027194524) (lf 139103322218653) (lf 3187075)) (node (node (lf 10805780625) (lf 16107044931) (lf 10805780625) (lf 10805780625)) (lf 99135754491495030974873608) (lf 57731273252903) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a44ac8e91129 0x2194283c50d0dea 0x14360ba87c10f36 0x30a37ac5930a46) (w 0x148c28340c388c2 0xd0c1894a618b26 0x29962d4851494c7 0x20f4432c8ef10c9)) (q (w 0x1004534c50714cf 0xc92535c3c90c5a 0x229440d86050e02 0x21a443587930f2a) (w 0xf2431682490a0e 0x23bc40947938e56 0xc8c537c7c114db 0x239a538c2ed02e2))) (q (q (w 0x1c243b848e791d2 0x1a5401b83c094e7 0x1d243af84f109e6 0x3e40cf4a7589c6) (w 0x69c0e441bb8376 0x29de43287c08393 0x29ee0ba8a798a12 0x142253ec0770a4e)) (q (w 0x13ca53fc6f70e06 0x2a0e3af8a818e12 0x55c542c2ed0645 0x2a263a3875e950f) (w 0x146a545c1570a15 0x13d2546c5a107b2 0xc0a547c137076e 0x51c5304a91822a)))) (q (q (q (w 0x272c34a89be94c3 0x173c3004a93938e 0x1f4647487d0952b 0x13ca54bc7470ec5) (w 0x236c3e94a99825e 0xd4439e47d39016 0x2a6e1a7873c9017 0x212a54ec6951511)) (q (w 0xd344d74a9f91ca 0x22fc4584aa186a2 0x80c4b7487790ee 0x2a8e26585c29163) (w 0x1c12552c371152d 0x1cd2464c79b1192 0x23144344aa78ca2 0x201a555c8a51553))) (q (q (w 0x2abe1908aad94da 0x24ea558c6690e79 0x2ace49589310cba 0xc1255ac6610be5) (w 0x22344454ab78662 0x150c1ab819a9117 0x150e1ef851886af 0x2a84490834f1275)) (q (w 0x2aee1d884f09573 0x146a55ec7470ec1 0x28f414d4abf87c2 0x1eaa560c227045e) (w 0x187451647898f12 0x2b0e16d829a8f57 0xe42562c3b109f1 0x204c1904ac785ce))))) (q (q (q (q (w 0x2b2e26585ca9593 0xbfa55bc2ed156d 0x26ca17fc3090dde 0x4bc4e44309825e) (w 0x2b3e34a8766959b 0x271a3cac7950fa9 0x220442747d5825e 0x2b4614b842d0fee)) (q (w 0x2b4e09282f70625 0x5256ac1250029 0x1e3c3fc4ad787c2 0x2abc55b47f9852e) (w 0x23a446b4aaf8662 0x13842794ad99012 0xbb43928aae95b7 0x2b76113829a955f))) (q (q (w 0x1ef21bec37d0ec5 0x161427947bd91a6 0x105c22a841895bf 0x2b8e474880895c3) (w 0x1d9a572ca050029 0x203a2c3c5870d36 0x48c27c4ae7911a 0x16143a3837c95d3)) (q (w 0x2bb610189bc95d7 0x287256bc39f15ad 0xb9c1464aef8406 0x2bce342876695e3) (w 0xa6a46cc8db11b1 0x23bc44f4af58562 0x181457cc89315ef 0x2bf63a4855695f7)))) (q (q (q (w 0x17123fbc7f7052d 0x95c1454aff8a96 0x15fc1be4b018caa 0x2c0e22f86dc86fb) (w 0x676275819d0aad 0x2c1616d82270519 0x202419187911029 0x1c6455b833105da)) (q (w 0x49c0c647918e4a 0x25a400a412783ea 0x2c1e2b281b892d3 0x141a584c2b70dbd) (w 0xb9c1454b0b8a42 0x4dc56a4b0d8cce 0x2c3e2a4871295ab 0x145a588c5831589))) (q (q (w 0x182c39a4b1389c2 0x202447487ec8c17 0x2c5e1da85f6962b 0x210258cc21104d1) (w 0x1dc2420c88911b6 0x236c40b4b1b8e8e 0x2c7603c88f6902f 0x1fd458fc8d30f05)) (q (w 0xadc3564b21800e 0xa32591c5f30bee 0x2c7c4264b25856e 0xc0258fc42d000e) (w 0x1a842f94b2785da 0x2cae17683209653 0x1e32596c2190bc1 0x2234435478d8f1e)))))) (q (q (q (q (q (w 0x9a2435c81b0f1f 0x2cc63198b2f8432 0x2cce10c86390bc1 0x1b7c23f869f0881) (w 0x1b7259ac39f0dca 0x2a1a59bc6e50562 0x2cdc3574a878e56 0x21ac1924b398dba)) (q (w 0x1bd60a386f490d7 0x73a422c88d1089 0x1e643e54b3b8216 0x2cf634286de8f97) (w 0x1e0e3c28783000d 0x5da3c2c79b1591 0x11643574ac98f86 0x100259fc6df0dca))) (q (q (w 0x1a1c50b4b418c72 0x1d40ba4b43941e 0x2d0603d8b40968b 0x1fc25a3c13b02e1) (w 0x1e6440e47f18f32 0x12a431f8402903b 0x1e644084b4980f6 0x2c8659082968f33)) (q (w 0xc823fac7f5052d 0x1ec2004b4b8e02 0x2d3e31c8a3e969b 0xa6a426c84d0859) (w 0x23a43e1437986f2 0x2d460bb88099012 0xc4a5a9c8950fd9 0x23144214b558566)))) (q (q (q (w 0xbe25acc7c716af 0xbac18b4b5b820a 0x1ec03b88fe96bb 0x1dfc3be800696bf) (w 0x1dfe46287ee8efb 0x21ac28547ef8f8e 0x1cac0a682ed16c3 0x2d960a4817496c7)) (q (w 0x1f1237ac1e90de9 0x1bdc18f47c591b6 0x51c4b2431f864e 0x2d9e4048304864f) (w 0xff25b4c2ed0649 0x525b5c4f7074a 0xefc2fb4b6d805e 0x2dc6381850a96df))) (q (q (w 0x9aa5b9c11702ed 0xc925bac2190c72 0x39a3cdc79b1026 0x2b9c1814b77816e) (w 0x5d2573c6e90f92 0xefc27c4b7996b2 0x2df603d8b7496f7 0x1faa5bfc8ef1079)) (q (w 0x204e4098b8191de 0x21ea5b0c72b16c1 0x2a7e2cd842d153e 0x1cea5c1c09d0319) (w 0xdb414d4b858696 0x2e265568302970f 0x9a25c5c3a509f1 0x138427a4b8d8fe2))))) (q (q (q (q (w 0x2e4638085de971f 0x204444b8b93860a 0x23b4475882711b6 0x1b9422c86de9023) (w 0x2e563f7817691d7 0x2e5e31f807b04d9 0x1ce25ccc2ad0475 0x1bfc3004b9b8656)) (q (w 0xb7c14d4b9d8a16 0x100a5d0c391173f 0x132c3714ba3895a 0x64c0ca8ad0974b) (w 0xb8436a82be974f 0x2ea632587368dab 0x2eae32285d30c25 0x14525d6c0b703a1))) (q (q (w 0x167428a4baf8b42 0x13a428c4bb189ce 0x2ed627085189767 0x2ede1c882ad0631) (w 0x13ca5dcc4e515c9 0x1d44844bbb8ad6 0x29645c34bbd80f6 0xdcc14d4bbf86e2)) (q (w 0x20ae472882a9783 0xe425e1c65d0e75 0x1ce44f04bc583fa 0x2e6c4e44bc78656) (w 0x100c5ac816e9793 0xccc19f8bc69797 0x210c554850a979b 0x13d411b8bb89087)))) (q (q (q (w 0x2aa656a83b5062a 0x2b525dcc6ff0c09 0xe411d4ad5873e 0x2f46328873a979f) (w 0xc525e9c04f0315 0x2f56095818d005a 0x1d725ebc12f030d 0x4bc18a4bd98d8a)) (q (w 0x2f7626085ca97b7 0x236c44b4bdf8af6 0x28543318a50912f 0x2f8e446889a97c3) (w 0x1722452c8c51149 0x16842e44be58976 0x15f42e54be78976 0x2e065c0889e97d3))) (q (q (w 0x2c825f5c0c9174d 0x64c0c880c70192 0x2fb60f181db03ba 0x1dc25f7c3c30c2d) (w 0x231444c4bf18d62 0x62c01581869133 0x2fd601784f497e7 0x13e25fbc55909f1)) (q (w 0xb7c1c84bf9805e 0x2fee102829b170e 0x23525dccbb90a15 0x1d9a5fec50710ca) (w 0xe942f04bff8aee 0xac01683189803 0x24ec19a89249807 0x2f4a5e6cb9b179a))))))) (q (q (q (q (q (q (w 0x18ac5084bd380b2 0x80c0c34c058c82 0xbdc5b684f4980f 0x16412c4b6d8e22) (w 0x302e34a87609813 0x19f4606c76114b1 0xf2450b4c0f8d06 0xcd44ee4c11944e)) (q (w 0x42c18c4c1394aa 0x305e0288612982b 0x13d25dbc36d176d 0xbc2fb4c19825e) (w 0x30762f78c189837 0x2db418a8bd50475 0x80c097818c983f 0x2e665cc83189843))) (q (q (w 0x3082611c4ad0809 0x1c3c18a4c258656 0x30a62708c18984f 0x2e62615c2f70629) (w 0x9745c383911806 0x2f525ccc1790406 0x132c3724b6d96da 0x1e340034c2d8cb2)) (q (w 0x6e40558ba68f1b 0x292a617c1e3036a 0x28145544c318492 0x2aa45fd80a29553) (w 0x2e645b6801505ee 0xcac12e8179009a 0x2e6c5028c130406 0x167428d4179984a)))) (q (q (q (w 0x174c3218612940b 0xcac0bc8bd69553 0x1e420241798406 0x2edc0268c1e9733) (w 0xbec12e8309030e 0x2f5e61089cf0406 0x2fec05183b51831 0x1345b680150206)) (q (w 0x273c101825d030e 0xbec1848bd71842 0x304c1958179066a 0x18dc51f41799736) (w 0x1ce452a43098c7a 0x277c0ab897696db 0x2fee2e7860297af 0x145a5aacb550629))) (q (q (w 0x240b34c138b46 0xc40e84c1f8016 0x30962e786049843 0x24e2619c7270792) (w 0x2f3261ac8f705ae 0xed411d417982f2 0x17825e6c31509ea 0xb5c52e4c3795f2)) (q (w 0x193420c4c399232 0x2f8c3e44c3b8996 0x30f62938a1897c7 0x30fe50b82d71211) (w 0x310649d833313c1 0x58e0b2800f02c5 0x59644f8b7f0801 0x23da44fc8db1145))))) (q (q (q (q (w 0x15dc27948a3895a 0x2dfe1ba829a91b7 0x292a621c5d30c1d 0x209c3ef4c458792) (w 0x272419a89b28fbf 0xcec19689e0988f 0x1ce4623cc471893 0x27220bcc1790656)) (q (w 0x24ea625c923067e 0x312c626c33b0672 0x313e1f18c3a9897 0xc8a628c3c30825) (w 0x2f3c18a4c538dfa 0x2a0c388869d0d2a 0x4bc2bb8a9909f2 0x2d542f886aa98ab))) (q (q (w 0x2a0c388845f062a 0x4bc2bb8a9909f2 0x315c33e8a8298af 0x315662a812f0aee) (w 0x315e320863d142d 0x31664bd815713c5 0x316e1b682e10721 0x8ea62ec2f702cd)) (q (w 0x30a62fc031056a 0xe7c1f840c38066 0x1b0633f86c087e3 0x17521f6c39f07d9) (w 0xe7c1f545d58746 0xf061ce83c087d7 0x1aa21f7c39f07dd 0x19f435546a98cfa)))) (q (q (q (w 0x1ab633e86ac8d57 0x1a4a357c67d0d5d 0x82c12846938cee 0x956105825484a3) (w 0x137a129c20b04a5 0xe541d744df8732 0xf4e1cb83d2875f 0xf521ebc39707ad)) (q (w 0x82411143d5872e 0x1ade33c86b68447 0x17421d6c3950759 0x82411245d18cf6) (w 0x2ade38c8ab6844b 0x2c02093c343024d 0xd045824b018116 0x30ce30f8c32960b))) (q (q (w 0x2cca557c719155d 0x14b45a44b338e3e 0x2d8e1978b629693 0x204259ac2991669) (w 0x10f453a48118e3e 0x1bc63788c5294eb 0x1a3c5c78b000d 0x1e1c00347818f02)) (q (w 0xa63cb8028800f 0x3d2024c79d0091 0x1ed407a47878f66 0xa5e3f9829681eb) (w 0xd62164c7fb0591 0x20841ac4797903e 0x1e76424842c86b3 0x10b23d9c84b0859)))))) (q (q (q (q (q (w 0x214421647b5909e 0x1fce4298452885b 0x114a3fdc85708a5 0x216423e445390aa) (w 0x137e43184de88fb 0x151240fc8710a89 0x21d42a2482190e6 0x174644885d08a8b)) (q (w 0x1c12424c8cb0e09 0x233c382484b91a2 0x1c164668704909f 0x1e1a3ecc8ef0fb1) (w 0x23bc3cb478791de 0x207e477881e8f2f 0x20823f9c8e90fe5 0x23a4424482191d2))) (q (q (w 0x1ebe46287ae9093 0x1f723e4c88d0f91 0x223402447dd911a 0x3d644680f48093) (w 0x1f5a2a2c88d0a89 0x209c3d847d7904e 0xa641380288f63 0x1f923d3c8e30f4d)) (q (w 0x238c41a47e591c6 0x20d64718878904f 0xa5a428c8e3116d 0x238c3ce429791c6) (w 0x214e47288ac8f3b 0x1eca3c0c8e50f01 0x234c3f347b391ca 0x20b6469882c8fcf)))) (q (q (q (w 0x22f241cc8d31071 0x22fc4174855917e 0x200e45f8802905f 0x20c2003c8bf000d) (w 0x220443048319102 0x1e2e440878a90af 0x1eb23dac8810f69 0x209441147ad904a)) (q (w 0x201641288049047 0x52412c9fd0029 0xe8400a4437886e 0xe761ce80148743) (w 0x5242cc9830029 0xe4c00a486193f6 0xe7e1cf80148727 0x521d1c3a30029))) (q (q (w 0x10f400a44318862 0x218e4ce8014887b 0x52438c9f30029 0x282400a487393ce) (w 0x21e6500801490eb 0x52440c9eb0029 0x27dc00a488d939e 0x22b649480149123)) (q (w 0x5245bc9ef0029 0x241c00a48bd936e 0x564a58014917f 0x1102009c0130881) (w 0x44220400d801a 0x110610785d08023 0x2e4a2e8c43314e9 0x8642f248c58432))))) (q (q (q (q (w 0x23360448c4e9197 0x13e427283b70741 0x283a467c57709e6 0x106a468c6410c6e) (w 0x234e2658659076a 0xc545aa802d0475 0x440098ae491c7 0x177a472ca55001a)) (q (w 0x131436e48e9912a 0x169400848ef8d2e 0xaec3b149078b3e 0x1c244a5c6ab1253) (w 0x2a0c27984f908be 0x2b6418149838aee 0x26de1178c2a933b 0x273e26586670831))) (q (q (w 0x279e4dc83c91381 0x193c4f5c6b90dbd 0x136c1e5878293df 0x1fca4f9c5090a0e) (w 0x159c1d380ad0942 0x165c3da44a18d1e 0x8b418a47f38b32 0x271c31789be93ef)) (q (w 0x18bc31d8a0e93f7 0x275c31a89d093fb 0x290c3178a5c9403 0x18743178a489413) (w 0x252e4a5875e94eb 0x2e4e38a87171485 0x1694615c4bb0b85 0x1c5c38c89be98a7)))) (q (q (q (w 0x13c422f894a98c3 0x26e431a89be98c7 0x290c31a8a1a98cb 0x1e1e0c8878698cf) (w 0x32c0ed8beb03b9 0x2e245434beb83ba 0x16143b14c6985da 0x31b61d284f698d7)) (q (w 0xc42637c2eb0645 0xadc3554c71806a 0x92c5904c7388c6 0x5146374245848a) (w 0x31be09f87828497 0xc5c355870b0ec9 0x74462f80b70172 0x31de089817698eb))) (q (q (w 0x1c4a63cc24917f5 0x4fc58f45118a22 0x1ac42c5877098f7 0x2c861798b2098fb) (w 0x31fe105820904d1 0x245a640c7cb118d 0x251a641ca55173e 0xc8a642c90303f2)) (q (w 0x322609f8c8785ea 0x2d1a645c77f11b9 0x18cc5204b4783be 0x1a1455e4c8d8c7a) (w 0xe6c4f885dd191f 0x169c4724c91872a 0x325638183229927 0x325e0858211062d)))))))) (q (q (q (q (q (q (q (w 0x13dc63a82bd0185 0x161409a876503a2 0x74462f83168187 0x30a3b2c585026a) (w 0x1ee2061c7650e16 0x86c1d64765800e 0x317e38b85dd0bbe 0x161463ac13509e5)) (q (w 0x4340b84c9989c2 0x9243024c9b827e 0x49409b8392993b 0x32861ee8412993f) (w 0x77c0f780c312b5 0x328e23187628187 0x2392652c3d914c9 0x2af43b184630ae2))) (q (q (w 0x160455d4ca78e8e 0x3e409b8ad69953 0x169c2ab84f30a2a 0x329465488e50ae2) (w 0x13ca655c74709c2 0x4343c54cad826e 0x5d464086d2995f 0x25e43b881450d62)) (q (w 0x14b403d84a913c2 0x329c50c86850b52 0x30c3a38cab157a 0x9743bc8a2909c2) (w 0x30e1b88c8d0d86 0x38a640c2470649 0x50c0ba4cb1816e 0x177c4c54cb380ce)))) (q (q (q (w 0x31ba65ac209041e 0x1ec0ba4c6f8292 0x32e60a28322996f 0x29265dc7df03b5) (w 0x3941c4804d1806 0x1224248851d01ce 0x16a415e8b1b0906 0x2af465385810d56)) (q (w 0xdc42708cab152e 0xb5c3bc8a29122e 0x9740b480c30596 0x1a1c2ee40c38d86) (w 0xe6c4f88a071807 0x7a449f4cbd872a 0x173c12a4cbf83de 0x29343908a949983))) (q (q (w 0x13ca661c3c307be 0xcc1e04cc58216 0x4d40e884f708c2 0x332608584f4998f) (w 0x1de4665c77714bd 0x1a7455e40c38186 0x1b8a667c29b199b 0xa5416c4cd18d62)) (q (w 0x50c58f42918522 0x2c7e34e829a852b 0x19c0ba804304d5 0x1ffa669c7f10f96) (w 0x111c16c869310a6 0x22ac3494cd5854a 0x1bc1354cd78f3a 0xb641d682c119b3))))) (q (q (q (q (w 0x22d445988051062 0xa942ed844b0d26 0x22ce33b8cd68bb7 0xa5c3fe4cd7854a) (w 0x942f24cdb85b2 0x1e763ce885a99bb 0x20ac3d9839b18bd 0xc8242dc4b110ba)) (q (w 0x17742f2870104be 0x235c44a88e1103a 0x33861ef851499bf 0x20ca671c2a50d25) (w 0x94672c3ad0f1a 0xdc46474ce7872a 0x216c33d8c5e991f 0x2174415885319c6))) (q (q (w 0x1ae458d485b8962 0xc92674c9df13b2 0x1f2c40e817504c6 0x33b6012817699d7) (w 0x1e0410d806f0bca 0x33ac677c13f0292 0x338c65a8c5f0e02 0x2174214882b10a6)) (q (w 0x1f2c38b84b110b6 0x1c9446b889511c2 0xe5c1ca8b409057 0x21fc401829090b7) (w 0x2d72148c59b153e 0x177c4248cf18422 0x5144bd4cf3912a 0x2a7a67bc17519eb)))) (q (q (q (w 0xb0418f4295852a 0x82c104826a953f 0x1d963b2811c99f3 0x33061358cc10bc1) (w 0x1812674cce913c5 0xb045fd4045808a 0x52467542c5858a 0x336c3ff82f30f02)) (q (w 0x226446e4cfb85b2 0x1c842e787330bbe 0x2efc18c4cfd8e2e 0x34061b88cce99ff) (w 0x340e4c789951322 0x2fec671825f19f9 0xb142cd86b70842 0x1c5c39988d515ee))) (q (q (w 0x11dc3004d058e42 0x341668284711a0f 0x1ff4429883510a2 0x2bdc16282d90ffe) (w 0x1c842e7873311aa 0xeac2f048358e2e 0x21f414887830436 0x338c66f42918b36)) (q (w 0xa441ca841f1a13 0xc7c19081490e02 0x200c16c82c11912 0x166c43d887f10a6) (w 0x235c44a88e1103a 0x33ac6718cee8523 0x336c3ff82f310a6 0x108421487cb05b2)))))) (q (q (q (q (q (w 0x338c2018c5e9007 0x20cc41d88b507ae 0x33be133821b0f1a 0x1784135807b0bb5) (w 0x1c046778d0b8bbe 0x322418f83210292 0x23843f8881d0582 0x237c42288d7112a)) (q (w 0x33be38b87250e66 0x1084677842b1005 0x238441a82910852 0x1c9439988d7112a) (w 0x100c67342918e2e 0x86c03785e502ee 0x338c0a4813f0f02 0x1ffc179885319d6))) (q (q (w 0x10a63e582d919b6 0x1e3467388b51a11 0x99c10d81770806 0x322446f88450f96) (w 0x1c0468588e1103a 0xb0418f83210292 0x108c21384710852 0x22544228291083a)) (q (w 0x235c46f881d0fe2 0x33a4392873311c2 0x162c6818717106a 0x109e03d83ac8523) (w 0x1e343b2883302ee 0x200e0378cec8853 0x10842a081b70851 0x107421448359006)))) (q (q (q (w 0x20d40cd859b036e 0x1e343c188830f9a 0xe6c675813f1006 0x22542ef85e50e02) (w 0x235c3e587d719a6 0x33a4392873311c2 0xa8c14f82a119fa 0xbec148828f054a)) (q (w 0xa462c58d030e2e 0x5dc0ba80ef0f19 0x109a151c2670436 0xa8c2f2826b1006) (w 0x20b440282d90582 0x109e459884d085a 0xb64214c2c519d1 0x5d407787831002))) (q (q (w 0x2006133821b02ee 0x20161b8836f12b9 0x1e9c07880cd03b1 0xb643ff87fd0f02) (w 0x5d403784291a06 0x3302066ccb302e2 0x1e043f2806f0756 0x10a416c87ff0ffa)) (q (w 0x109c40080cd027a 0x1f7c44a8af71966 0x235c46a87cb0fe2 0x340c38b873311c2) (w 0x1c8467440cd93b6 0xa7c67e8ce881e3 0x3c44e680cd054a 0x17842ed85de819b))))) (q (q (q (q (w 0x5d4380807b04ce 0x1f2c3f88ceb112a 0x51439988e111ae 0x163c2ca80cd0e4a) (w 0x16cc38b852f0522 0x30c3ba858b0b62 0x10e0218044819b 0x214c42a887d1a09)) (q (w 0x56c3dd87bf0f7a 0x5d40bb80ef0086 0x238446a87cb15ee 0x33a439085cf0e66) (w 0x36a022c58b0e2e 0x1e043c4801f019e 0xd620adc87b10fe 0x33c17980db035e))) (q (q (w 0x1e0c3b287a90fea 0x150421588d905a6 0x1ec40ad859b0a7e 0x1c5c392873311c2) (w 0x1eb445a41af859a 0x179406d8693019e 0x6bc10d8025003e 0xb4c0ad859b0842)) (q (w 0x225447087b1059a 0x1c5c392873311ae 0x281c64785dc819f 0x34220adc3950736) (w 0x339c00f8783115e 0x11c423c840301b6 0x4fc0ad80cf083a 0x21140ba81770292)))) (q (q (q (w 0x237c3e587b1112a 0x1c9439988e111ae 0x340c38b82fb008a 0x2b414a404580ea) (w 0x4f406d801f0eca 0x32cc0ba817703ae 0x1ccc47087cb0f62 0xbec4ed89cd01e2)) (q (w 0x1d42c58d030e2e 0x1f2c470401f808a 0x3c63998175019f 0x7c0adc725028a) (w 0x1d4022858f0b2a 0x30c2d985b1019a 0x7e3ba87170a5e 0x7bc4bd8c99127d))) (q (q (w 0x1c0466a85de808b 0x5d46758a9f04ce 0xa6a066c7cb103a 0x11141d641af92ea) (w 0x17942238ce283af 0x1e34457883303ae 0x107c41542918f06 0x1bc13382910846)) (q (w 0x1ccc46b889500f6 0x33ca148c7170e4a 0x1c0c38086fd06e2 0x97c5ae8320852b) (w 0xa740d743ab8422 0x177c401867b19f6 0x9ac1608cd50bca 0x20744bd83710756))))))) (q (q (q (q (q (q (w 0x2254066813f0fe2 0x5dc085877511ae 0x1c9439988e10f96 0x20aa0d7c7170a5e) (w 0x6bc211841f10b6 0x52446f88450522 0x225402280cd027e 0x1c9439988e111ae)) (q (w 0x6be29787170eea 0x6bc1498cd51969 0x1ccc46b88950eea 0x6be38b852f0e4a) (w 0x2af433e8b1f12ed 0xa4e35c86e48523 0xa421d5c5cf0bb9 0x323c66f429186e2))) (q (q (w 0x52409f8ce712f6 0x12940ba817719f2 0x16ec0d780750956 0x1f2c3f8888b008a) (w 0x1c9439988e111be 0x1dd438b852f12ca 0x109e03d826a835f 0x3362214c21b19b9)) (q (w 0x22ac45a877d0546 0x281c1b88c908547 0x11e61b88abc8857 0x278c4ee8d0113bd) (w 0x16ec03a80cc8a7f 0x1f2c44a888b02ea 0x1ccc47088d711be 0x7a429f8725028a)))) (q (q (q (w 0x30c3ba801f035e 0x179200fc7170a5e 0x33aa066c449089e 0x1c0433d880318f6) (w 0x335c65a85df0bca 0x6be3e58cd3019a 0x1d8a058c1b10161 0x6c61b883170e16)) (q (w 0x19dc67187f91169 0x4762ae811c8893 0x2c2227caa514ad 0x33ec3c180db0f4a) (w 0x5dc07787b10292 0x112058c7cb02ea 0xb0c0ee404583d2 0x10b42b1876481b7))) (q (q (w 0x1e3400387b9023a 0x5d40bb813f0292 0x1c9439988e10f96 0x6c44bd411d8a5e) (w 0x5d40bb81450216 0x1c9439988e10f96 0x14bc10882670a7e 0x17820d8c5590e2e)) (q (w 0x1c0417a807b19ce 0x1f2c675817502e2 0xdaa161c0cd19a6 0x112445a83591046) (w 0x14ec29c82a519c6 0x4740d784290226 0x1f2c0bb80cd11b2 0x1fc4135831d0582))))) (q (q (q (q (w 0x238446b88950586 0x14bc38b87250e66 0x6be52c829a823b 0x11d4058829d154a) (w 0x179467384970806 0x113c3c188af19c6 0x4fc0668cd30ab2 0xb043e581770586)) (q (w 0x15a2058c7f104d6 0x10a40898ce310ee 0x5dc08e84250162 0x1f2c2ac844f05f6) (w 0x225406688df108a 0x14bc39988e111ae 0x177a058c7250e2e 0x98c1518ce31696))) (q (q (w 0x334161813f0162 0x1f2c3f88cd3112a 0x1ccc47088d7103a 0x1140d8853f0e4a) (w 0x30c00f87170a5e 0x2c65528994808b 0x114066caa5140d 0x7e00f85590162)) (q (w 0x10a022c3df0c1d 0x13da08ec7210b9e 0x17342ef41b189c2 0xa8e3908c2484c7) (w 0x31d2161c07b0805 0x125c201431d89c2 0xdae01c839c86b3 0x7a214c31d127d)))) (q (q (q (w 0x19c5b2401f8eea 0x113e011826a8893 0x28f43ba8d011485 0x30c29cca3f08eb) (w 0x1bc137401f803e 0x1c845fd453b8436 0x158e09b88748abb 0x15a63e3877f04d9)) (q (w 0x16ce0bb87ef04dd 0x14fa2edc84511bd 0x185233bc0c30eea 0x2a5c4bd46fd8d72) (w 0x1e241b8897a8f13 0x2b6c0858171028a 0x1c9439988e10f96 0x19dc3ba87170a5e))) (q (q (w 0x6ba3c4c5590cef 0x133c17480eb016e 0x29744ae891903f2 0x13da0d7c07500c2) (w 0x1e223d2c4e1026a 0x7bc21445b58b6a 0xc92214c67703d2 0x6bc50d4677828a)) (q (w 0x2d2c62f47898522 0x1c9413482150d26 0x6da3d3c8ab1052 0xa3c15482ab0336) (w 0x1e9c13085e50d26 0x1df43c188ab0f9a 0x2074033806f1936 0x23843eb87f10f96)))))) (q (q (q (q (q (w 0x1c9439988d7112a 0x10941d6819b8e2e 0x326c3be8829083a 0x1c9439988e10f96) (w 0xa3e03780670e2e 0x1a4c15482ab036d 0xeb43d382610bca 0xa3c2cd84210a82)) (q (w 0x1df443d88291156 0x1e242158c9b0f02 0x1f2c3f887d7112a 0x1ccc47088d7103a) (w 0x1c5c681853f0e4a 0x66a147c06700de 0x20a40eb841d084a 0x19c3e58c9b0efa))) (q (q (w 0x1ccc47087f118fe 0x66e03787170e4a 0x17942ee82611695 0x75c0cd84b1088e) (w 0x1e043be885d1052 0x10ac2dd87891936 0x1fc444a888b18fe 0x235c46f881d0f96)) (q (w 0x14fc392873311c2 0x1bc0338075051e 0x25a20cdc7170a5e 0x118c2d4800d0022) (w 0x1c2c17b87610cfa 0x151c4bd8371062e 0x4ec08582111626 0x1fc40ba817704de)))) (q (q (q (w 0x1c9439988e10f96 0x1c5c297819b0a7e 0x1ac459c419b8eea 0x13d4661840708ba) (w 0x246427084cf0a2a 0x98650d8a5d14b2 0x2af434282950645 0x33c433b428f86e2)) (q (w 0xa3c130429584d2 0x1d40a287250e2e 0x13d422e858884c3 0x6bc27081a9051f) (w 0x193437e41af9436 0x21e4448839f0553 0x34008801310e6 0x2af42d4867d08c6))) (q (q (w 0xa5412082490a8e 0x9842a381af06e2 0x2bdc0ba81710216 0x235440e87cb0fe2) (w 0x51439988e111ae 0x16b40cd853f0e4a 0x66e3ba87170a5e 0x16a40d7c6bd1635)) (q (w 0xa46148897a84c3 0x1ec148815b0a7d 0x14bc06187750336 0x10a42da8717003e) (w 0x56e45288dc803f 0xdec666419b8e66 0xdee2318abc852b 0x7a406187750521))))) (q (q (q (q (w 0x4c1cf401f803e 0xf5c41c884c8523 0x30c00f853887af 0x18dc23a8308803f) (w 0x44440401f803e 0x10765128013001a 0x289c3ba8d011455 0x7e00f80c3144a)) (q (w 0x1ae428e870d0c1d 0x1bf4604864d07be 0x2d545e6442187be 0x109654782f7024a) (w 0x130c214c3b10825 0x14642d3804d11ca 0xf842708ca50a2a 0x111e3ee81dc8857))) (q (q (w 0x302418f86171861 0x11d612e87710e0e 0x292c29cc72918f1 0x22e435b84750d72) (w 0xe9c1e187b30a3a 0x2d5c54f84050806 0x1f043e38a6d15ee 0x5142c7859502ea)) (q (w 0x14b452d8a0314a6 0x25e42c5807b0c72 0x286452084e10b62 0xe9c1eb447593c2) (w 0x10142018249048e 0x1f1c3bf8b5704da 0x5142c7859502ea 0xf5e03d86390a5a)))) (q (q (q (w 0x92463c8b8104d9 0x1ac435c8a4b0e52 0x25e42d883d68a7f 0x29045018a5308ea) (w 0x7c51489e11432 0x2d5c20243d78186 0x5d425584758f8e 0x25e40fc8145122e)) (q (w 0xdbc3d28cc7074a 0x15642b2895b09c2 0x1d722a0ca190a5a 0xa842c7c5df0df2) (w 0x225438d82a5053e 0x6643d9429f91ce 0x336c16c87ff03b6 0x12ac24b849d053e))) (q (q (w 0x1f6444480db0b76 0x5d43e187c10f8a 0x15044bc852d028a 0x18e45018a531326) (w 0x278450c807b1482 0x666170829a81b7 0x1d2c47283e50c2d 0xa6c3b8869f0e0e)) (q (w 0x1c24278429f94aa 0x239434f829a85b3 0x1b8c14f85a70b52 0x90412484951496) (w 0x1dfc444826d0b76 0x14fc0cc87c70f8a 0x25e214fca550c72 0x150414f8175028a))))))))) (q (q (q (q (q (q (q (q (w 0x290431c852d01b6 0x296c4f08a1900f6 0x36c6808a5e81b7 0x296c5148a5507ae) (w 0x100206dc0c3003e 0x2d4c135429f8752 0xf5e2e782490bc2 0x9aa29fc58111c9)) (q (w 0x193421045418492 0x16563428cd08843 0x225445285df18f2 0x99c18f88151032) (w 0x99e12487290b9e 0xaf4188838901d5 0x1ac43b886e30e16 0x22941348c790422))) (q (q (w 0x14522cdc8190efe 0x181435883c314e6 0x206445285b198f2 0x173c4bc8145063e) (w 0x108452582490e52 0x296c4f0825d0b16 0x108452586211452 0x162c52d8a2904ba)) (q (w 0x36c061801f1482 0x31e423986048b6b 0x92439485cf0c42 0x1e960a2831e8f13) (w 0x245c26782670b36 0xb841b6806100ea 0x1c6c12487290c42 0x295414d829514be)))) (q (q (q (w 0x325a133c14514b6 0x19dc0b6826b05d6 0x51440e87cb0fe2 0xa5445485b0852b) (w 0x295414d836d04ce 0x92439485cf0c42 0x97452d84211496 0x1ae4475426792f2)) (q (w 0x20743d242958c9a 0x151442744219152 0x1d042ad81970e36 0x1ecc52f82f509ba) (w 0x1b8c41b869b0f02 0x18143c486b107a6 0x294c4c9842118f2 0x1ca42e784431406))) (q (q (w 0xa5452586210492 0x19c03a891705d2 0x65e26183f300de 0xc7a210c1990529) (w 0x5142a2c7c114da 0xec427a459b8492 0x166c0b6810b09c2 0x5140cb84211496)) (q (w 0x169c2d4897911ca 0x290452a89e104ce 0x30c00f8a5b1452 0x3382061c5b501b6) (w 0xf7c20c40db89c2 0x130c47241978c9a 0x7a44bc4267896e 0x7e00f80c30b37))))) (q (q (q (q (w 0x13cc27a845d0781 0x16c600581250187 0x1c4a2dacbe302ed 0x441b547a78eda) (w 0x1eb600683c08f53 0x1eee27984f508ba 0x1ae43b887070c21 0x1c1c30747bd8c96)) (q (w 0x1ef435c860b0ee2 0x207445447bd8c96 0x5d23e6c3210f7f 0x1e143f545458a8a) (w 0x33e45a985e08f0b 0x2af23ecc209041e 0x186439a47e58cfa 0x1ffe32587348ffb))) (q (q (w 0x206c400c7c902d9 0x208e31f8b4e9007 0x9b43f7c7ef02e9 0x19fc34187709053) (w 0x20d61a287389057 0xe4241bc8870b75 0xf84148483985d2 0x1ca464e429187b2)) (q (w 0x4c0088878909f 0x1ddc4ef485594a2 0x1384547485d93c6 0x21ee12c861290ef) (w 0x175243ec4810831 0x49427a45d58d02 0x220e638831290ff 0xf84203887f073d)))) (q (q (q (w 0x2c6a203c87709c2 0x328c55e48ab8d82 0x22ce27483a0915f 0x2ce254fc835003d) (w 0x2e40e84b4b8d7a 0x1a6c2c08a88969f 0x2d961a2873696bb 0x9aa5e6c14512d9)) (q (w 0x101c28a4be39026 0xf1c683440789c2 0x30c634785dc984b 0x286262fc71b074e) (w 0xf02638c52f0a5a 0x8441434c7b88be 0x11bc2358600991f 0x325e45c86b688df))) (q (q (w 0xe5c1ca83fb13c9 0x326e2d385149933 0x1842651c2a70445 0xfb2305c60f0c16) (w 0xe7a659c6090912 0x15d42b580f7001a 0x330602d84f109ea 0x237a661c0ff034d)) (q (w 0x17c427b4cc79116 0x3346096818c999b 0xfc2669c4b50b91 0x4ac0c64cd5890e) (w 0x2edc14d412b812a 0x336639c89ae99af 0x1d7a66ec57709f1 0x17ac4a54cdf8d2a)))))) (q (q (q (q (q (w 0x265c1988cd899d3 0x31564cc832b18aa 0xbc675c7111831 0x1a6414d4bd597aa) (w 0x33be4d5819899db 0xfb2678c331132d 0x33c44cc4cf380a2 0x305e0278c1699e3)) (q (w 0x33c267dc6970dcd 0xcac4d58391170e 0x33bc3b989ac99e3 0x31544d8820319e2) (w 0x31561958739135e 0x141c37f831b0c09 0xc6e4328af70a0a 0x33be4d2862f1359))) (q (q (w 0x2662226c44d0371 0x33c65cd89af0662 0xfb2681c0890741 0x341628c8517090e) (w 0x269a683cc5b0535 0x265a684c99f0c52 0x2f3a685ccf106e2 0x1d8460c82b70be2)) (q (w 0xc4c18c870b0e22 0x265c097832b1a16 0x12e407245f199e2 0xe42f7823a8973) (w 0x61c026818c8bdf 0x1ce43ba89ae979f 0x268c19585f11362 0x2d5411d45f198aa)))) (q (q (q (w 0x33c63bb89a298ab 0x342e34c82330be9 0x343632285d30be5 0x2a5a687c3c90a0d) (w 0x182a688c3770b0a 0x1e32689c6450ba6 0x10b44f981410296 0x2aac3004d15909a)) (q (w 0x1c6c6014d178a0e 0x2aac3024c038b9e 0x346627084f09557 0x13c268dc0f709e5) (w 0x1dc6114d1d876a 0x219457b8b9c9a3f 0x266419b8cd8973b 0x17c62f889210656))) (q (q (w 0x2e8a66cc4cb0dcd 0x186c2ef4d2180ee 0x9345904d238b9e 0x2c8618f83231912) (w 0x1684692c4b50b85 0x34a626585c89a4f 0x34ae105820d0641 0x2412696c14d0a15)) (q (w 0x125426883fd00ee 0x2b1a1fec395072e 0x29b446a4d2f8682 0x34ce2e987129a63) (w 0x34d6278803709e5 0x80c2e24d378726 0xa2c17289049a73 0x5c269dc06100ee))))) (q (q (q (q (w 0xbdc1b54d3d8f96 0x5c269fc3190626 0x7a44b34d41822a 0x5d403d899a9a87) (w 0xe4a6a2c32b0692 0x34d42798d4781f2 0x266a2a9c54b0aa6 0x192c33289f5193a)) (q (w 0x18641fd84a913fe 0x2d5c1cd8395072e 0x4b46a34d49914a 0x352e46a87329a8f) (w 0x34b44f44d4d90ca 0x4cc1db84f89a9f 0xc0c08a89489aa3 0x281c3b1835b06ee))) (q (q (w 0x1bc40a289669aa7 0x1c5c31a85dc8de3 0xe54342869513e2 0x13442e34d558736) (w 0x356626589e49aaf 0x2a2e1cc83971515 0x1afc6adc3db0c1d 0x357e17b81a49abb)) (q (w 0x21b26b0c6b90ee1 0x2fc0e44cbb9976 0x27e41c981a1001a 0xe5c65d850e817f) (w 0x4c05f41c98732 0x27e42e58c53098a 0x9c61388610817f 0xe4a65dc577140d)))) (q (q (q (w 0x12ec6b1c013001a 0x32ee38a8cba9acb 0x33aa6b3c36f0349 0x27b26b4c3131a7e) (w 0x1dd45034d6b8eea 0x15e42c28d6d93da 0x1a5455e4d6f8346 0x35be2a98d6e9ae3)) (q (w 0x10026b9c5db0e65 0x35d61ca83970c82 0x259a6bbc2b70471 0xddc3b34a8b9516) (w 0x35ee04e81889af3 0x32761cd83971939 0x358a6bec3770ec5 0x171427c84550902))) (q (q (w 0x35fe4fc82030b96 0x281c6c0cb7f152d 0x27e46bf89ed0eea 0x13146b24d479a8e) (w 0x35bc2a98d469acb 0x35be4fc8cd69a8f 0xc6417b822d0725 0xd0418c4d7f8626)) (q (w 0x35c44ff4d83845e 0x33345ff4d718ef2 0x41c6b889ed1976 0xdc464f82370726) (w 0x1c5c4f88715140e 0x16141df84f6999b 0x1c4417b81a50726 0xdc464f8ccd062e))))))) (q (q (q (q (q (q (w 0x1c5438b8a0713e2 0x18dc6a68d2c999b 0x14bc6b889f1153e 0x266c0d2837d13da) (w 0xc5c1a0870b05ee 0x1c941cc83970632 0x351c4938ccd066e 0xdf61b889cd0aa6)) (q (w 0x1ccc2978cdd13d9 0x18dc2f0889511ae 0xe4c1b5822d1336 0x3536108839b072a) (w 0x1ccc2978bff13d9 0xadc2f0889511ae 0xd044cd823b0c6e 0x353400581050626))) (q (q (w 0xdc41cd839513e2 0xed427a41058422 0x361629889e51a9b 0x27a44fa83e510f5) (w 0x219457b8d2d193a 0x4c31e873311aa 0x1a842f685e913fe 0xe644fc83970d2a)) (q (w 0x266c4e683370e4a 0xe4c0838d85157a 0xdf40828d83046e 0x333419b872506e2) (w 0x27342a98d47124e 0x8cc4fc829a820b 0x35bc0fe81a286fb 0x150c4f445e98682)))) (q (q (q (w 0x27d4298852913ca 0x2bdc46b8c9d0e66 0x18dc2f08893112a 0xcdc392839b072a) (w 0x266c2f48d6a8bdb 0x27c408380ff0bda 0x279443b89e88bd3 0x1ccc2f6c5310a52)) (q (w 0x18dc2f0889511ae 0x17a41c9822d1336 0xe54108837d13e2 0x333419b87250736) (w 0x27342a98d47124e 0xa12082c105140e 0x90417383410cce 0x327415189ff1336))) (q (q (w 0x235444a8af7197a 0xe5c30e873311ae 0x27d21bec9f10e4a 0xa0c32782410546) (w 0x1841738341051a 0x216c20089ff1336 0x225457b8845197a 0x1ccc46b88d511be)) (q (w 0x27c41ca83970c6a 0x361427089e88bd3 0xe0418b4ccd8a52 0xbdc0d34d6b862a) (w 0x327c2a981051ad6 0x3e409981a4820b 0x6962a980f90726 0x27d42a180ff02c1))))) (q (q (q (q (w 0x351c31a861d13ca 0x2fc4f64d6b89c2 0x281c3b9877513fe 0x6f61bb81c1037a) (w 0x27b40fe8579017d 0x2fe3b9877513fe 0x281c2c28a810ec5 0x354a05fc1bd017e)) (q (w 0x3554384889d0f32 0x233c54184f313ca 0x1c6417683370aee 0x32420dec9ff0e9a) (w 0x1e6444a830306b6 0x1c6439988e111ae 0x66458f89ee919f 0x187431b89f51336))) (q (q (w 0x6f44f6852f119e 0xcdc39289f913fe 0x27b20dec9f105da 0x6f436187791306) (w 0x1cbc6b58d4e837b 0x232444c874f0bba 0xc0c403880d10ca 0x4540de8a0706ce)) (q (w 0xe641cb80bf1292 0x1c942a9839b072a 0xbb46a38927066e 0x4144da8719139a) (w 0x35c205fc1a513e2 0x27e43ba8a0716fe 0x1d1c1ba8760834b 0x147469483ec837b)))) (q (q (q (w 0x69c66181fd020e 0x1dc435e86b90346 0x32e44b348cf8b46 0xbb449383370e4a) (w 0x212440a89cd136a 0xe6c1cc88cf0e7e 0x27341768d470e4a 0x27b408289b50e32)) (q (w 0x6962a980bf034a 0xa6c0dec6a30379 0x6944ff8773140e 0xc8a05fc0bf13f2) (w 0x5340d2c86d103a 0x2fc4f485291a5a 0xcdc3928399072e 0x27341768d47124e))) (q (q (w 0xe4a05fc105136a 0x3562082c0f90266 0x164c0e443fd87fa 0xd4c55841c982ae) (w 0xe6c1ca8b2c919f 0x2cb65c6889c963f 0x69a5c6c3451105 0x12f42e44c918aa6)) (q (w 0x351e3cc889c9987 0x29dc0b84d4f860a 0x27941ec851894ef 0x354e291852d13d2) (w 0x355628b84870a31 0x2bd41c84d5993d2 0x7d40d14af593f2 0x142a57ac35115ea)))))) (q (q (q (q (q (w 0x35ae1cc83970e56 0x7bc6a98a770a15 0x27b253bc399072e 0x1cac08a8a770aee) (w 0x16144a44a77829a 0x356407f810714ee 0x1ce41958345136a 0x118c0098af5124e)) (q (w 0x41c4fc87630ec2 0x198c39a4a7781fe 0xc0c3e981b495eb 0x72639581c88fa7) (w 0xc8a6a9c3450625 0xbb40a28d59865e 0x35c61a887389adf 0x29da6c1c58515b5))) (q (q (w 0xddc0d14a778e8e 0x36163f6826e8347 0x273464881a314ed 0x68e05f8a030aa6) (w 0x1c741b381150fa5 0x117427a47d385da 0x13841478ada94ef 0x29de53b84f29923)) (q (w 0x351403d8d3b1335 0x13ca69dc1751a92 0x1c6c2f0428f851e 0x8dc4cd89f104ca) (w 0xedc01d8211045a 0x279414781070742 0xe6c1ca82411a76 0x184433889510d2)))) (q (q (q (w 0x29c0a687cb02ea 0x34b443687d7036e 0x1cac1cb83990a46 0x26d464f8c9113d2) (w 0x281c2b2818f0fa6 0xc7c4a489ed03de 0x34b4436881d029a 0x1cac1cb83990a46)) (q (w 0x26d464f8c9113d2 0x27b42b281ef0fa6 0x6de0c78a071292 0x6dc1ad8d5f1aa5) (w 0x63c3e989b5193e 0x27b40f78a070aca 0x41c14741b79292 0x26d464f8d7f1ace))) (q (q (w 0xcac199832f1336 0x35c449341b7836e 0x280a0dbc1b704cb 0x6923e9c0bf1ae2) (w 0x26d469682ed065e 0x2e34395814d0a46 0x1c4427081c113d2 0xe641cb84f509f2)) (q (w 0x32461a7899a971b 0x2d5c6a4885b0e76 0x27a43958d2d10d2 0x14b41cc839709c2) (w 0x26d41208b629a77 0x266c1a78d7f0512 0x21a45ab8d4910b6 0x14b41cc83971a5a))))) (q (q (q (q (w 0x2d8e1a7873890b7 0x26d441f8895163d 0x266c54f86391682 0xe541cb885b16c6) (w 0x216e29689f10e36 0x27a45a0c3e514c9 0x3526394872b13ea 0xcac19783191369)) (q (w 0x13cc0e08d4910b6 0x27c44f2800d1a76 0xedc017836b077a 0x281c4fc8b8d077e) (w 0x1f4c4938393020a 0x2fc50181a3036e 0x7064f689cd0aa6 0x7a46aa81c913d1))) (q (q (w 0x249c1a8818690b7 0x41c07f818f10b6 0x13cc53b81bf0026 0x4140e0810712ce) (w 0x154c4e689f9036e 0x27b40d180bf1406 0x1ca43168c9c820b 0x6de4fc8d64820f)) (q (w 0x6fe4f8871b1979 0x27a20e0c6450e69 0x7f42e3455387be 0x2e362ba84f890b7) (w 0x2fc69dc7351405 0x32f457c8c9c9a93 0x19a44ff89f51336 0x2794331865d0ca2)))) (q (q (q (w 0x5340d28d2d0a4e 0x18641cc83970e56 0x180439f8bf0834b 0xe641cb8af71192) (w 0x1bc44244bf18736 0x327445488a1103a 0x224c65e865f1336 0xe6c1cc872917e2)) (q (w 0x6944f485a30c32 0xbb4503871d065e 0x1bc64e68927136a 0x4544a4857915b5) (w 0x1bc44fa4d538216 0x195c3228d5f93fe 0x2c7c10c8d4e9acb 0x194c3328d5e9a9f))) (q (q (w 0x35944f88d4f1336 0x18640d289e91aa6 0xbb438e832f1a92 0x68c50389cd136a) (w 0x280c08287d3124e 0xd2439c4105817e 0x280c41a81048347 0x138428a40bf817e)) (q (w 0x145402d8516820b 0x352632289f48fa7 0x354e2a8800f034d 0x357e05f84e10fa6) (w 0x146a6b2c551034d 0x13843e943e787ce 0x35fe3ee881a9acf 0x146c24084e70021)))))))) (q (q (q (q (q (q (q (w 0x16420c8ae10a32 0x1a542fa4d87809e 0x362e02c85189b13 0x152c6c6c1fd0b89) (w 0x2fc00781a7033e 0x8e26a9c0bf1aa6 0xd445d04d8f8d4a 0x7ac49389051782)) (q (w 0x67c0e481df1a86 0x63c4e689f912ce 0x357c4f480bf001e 0x34b20e4cd5313da) (w 0x1ec293840114ce 0xd2c4cd89270c7e 0xe541cc83970692 0x226465e4d438e56))) (q (q (w 0x33742f58734997b 0x1dc0ba45eb9506 0x1b06360877099bb 0x17ca57fc55115fd) (w 0x148c6964d53876a 0x357e3958399072e 0x1ce26c8c34f1561 0xd341454d9386a6)) (q (w 0x13846544d95810e 0x13840948ade9953 0x36661b383029b2f 0x36526cdc4b70835) (w 0x19043994d9d85ce 0x281c688819e9b3f 0x280c05f800f0eea 0xf8c20b4da18392)))) (q (q (q (w 0x2fc007819e9b47 0x369e38487629b4b 0x36942bf8377152d 0x6822bfcda113da) (w 0x1c243e94da58aa2 0x76c6bf83229b53 0x326431d89fe9aff 0xff64f2849507fa)) (q (w 0x13ca6d5c2ed0605 0x146c6d281290af2 0x176c6ba4da589c2 0x27a22edc6410e66) (w 0xcd42ed85251b4a 0x14402680871336 0x3696392800f00c2 0x57c6d6c4e11825))) (q (q (w 0x25226d7c52513d2 0xbb4181812906ce 0x62c0858343136a 0x35ac4f44db1830a) (w 0x36c46b5c13b02be 0x238446a879910ca 0x1c9419a86410e66 0x36626d8c2030e2a)) (q (w 0x26d44a482ed0662 0x21b43cc812f0252 0x62c0c68d6b0216 0x36bc6d8899b069a) (w 0x35ae10187151b4a 0x172c2e284c1120d 0x2bfc0d08d998af2 0x2794101800f13f2))))) (q (q (q (q (w 0x2a8c4ff4d6b9ad6 0x6842a8854b0ee6 0x27b42bf8a07001e 0x2fc0e48a031b42) (w 0x7f44fc8d989b4b 0x36be2d18d289b33 0x36926d8c77313fe 0x2fc6d089ed1b32)) (q (w 0x2d5c1fe85c29b33 0x241403b81750f8e 0x15442a58aff040a 0x14c44a481a103c2) (w 0x69a0d0c96713ca 0x5140d081fd15fe 0xcdc0078d9912ce 0x15fc5038d6b124e))) (q (q (w 0x280c05f8da113da 0x171a05fc9cd0392 0x1e42ed41a18af2 0x5dc0858a828393) (w 0x211c50387cb0d2a 0x1ec2ed84010e2a 0xe541cb85310c82 0x139402883a08aff)) (q (w 0x347458b802d0822 0x279426588d3076a 0xcdc0ef87250afe 0xa1402780a08aff) (w 0xb9c1028341051a 0x266c1178b1716de 0x273410189270afe 0x176e2708d1c8aff)))) (q (q (q (w 0x14c429489e513d2 0x35ae2d185c495ff 0x27a20dbc011036d 0x20f44328d2d1ad6) (w 0x2bfc2e584cb07fa 0xff63928399072e 0x12ec0db854d1531 0x27e42e585c5098a)) (q (w 0x35ae1fe89270a9b 0x27a46ccc4e11531 0xed427c4da18a4a 0x35aa6d9c12f1b4b) (w 0x2a622bfc9cd0afe 0x34f26b5c57f0e1a 0x1ccc4b388e1028a 0x18a43af8a070e2a))) (q (q (w 0x13c44f2810b0bce 0xff40ef8d1d09e6 0x35ac493833715fe 0x1c1c38685d313ea) (w 0xff64e687250afe 0x249c48282010b95 0x326403d8079092a 0x249a100c9e51aea)) (q (w 0x211410085311b42 0x27944cd8107114e 0x190c32c865b13ea 0xff64e683fd0c32) (w 0x132c2bfc2030b95 0xbdc27481088bcf 0x2792084c15d023e 0x170a2f3cda10bce)))))) (q (q (q (q (q (w 0x27944f484cb0b46 0x179c49385310a52 0xcd40cd8c9c8bcf 0xcac144419b8e4a) (w 0x23542f087330422 0x2a2c4338865112a 0x273c1f0805d13d2 0x18740cd899b0cce)) (q (w 0xe6c1ca8c4f13ea 0x170a57fc7170e4a 0x35ae1f88c4f890e 0x1a143068c8f0bc5) (w 0xe6c1ca8cd90dca 0xb9c6b586670996 0x225427d8aff139e 0x1c942658a8b10ce))) (q (q (w 0x18dc399460d8e2e 0x18344cd8c8f866a 0x1c94545886511aa 0x4c1b5460d8e2e) (w 0x33642ce828d08be 0x1ccc17385c30656 0xf64333872513f2 0x27d40cd899b139e)) (q (w 0xa6a6b5c4cb032e 0x1a1435886e105ba 0x225457b85dd0c02 0x199c6b588d711aa) (w 0x27d430e819b1336 0x2bfc30689e9032e 0xe6c1ca89f9072e 0x183626587170e4a)))) (q (q (q (w 0x327c57fc4e509e5 0xbc0458d6b8726 0xff44f885e70c1a 0x13842a14d75939a) (w 0x34b409d89e91b43 0x249c3e5886502ea 0x15fc4fa88e111aa 0xcd431b819b0e66)) (q (w 0x18340308d751336 0x1c5c3928399072e 0x172c0ef83fd13e2 0x18364e685e70996) (w 0x10444938d2d0aa5 0x2354326820310ca 0x18dc0cd873313ea 0xe641cb899b066a))) (q (q (w 0x154e26587170e4a 0x106c04580971ad5 0x172c30685530cce 0xff44f889cd0996) (w 0x80c2a645538bce 0x1c943998337124e 0x183610189268a9b 0x1f8c42b84b300ee)) (q (w 0x107e2d6841f0846 0x172c20f82010445 0x326420082a7092a 0x225442285e10bba) (w 0x18d42a688d711be 0x1c5c2f3855313ca 0xc1cb83fd13e2 0xbec4e6839b072a))))) (q (q (q (q (w 0xcdc30640038d86 0xdf406d89f48403 0x80c49385e913ca 0x2a2c2bb821113d2) (w 0x235444a88650bc2 0xe6c1ca873311ae 0x8042df8cbb0e4a 0xb9c14942a78bae)) (q (w 0x18dc4fa899b0b82 0xc15386190c3a 0x234c4f242a7939a 0x1f2c0ba806100ee) (w 0x273410081df11c2 0x27e467686e686fb 0x107e4fc819887fb 0xdf4399861907fa))) (q (q (w 0x249c4b38905028a 0xa9c4f88203040a 0x273439285c10402 0x358a100c0031976) (w 0x118c24682a78022 0x151c4fc86e70dca 0x27d40cd899a86fb 0x66e30c86430cb6)) (q (w 0x66c2de841f06f9 0x66e4e680031976 0x72639283350391 0x266c1becb871a5d) (w 0x13444f289050392 0x27e40cd85c90996 0x27340018cbb0402 0x12ec4fc81b68337)))) (q (q (q (w 0x323a0e4c457036f 0x27e41be43fd8e4a 0x27a45f382a686fb 0x7242e4858b0a0a) (w 0x2354432856b0aea 0x27c41be899b07fa 0x27e41cb82010336 0x32ec4e687250732)) (q (w 0x55c287419b8006 0xe5c5f389e912ce 0xa9a100c58b0732 0x8042e442a793f2) (w 0x1b72100c1c9054e 0x1a144fa89e50c9a 0x27a42ee8c9d0a4a 0x2f9c2468895114a))) (q (q (w 0x804153886710d2 0x32ec392839b072a 0x15ac0e485c90c6e 0x27340cd80030aea) (w 0xa4453282a68403 0x27a42b5857509c2 0x14c429485ed13ca 0x27e41008203124e)) (q (w 0x27c44cd819b0006 0x4bc1a3818c8403 0x27a42948927013a 0xdf62bb8a071b62) (w 0x15d40c680930781 0x27a409783471852 0x27942988525124e 0x1af4153437d86fa))))))) (q (q (q (q (q (q (w 0x15dc2b585751672 0xdf42e0866713f2 0x107e001819b0402 0x107c4f285310c19) (w 0x66c001820106fa 0x16840af83e68403 0x42415383bf0726 0x27a42b585751852)) (q (w 0x4262988525124e 0x249c27280950741 0x14464f8ccd1a9a 0x132c46983b50822) (w 0x80408489e50cb2 0xe05f80030336 0x3532084c2bd0d59 0x1dcc066419b89ca))) (q (q (w 0x8063b98a06819b 0xc4ff85770199 0xe00189ff0402 0xa9a066c4c517d1) (w 0x281a1bec59d0b42 0x17121f3c7731a22 0x172c0db841f8b3e 0xf9c4ff81fd019a)) (q (w 0x1d2c2ab40cd8af2 0x108e27183e78b3e 0x45469e454d817e 0x2a2c0ab892710da) (w 0x168c4f489670406 0x13142e585c303be 0x1c942a68c53054e 0x273400189b50662)))) (q (q (q (w 0x2e222a9c0cd1292 0x249c4b38d6f022a 0xd9c2d285c90406 0x15d40e48a07054e) (w 0x1c942a985770ad6 0x1c644e6833105da 0x3344a48003136a 0x154e15d829a819b)) (q (w 0x1dcc50385771b01 0x3364fc80cd13fe 0x1042100c5770401 0x13845d745bd87b6) (w 0x1cfc42488148bcf 0x304c3b8813b0646 0xe6c1cc84e10b42 0x27a4294860c8bd3))) (q (q (w 0x1af42f485a50b92 0x15d4153820113fe 0xcc417687250ad6 0x8044ff45e98e32) (w 0x7262f4856b0392 0x146c0af815d1a6d 0x149449389e909c2 0x12d423f89e50a62)) (q (w 0x27420c42018902 0x72410085c28bd3 0x2f72100c5a5136a 0x249c2cf82a70406) (w 0x724292852913ca 0xc0668201136a 0x168c4f445ed939a 0x1c243af45ed8bda))))) (q (q (q (q (w 0x183622a845909e2 0x183415384e315f9 0x131421181b690af 0x215c503877313fe) (w 0x2fc10085ed0b86 0xc4da80cd0392 0x80c2e44003939a 0x7261a58738819b)) (q (w 0x2a5a100c5750afd 0x15ec2e58739071a 0x1cd2211c0031406 0xbb42d189e9034a) (w 0x27340018a03065e 0x15d42e18a070e3a 0x69610089270846 0x27d2100c5750b95))) (q (q (w 0x198c32589e5020e 0x69441a89b48847 0x27c20d2c0031406 0x1ca464e45ed9a92) (w 0x2bf62bc85ca9517 0xd444934be983fa 0x353c5f48949022a 0xd144da82ed0e3e)) (q (w 0x2a2c4fa864513e2 0x2bdc0018a03139a 0x1ce4648832b0c32 0x280c39a80031406) (w 0xc69d49498006 0x323e40e8b2a98a7 0x92464e8c919152 0xd144da832b0e52)))) (q (q (q (w 0x280c62986190e72 0x252a64ec9cd0006 0x197c37887470aee 0xd1464e899b06a6) (w 0x314c36181a50e72 0x145a378c0031406 0x13842d88c9d82c2 0xd2c4f4837d1ace)) (q (w 0x2ccc4da87391a86 0x194c4f289f11336 0x1bc44fa86510c8a 0xe544a4889318a6) (w 0xc50189cd0736 0x2be459941a5834a 0x27944f8899b020e 0x314c33186570cca))) (q (q (w 0xe6c1ca8345136a 0x6944ff87ff13ea 0x1ce44e680031406 0x1ab20d2c0031406) (w 0x15ac2ab437d8576 0x15362b5854c8de3 0x27d24a4c4e70fa5 0x9b408382410c2e)) (q (w 0x211c41e87f115ee 0x18fc16b807907fe 0x11fc4ff89e5120a 0x6dc25a84bd0906) (w 0xe541cb854d054e 0x5e40d28495139a 0x27d45d581be8a9b 0x2bdc13681070482)))))) (q (q (w 0x20fc41e87f1112a 0xb5c03c83ff108e 0x27fc4f289050c7e 0x6dc25a84bd08fe) (w 0x12541ca8397054e 0x1bc2629c74d02f2 0x2fc2a687070e1a 0xc50181a518a6)) (w 0x54d939a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15100485699),(3,14794586003383372529668),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,614087174935424901342394916889),(20,130868728892618215167950853),(33,108203214755541699262603271),(34,8781695141208057897161),(36,129659876868988179732037639),(88,120958426775587),(95,1269827),(97,1026936177184374916),(102,123709957996697),(103,3088665),(109,127008492937417),(120,20106967047813607907177487843408920584),(122,129660319644891343849947155),(130,14899929286),(131,13208332667674329276457),(132,1135039063399170189),(142,108203325436006141721239559),(147,99516339658888),(149,7416419879479216906373),(173,3088743),(177,14362542231),(178,108504929629537204097810440),(188,15099961385),(203,8892371093253386739848),(204,16175153329),(205,125907571474579),(206,9224371956933029240979),(208,1013431975908999325),(209,16711590057),(210,15101198403),(215,139104395968719),(216,120960709066900),(219,8892344073304957091907),(221,10805797013),(222,16980418733),(223,107603696131604588264226883),(224,16711999717),(228,16711590041),(235,1459210814321369092),(256,123709018448032),(273,10773132750418941878276),(274,10773348923201055662084),(290,17614360195764927671581866039235985412),(293,93698355485967695105744921),(296,10846928735012546469894),(297,10847144907794660253702),(298,10847144912193109417990),(304,139104395911375),(305,107602773289988398068310052),(306,16710656024),(307,9150670547930928717944),(312,71939646596776407743144101),(327,9298167939327006572692),(328,70730204196258027646017668),(329,1085495069048963248),(330,1085494517548261552),(331,14352044302795457003554),(335,812120101569158100485777981445),(337,108203325436006141721624614),(339,119860593524803),(340,1085494517279801510),(353,812120101089506725772310945817),(354,108203214755541699464142895),(356,15495760444266467606542),(364,16846127300),(383,11363464596172608667668),(388,1080989263015518249),(397,68623788864252174315367489600949264439),(398,120960708944029),(399,1396146674501730326),(403,47832379891735),(427,1270082716897075218),(428,812120101421584151194838286344),(437,108312969494662),(444,128655545507997),(445,139103053652156),(446,1135039063399170237),(457,80273342496835),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(469,107598678076773038438522948),(470,1459208065542299652),(471,1459221259950268420),(480,1026932878649892996),(489,12027664488512367419398),(490,12027736546106405347334),(491,19275915564526235909572324747032952840),(499,1013430877135978650),(501,963883583378350214),(502,1035941177416278150),(503,1035945575462789254),(504,1035945575865442438),(510,113643491678314068152082473),(515,1049460773398061237),(526,981902380337037398),(527,123709823869088),(528,1085496168560566473),(529,108208048419553626290577449),(530,7748537835650330984595),(531,732891938021731961982089986073),(532,936861435925414024),(533,9150670546281123864696),(534,15053020595190753755202),(536,112709740839044),(539,113809252466820),(542,120406322233476),(544,1819510331262394434),(547,15827729771202034712590),(548,693273020434127532562464317447),(550,703177750449056501326776868884),(551,732891937394475107831146151941),(553,126941195970631135958433804),(567,108203214755541699263078479),(570,84930876147055783683063816),(572,16980476085),(574,126941269766614630185615374),(592,126035128835749417312296977),(604,62569327548887949571621000),(623,1837518131762454546),(643,12617996333166656798742),(646,1906764406486890619787100750528520),(648,9224389972980537901207),(668,108202919607636520111366185),(669,732891939054749633958316810245),(671,9335169515515287289976),(672,732891939128536614101445804040),(673,1040449725517078678),(674,217894373905014535678446452744),(678,8302034744445149667369),(681,15906717885),(686,108203325463028289376133158),(689,9297974246605583335548),(692,84930876002923001273434120),(703,123709823778969),(707,1139543210634739869),(711,63145550647122476612680803369643114532),(714,1085481871217647725),(717,1116958684795379737),(728,1026936177184645267),(729,17281748935912820717339926705188536328),(730,107899876279781799720288264),(734,8560329696078257004740),(744,1139543211641626824),(746,15436906723),(749,125908847091913),(755,123709488226502),(756,8560226109437932544153),(757,9335174023513431048340),(758,1121524407165812803),(759,1049447026616762533),(760,11274756136),(773,1121527164670107874),(774,139102986576077),(827,767558489734897463723427094553),(841,13429788193594314162220),(852,1135039063399366860),(853,1080994217999302828),(854,1135039063399170220),(855,1135037413527748780),(859,1648379043718479918),(864,1126031863674814670),(874,72846599224890719823233164),(890,29319661174406345270697992),(894,1085495069048881318),(898,128150638416193211930918962),(946,163423802475829895813851561988),(958,14351864145614343290884),(959,3481897),(960,14499438098204019703812),(961,14647012050793696116740),(962,10957897435329520353318),(963,1022563257273840241868556894227),(964,13208332683068297371689),(965,14942159955973048942596),(966,15089733908562725355524),(967,3514711),(968,4464359792956691103764),(969,2089320948503085798942478038278166),(970,3514653),(971,15237560077027937501210),(972,3547445),(973,124825944559043676800860182),(974,12433582936723997425730),(978,11437233557518174904345),(979,124259780935858),(980,70730204155725630730969234),(981,8412724170455587283040),(982,70730573144651400432124101),(983,3481873),(984,3547409),(985,14499618272979467206722),(986,14942340130748496445506),(989,70730573144653599589597332),(990,136905372786910),(991,2941239),(994,3449113),(996,3514649),(997,3547417),(998,13245293700469504753702),(1000,3416349),(1001,122060220809351),(1002,1080948033208582196),(1003,3547421),(1004,287233524912066782588207128584),(1006,3514655),(1007,3547423),(1010,16980467900),(1011,3252519),(1015,89765988985562362099712008),(1016,3547433),(1017,122407650373614628820762655),(1018,14610298719827390726178),(1019,14905446625006743552034),(1020,15089914065743839068194),(1021,130567973429475023482552332),(1022,2039913),(1023,16712081639),(1024,129659360333134167904780296),(1025,93996048654502607250948104),(1026,103915996545052),(1028,2531609),(1029,16712007833),(1032,943342954769967026144683524116),(1033,2548009),(1035,3449143),(1038,3547447),(1039,124826092304153396034289690),(1040,126035018123768025208995866),(1041,1080989261941514281),(1042,129202415255684),(1043,3187015),(1044,17281748935912820717348933904443293704),(1045,1925342),(1046,3252549),(1047,3285317),(1048,3318085),(1050,2039989),(1051,125731864331660682236395552),(1052,1085470876638642321),(1056,2892105),(1057,99438502491269246541676566),(1058,3514697),(1060,126035018231867610875183154),(1061,130568490055422470280331314),(1062,14610298737421724516418),(1063,108202698242201285109932073),(1064,3187055),(1065,3219821),(1066,8855419053362740494448),(1067,76472749435900853153382467),(1068,80273342496803),(1069,1013431976714698909),(1070,138554572021814),(1072,80273342496875),(1073,756685010740740136),(1074,3383639),(1077,103669742715787666243502102),(1080,1026900988382969956),(1081,900800198816596040),(1082,1134987379439861884),(1083,118210990350469),(1084,1080944183911415920),(1085,8560329705973257404550),(1086,8560293666731079549064),(1087,115461875736723),(1088,963850593599782998),(1089,846777897163571333),(1093,3514721),(1094,80273342496822),(1096,1035908187637710950),(1098,3416421),(1099,3449189),(1100,3481957),(1103,3449191),(1105,5608458778881888428056),(1106,3481959),(1109,1139542662556926158),(1110,684627416702812184),(1111,139104999809212),(1112,88520954478622),(1113,118211661054084),(1115,1008886589873487968),(1118,810728206269186100),(1119,657604719426961424),(1122,59156893081821415007425470384019152916),(1124,124826092412252981700476978),(1125,881448370804924729786653646889),(1126,8892371098750474723463),(1127,136902687924377),(1128,1026930674324283433),(1129,1085493419378811016),(1132,3449209),(1133,139103322128532),(1137,68915560935102388437680265),(1138,1117012568181407864),(1139,3416445),(1140,126034796825896133218549796),(1141,1085498367650930864),(1143,8892402627798036652237),(1155,1053966022829768839),(1172,1139548160584810669),(1188,122060489285767),(1189,9335178533160573698252),(1204,80273342496798),(1217,1139542662422732948),(1230,113945538413550667857018900),(1243,8449437547607555735699),(1255,8892344063958369771656),(1267,8486403092793753395252),(1269,1085497268139516080),(1271,1085497268071956649),(1273,540425225560827177691266369660657860788228),(1275,6789217068525546537093),(1277,8855464075059792781364),(1278,1026930674324349033),(1280,1026930674324283446),(1282,1013430327111630998),(1284,9298240002412830990441),(1328,12618009843414641926169),(1329,846776247694598292),(1330,118211594543302),(1331,2810185),(1332,12138380987250208456726),(1333,2089320948503085798949074168365064),(1334,3383607),(1335,2547993),(1336,2393542227604802192115448508760084),(1337,15973728467),(1338,1080990362527146085),(1339,14094540948),(1340,84931392682915844300881942),(1341,19608019702233996458672799008914849800),(1342,19608019699756604890786126845876289553),(1343,12617996333166656643094),(1344,16846127252),(1345,139104060407956),(1346,11437512781245968719894),(1347,11437373169657520234527),(1348,16980476124),(1349,13208337187766631063593),(1350,1013428127551529110),(1351,115462211281029),(1352,762606125262424593148619759641),(1353,8744567407048492089396),(1354,108203214782563847118823494),(1355,16980345020),(1356,120960373399705),(1357,16712007849),(1358,139104396026076),(1359,68915449876284992429301785),(1360,101715094208552),(1361,1085491220154384585),(1362,16980345013),(1363,16711999689),(1364,1085494519158849702),(1365,103669742931986839857840166),(1366,2548021),(1367,4464359792956825436180),(1368,136902688047273),(1369,8596867351469420511256),(1370,8707894651363880632489),(1371,11363739315200122454036),(1372,101712878960664),(1373,120960373596361),(1374,16980476092),(1375,999917328266346631),(1376,99517145063524),(1377,15704924329),(1378,120960038019220),(1379,1085470876638716064),(1380,125731532119097580047204360),(1381,1085491220020011168),(1382,1116976830227611700),(1383,1139543212245614780),(1384,2150158270771006118241827568320546),(1385,103366442524819),(1386,109413554888838),(1387,968384434159108228),(1388,3088693),(1389,14765711508),(1390,128655008538789),(1391,139102315061396),(1392,1044947826982305928),(1393,3416373),(1394,1116972980930379896),(1395,84931429423264009921380372),(1396,120959433678995),(1397,16980025501),(1398,810736453881167924),(1399,963858841211764822),(1400,8892375579807966331016),(1401,139102986403949),(1402,16712081609),(1403,3383655),(1404,2941285),(1405,107900983300638041969311782),(1406,123709018079389),(1407,14765162643),(1408,8523301086745796616327),(1409,8892402627796627202245),(1410,1044934630963486856),(1411,703187724824897537175839735820),(1412,8892402627794479456421),(1413,103367622126017478889357334),(1414,8892235968219517862024),(1415,1017935026519163058),(1416,112713432014996),(1417,14899929238),(1418,2531625),(1419,1044961022799585444),(1420,89466598545432033873960998),(1421,16980492510),(1422,5608458756888971116553),(1423,107598678058756988245286953),(1424,28317910111549796070663083291354236713210958888964),(1425,623994323983129723818510745796),(1426,71637414930176079903924360),(1427,93091568025198314727579684),(1428,9335097462319832735940),(1429,11437512781245968719910),(1430,107900466575600955592851492),(1431,732891939054749636707565772838),(1432,732894659137843769623208861734),(1433,107598124629397786098835497),(1434,72846562326915467196104877),(1435,1085498367650955437),(1436,623994626362167588914137268428),(1437,8117414155484147056661),(1438,1085498367650693229),(1439,623994626362167588914137006252),(1440,127008023134415),(1441,8855464086055177527368),(1442,693273020434064477219409018897),(1443,84630747904707702707920916),(1444,99136086609449551411879961),(1445,623994626214584626924840673484),(1446,812120101089475198925517692953),(1447,66498484090639526938181777),(1448,93392766444406249623814152),(1449,2924841),(1450,828761849185280148),(1451,3481929),(1452,2695449),(1453,12081062043),(1454,16980517069),(1455,756683907134595081),(1456,1785067471473744751977227037753366),(1457,2039977),(1458,16712007861),(1459,84931318724783519685705748),(1460,93696104703966975753502742),(1461,6653175107089099628750256309059592),(1462,15772090488),(1463,1044961022799282309),(1464,103367511405016790554009622),(1465,693273020434118520414937350149),(1466,732891031327367257607480066056),(1467,62870636653085369849487502),(1468,99437395542479395497361416),(1469,125908846542981),(1470,732891031327367257607480066073),(1471,16980459709),(1472,2941225),(1473,7416419872882147139732),(1474,136904768397465),(1475,15705022645),(1476,93998262389909286474366996),(1477,14765162565),(1478,123708817047700),(1479,14430011540),(1480,107598678076773038303895588),(1481,138553766912117),(1482,89765988985562362099695624),(1483,732894658104826098746225115161),(1484,812120101089506725772176728081),(1485,2039865),(1486,8376927353406708660923870835425302),(1487,15704924305),(1488,1053945679247048849),(1489,812122821762932697843678453768),(1490,8892402629996791275696),(1491,17613853160286055090968586459025743899),(1492,136905372786872),(1493,1121523316177813670),(1494,66497856833787026402869393),(1495,1013428127752904902),(1496,123709756727494),(1497,118210788769939),(1498,14430027926),(1499,828761848849629332),(1500,59489889687644719326815724927050891286),(1501,123709756686484),(1502,900799093062967305),(1503,12685058172),(1504,15705022621),(1505,136904567234744),(1506,1013413282600845469),(1507,8053530678),(1508,98964100030516),(1509,17281748995341499459303909360840900616),(1510,963817602948472855),(1511,828750302635262087),(1512,136904701452472),(1513,828754151395762311),(1514,6789217058628868055173),(1515,131948912238615),(1516,940872213290279999756806357052),(1517,828761849185206425),(1518,1013430876196380832),(1519,1139534414541824160),(1520,1121525515468800072),(1521,93997819650028871591690248),(1522,1085491220154278048),(1523,1085491219684516000),(1524,15101198493),(1525,3189150858733424164172139841602906166776741905),(1526,389300641935207676465297750378285868654596),(1527,1071983720075149383),(1528,1022605572186666795119619366962),(1529,828750302635278469),(1530,115458654150789),(1531,13154549853),(1532,120956212289669),(1533,108203214782563847118823462),(1534,13909268418326325411862),(1535,139104060448956),(1536,107601666485341776270606372),(1537,107599010140684363347304516),(1538,1035937873579024425),(1539,1013411081497002132),(1540,11275657367),(1541,1139548160853319868),(1542,1126029664986824828),(1543,15772123260),(1544,8855401035659521876039),(1545,123709488251030),(1546,846777897163456533),(1547,1044962122310688903),(1548,115461875736729),(1549,8560320698771720708229),(1550,8597214178124187869337),(1551,14362534021),(1552,66497856797758229383905413),(1553,812122821762932697843544236040),(1554,886400735277397600364078424137),(1555,1022418282630906004),(1556,118210654806169),(1557,1085491220154384591),(1558,8892402626148500578480),(1559,25942836127355921462632720756362311845709443399697),(1560,881451091183166767883663024196),(1561,13208332683068834390054),(1562,8855121781692070961176),(1563,108505372423467962206814244),(1564,9298239956233342033961),(1565,8892371098750475092104),(1566,9150485846462082768921),(1567,8855337954475728314409),(1568,1116976278525124649),(1569,1071984270167023814),(1570,9150620954450769551431),(1571,136351521906729),(1572,136343267483689),(1573,1116991673835397161),(1574,1116976274297233449),(1575,1013430876397756615),(1576,936859236566106183),(1578,564556275180358766082617671812),(1579,1080973869852729385),(1580,138546787311639),(1581,1085468677414166688),(1582,963869838073323654),(1583,107599010100150317097787465),(1584,125356406153333),(1585,76473782543656368075407570),(1586,8412616116501197168692),(1587,9298185943824139755625),(1588,287228385464646362625552408596),(1589,139104999669917),(1590,120960373129285),(1591,119988322814686348131360772),(1592,1117002665260949529),(1593,1080994217999442085),(1594,120960373399709),(1595,693273020434023943173495128069),(1596,886400735498763035597401940009),(1597,1067478469435760772),(1598,16778125407),(1599,10920940896786848227363),(1600,767558489734897463723628347399),(1601,136351321096208),(1602,88514310144016),(1603,11437512781245968465939),(1604,11437512781245968490515),(1605,3088681),(1606,1117018059497611305),(1607,15975411823378518417446),(1608,13245293700469504778278),(1609,9150589481488167305336),(1610,11437512796089442820118),(1611,1765472634030112814),(1612,12101964889459450839107),(1613,120410953367750),(1614,8191322758105848234118),(1616,7674777890300112208007),(1617,10773389459995748507652),(1618,118211594543305),(1619,1139547058992545912),(1620,139102650998985),(1621,9335169512215611351160),(1622,120960373399685),(1623,1002751380351690879196421210116),(1624,53199119357155448965939336),(1625,1076488417469587590),(1626,13135108664975164244003),(1627,693273021061321334668216442902),(1628,93696104703966975552118809),(1630,128457666519951993725583427),(1631,85768416796697),(1632,70730462428158160820273303),(1633,1013431975841890449),(1634,14765670421),(1635,3088737),(1636,14094467093),(1637,1135043453593198689),(1639,139104396067004),(1640,828750302635163781),(1641,1013431975842226336),(1642,1035950524204638342),(1643,1053943480022466708),(1644,8892393620598513279152),(1645,277330607474187983474303189008),(1646,693273021061321329719944331281),(1647,1139548160853319900),(1648,1040453574143393993),(1649,13429788193594314162225),(1650,188188649182078803550041849860),(1651,22972247214591635890520070),(1652,626473226597632970022517833925),(1653,107764287692953),(1654,132507057864933),(1655,8855464068462723014696),(1656,1008898683897258024),(1657,1035941177416278153),(1658,1134975279509479447),(1659,5679698648282214837606074665869320),(1660,10920940896786378416136),(1661,8892375604549595537584),(1662,299614134341578315137754267684),(1663,828761848245551228),(1664,139104396066997),(1665,7785431306752970793092),(1666,8486470663288422318214),(1667,1085496165406253216),(1668,8486403086198965608488),(1669,8892375604550803300525),(1670,1121526065091354820),(1671,103366958029716727928528918),(1672,2072733),(1673,136905171460325),(1674,255925562459833196645845100537817212301548029609189380),(1675,19608344260406572436277187413438677014),(1676,14765711556),(1677,120960373153939),(1678,125908847050953),(1679,812122821762932697843544301585),(1680,812122821762932697843678519313),(1681,107598678099293235598630948),(1682,1013431976714690761),(1683,1013430876867518665),(1684,1085491220154228896),(1685,1396180759429439523),(1686,846786653429897554816791928857),(1688,3088695),(1689,1126026915805282482),(1690,14765670533),(1692,123709958095001),(1695,7268863942938726662278),(1696,693273020434118520415205924886),(1698,46528030630555886493452830239680045078),(1699,2924853),(1701,124523824063861177390399544),(1702,125908175888532),(1704,120959769223301),(1705,1062977070778040521),(1706,118211594543254),(1707,8892344075504718184593),(1708,93696104699462276413071382),(1709,8781695141208057831625),(1710,1044962122311262409),(1711,12618009843414440796185),(1712,137455128600798),(1714,14966546578),(1715,14899929223),(1716,6936804533562298761350),(1718,138553498476611),(1719,11437512780696078508057),(1720,2039961),(1721,99438613306857622015246392),(1723,1067452079008948356),(1724,139104060407965),(1725,7416419872881677353108),(1726,139104999932061),(1727,2393557082885273603167948818825238),(1729,139102650605716),(1730,125732122414916735919751176),(1731,70730720705090442044432519),(1732,9335137996365948010660),(1733,968389381894496391),(1734,123709958095005),(1735,71637304344289428509073540),(1736,16711753897),(1737,16711491737),(1738,8560081976655523029127),(1739,139102650605721),(1740,120960708944025),(1741,8892375592454497796232),(1742,8892375571561427705991),(1743,930967483902603376592316465193),(1744,127008023060630),(1745,8560329692229227577479),(1746,125908846977172),(1747,139102986592444),(1748,138003609215111),(1749,93091568025198314727579668),(1750,15101255830),(1751,1085491219684466848),(1753,1031445274437263513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eac30b87071295 0x9b4083824113ea 0x211c41e87f115ee 0x241416b807907fe) (w 0x120c23f89ff13ca 0xa9c0db84b5097a 0x5e424a8395072e 0x6dc21c8856836f)) (q (w 0x273439a86190aee 0x153450381a5017e 0xa9a05fc0031406 0x69405f84810b3e) (w 0x6de3328734817f 0x1b022a6c0031406 0x32f438246f18872 0x1c7c378873f0e92))) (q (q (w 0x197c4fa89f10e52 0xbb439a86190ca6 0xe6c1cc8349136a 0x280c2cf854d13fe) (w 0x2fc4cd89cd0006 0x15360018a030e72 0x20f2378c6530e75 0x1c7c03b83ff17e2)) (q (w 0xd4c4da892705da 0x18641ca83970692 0x27d4394865f13e2 0x241439a87390ca6) (w 0x12d424084bd13ca 0x280c4e6854d054e 0x266c0d284950006 0x2d8c50140bf817e)))) (q (q (q (w 0x115c30642a78006 0xd240df8a068693 0x2bdc08389f51a1a 0xffc41f883d112a) (w 0xa9c4cd863f00f2 0x280c4e68395072e 0x116422a84950006 0x13144ff84c113ca)) (q (w 0x69405f84c7120a 0x41c59985ec8007 0xd4c1a5899b136a 0x326429689270e72) (w 0xe6c1ca83f30952 0x186400189ed139a 0x2fe452889916ae 0x19444cd8a8b13e9))) (q (q (w 0x229405f89e50cd2 0x2c7a05fc619139a 0x357c54f41a58e3e 0x2734195834b124e) (w 0x6fe39c800313da 0x228444a81a5136a 0x266c4fa89f11516 0x273433486510cba)) (q (w 0x69605f88690c32 0x6fe05f8869037d 0x21145a481c9124d 0x19144fa8107114e) (w 0x27944e68397037e 0x6fe00189ed034a 0x9964228b4904c9 0x27941cb8107114e))))) (q (q (q (q (w 0x273400189ed034a 0x2ccc132889a820f 0x41c4fa864513e2 0xe541cb81bf136a) (w 0x27b40d289e50736 0x35144da41078006 0x7a40a28d6f0e72 0x364c493852d12ce)) (q (w 0x279405f87c71032 0x1ca400189ed034a 0x41c4cd865313ea 0x150a05fc735139a) (w 0x361c309410789d2 0x174c32883df10f6 0x2fc57a89fe834b 0x2ccc0e489b4837f))) (q (q (w 0x273421188a1112a 0x266c1cd81bf13ca 0x27fc32b89f10cca 0x2b6a132c395017e) (w 0x99439a42a78252 0xd2e05c80ea84cb 0x1cd430c81650845 0x27341ca839700f6)) (q (w 0x249c29680bf13fe 0x27b40df89e504ca 0x6dc4cd41658006 0x2fe05f89ff02ca) (w 0x1b920b2c9f9199d 0xed420841bf896e 0x9961ec84b70cb2 0x104a211c25d0ce1)))) (q (q (q (w 0x57c28d80890902 0x15361f6851489d3 0x35b22f6c4e11949 0x183605f8a030006) (w 0x27b43bc89ff02ca 0x2dfc05f8a030006 0x145a001c60d13f2 0x1c342f940bf89ce)) (q (w 0x17dc6bb85f282cb 0x66a338c70d0c1b 0x2240c547058242 0x241646b873290af) (w 0x13c2493c2c70d6d 0x15dc54449678aee 0xcec44a8904939b 0x279615a8238920b))) (q (q (w 0x27c621784bb1695 0xc924facb7f1815 0xfa44594a8b94fe 0xfc2459c51b0a2e) (w 0x104420d848900a2 0x2cce01c8238963f 0x180430282c704a1 0x1bbc374832284a3)) (q (w 0x4400988ac9697 0x425f8c937001a 0x2922629c4b50982 0x1cca64cc6290c76) (w 0xc8a64fc33d0e32 0x5343958cbb94fe 0x1d7a65ec86514da 0x25622a9c7630aa6)))))) (q (q (q (q (q (w 0x2152666c1150b0a 0xbe242aca51001a 0x3502185c0fb0616 0x139c64d4d0d83c2) (w 0x1a9635285f89937 0xf5255dc5751575 0x33c39943d588d6 0x3dc42c4d2f82e2)) (q (w 0x49442c4d378626 0x1ec1e486f49a77 0x1c9c1e486049a7b 0x177a6a1c20f0416) (w 0x22442c4d458d0e 0x307660e8bda9a93 0x824105833f084d 0x27de09b89f69a9f))) (q (q (w 0x34da6afc7751311 0x1de44c848839106 0x358e3428cb49a6f 0x1b82067c0cf02ed) (w 0xe945c74d6b8996 0x35d61da898a9adb 0x26240cc86b91859 0x36062f0898a9aef)) (q (w 0xf0c1ef82a31319 0x10641d28c370416 0x1c5c10782090836 0x361e0068858986f) (w 0x364e2d289070026 0x180a6d8c73d1325 0x1d7a6dac819114a 0x1c4418a4db78aee)))) (q (q (q (w 0x36ee69883249b73 0x36f6106820b0e66 0x34008801310b1 0x1d342bb80b09b7f) (w 0x370639a89928163 0x1cf26e1c14d0649 0x13846a64dc58cbe 0x37264c78d009b8f)) (q (w 0x372e0af815d10b1 0x20d44c98dc91a6d 0x36f2058c0b11312 0x446c34d37829a) (w 0x372647487ec9b0f 0x23f26e6c7771311 0x18403c818303fe 0x1fc41928cf90276))) (q (q (w 0x1c94106820b103a 0x264c4c083350686 0x60e470812f106a 0x26244c882031a0d) (w 0x26544c787750ee6 0xd0c41a89930162 0x373e246801091fb 0x174c1178ced0be9)) (q (w 0x19044c8898b12fa 0x263c30c863b0c6a 0x33b26e8c8351326 0x174c11785f5131e) (w 0x5144af4dd38c92 0x14c46e88dd59b7a 0x2c44ca87150e4a 0x264c47e891f066e))))) (q (q (q (q (w 0x36826ebc981106a 0x1ae4307870f1106 0x263c1738b01170e 0x261432a834107be) (w 0x1dcc4ca470f9bae 0x220e41a89930162 0x1c3e3878dd99322 0x36826edc7731321)) (q (w 0x3776309887b00b2 0x3764326870f07be 0x1f626efcdd7130a 0x104461d83a500c2) (w 0x7c31b89890996 0x19346ef85d31316 0xf7c387897d1bb2 0x247c19b8dd7130a))) (q (q (w 0x1c544c084fb11fa 0x2c44ca88351326 0x1c942948d36803f 0x20d44c987151302) (w 0x2e0a387c0b1132a 0x2ce261dc203025e 0x262435c82950996 0x2c44ca898f0eea)) (q (w 0x193c17388351326 0x55c4af42959ba6 0x14946e88dbd12bf 0x26043928295130a) (w 0x265441a89930e2a 0xa5600f89870162 0x1c3c3998183123d 0x260439285251ba2)))) (q (q (q (w 0x265441a89930e2a 0x60e00f89870162 0x20744afc95f0649 0x1c94106820b11c2) (w 0x261c4c088351326 0x35dc4c54d37803e 0x26044c783fd0eea 0x265441a89930e2a)) (q (w 0x25f40c189850162 0x109269bcd37052a 0x4ac42c842589ca 0x247c46683430406) (w 0x34dc29085291312 0xa544be8183130a 0x7c4c388351326 0x316c59f401f9bb2))) (q (q (w 0x1dd44c486b90406 0xcac0588995131e 0x193c1738337123e 0x7c19a897d1ba6) (w 0x376441a89931302 0x60e35c8b3e803f 0x26dc6138c1b10b1 0x196c142828d009e)) (q (w 0x263c56188831322 0x34ea14ac22f0682 0xa1402782950056 0x220c4c8865b051a) (w 0x263c1a0822f1586 0x80c6e58186852b 0xefc4c2852b1312 0x264c2708c291a9a))))))) (q (q (q (q (q (q (w 0x3522466c12f106a 0x4bc101818d0256 0x14844c28989084a 0x264c46689870a4a) (w 0x622466c295106a 0x18ac3f88cf900c2 0x260419a801f131a 0x238409788351326)) (q (w 0x23346de87330276 0x2c44ca87150e4a 0x25f43158981066a 0x264c00f898d052a) (w 0x30b44c848cd906a 0x1ac429787731312 0x180c39989850596 0x229446a8d4f18fe))) (q (q (w 0x34ac40c8a6d0efe 0x83c10588cd123e 0x2c44ca87150e4a 0x25f43158981066a) (w 0x264c00f898d052a 0x330428a48cd906a 0xed46528c130b46 0x1ccc297898909c2)) (q (w 0x265438a8725131e 0x247c38789870162 0x260419a88cd0686 0x263414a897d0c56) (w 0x306e41a8993003e 0x2384616c81d1a55 0x1c944c28c1b19f3 0xa544be8981066a)))) (q (q (q (w 0x1cca60dc8351326 0x306c2988d4f1916 0x18ac4668343123e 0x1c9414a897d066a) (w 0x20d44c987151302 0x7c4c680b1132a 0x1c942988dd4852b 0x187405889950e2a)) (q (w 0xcdc00f898d1316 0xa544c088351326 0xcdc3928cf8919b 0x306e4c088351326) (w 0x329461b84091981 0x138458984070a2a 0x14bc4c484cb0b46 0x23344c28c1b0e66))) (q (q (w 0x1c3c44189871322 0x2604392898f066e 0x187405889950e2a 0x7c4c682951316) (w 0x247a00fc8351326 0x250200fc01f11fa 0x42c094830706ce 0x25fc38e8209041a)) (q (w 0xcb44c040b1803e 0x25fc1958b8312fa 0x1a3c1d64295803e 0x82400085e10bbe) (w 0x7c4bf871d041e 0x18dc4058992860f 0xd345c144078c32 0x20bc183840712fa))))) (q (q (q (q (w 0xa54182811b0f72 0x8341b3894103ea 0x1c7410480050002 0x5a444a801f12fe) (w 0x64c28ae30162 0x186419587311b61 0x106c2e08988800b 0x264c1d286670eea)) (q (w 0x1a1c55885e11322 0x13cc2ac875d000a 0x2254107809d1706 0x2c46a6898b11ce) (w 0x25fc38e83010656 0x8345718209003e 0x13d42038c00800b 0x262c000800512fa))) (q (q (w 0x83c10489851a9a 0x225400f897f0e3a 0x2602000cae30162 0x2e6c4c980058662) (w 0xfaa14ac01f12fe 0x2b1c4be43078912 0x36f431d86411322 0x101c09d8186880f)) (q (w 0x1c7439c89930a4a 0x101e0fa801f12fe 0x14943208cf90e65 0xd441a6899312fa) (w 0x7c4bf871d080e 0xd6c1b389411302 0x2c400082950602 0x212426b8ae30412)))) (q (q (q (w 0x83c00f897f0e3a 0x1a1c4c84001841a 0x197c332898b196a 0x7c4bf871d0c32) (w 0x262a387c737080f 0x4442c47b99a9a 0x160c2b98dbe905f 0xed427b4883931e)) (q (w 0x23f663685e0919b 0x190431b87b91309 0xcbc2948dbc8f73 0x2ac60a6801f12fe) (w 0x3534563c3a51b01 0x2e0e107820909ea 0x109e104820b084d 0x109c4be834f0e1d))) (q (q (w 0x2ac44c98b83130a 0xc9440c877f0e3a 0x7c4bf832f029a 0x2a6a387c20d0416) (w 0x33b44f74ab18c32 0x26344c8898b05ce 0x264c314863b0c6a 0x3702558c98f1562)) (q (w 0x1864558897d0c82 0x18643dc8dc09563 0x2e0e0fe85ca8f73 0x26445f4c4cb17d1) (w 0x264c3ba87731312 0x26143dc897d1536 0x250438786191562 0xcbc182810b022a)))))) (q (q (q (q (q (w 0x135c000891f1302 0x83c104820d1092 0x2b8c00f897f0e3a 0x220c5c54001912a) (w 0x1b9434284b70bc6 0x18744c686b913de 0x83c1048d4d1316 0x25fc38e82e70c32)) (q (w 0x160c59145e3803e 0x262c1da88cd0ba6 0x2644311862f131a 0x25042f18619131e) (w 0x834398830106ce 0x25fc38e874d0412 0x1af40df45e3803e 0x1a5c118882e837f))) (q (q (w 0x263430e898b162e 0x263c37286e70d72 0x6fc27284e30e1a 0x130c6c3470f8c32) (w 0x263c17381bf0e1e 0x1c3e27284e30c32 0x216412b83e30c25 0x26344c58b170462)) (q (w 0x1c3c4c886230c5e 0x1c3e30c870d09ca 0x2c4182833d123d 0x83438785e30216) (w 0x7c4bf871d0412 0x2c454d89928163 0x33b42f940b18c32 0x262c4c883b50ba6)))) (q (q (q (w 0x18ac31b863d131a 0x2c44be87351326 0x2612058c619131e 0x109a058c0b11562) (w 0x197440c89850efe 0x1d540a68cb5064a 0xd44180891f1302 0x101c4be87390656)) (q (w 0x1c74104820d0416 0x1cd4058801f12fe 0xc02058cae3112a 0x1c74104820d0ea6) (w 0x2b8c000801f12fe 0x264c00f897f000a 0x2602000c0010162 0x2054106820b12be))) (q (q (w 0xfaa058c32b0002 0x183c30884bb04ae 0x174c35c81990dca 0x18d44c6897d1316) (w 0x263c4c286290c82 0x1dd44c4861909f6 0x2c7c30e8d74880f 0x178e30c86b9131a)) (q (w 0x263c2f181990dc9 0x2624265861909f6 0x25fa203c4070eea 0x364a2f1c01f000a) (w 0x172c2e485750ad6 0x247c4c282030996 0x1ccc4c485290a4a 0x263c20385e30eea))))) (q (q (q (q (w 0x235c00f897f0e3a 0x11642f940018002 0x60008dda880f 0x44c980b10e71) (w 0x82c1978dc28003 0x2c600f897f041a 0x1cca2f1c6b90c15 0x1e64180470f8662)) (q (w 0xd6c579473191c2 0x119415e86aa8ea7 0x1ee62c289408eab 0x1d9a417c7991151) (w 0x1a1408a835b0f72 0x22542ef83050602 0x247c058881515c6 0x824106871f1ae2))) (q (q (w 0x2e6c00f897f041e 0x186400089951302 0x30b445440b18e6a 0x19744c689851a86) (w 0x2e6c058898b0c8a 0x2c639a86191302 0x1de44c8874713e9 0x82c4af47b9931e)) (q (w 0x369c46d4883841a 0x333c4c848cd8aee 0xd6c46689890ef2 0x2b8c55b83010216) (w 0x263c1068883102a 0x1c6400089950412 0x7c4bf80b11326 0x220e24085ca8003)))) (q (q (q (w 0x117c00882031a72 0x1c243a4885912ce 0x2ffc3b1812d0242 0x15dc4c7835b119a) (w 0x140008980919b 0x7c4bf80b11326 0x439589808003 0x1632585e28003)) (q (w 0xfdc30287291301 0x1dfc44c826b0bc2 0x82c403880d15ee 0x25fc38f820f0412) (w 0xe9466440b1803e 0x1c7c05887d9060a 0x262c4c2898d00f6 0x195c331864b123e))) (q (q (w 0x1cd46b8832b0c32 0x6dc4be84e10e72 0x7c4bf8209041a 0x2652058c001130e) (w 0x25042c285791b9a 0x25fc085811509e6 0x13840588991003e 0x34aa2f1c001130e)) (q (w 0x261421387eb14da 0x1ba438f898b0cba 0x1cd430c85e3060a 0x25fc19c8209041a) (w 0x31e22f1c981003e 0x1c7c69187290d8e 0x19444c0898b131a 0x25fc10487350cba)))))))) (q (q (q (q (q (q (q (w 0x26140588991003e 0x25fc19c8c7f084e 0x1dfc4038af7003e 0x109e2f1880d1132) (w 0x262c4c281a51319 0x109c319863f0c4e 0x44c3898f04ba 0x25f2058c0b11322)) (q (w 0x247a058c0b116c6 0x36fa058c0b11ae2 0x25420b41a5931e 0x57408344278772) (w 0x2b842738dce820f 0x57c60b85430a36 0x183c213810710b2 0x261c4c785d307be))) (q (q (w 0x1c9419244278002 0x834105813b1302 0x264a2f1c0b11326 0x692363c0b10ef2) (w 0x17242b6857b0906 0x168c1018d390ee2 0x261c36389890e8e 0x233418046c78002)) (q (w 0x2c44c987190412 0x1ba6106801f12fe 0x26123ecc6c71321 0x18dc320898b084e) (w 0x9aa213c0b11326 0x20640c4877f00c2 0x82c5578b2b0216 0x1c9400f897f0412)))) (q (q (q (w 0x612466c0b11326 0x9ac030895f8712 0x82410588190efe 0x2c44c987251a56) (w 0x42c55748cd919a 0x8241058427119a 0x260414a801f12fe 0x4a213c0b11326)) (q (w 0x21644598519090e 0x13842798a770ae2 0x42c0c480870126 0x109c4be834d155e) (w 0x25fc104898f0416 0x264c0008987003e 0xf02213c9810162 0x13d453b89890f72))) (q (q (w 0x274049820309c2 0x261c0858189030e 0xd3405889930002 0x25fc104820b155e) (w 0x26040588993003e 0x1ee46b186de90b3 0x180c4c482cb0d62 0x1dfc45286e918fe)) (q (w 0x205440c8ae3112a 0x21644be862b1656 0x26043928427131a 0x264c38c820f0416) (w 0xa5400f897f0162 0x263c66744278fb2 0x2b8c180835b0dd3 0xa5421385e3102a))))) (q (q (q (q (w 0x1c64104820d0fb2 0x7c4bf80b11326 0x109e3928980852b 0x834180835b18d5) (w 0x264c19e87190412 0x178e00f897f0162 0x109e05884271325 0x1d1c6958aad0bc5)) (q (w 0x247c19e89810e4a 0x25fc0588993052a 0x2abc4c045e3803e 0x178c4a081150416) (w 0x2c44c98295123e 0xa56104801f12fe 0x2c44c98427193d 0x2b1a213c01f12fe))) (q (q (w 0x13842bb84f10bb6 0x14bc2988989130a 0x2b8c44c88d7084e 0x83419e8305101a) (w 0x44c3820f0412 0x25fc05889930e32 0x1b1c48f420d803e 0x83614a8619041a)) (q (w 0x247c08a8d831281 0x261c106810b0fb2 0x264400f897f0002 0x83e26885c8841b) (w 0x2dfa14ac3770b0d 0x265410686e9131e 0x109e096828e841b 0x25243b886b907d9)))) (q (q (q (w 0x13140d2874b1936 0x69669485c917ce 0x1dd44c485a30406 0x261c10680b11326) (w 0x168c0d245878002 0x8346af8001130e 0x357a000c0b11326 0x2abc08a894103fa)) (q (w 0x264c104820b1302 0x400f897f0162 0x376c1068587123e 0x60588993041a) (w 0x110200fc79b100d 0x119408440b18736 0x69630e82a28213 0x472104c61d0ab9))) (q (q (w 0x1c5c1fe411d8c3a 0x8362708d548417 0x232a151c5710ba1 0x187467e43fd8e3e) (w 0x112619984488883 0x34b22aec747115d 0x10ec4f845878e56 0x178e3938b9c8ba3)) (q (w 0xf5a363c71f1189 0x1ca418d43d78c42 0x1ba63958a8a8637 0x16c229cc6210a71) (w 0x10d421045b189ca 0x18ac31b8a3a8843 0x26bc0458ae48f73 0x216607b8bb28fb3)))))) (q (q (q (q (q (w 0x173c10c871f0bc1 0x40898cae915f 0x1ea600987a8918b 0x24aa465cc051a11) (w 0x22ba466cbbd163a 0x2416390861d120a 0x1c6464f833d1339 0x9243948c8e923f)) (q (w 0xb143c282689283 0xb1612487290c42 0x9402180ef0f15 0x29b418285e1064a) (w 0x1fb43f58ae3112a 0x173c00182ed0e3e 0x92431082190e52 0x112c1d640438002))) (q (q (w 0x17842ef801d07ee 0x10c1358941113a 0x181438f87f71062 0x173c39482490c42) (w 0x19e410c82ed058a 0x212a021c0010a72 0xeb2077c74509ba 0x112c26ec84d105a)) (q (w 0x1d140778ce48e8b 0xfdc22582a50086 0x250444e85e10bbe 0x19e43c480030e3e) (w 0x9ac02082690a72 0x1ca412486210c0a 0xc12077c0010b9e 0x117c3b342a58442)))) (q (q (q (w 0x29b443286e88e8b 0x136c0a0850a8dd3 0x1e1639383c90a4e 0x1c7c1828d470bc1) (w 0x238c04383a09063 0x292a425c711005a 0x1802471c7230e4e 0x25262e789418792)) (q (w 0xcdc4bec14d02e5 0x26060a0850892ff 0x1ccc4c2cd310645 0xf242854987828a) (w 0x1a242ee49898e4e 0x262e37f86ed074e 0x1cac61987bf0649 0x263e56a84f2931b))) (q (q (w 0xc924c8c4e70a39 0x61a4c9c15305ea 0x235208fc15d023e 0x14a40a6820b0dd2) (w 0x31545ed4995866a 0x80c0c6499d825e 0xa3c21f8b8693e3 0x8b418c836f06e2)) (q (w 0xd0c4fb8711025e 0xe742c484f693eb 0x29724fbc431087a 0x332c52d4a8b8ef2) (w 0x177c37f85089537 0x28fc31a8a16955f 0x1dd454549fd93fa 0x4bc42589f69517))))) (q (q (q (q (w 0x1c8c39289d29097 0x27843958a289563 0x1dcc51a4ac79562 0x2bce3bb8a5a95c3) (w 0x2c7613f83850319 0xd0c1458d951095 0x8bc1b7837113ea 0x2e2e13c818c9097)) (q (w 0x2742d84b9b871e 0x2e6c117828b1096 0xa6a425c12f0686 0x1c445cdc28f087e) (w 0xc541b6837106de 0x2e761a1812f0632 0x2e6a4fbc3a113ed 0x27d41b889f709ca))) (q (q (w 0x62402c8127044e 0xd0c0978b9d04ea 0x34fc6148c5c824f 0x62402c81270626) (w 0x2e741a1812f04ea 0x7d41138b9a824f 0x1c4427a839d179e 0x27d41a1831305ee)) (q (w 0x1aac3b0812f173a 0xe741e08087161a 0x1c4417b8a7709ea 0xd0c09783130e16) (w 0x2e74113822f13ea 0x2c7442549f5824e 0x4bc5ce812713ea 0x7c449f41278686)))) (q (q (q (w 0x7ac47c41f191f6 0x285a0f5c1f103ca 0x22fa0f8c4af0956 0x244c008800d0026) (w 0x220e44185c49097 0x27d6262857d0b8d 0x16c24fbc8950d8d 0x146a58ec125136e)) (q (w 0x2ec25cdc04d00a2 0x165c2844b9d87be 0x12f40064bb3828e 0x45f64bbd898e) (w 0x2e9e0008ba697b7 0x9125f6c001185d 0x43be42458002 0x1e00080068efb))) (q (q (w 0x1e323c0c0010f01 0x43c1478d8002 0x1e2e000878a8f07 0x2faa3fbc0010fed) (w 0x43fc4beb8002 0x1fd600087f48ff3 0x27ca14bc001052d 0x456849f38002)) (q (w 0x30060008cda95a3 0x1d9260dc00119cd 0x463747658002 0x2c860008b20985b) (w 0x16aa000c0011a29 0x1fa41294c2f8a8e 0x1e2c3fb42538f16 0x287c10c89a0986f))))))) (q (q (q (q (q (q (w 0x31ae120828298ab 0x31b650d84ab1231 0x22bc2ef844b0d25 0x1a4e10c871f0b9e) (w 0x1b8615b82ad0dc1 0x1fe03f877d0f3d 0x896112878b0fc5 0x4c0068011116d)) (q (w 0x1e34216479f9466 0x2f165e08bc498df 0x340263cc33b1b3d 0x15c45f84c7f926e) (w 0xc9438086029917 0x238446a881d15ee 0x15dc3bc892e991f 0x31fe63f8939154a))) (q (q (w 0x31fe63f88351275 0x2472657cd310e65 0x1d1265ac925150e 0x864182445d88ba) (w 0x2ae449282ed0e8b 0x1c943874ccf8656 0x24e4451892a8e1f 0x79c0f6893e9147)) (q (w 0x312e62585f099b7 0x339615e82bb03a1 0xc0418180230449 0x2e7c05a80e2844b) (w 0x8d42fd4b9f811a 0x95c1f48612846b 0x339e415800c8c27 0x33b61db812d09f1)))) (q (q (q (w 0x2a7a5f7c24117dd 0x5341914cf98666 0xbb4395832f19fb 0x34561c387389a13) (w 0x34ae52882e71355 0x1b72696c62f0c6e 0x34de33e867f0996 0x294269dc2410c2d)) (q (w 0x191c6a94d4385ce 0x1e7a6a4c6810cfa 0x10fc21d84350eea 0x296468a8d4f94aa) (w 0x34da6afc3830fca 0x1c3c2928a150c9a 0x28945438a6d11aa 0x2774415833b0b46))) (q (q (w 0x294417389ab12ea 0x295438c8d5f0ee6 0xe0c3f28a591a2a 0x2ccc31d8d429abf) (w 0x35242fa85f3142a 0x357c30c8d2d147a 0x2954340867d0532 0x2962599c2fb1a2a)) (q (w 0x29443f28d2d8ee6 0xe0c3f24d4385ce 0x358e32186109abf 0xc441758cfd13b9) (w 0x35d63b98a5099fb 0x24dc0978b8b0631 0x2e2e19a83371356 0x35a60978bcf1ad1))))) (q (q (q (q (w 0x1a0433f827b04e1 0x184402e860e84e3 0xdac13885ef1aef 0xc4c38882f709ea) (w 0x1a0433f82990632 0x1a0433f8d768bdf 0x235429487329b03 0xc8428c8a6d144a)) (q (w 0x1c94120805d1812 0x14c46578cfc9b07 0xf8c1f48a15144a 0x185c13b8d8299fb) (w 0xc346c0861919fa 0x1a0433f82eb0e22 0x190c6ba42778e4a 0xa641388d810476))) (q (q (w 0x1c545c582770622 0x345452a87e514b2 0x10fc1c58d6917e2 0x4dc41284350876) (w 0xe1c1c185ef024a 0x9c64ee8b33138a 0xe0c1c583871ad1 0xd9c094895684ef)) (q (w 0x2b8c18187e514b2 0xbb41248321102a 0x2f3c08587190e42 0x26aa186c9dd0676) (w 0xe2c1c3830d1a86 0x27141388a470706 0xe0c6a1430d84ee 0x62c07b818c8bdf)))) (q (q (q (w 0x20643bf826d00c2 0x18ac4ee82491656 0x20942f789ab0676 0xe1c1658721061a) (w 0x27141388a470716 0x204c136430d84ee 0xcb41248b2b0bdf 0xb2c03082811356)) (q (w 0xc8a140c7290c32 0xbb419682490bde 0xc345b645ef8e52 0x24c668430d870e) (w 0x2cce18683870716 0x17ea140c28119a1 0x8640c68a3d006e 0x17bc13480610422))) (q (q (w 0xa0439e8a550c56 0x92419188190efe 0x1ca459989ab065a 0x2fcc09d89dd05da) (w 0xe1c33e82cb061a 0x27141388a470716 0x924595426984ee 0x188c3158d2a84ef)) (q (w 0xc3612487a48503 0xbac4d5827b0621 0x35bc65c830d138a 0x291c3908383070e) (w 0x25d44ee833704e2 0x10ec21f826917e2 0x36bc528427b886a 0x1dcc519841d142a)))))) (q (q (q (q (q (w 0x1ccc29785290a62 0xcdc13d8a6d11aa 0x9a45f8838b13ba 0x1c8421a843b087e) (w 0x1c5430c8271148e 0xe0c33e8683181a 0x2b0434685de84f7 0x1ac1448b210422)) (q (w 0x29440f3817500c2 0x93c17282e71096 0x271438089ab0482 0x35bc65c830d063e) (w 0x235c40e87cb112a 0xcdc0a2873311c2 0x27e433a897513ba 0x10fc1348bf1070e))) (q (q (w 0x291c39084350876 0x296438a827b04e2 0x19f46a9427b9abe 0x168c41542898d02) (w 0x14a4519841d0707 0x291c140827b0a5e 0x10fc1348bf104e2 0x2952134c4350876)) (q (w 0x2772134c2691a2a 0xdc43b042718e52 0x1c5438c8a59138a 0x5d213dc67d0d06) (w 0x168c2e4428183ce 0xa2450a45ef8406 0x359c270854c8ceb 0x1a0c33e8db68d1b)))) (q (q (q (w 0x1e9609088248ec3 0x9244ca484b8112 0xcd4124826c932b 0x2c860878c1a9583) (w 0x1f92596cb2d0bbd 0x3432599ca59177e 0x4544ab4b6d8f92 0x1de43cf4957923e)) (q (w 0xa2633082889717 0x28f233ac6751479 0x30ec0934c0d8512 0x334610285ca9877) (w 0xbb41378b150601 0x1ba258ac71f0432 0x1d41364cfd829a 0x34ae6a48a149a2b))) (q (q (w 0x14226a1c3bf0bf1 0x5e42f84d4982a6 0x57409081889aa7 0xdc07c839e9abf) (w 0x3e664a8586806f 0x2194470881d029a 0x13844b34d8391aa 0x15dc2708d349b0f)) (q (w 0x1e9609687a49b27 0x19d630e86290ce9 0x365617782f10489 0x2ee61e881591771) (w 0x6126d3c07b04dd 0x362a679c51919e6 0x2e045fd4d8b80ba 0x1e2c3f44b81965e))))) (q (q (q (q (w 0x4a40c3425184a2 0x36be040818a8fd3 0x86403d824917c5 0x271449b89dd04ee) (w 0x18641a2835104e2 0x26ac5f087390656 0x28f43258a470cca 0x9c639a8a510cae)) (q (w 0x2fda5f0caad0601 0x149c3c94be3874a 0x1c7c1804793942a 0x15c1f64bf78432) (w 0x86438f8be080af 0x1a1c2938aae9b63 0x194451e8a150432 0xd3c4d586190c8a))) (q (q (w 0x25d40a2882b0b16 0x205444a872b0e3a 0x2894684881b0f1e 0x29643bb8a330706) (w 0x1cd413883810fca 0x1ce44ee8345138a 0x173c10c8d44955f 0x19743c94d458e3a)) (q (w 0x2abc5238d45147a 0x28946848815112a 0x29643bb8a330706 0xe044ba87e5028a) (w 0xcac30c882b0b16 0xd144e282710e6a 0x1ce44ee834f1356 0x9c639c8351126e)))) (q (q (q (w 0x91c0f080250ec9 0xc7c0ba8173080a 0x1f2c4228c891ade 0x51447088df103a) (w 0x27744ba820b0e4a 0x285419f853100f6 0x190c32689ab147a 0x9c452a89f913de)) (q (w 0x1b8c24a86df0c32 0x1d96134867d0cfe 0x29541ad837712ad 0xbb44ee479384e2) (w 0x271452c87e50f26 0x295450a85311666 0x9c46a7479384e2 0x1ccc19b89dc9057))) (q (q (w 0x1dc201884511be 0x134451289130792 0x125413d882b0706 0x199c3c98a150a62) (w 0x29543b28a470e42 0x1b8c36f861904e2 0x1e4e134867d0cfe 0xe0c20183c91449)) (q (w 0x10d448984d300ee 0x285429884950876 0x25d2415c27114aa 0x1ccc470881d061a) (w 0x1b7c30c827b0a5e 0x1c8433e867f04d2 0x26ac1388a55066e 0x1d9452389dd0f26))))))))) (q (q (q (q (q (q (q (q (w 0x20ac2928d728f27 0x132c2688a25142a 0xcdc3c98a330706 0x1d94523872113ba) (w 0x1b7c371827b0c32 0x2954134867d0cfe 0x15e427c427b84e2 0x24dc13d8a508ecb)) (q (w 0x178465185dc84f7 0x20ae17783008f27 0x12ca489c2450c09 0x1ec20244b38f3a) (w 0x1fd412387828f3b 0x28cc3b08d2c926f 0x255e1388a5504f6 0x27e60a0814b0f19))) (q (q (w 0x9c452a877912ad 0x34ac51e427b84f6 0x2abe097827a92af 0x35d25bdc13316f5) (w 0x19fc4ce8c1d0dbe 0x295413d82690cfa 0x30ec58e499d84e2 0x40c13d8343133a)) (q (w 0x61c0b38c5d183e 0x80c1a18aaf179e 0x13ec519827b1666 0xcc454389748207) (w 0x27744bac27114aa 0x29445d28a14933b 0x235438787730a4a 0x19f433f899d14da)))) (q (q (q (w 0x9c452a871904d2 0x27144ee876114b2 0x2892081ca330206 0x28cc08183838706) (w 0x29446b58a148207 0x19fc31e86410ec3 0x9c452a82690cfa 0x267608186191466)) (q (w 0x19fc31186290ec1 0x9c452a82690cfa 0x1d8608186191466 0x285431d86df14a1) (w 0x29443178c0c955f 0x10ec27d83eb1a6e 0x29544ce89ab1466 0x1a043078d8104e2))) (q (q (w 0x186433f8761148e 0x40e51983830206 0x27141c1c7751665 0x1d86081827114aa) (w 0x25d24cec1590f05 0x1c6438788e1103a 0x295408185210ec2 0x46a3b0c9dd04e2)) (q (w 0x2ee24bac77d0f6e 0x190c51e4a33849e 0x9c41c18a549667 0x86459943838206) (w 0x1e6413b8301148e 0x1c9419d8719103a 0x2cce176827114aa 0x2fcc0c5884b1429))))) (q (q (q (q (w 0x2384387852b030e 0x1f941c283811666 0x294452c89dd0dbe 0x19f433f87790eea) (w 0x1c64081827b04d2 0x9c452a8383138a 0x144467347e59356 0x57c0ae882505f2)) (q (w 0x10ec21a86830fca 0x289413d8681087e 0xa0a21fc3830ec2 0x2cac18082410422) (w 0x1c3c470881d0f32 0x2854269852b0132 0x1c9419882ed0cce 0x29444ee86e30dbe))) (q (q (w 0x1c6421f834d0ef2 0x10d433f8383138a 0x2954134867d0876 0x40c2d6827b04e2) (w 0x10d63d2827a8707 0x9c452a8775181d 0xe0e1c1835b0206 0x255a21dc1f50fd1)) (q (w 0x19d452386370c82 0xe0c30c827114aa 0x2c0b38188887f 0x2c04146823f086a) (w 0x9a414c809d0512 0x9c452a8675148e 0x49c1a683830c32 0x10fc4d581030b5a)))) (q (q (q (w 0x19f433f8aaf04f6 0x18641388a5504d2 0x9d46af41038706 0x17cc2fa836b04e6) (w 0x184450a8635147a 0x26ac0818613008a 0x186433a8a47087e 0x9c452a827b0706)) (q (w 0x11633f867d0d02 0x27e43c683d10a15 0x9bc16082548207 0x1d4137416784d6) (w 0x9a6265841084ab 0xbcc3fb42718c9a 0x9d6044887484e7 0x9ee4918c7f1279))) (q (q (w 0x9ba144c019089d 0x1fd214cc0190046 0x1ae462142c1859a 0x1ed405842cd8c86) (w 0x1fd21b5c3c50792 0xb02167c2d5059e 0x19642fd42c185a6 0xd7c41542d38d2a)) (q (w 0x1d0c1b0875c8707 0x10fe1a18318886b 0x25ea227c34319fd 0xc44f245118b26) (w 0xd8c17f40318bf2 0x54c07a46758426 0x19fe0a9850a8cfb 0x1a062e986b91ac5)))))) (q (q (q (q (q (w 0x3d2341c2490c0d 0x17ca07ac19102a2 0x54c64341518c86 0xd0c1018cd68ec3) (w 0x1a8c11c47a5808a 0x1ae435f88548d47 0x174c0a847e59636 0xa6e022829a82a3)) (q (w 0x2cfa3f4c04515b9 0x1141bc4825808a 0x20ae0228b2286f3 0x2f02425c045170d) (w 0x11459c4957808a 0x27160228b7e9357 0x2e82006c0450019 0x11400849dd808a))) (q (q (w 0x4e02280128023 0x662483c045120d 0x1143dd4199808a 0x1eb602287ac8f77) (w 0x34024f2c04519ad 0x11466049f9808a 0x28960228d06942b 0x154a148c0450521)) (q (w 0x1145614553808a 0x291e0228c52947b 0x1ea2528c0451779 0x1140c147a9808a) (w 0x29560228bc48307 0x2322022c045173d 0x191c4154a5985e6 0x1d0c52c4aaf8ba6)))) (q (q (q (w 0x22c6458891c8e87 0x29660fa820312a1 0x2232561c00d1179 0x21d256ec00d0026) (w 0x291c0068b238026 0x2242599c4c1096a 0x2ce600680130022 0x1f962b6857b0fca)) (q (w 0x104a59fc7070ee1 0x19542084b7f8136 0x28f44258390970f 0x4c0088ac2973f) (w 0x2e9651e83909743 0x196c11586990bf5 0x238440e8a869773 0x2f063f48318977b))) (q (q (w 0x4c4314bc586e2 0x27145d24863801a 0x30362e785de974b 0x2c8e00680111645) (w 0x1782607c3cb0a15 0x5646074c1d8b9e 0x314e3338cd8981f 0xa6a62ec6870bc9)) (q (w 0x51c6864c8785ba 0x51c0f08d2e9947 0x335e391833d1983 0xfc424384890ee1) (w 0x4c008801499cf 0x1d044104cff801a 0x132c33386e49043 0x12f42638b229a03))))) (q (q (q (q (w 0x444314d079232 0x2b760088adc90c7 0xa32695c3371a5d 0x34b61178661147a) (w 0x239269bc4bb0b8d 0x161a6a7c4bd098e 0x11ec5d34aab9556 0x358e0278ae488f7)) (q (w 0x21d26b5c3c30a1d 0x96a6b9c093010e 0x9343014d7580ba 0x11d40ba4d818d6a) (w 0x36de35f8b1a88eb 0x36f634b83b30bf5 0x36fe2cf85a511c9 0x24026e0c59312c5))) (q (q (w 0x11fc1f84dc380ee 0x31ba6e5c4170836 0x13142e54dcd8796 0x37460f389169b9f) (w 0x27626e9c4c30dcd 0x27626eac7270e56 0x255c1c84dd79752 0xf3c6374dd983ea)) (q (w 0x55c4f04c6f87a2 0x26c1464ddb92f2 0x37863e081709bbf 0x14226f1caf701dd) (w 0x2f44499486b90d6 0xf2c5b04bd19256 0x1e46114de5848e 0x274432e89d69bcf)))) (q (q (q (w 0x224c3f88de29bd3 0x173c10c85df113a 0x6f414d4de385da 0xc1e183887a837b) (w 0x17c25a2c1f31689 0x1f9c1674deb8672 0x26ca0b3c16704de 0x1d4c36347e7868a)) (q (w 0x197439a46c785fe 0x250639389408ea7 0x5ca6f6c69d0535 0x37b455e4def9012) (w 0x37ce35d86e49be3 0x17da6fac23d057d 0x1b7a351c5f30d46 0x37b60cc86b91bda))) (q (q (w 0x37de520863114b5 0xee61dc82370bed 0xecc3d484b70dcd 0x17d42f987490332) (w 0x268c31b8a2c8f53 0x37ee19d85f09bf3 0x1ea2184c30919dd 0x1ea634a8c0b0e0e)) (q (w 0x18be51a862f1459 0x302e4df8637132d 0x33be4d3863d1491 0x2fb60dc80ad17d9) (w 0x18526f6c64d1bd9 0x51c4bc4dfd87b6 0x1ea632c87a89bff 0x1bbc3758db50649))))))) (q (q (q (q (q (q (w 0x277c3d489d69b6b 0x444394e0193a2 0xc9a701c013001a 0x202417f4327829a) (w 0x28fc3118a3a9c0b 0x38261988daa9c0f 0x37ca594c3b31651 0x193450c4df3896e)) (q (w 0x1aec6ad4e0b8c96 0x30363108c0c9ab7 0x2bd44dc4e0d9132 0xbc417789129c1f) (w 0x29b454342ef8e02 0x384603381749227 0x384e3af84591295 0x1f0270ac3a50d45))) (q (q (w 0x84c1804e17997a 0x386635f8a728427 0x3792040c08115c9 0x169c4c84de582b2) (w 0x36f632c8dbc9323 0x262a457c621115d 0x1cac4c9498b8c62 0x30ee1a18c3a9327)) (q (w 0x1d82387c7190e1d 0xd045e247618e56 0x382638c8e08978b 0x24126adc64d1ab5) (w 0x13645d949058e2e 0xa9638f82a49767 0x25fa4a4c7271291 0x18ac560497f8a52)))) (q (q (q (w 0x31e638c8c789583 0x9da186c3330619 0x1ca434142778e52 0x19f617a867c9c37) (w 0x3d26a2c61b1a89 0xd0469640f589b6 0x317638d8c5c9a5b 0x303a5cfc341173d)) (q (w 0x1ca46c04c0f8e56 0x379e31f8de69b03 0x360a021c32d0085 0x1cac5194d838e56) (w 0xdae1cd836a9467 0x36d21cdc39718dd 0x1c9c68b4c6f8e52 0x333e38f8cce9a2f))) (q (q (w 0x2e02349c6210d25 0x45466b4b818c42 0x36d63108de299af 0x3ba435c72b10d5) (w 0x1c9c08140ef8432 0x2fae0f18bea8207 0x2522000c5270001 0xcb413b49498c3e)) (q (w 0x19f626d867c84ef 0xdaa022c1ff0089 0x14a466b436b8cf6 0x335e38f8db48cf7) (w 0x25f2077c32d01dd 0x18b4524497d80f6 0x38344064db58c7e 0x2bdc3bf80ee9bc7))))) (q (q (q (q (w 0xc942818e1a9c1b 0x387612488151142 0x387e18f87bf1c35 0x1f02710c7bf0c09) (w 0x85c1824e238f36 0x389e2d28cd29c4b 0x1cac555870116c1 0x2c6418b4aab829a)) (q (w 0x21ac37482eb0fd6 0x191435f860a9633 0x4c561460b8ba6 0x2b0e2d2859f120e) (w 0x269a714c8d1133d 0x38ae3dc89a50c3a 0x38b6311862b1359 0x234471486351349))) (q (q (w 0x321c59a829a91a3 0x26fc30e89c09c53 0x1eae3d58a2e9c5f 0x38c6498861d1265) (w 0x38ce31a861d1421 0x38cc50786291475 0x4c00683a29c6b 0x29d47034e378022)) (q (w 0x271c31189c09c0f 0x38ee2cf88549c73 0x38f650b86231421 0x38fe4cb8639137d) (w 0x86457188950d8d 0x29e653c81708d8f 0x27da0a0c4db0282 0x1cd452d49f795c6)))) (q (q (q (w 0x390e3a4894a9c83 0x39162b8858110c5 0x35e2363c6c71591 0x271454b4ac98b0a) (w 0x392601a84f89c8f 0x2a22725c3bf16de 0x2c5a494c7471252 0x14fa726c5d30c8e)) (q (w 0xd3c378453f8ae2 0x174c1188b6e8de3 0x394622f84f09c9f 0x394e1ae83630fed) (w 0x136472ac98b1099 0xf024f9c50913e6 0x162c6b54e5788aa 0x39660918ae49ad7))) (q (q (w 0x391a3a2c71f0e89 0x2470a4e5b8aee 0x12241f5863f0802 0x2eac72086110786) (w 0x28b42e986450ffe 0x29441e04e1587e6 0x14a461e4e4189aa 0x355e0fd8d56987b)) (q (w 0xeec00880130739 0xe8427b4e5d877e 0x4400687ad0026 0x100c1d38dcc9cbf) (w 0xf2c2864dcd880a 0x11142004e6180d2 0x38460a58e109cc7 0x283a730c14b1cc1)))))) (q (q (q (q (q (w 0x208e4118a170c66 0x39962bb8da51305 0x399e21784330b55 0x39a62b885811741) (w 0x25d2735c4d90a11 0x136c6a449758006 0x48409688b69a93 0x39be16b890c9cdb)) (q (w 0x3202738c78b1ca5 0xe744b34c8182b2 0x3400983a11ce7 0xa8c2628e758022) (w 0x15dc56585cb1106 0x44408c878a9cef 0x39e61e089668f17 0x2fda3c5c78b1ca5))) (q (q (w 0x2b8c3a24e5385da 0x2a1c6bf88150356 0x55c17682fb188e 0x36c66d88a869cf7) (w 0xa326f6cded1431 0x2ae44d7809d0caa 0x39ec6d84e7d9276 0x25e41768e7d188e)) (q (w 0xac415b8ac713c2 0x2af42c08a410d56 0x271472381bd12b6 0x13ec50c8ded1a22) (w 0x16e428f85210a46 0x24aa2dcc2fb0b5e 0x2a9c6f6c73906a2 0x16e628f85230b72)))) (q (q (q (w 0x5fc73ec4e309e5 0x8fc34d828d11ca 0x2a7467689291512 0x27433381bf0a7e) (w 0x8646f18bf682ff 0x2a2452086850e3e 0x8645964a9d953a 0x290438f86210b9e)) (q (w 0x1b7416586850d2a 0x2e92165c6bd037e 0x2ae44d782e702fe 0xb1435b417f9276) (w 0x201c5718af71c3a 0x1964520821917ee 0x99c23482cb0c32 0x1b0c54e85710a7e))) (q (q (w 0x311c4f0824905da 0x2be402142c585f6 0xd743d48a410d26 0x2784162835b06c6) (w 0x34444ad86c30e9a 0x23c4429885102fe 0xbec3a6877b11e6 0x147c50c85230d86)) (q (w 0x16e447185211496 0x177c1108bda82ff 0x205440d88950fba 0xadc14182410652) (w 0x1a14355829d0562 0xbb40ab89c5157a 0x173c30d871f037a 0x6f452089e1058b))))) (q (q (q (q (w 0x7fc48b8e470b02 0x26bc04e8ba512f2 0x294c49d80031572 0xb2e688895b14b6) (w 0x1dfc70e86cb165d 0xbb4313880d15c6 0x1a1466b46938492 0x1d141ad8119157a)) (q (w 0x1a4e176869317ee 0x290417d89e1188e 0x6f4688895b14b6 0x292c471817f0596) (w 0x147c29085231432 0x1ce20bfc5b90b5e 0x1a4c49245af9572 0x34441958ab31236))) (q (q (w 0x24e439387390e6a 0x16e428f8d711266 0x148c290817f0b5e 0x1a4e57b80428b73) (w 0x37b40bf8af50b71 0x5fe28f852302fe 0x2af418c82b70535 0x35322dcc3710686)) (q (w 0x1a541da865902ca 0x272456685b882cb 0x5fc29085231276 0x1d346b8827a8f53) (w 0x214e57a892a90a3 0x148c0bf88510f51 0x292c47182ca82ff 0xf6c43e8b1a8597)))) (q (q (q (w 0x164c16586bf0caa 0x391c04e89790a7e 0xa92165c169135e 0x12941cd87a98232) (w 0x352428485bb09b2 0x1e64432888b1616 0x1c3c47088d511be 0x277c5eb82ed0662)) (q (w 0x25dc2c98a4f0e46 0x8fc1c78c6a90a3 0x33b44948a970dd2 0xcc4387855911aa) (w 0x29244ef8bd710a2 0x18643308655147e 0x34444ac809d05f6 0x24544bb859303be))) (q (q (w 0xe3e1a68ba503fe 0x1604355838b1649 0x6f44e28e47157a 0xd345d2809d071e) (w 0x5fc1658779135a 0x2a1c73d8be08597 0xbb42c5897903ca 0x2b1c4f08c471636)) (q (w 0x13ec4e28ca70d7e 0x1c7c688895b05f6 0x1b3c606438f8432 0x1ba43f588931662) (w 0x2784623824902ae 0xbec0bf89790b26 0x292c10c871f14b6 0x2cb21c7ca41071e)))))))) (q (q (q (q (q (q (q (w 0x86438f8b810d8a 0x6f41c746c58b9e 0x13c2428c2cb071f 0x23c62b8887d89c6) (w 0x28fc17689850415 0x1de40de89df17ae 0xb2c42887230676 0x262c28442cb82fe)) (q (w 0x1f7c44a886517d6 0x223c4438885053a 0x27842dd86ab02ae 0x2af42ac8581158e) (w 0x6f44e28e471482 0x77c0ff8593122e 0x26bc55c8ba512f2 0x5a4001817f09f6))) (q (q (w 0xb2c50c84a914a6 0xe3c688895b14b6 0x222446c870e871f 0x15644fe85bb13be) (w 0x24540f88e47037a 0x25dc0ef81ff0b26 0x25da428c34d174a 0x238440e89df150e)) (q (w 0x21444d68dfb18f2 0xe3c3918779142e 0x39c2165c17f0596 0xa941818a331b02) (w 0x1f04571886515ee 0xcbc65181410f86 0x186c2e789e105da 0x294c5018a410e3e)))) (q (q (q (w 0x34444ad811514b6 0x6f44bc88e31496 0x256c0f789790b26 0x162c70b41419a22) (w 0xcbc58d82a582e2 0x329c4f086bf029a 0x7bc08a8141138a 0x50649d8d1112b6)) (q (w 0x5c21c7c2490dd1 0x53417682491c46 0x5fc165814090a3 0x19dc1ad8e008283) (w 0x298453f85ff0606 0x18a45718a6d10ca 0x19ec3e187c114ea 0x1c8c0a385931946))) (q (q (w 0x24e408a833d0e32 0x34444ac89771492 0x277c19382a49113 0x160442a86bf1636) (w 0x7bc4448e470ae2 0xcf46888959022a 0xb2c0a087791272 0x1564723414182fe)) (q (w 0x1d1408c80ee854b 0x2064571877f114a 0xb2e19682ed102a 0x1f04444ca6d1a11) (w 0x23ce4e28df091b3 0x202470441418282 0x327a4c2c33102e2 0xbb431582491b76))))) (q (q (q (q (w 0xe146f8498b8662 0x1c8c5de873294eb 0x9da54ec3310e32 0xeaa559c8e1103a) (w 0x8642204acd874a 0x2745864af98d0a 0x1bb41814b0d869a 0x2b8c432850914fe)) (q (w 0x29fe0b887c30f82 0x206a1c7c157071d 0x55c684832f16da 0x2cb608a8850964b) (w 0x214608a81ef10a1 0x2cc60ab8bfd0e1d 0x23f25b6c14d1315 0x9ea47ec4d70dfe))) (q (q (w 0xadc46a844f197a 0x6f451f86ab0416 0x2f144ef89ad066a 0x25dc2c989c70e9a) (w 0x385c0b84bbd8ef2 0x277c4bb8147066e 0x2ef4085812f04f6 0x7942c98abd0b02)) (q (w 0x25644bb8371154a 0x1d3468888f3138e 0x2ef63bc814102fe 0x235440e88651975) (w 0x2f86391873311c2 0x2ff638b83350c6e 0x311e6378c8f0e65 0xc42635c14d1689)))) (q (q (q (w 0x2862637c341044e 0x2722647c91700ee 0x32ee5de814113f2 0x10b22dcc12f0b71) (w 0x128c3c68b1909b2 0x1bc085810d0da2 0x11240ba81710b76 0x9241c787c1110a)) (q (w 0x280c31389e11882 0xdc40f2859314a6 0x26bc0a38aa50ab2 0x245c03080e48893) (w 0x32f43e08b4502ea 0x123c24082b1057a 0x2c6c35589e11882 0x112452581bd0d7e))) (q (q (w 0x7942c9817f135e 0x160455e8aeb12b6 0xdc46538469154a 0x296c2dc827b028e) (w 0x1d340a08bbd1392 0xaf425c866a8893 0xa0c14d81bd04ae 0x20c06887e9051a)) (q (w 0x4dc1038ae505ca 0x2f145cf8341024a 0x2af465385b90892 0x2bac2d68cbb06e2) (w 0x2ef44bc81411392 0x112627187128283 0x3712251c00b18f5 0x2cb44b044b9869e)))))) (q (q (q (q (q (w 0x16e649f8973123a 0x177451f84af121d 0x1c4c18584f5074a 0x16ec37684d70dfe) (w 0x22543c7888b0a12 0x55c54388151036 0x7ac2dc832b0e56 0x1864195838901ce)) (q (w 0x1d1c2ea87350e72 0xaf41588685037a 0x35c414d89c5157a 0x23e2185c72b1a22) (w 0x16ec0f888a3164a 0x12a45e841eb83d6 0x1842dd81751272 0x39c07281df0712))) (q (q (w 0x206c3e4888b03d6 0x17c20f5c157150e 0x201c3a241f1865a 0x25844b88115197a) (w 0x7c40f5893f123a 0xbb418585fd154e 0xaf41588559037a 0x120414d89c5157a)) (q (w 0x15c427d85ab091e 0x1d1c6888d710aa6 0x27dc3e141eb8b5a 0x37ac68681150c66) (w 0x26644a389d7028e 0x12be4ef8965124a 0x16e667f8b2517e1 0x1afc24884830615)))) (q (q (q (w 0x271455e8685095e 0xc2e6888d71037a 0x3400885b912d1 0xc2c58d44918026) (w 0x12bc248855903d6 0x15c40de8abd0d0a 0x27142ae87470aa6 0x25ca0f5cd111ae2)) (q (w 0x24744b086bf10a2 0x162c2c98b1b127e 0x1cac0f8849103d6 0x15c42ae81bd095e) (w 0x2af434287470aa6 0x7ae6888d71138a 0xc2e0ab814d1239 0x1ce20f5cb6303d5))) (q (q (w 0x125407584918712 0x5d42dd890100c2 0x32f43e08885168a 0xac44d98dc10666) (w 0xa6c4e28abd057a 0x16e65b18996895f 0x7a42a98559095e 0x7ac4b1827b028e)) (q (w 0x7ae3a3874d1ae2 0x29fc0b886f715cd 0x5fc47981ea895f 0x3ec17c417f8282) (w 0x1d120f5c71309ee 0x22743f887990512 0x188410c8cd7181a 0xa2612482ed0e3e))))) (q (q (q (q (w 0xb0a335c6570e69 0x38140bb46f796ae 0x228e2c28d7c90a3 0x100a487c6e91bc1) (w 0x1b3c3624a7f96f2 0x3882362c2490512 0x2b9e5b083250dfe 0x2b9a575c6cf13ed)) (q (w 0x13e2555caab0e06 0x20d40a04b1988be 0x4c09c414182fe 0x2cb61018e7682ff) (w 0x5fa5a2c5251419 0xa8c2628e5f001a 0xe3456585cb1106 0x5fe596857706ee))) (q (q (w 0xbfa0d6c1ad1cf5 0x167c6b042a39a8e 0x2de66628d2e965b 0x2ff25dec2491865) (w 0x4bc5314bd182ae 0x32ee2948cc094c7 0x23f2660c30d1495 0xea42f048fd8dda)) (q (w 0x1e7a662c6390436 0x337266bc5710b02 0x4547044cff83da 0x14a4292892a9a1b) (w 0x15dc69a8e789afb 0x2b8c0d68bf69b77 0x2a1c0ab88150f22 0x1afc58d858b12de)))) (q (q (q (w 0x86417686c5145e 0x28dc4ea83350e46 0x37061798c36835b 0xc944c98a331b02) (w 0x86c40e886515ee 0x1ccc22088e111aa 0x173c19a87170e46 0x4bc22749938492)) (q (w 0x2c6c2c58be0889f 0x5344c98a2f0d7e 0xadc227892f0a52 0x2af434286ab053a) (w 0xcd40d689bd06e2 0x254451889ed0e9a 0x28b438b862f1a22 0x391c66b89d50b02))) (q (q (w 0x50451b88f3146a 0x27543178a9c835b 0x28dc479896f0282 0x3884543444f8282) (w 0xb6c15b82830482 0xb1455e85010d56 0x2e940ff890d138a 0x28341a6809d12de)) (q (w 0x113c2948525125e 0x28c44f68a2f0b9e 0x18bc68889510e46 0x6b44d18581145a) (w 0x28d472389d50662 0xb160a08a3711e6 0x149450686550bd1 0x25bc33d8a9d125e))))))) (q (q (w 0x1afc58d8481090e 0x18bc6888951058a 0x335c4ea8a2d0e2e 0x268c51b88f31c8e) (w 0x34aa162c141035a 0x42c0ef83270a52 0x49c5e28b9f125e 0x6b44d182c5137a)) (w 0x18bc516871713aa 0x50451b88f30e46 0xb160a68aaa835b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3813588059840100953665745196412329075820142596),(1,67),(2,136905372786914),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,93393873249063318258499606),(20,130868728892618215167950853),(24,71335072983970160288530573),(27,896324638145159302),(33,886396201694690895436865437737),(34,779206857906569349),(36,129659876868988179732037639),(43,1035941177416278159),(63,178283314408939000453610389508),(64,74959046177398833338679416),(88,222108194734179),(95,122060489285782),(97,1026936177184374916),(102,123709957996697),(103,113944505377854945593819144),(109,127008492937417),(119,7261835529744121302002566739337220),(120,20106967047813607907177487843408920584),(122,129660504112334830194294803),(124,56830784658962734433899193782314934294),(129,67963718123630520544414784668303507460),(130,14899929286),(131,1040449724912705683),(132,138554573168781),(142,13208413748962577801223),(143,7932928713543084351635),(147,123157450399897),(149,7416419879479216906373),(160,16979337303),(168,1085497268072390852),(173,3088743),(177,14362542231),(178,1139543212245459092),(179,3300664114626761056438986344254592105171714054),(188,15099961385),(191,76473450448213246087733428),(193,76171219011327288455594156),(203,8892371093253386739848),(204,1974449),(205,125907571474579),(206,9224371956933029240979),(208,1013431975908999325),(209,16711590057),(210,13208413748962578186278),(214,1139547060469235799),(215,139104395968719),(216,120960709066900),(219,16712081577),(221,10805797013),(222,2072805),(223,1085495067438293168),(224,16711999717),(228,16711590041),(235,1459210814321369092),(245,9224389971330935062708),(248,92362802389045),(256,123709018448032),(260,13208413752811003355174),(261,13872496534515737878569),(262,14430101654),(263,1085491220153893009),(265,762606125262424593148619890729),(273,10773132750418941878276),(274,3434472668208656014158568672651578567322386438),(282,8707908163811694452869),(290,2150190453584585897409895756611588),(293,93698355485967695105744921),(296,3991994021096221501340137090413146846458331140),(297,252559716987521837668862312452),(298,732891937394506634678811959313),(304,139104395911375),(305,107602773289988398068310052),(306,1085493418707771593),(307,9150670547930928717944),(308,8892375602350102462660),(312,8892371098750475092164),(313,14905446623357811671084),(314,76169742915970285777748092),(315,1396172513025105961),(317,83571205636120),(320,693273020434019437374643249160),(324,32644797613768524266119209),(327,9298167939327006572692),(328,8043748802220925706372),(329,1085495069048963248),(330,139104395829405),(331,1751958533056086060),(332,89464347826477860678443013),(333,172),(335,812120101569158100485777981445),(337,13171245515396144726036),(338,2072669),(339,120960708747417),(340,1085494517279801510),(352,14610298719827592028177),(353,812120101089506725772310945817),(354,19608222563468536569923854713726746649),(356,15495760444266467606542),(357,93997782959210404992327709),(358,132506655170758),(359,14610330271413866733609),(361,9335137994714801275044),(364,16846127300),(375,3991994021428548795075370103158827757202644996),(383,11363464596172608667668),(387,591805464999363113124680237190),(388,1080989266169765993),(389,83568722632727),(390,11437445226700862644249),(397,8376892688969619483514553105850423),(398,120960708944029),(399,1396146674501730326),(403,5838675991),(420,16980254925),(421,62871706577752443885592712),(427,1270082716897075218),(428,812120101421584151194838286344),(437,30226798351064124178899015),(444,12685058205),(445,139103053652156),(446,1135039063399170237),(449,93091900318794869966807076),(455,8376890210369236453171560085528607),(457,80273342496835),(461,262474421489161483201370275844),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(469,107598678076773038438522948),(470,1459208065542299652),(471,1459221259950268420),(476,8560320698774204096645),(480,1026932878649892996),(489,12027664488512367419398),(490,12027736547755672788998),(491,2353014560199572512209739983388680),(499,1013430877135978650),(501,963883583378350214),(502,1035941177416278150),(503,1035945575462789254),(504,1035945575865442438),(510,107598382910851808959569961),(515,8560320698774741164228),(526,981902380337037398),(527,123709823869088),(528,132506654974153),(529,9150634525732254580777),(530,905324692319305875),(531,76170591758966837843533957),(532,936861435925414024),(533,9150670546281123864696),(534,15053020595190753755202),(536,112709740839044),(538,114852565071885135562367005),(539,113809252466820),(541,101165607100566),(542,120406322233476),(543,846776246755074196),(544,36573991003988746660413476),(547,15827729771202034712590),(548,137454121869490),(550,703177750449056501326776868884),(553,126941195970631135958433804),(558,139101979844796),(567,108203214755541699263078479),(570,17281748995341499385625023305551626248),(572,16980476085),(573,18445188565120529758305334745335291919),(574,126941269766614630185615374),(584,2039969),(592,126035128835749417312296977),(593,1067478469435760787),(599,15620214017937585642841472216059789332),(601,2271892347914856037619194541916176),(604,16711983273),(622,262470492037476336092465086468),(623,1837518131762454546),(628,64987400661665223802036359),(643,12617996333166656798742),(646,1906764406486890619787100750528520),(648,1134975282328625239),(668,13208364209366676987945),(669,732891939054749633958316810245),(671,1139547059999326328),(672,732891939128536614101445804040),(673,1040449725517078678),(674,217894373905014535678446452744),(678,69521425950599287018160262),(681,16980590812),(686,16980222140),(689,9297974246605583335548),(692,84930876002923001273434120),(703,123709823778969),(707,103366404595866019574505497),(711,63145550647122476612680803369643114532),(714,1085481871217647725),(717,1116958684795379737),(727,136897251049496),(728,125357748822163),(729,17281748935912820717339926705188536328),(730,107899876279781799720288264),(732,136901277679656),(734,8560329696078257004740),(744,9298244508218461790415),(746,15436906723),(749,125908847091913),(753,1022571721747150195846537592854),(755,123709488226502),(757,9335174023513431048340),(758,14430101705),(759,123709488234649),(760,11274756136),(773,136904701681871),(774,70126147164355531113824388),(777,8560329705974398263431),(791,8855464099249048592480),(821,16712081637),(824,70126147096801536703266948),(826,93089354384378223936118804),(827,767558489734897463723427094553),(829,299616552193145460409961259033),(830,15827698258648691277843),(831,846786653429897554816791928851),(832,132506655170726),(833,886400735498763035595321565225),(838,1035949974515990728),(841,1022569606016082725675769102377),(849,626467786025566774630070681732),(850,8449626711987856973988),(852,1135039063399366860),(854,1135039063399170220),(855,1135037413527748780),(859,1648379043718479918),(864,1126031863674814670),(866,2393604139115647400121797945237545),(867,2821343733379026939720365128847938325047312392),(874,72846599224890719823233164),(880,8892402627796626940069),(884,1022566885453503851782761398294),(888,16711999657),(890,29319661174406345270697992),(891,1052280468710870499102741045273),(894,1085495069048881318),(898,125907571515539),(903,13872496536165005320245),(920,113945538413550667857018916),(929,1022576255735541137062188507191),(930,93091014604860055328464916),(937,16711983305),(938,131957302001805),(944,1396163716999208979),(946,123708212748436),(958,1751936540138848260),(959,3481897),(960,1769950938648330244),(961,1787965337157812228),(962,12618036865012607426579),(963,1022563257273840241868556894227),(964,13208332683068297371689),(965,262463237855265752723526688774),(966,1842008532686258180),(967,3514711),(968,4464359792956691103764),(969,59156568563266547544185103954687098884),(970,3514653),(971,15237560077027937501210),(972,3547445),(973,124825944559043676800860182),(974,812120101089506725772176728089),(975,1008926177124515936),(978,123707206082708),(979,124259780935858),(980,93091014604860055328366597),(981,8486529217774857560160),(982,8412697195593711812805),(983,3481873),(984,3547409),(985,14499618272979467206722),(986,14942340130748496445506),(988,1035953266741813289),(989,8412697197792869286036),(990,136905372786910),(991,2941239),(994,3449113),(996,3514649),(997,3547417),(998,13245293700469504753702),(1000,3416349),(1001,122060220809351),(1002,1080948033208582196),(1003,3547421),(1004,74960817064825511073480744),(1006,3514655),(1007,3547423),(1010,76472860125379091734855782),(1011,136901613240372),(1012,12148088997),(1015,89765988985562362099712008),(1016,3547433),(1017,122407650373614628820762655),(1018,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,130567973429475023482552332),(1022,2039913),(1023,16712081639),(1024,129659360333134167904780296),(1025,93996048654502607250948104),(1026,103915996545052),(1028,2531609),(1029,16712007833),(1032,943342954769967026144683524116),(1033,2548009),(1035,3449143),(1038,3547447),(1039,124826092304153396034289690),(1040,126035128804232467466305562),(1041,1080989268317118505),(1042,76171219038349435975631020),(1043,3187015),(1044,17281748935912820717348933904443293704),(1045,76171182117838041390874820),(1046,3252549),(1047,2941237),(1048,2109620692288900960889202582781972),(1050,2039989),(1051,125731864331660682236395552),(1052,1085470876638642321),(1056,2892105),(1057,99438502491269246541676566),(1058,3514697),(1060,126035018231867610875183154),(1061,1548469),(1062,14610298737421724516418),(1063,108202698242201285109932073),(1064,1785000614852978234564148115701768),(1065,1121528808567537688),(1066,1080983771162443888),(1067,7416419867933875028103),(1068,118210788761747),(1069,1013431976714698909),(1070,138554572021814),(1072,80273342496875),(1073,981897982156013608),(1074,3383639),(1077,1906764406487333341657515841339414),(1080,1026900988382969956),(1081,900800198816596040),(1082,1134987379439861884),(1083,118210990350469),(1084,1080944183911415920),(1085,8560329705973257404550),(1086,14765744324),(1087,115461875736723),(1088,963850593599782998),(1089,123709823770784),(1092,1860034478551244825),(1093,3514721),(1094,80273342496822),(1096,1035908187637710950),(1098,3416421),(1099,3449189),(1100,3481957),(1103,3449191),(1105,16980590749),(1106,3481959),(1109,1139542662556926158),(1110,684627416702812184),(1111,13134545706772720951337),(1112,88517128732696),(1113,1040453574142902404),(1115,1008886589873487968),(1118,810728206269186100),(1119,657604719426961424),(1122,14942159953224739758086),(1124,124826092412252981700476978),(1125,1035937876733272169),(1126,900803498021822473),(1127,136902687924377),(1128,1026930677478531177),(1129,1085493419378811016),(1132,1265559327738339353),(1133,139103322128532),(1137,136354877857879),(1138,1117012568181407864),(1139,3416445),(1140,126034796825896133218549796),(1141,1085498367650930864),(1143,8892402627798036652237),(1144,16980336836),(1145,2072817),(1150,107602515179684354985713700),(1154,36573806527533662142373929),(1155,123710025072775),(1159,15620214017936376680060815445055422484),(1161,15237402448841687867423),(1167,2454463747326441678224943078383636),(1171,1648379043718479911),(1172,16980345005),(1179,17613609726801645310645872814238875652),(1184,108202919607636519910301769),(1188,13208364209366677250121),(1189,9335178533160573698252),(1195,1548445),(1199,833250053770608776),(1203,139103322128580),(1204,80273342496798),(1210,1033125766064871882756),(1214,5679292592766211999118377204523028),(1215,84629271876933285769805832),(1216,846786653651262990050518048787),(1217,1139542662422732948),(1218,2454389457624683023001919437324308),(1219,20106967047813607907177500489470435353),(1220,103366958002694580072947734),(1221,2454463747024210200803287043874838),(1222,2089338279360887753966861708214294),(1223,990907380098572422),(1224,120410953269398),(1226,299612623073582792313586130969),(1230,119989097627488584571437060),(1237,76171219038349435975893196),(1243,8449437547607555735699),(1250,2072765),(1254,16980476129),(1255,8892344063958369771656),(1262,103366442352785),(1266,101167217770644),(1267,8486403092793753395252),(1269,1085497268139516080),(1271,1085497268071956649),(1272,1013411081496985736),(1273,266422067352974076714173375407685570973149247089852420),(1274,8892344075503711551645),(1275,1032474637598514405937420509204),(1276,16980517045),(1277,8855464075059792781364),(1278,1080989268317249641),(1280,1026930674324283446),(1282,1013430327111630998),(1284,9298240002412830990441),(1290,8301980702354099962007),(1298,132503500660896),(1305,886468435123296014099766763527),(1310,1450153),(1315,1013429776953188487),(1320,1013429776952729733),(1322,123707407597725),(1324,88520954478620),(1328,12618009843414641926169),(1329,103366241173657),(1330,118211594543302),(1331,2810185),(1332,12138380987250208456726),(1333,2089320948503085798949074168365064),(1334,3383607),(1335,2547993),(1336,2393542227604802192115448508760084),(1337,15973728467),(1338,16980517025),(1339,14094540948),(1340,19608019702233996458672799008914849812),(1341,19608019702233996458672799008914849800),(1342,19608019699756604890786126845876289553),(1343,17281748995341499459411999600389832712),(1344,16846127252),(1345,139104060407956),(1346,11437512781245968719894),(1347,11437373169657520234527),(1348,16980476124),(1349,138554572218465),(1350,1013428127551529110),(1351,115462211281029),(1352,762606125262424593148619759641),(1353,8744567407048492089396),(1354,108203214782563847118823494),(1355,16980345020),(1356,120960373399705),(1357,1135043461646319713),(1358,36573843362474463777431583),(1359,68915449876284992429301785),(1360,101715094208552),(1361,1085491220154384585),(1362,16980345013),(1363,16711999689),(1364,1085494519158849702),(1366,2548021),(1367,76171182113334440287084740),(1368,14362288247),(1369,1697913688058929193),(1370,8707894651363880632489),(1371,11363739315200122454036),(1372,101712878960664),(1373,123709152665801),(1374,16980476092),(1375,999917328266346631),(1376,89464975227449398050234376),(1377,1013432525396541492),(1378,120960038019220),(1379,16644751479),(1380,16980476061),(1381,1085491220020011168),(1382,107601666485343975495229541),(1383,1139543212245614780),(1384,262470492037476332793191841836),(1385,103366442524819),(1386,109413554888838),(1387,968384434159108228),(1388,3088693),(1389,14765711508),(1390,119860593524790),(1391,139102315061396),(1392,1080987064260829280),(1393,3416373),(1394,1116972980930379896),(1395,160630559239934251580816217814850313961494),(1396,120959433678995),(1397,8458044610607422867242098339684372),(1398,810736453881167924),(1399,963858841211764822),(1400,8892375579807966331016),(1401,1117024657372807265),(1402,16712081609),(1403,3383655),(1404,586820152427797783963521949737),(1405,107900983300638041969311782),(1406,123709018079389),(1407,14765162643),(1408,8523301086745796616327),(1409,8892402627796627202245),(1410,1044934630963486856),(1411,703187724824897537175839735820),(1412,8892402627794479456421),(1413,103367622126017478889357334),(1414,1085478022457639065),(1415,1017935026519163058),(1416,112713432014996),(1417,14899929238),(1418,2109620680803662948188856632287240),(1419,1044961022799585444),(1420,130306893521044),(1421,16980492510),(1422,900821092691943571),(1423,72241878047169870420320452),(1424,22972247214602081519443974),(1425,1135026966690889852),(1426,26599578012717785949642777),(1427,93091568025198314727579684),(1428,9335097462319832735945),(1429,11437512781245968719910),(1430,1126032413497762011),(1431,732891939054749636707565772838),(1432,2454429081983027260147209089753119),(1433,9298172442926567202940),(1434,72846562326915467196104877),(1435,1085498367650955437),(1436,1035947774888738918),(1437,8117414155484147056661),(1438,1085498367650693229),(1439,15973769438),(1440,127008023134415),(1441,8855464086055177527368),(1442,8265042131474249883735),(1443,84630747904707702707920916),(1444,99136086609449551411879961),(1445,1396180209673625622),(1446,812120101089475198925517692953),(1447,66498484090639526938181777),(1448,93392766444406249623814152),(1449,2924841),(1450,828761849185280148),(1451,3481929),(1452,2695449),(1453,12081062043),(1454,16980517069),(1455,756683907134595081),(1456,1785067471473744751977227037753366),(1457,2039977),(1458,16712007861),(1459,84931318724783519685705748),(1460,93696104703966975753502742),(1461,6653175107089099628750256309059592),(1462,2454463747024210344919575436795929),(1463,1044961022799282309),(1464,103367511405016790554009622),(1465,693273020434118520414937350149),(1466,732891031327367257607480066056),(1467,62870636653085369849487502),(1468,299483377579778952843242938456915319136278),(1469,125908846616709),(1470,732891031327367257607480066073),(1471,7674750867053080813713),(1472,2393596711173106243296563449634854),(1473,123709823778973),(1474,136904768397465),(1475,8523332621290513662121),(1476,93998262389909286474366996),(1477,8265123243004034752625),(1478,123708817047700),(1479,14430011540),(1480,107598678076773038303895588),(1481,138553766912117),(1482,89765988985562362099695624),(1483,732894658104826098746225115161),(1484,812120101089506725772176728081),(1485,122060220211335),(1486,1040455223679312073),(1487,12148088992),(1488,981897982156111924),(1489,812122821762932697843678453768),(1491,2150128559605231334346751075393563),(1492,136905372786872),(1493,1121523316177813670),(1494,66497856833787026402869393),(1495,1013428127752904902),(1496,123709756727494),(1497,103367511418528140332621849),(1498,14430027926),(1499,828761848849629332),(1500,1085493417432424617),(1501,123709756686484),(1502,108202661339699891323461673),(1503,12685058172),(1504,846777897163497620),(1505,136904567234744),(1507,8053530678),(1508,98964100030516),(1509,17281748995341499459303909360840900616),(1510,963817602948472855),(1511,828750302635262087),(1512,299612018352391546369300832287),(1513,828754151395762311),(1514,6789217058628868055173),(1515,131948912238615),(1516,940872213290279999756806357052),(1517,47522051017481405818504279895360806916),(1518,1013430876196380832),(1519,1139534414541824160),(1520,2454458795566506023752209663451158),(1521,9932873797),(1522,1085491220154278048),(1523,1085491219684516000),(1524,132506252288157),(1525,47522051017484428944768603606655090705),(1526,3166850113202627106908418604445470220431294481),(1527,1071983720074371111),(1528,981897982155882520),(1529,828750302635278469),(1530,115458654150789),(1531,93091014622876103306788905),(1532,120956212289669),(1533,108203214782563847118823462),(1534,299612018352391546369300832278),(1535,139104060448956),(1536,33853833920188962826453008),(1537,107599010140684363347304516),(1538,1035937873579024425),(1539,1013411081497002132),(1540,11275657367),(1541,8412526037911579992116),(1542,107598678076772488547999780),(1543,103366404595866019775832071),(1544,8855401035659521876039),(1545,123709488251030),(1546,846777897163456533),(1547,1044962122310688903),(1548,115461875736729),(1549,2804229396311583113222),(1550,107598678058758090038738980),(1551,14362534021),(1552,66497856797758229383905413),(1553,812122821762932697843544236040),(1554,886400735277397600364078424137),(1555,1022418282630906004),(1556,118210654806169),(1557,1085491220154384591),(1558,14647012062339038109700),(1559,1008928926910300366),(1560,881451091183166767883663024196),(1561,13208332683068834390054),(1562,8855121781692070961176),(1563,262463237744553761983627837444),(1564,9298239956233342033961),(1565,110513066680473),(1566,1117002664724062233),(1567,8855337954475728314409),(1568,1116976278525124649),(1569,1071984270167023814),(1570,9150620954450769551431),(1571,20106967032958327989299375140134764566),(1572,136343267483689),(1573,1116991674909917241),(1574,1116976274297233449),(1575,1013430876397756615),(1576,936859236566106183),(1577,8892393616748611764393),(1578,8412679160296561352741),(1579,1080973869852729385),(1580,138546787311639),(1581,1085468677414166688),(1582,107599010140684363212816420),(1583,107599010100150317097787465),(1584,125356406153333),(1585,76473782543656368075407570),(1586,8412616116501197168692),(1587,9298185943824139755625),(1588,287228385464646362625552408596),(1589,5679314875989667099701046549880849),(1590,9298059812248247607377),(1591,846776247694762153),(1592,1117002665260949529),(1593,1080994217999442085),(1594,120960373399709),(1595,693273020434023943173495128069),(1596,113643491687314119574593577),(1597,1067478469435760772),(1598,16778125407),(1599,139100368863256),(1600,767558490878600102642631122951),(1601,136351321096208),(1602,88514310144016),(1603,16174686377),(1604,11437512781245968490515),(1605,9335047910078071111704),(1606,1117018059497611305),(1607,9150485859658302169097),(1608,13245293700469504778278),(1609,9150589481488167305336),(1610,11437512796089442820118),(1611,1765472634030112814),(1612,1080990362527146057),(1613,14698602694),(1614,8191322758105848234118),(1615,113643491687322916674248729),(1616,7674777890300112208007),(1617,693273021577830175329086578713),(1618,118211594543305),(1619,1139547058992545912),(1620,139102650998985),(1621,9335169512215611351160),(1622,120960373399685),(1623,93998447118591790729068600),(1624,53199119357155448965939336),(1625,1076488417469587590),(1626,11437665920675796656152),(1627,693273021061321334668216442902),(1628,93696104703966975552118809),(1629,20106967047813607870283999146502463508),(1630,124825059259460919407075353),(1631,85768416796697),(1632,767597786243794613547288485913),(1633,1013431975841890449),(1634,107598678045244540498288645),(1635,3088737),(1636,14094467093),(1637,1135043453593198689),(1638,76473413523137769741950997),(1639,762626982627302111829073002516),(1640,123709823778961),(1641,1013431975842226336),(1642,1035950524204638342),(1643,1139533865859792992),(1644,8892393620598513279152),(1645,85764121763857),(1646,693273021061321329719944331281),(1647,1139548160853319900),(1648,1040453574143393993),(1649,13429788193594314162225),(1650,8744747577974843482260),(1651,1126026365042745478),(1652,626473226597632970022517833925),(1653,107764287692953),(1654,120959769190533),(1655,8855473075661977755750),(1656,1008898683897258024),(1657,4665486586532983400160371099746452),(1658,1134975279509479447),(1659,5679698648282214837606074665869320),(1660,68915449876284992362192921),(1661,8892375604549595537584),(1662,1022566885453503851782761398297),(1663,693273021061321328070676889617),(1664,8892402623947866505385),(1665,7785431306752970793092),(1666,8486470663288422318214),(1667,9298172442926566572048),(1668,1396163716932083737),(1669,8892375604550803300525),(1670,93091752492638501932867609),(1671,103366958029716727928528918),(1672,2072733),(1673,136905171460325),(1674,732891937394506634678946177041),(1675,2231322579063310946033274303594518),(1676,14765711556),(1677,120960373153939),(1678,125908847050953),(1679,812122821762932697843544301585),(1680,812122821762932697843678519313),(1681,107598678099293235598630948),(1682,1013431976714690761),(1683,1013430876867518665),(1684,1085491220154228896),(1685,20106967047813607907172984243781550100),(1686,1031434827734524040),(1687,20106967047813607907177487843408920596),(1688,3088695),(1689,1126026915805282482),(1690,14765670533),(1691,8892344075504718569632),(1692,123709958095001),(1693,1071983720075411495),(1694,255044967753976253774043537433),(1695,7268863942938726662278),(1696,693273020434118520415205924886),(1697,1062975421308764293),(1698,107599010140683813456879657),(1699,2924853),(1700,103367511432038939214929939),(1701,124523824063861177390399544),(1702,125908175888532),(1703,9150598490336890331256),(1704,120959769223301),(1705,15100870713),(1706,118211594543254),(1707,8892344075504718160017),(1708,93696104699462276413071382),(1709,1085494518957596873),(1710,1044962122311262409),(1711,968375085223272584),(1712,137455128600798),(1713,9150337241971252297848),(1714,14966546578),(1715,14899929223),(1716,846777897163423897),(1717,103371385721188871769309206),(1718,14429618245),(1719,11437512780696078508057),(1720,2039961),(1721,9297920205609078169724),(1722,15436669095),(1723,1071984270166999175),(1724,139104060407965),(1725,7416419872881677353108),(1726,900803496478711895),(1727,2393557082885273603167948818825238),(1728,108203030288100962167349295),(1729,113944505517487426843893785),(1730,125732122414916735919751176),(1731,139103322169540),(1732,9335137996365948010660),(1733,118211594215559),(1734,123709958095005),(1735,71637304344289428509073540),(1736,16711753897),(1737,139103322169477),(1738,2150190453584401461496005454520324),(1739,139102650605721),(1740,120960708944025),(1741,8892375592454497796232),(1742,8892375571561427705991),(1743,930967483902603376592316465193),(1744,127008023060630),(1745,8560329692229227577479),(1746,125908846977172),(1747,732891938021731965830582009881),(1748,138003609215111),(1749,93091568025198314727579668),(1750,15101255830),(1751,6789122479188201316487),(1752,2048738789671607946269317837168671),(1753,1031445274437263513),(1754,1080990361453142057),(1755,139103724880079),(1756,950360688592978068),(1757,9335079445721226248392),(1758,1085493418036633764),(1759,1117016417612955768),(1760,2150098842696874529921138170052612),(1761,6641476425017444212745),(1763,125908511432852),(1764,89767022237457257977364516),(1765,70126184003803232857030790),(1766,245448422574926069058715598029328151317532899547348996),(1767,1085491220020043936),(1768,9150233644879191466009),(1769,8892393620597171101872),(1770,15436013655),(1771,1121528810715267126),(1772,101166882201753),(1773,136347495620631),(1774,70126220951342272722026664),(1775,70125113957525223174865041),(1778,1785067471473855432441669295087623),(1779,99136086568917154631327761),(1780,1121524407031365686),(1781,92362802372633),(1782,136902620020760),(1783,93392766444402401131790344),(1785,8892375605649040023728),(1786,4787213223945863495939665402364036),(1787,9150666049822886010953),(1788,8412724196295184293984),(1789,92367097372725),(1790,8781695141206782714022),(1791,1116958684124225559),(1793,981897982156275784),(1795,1080990369707925609),(1796,11363739317949035880468),(1797,1085495618804056136),(1798,8621046651157975999391358970568708),(1799,1121528810446585908),(1800,693273021577830168732083888135),(1801,9335178533160573698257),(1802,16472666025487030271735660093073206624962457079615995014094856),(1803,84930507212178156641771545),(1804,127008492904655),(1805,108202919607636518030991401),(1807,2231322579062277757210215699496982),(1809,84931392511760914035556374),(1810,762606125114837128110189740037),(1811,123708951306400),(1812,8892402627797298241705),(1813,1035953269896061033),(1814,1080956277666685031),(1815,8486529193585601749044),(1816,8486529178192438960152),(1817,1035937873579024485),(1818,1035953272043544681),(1819,124809201172684),(1820,8855473082259047522356),(1821,8855450587906115731568),(1822,8855473093254163800136),(1823,8412526037910505988148),(1824,4868342873544436110257308260958405),(1825,9335133490566693347532),(1826,1139532215585407016),(1827,2072796),(1828,120959433744517),(1829,1044961022799741061),(1830,127008962584740),(1831,1044962122512277637),(1832,130306893562061),(1833,93091014622876103441031209),(1834,65804006608978724842772776996427079746),(1835,1026935627428962436),(1836,9150292207624044707960),(1837,2072801),(1838,125908712800453),(1839,68916889267324277317238932),(1840,232759326963745275909612183559),(1841,812120101089511231571163136008),(1842,1139542662221209748),(1843,123160269340877),(1844,1139532215585505332),(1845,103367511432040588549742614),(1846,1008890439170834528),(1847,8264789925497070297129),(1849,9335065926671711387780),(1850,1139534415414280396),(1851,139104395993248),(1854,14765744276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b2227ce6d09e5 0x25920d6ce5b037a 0x17a638c89470cf6 0xb12355c2490589) (w 0x2db24c9c2490792 0x326471e4aab8a52 0x2e9607b813896db 0x34225e2c4c10b85)) (q (w 0x69c0e74b899712 0x2d9e5b3897c9933 0x1c7c1768219022a 0x268c41a8333137a) (w 0x25ba6e2c527145a 0x37140d189bd164a 0x27542938141035a 0x25440d68d71125e))) (q (q (w 0x5045068e470b0a 0x2c966b8892e8347 0x9041248e15145d 0x1f1c5368b57064a) (w 0x268c39684fb0f82 0x37164de82ed0e56 0x25f408a8d1112a1 0x149c2eb814d1b8a)) (q (w 0x26f46f589a300f6 0x28340d18b2513aa 0x1aaa6e2c141035a 0x3712355c7270666) (w 0x6b425c81ad106a 0x2bd451a41a38346 0x26f40f886c50973 0x233c0e489a313aa)))) (q (q (q (w 0xb2c56489509b8b 0x92414483250d0a 0x26f4393814d05da 0x28bc4d188350666) (w 0x24bc6c889d5154e 0x2a9c51787271b8a 0x5040d681a3145a 0x5060d681a30ea6)) (q (w 0x5020d1c7ff1469 0x24920a0c1ad0ffa 0x1c246dd41ad9ae2 0x5fc5ff87630d36) (w 0xe342e5417f8aee 0x1ff63b18e13071b 0x13c41a4838d08b9 0x5fc3fe87091b76))) (q (q (w 0xd1439c817f8aee 0x15dc2f5438d8e72 0x50672d81408bd7 0x36d450b86271421) (w 0xb5c03a8d848ffb 0x36162d28db697ff 0x264a381c7031311 0x3e24c9c5270e56)) (q (w 0x185453688650786 0x15140ba82410f82 0x264a07cc14d0e56 0x7c436249938c5a) (w 0x14845a246c58c66 0x25540f78932968b 0x36de3268df29b6b 0x14126e2c3b10f3d))))) (q (q (q (q (w 0x298a1cbc3970732 0xb643b1439999d6 0x33ae1a18d6885b3 0x2dca63bc06f18ed) (w 0xf3c54a4b7380de 0x1c342fc4d698d66 0x27ce1e289f29bc3 0xed404e86610835)) (q (w 0x54e0a9899c9bc7 0x267633c89491489 0x30cc3d982c7192d 0xeba4cec99d1292) (w 0xebe20183fb003a 0x1e843c084db0cfd 0xfec201801d00fa 0x1f600183c91466))) (q (q (w 0x1e321fdc3c91b05 0x105233fc117021e 0x2c5a3c0c661076a 0x18ec4e847a18cc2) (w 0x17fc2834c9793be 0x25622ffc8650dd2 0xe826f5c94d0c76 0x18a44dc4df1801a)) (q (w 0xf245a64df39382 0x38060968670969b 0x381620d80510821 0x5c24f3c9e71b05) (w 0x384e294814d066e 0x385619e81151a5d 0x3264acc951311 0xa7a70ec4b70986)))) (q (q (q (w 0xf442834e2180e2 0x136c4c0414b8296 0xf243c282509303 0x38ee2d28e3a84a3) (w 0x51c71ec1e102e9 0x95616b82549ce3 0x350a4f9c9f30a0d 0x147c50c4d43846e)) (q (w 0x1e2c5fb4e79946e 0x7c44914e7b8e8a 0x94273fc5f10666 0x1452128c86515ee) (w 0x168c06d4e818b46 0x33e06787329d07 0x24da35dc6bb1885 0x380427849378486))) (q (q (w 0x11440574c4389f2 0x290c4698a1a815f 0x1bfc28244519472 0xc92282c46f08da) (w 0x43c08b8937185a 0x962700c32f05da 0x1846308860f00ba 0x179259ecb3d0eb9)) (q (w 0x51469745e58c66 0xcf419889249d0b 0x236c0dd85569d0f 0x17142b6874909c6) (w 0xdd43b3456d8ada 0x16742b643758d3a 0x19ee38c867a8d3b 0x33a46dc3d90a29)))))) (q (q (q (q (q (w 0x236a067c63b00ee 0x23344cf48db8b42 0x16846694e8996be 0x3a3603a82809d17) (w 0x26845148637143d 0x3a466988b2a9d1f 0x3a4e23f801107d9 0x361a657ccaf063d)) (q (w 0x29440088013073a 0xd2426a4e95898e 0x220c2ce8e951cee 0x80c2bb857f0b8a) (w 0x330e2d08cc28693 0x3a2c34e8bdf1ce9 0x349a1a4c2030692 0x39cc0088bdf8aee))) (q (q (w 0x3465484e10d3a 0x2d1c5464e738026 0x1a747394b479d16 0x39d600481609ce7) (w 0x28da5efcbdf1ce5 0x39de52f8e738eee 0x3a2e35f83e50c1d 0x5c2686c3671a19)) (q (w 0xb1274ac1750032 0xf46395824f07a2 0x272274bc20501d1 0x1743404e9986a2) (w 0x15d42784e9b859a 0x84a74fce5d1d3b 0x309c5b7421386ca 0x1043024c27846e)))) (q (q (q (w 0xfe08e8175007e 0x1061cf83a10a29 0x141a08ec6450bed 0x181643285e318fa) (w 0x317c4c4853d1339 0x11b444a886515ee 0x5d453f87c30f82 0x173c2fe85270a1a)) (q (w 0x2e22236c3c90c3e 0x212c5e0453d85da 0x28f414149898682 0x169c5d04b898682) (w 0x5044dd4bc18b52 0x183632b860c98fb 0x181a750c5a30209 0xf36394824f079a))) (q (q (w 0xfb2303c62b0e65 0x15d45ee4ea388fe 0x2a161988a8497bb 0x2032752c8330759) (w 0x383617688071c1a 0x13c427a85790271 0x16742b585c49d4f 0xc762bc831c9d53)) (q (w 0x3a8264ec5a31939 0x1a46e04ea1873e 0x5d474a8c890646 0x2dfa3e2c7c5102e) (w 0xcfc54f4817899a 0x35661768d5896ff 0xe841cf81610a31 0x35c45f84dc182d2))))) (q (q (q (q (w 0x10c421e84371b82 0x10dc2d18b8a9b83 0x3704572843d0862 0x2e2e1d0839f0a2a) (w 0x21d43b9873911c9 0x10dc5c5841d0282 0x3a9a6e0c43d0862 0xe841ce8dc1068a)) (q (w 0x1ddc3cf877311ca 0x2e2c20e814110ea 0x35c421e8431086e 0x50443a877311ca) (w 0x10c421b8b8b083a 0x19744154b8b887a 0x3a9e2bc84f09b83 0x1f4a755c5a10fa5))) (q (q (w 0x38a43074ead8b3a 0x1ae432787070e96 0x1d2c2244e299ac2 0x3abe0a08a5e8893) (w 0x1052203c4071055 0xadc22c8239005a 0x3342758c82b0be6 0x35f46cf4cd189a2)) (q (w 0x1c5449e4d9f9256 0x367e39181411b3e 0x24dc21684d90e85 0x1d0e123872b0f1a) (w 0xb22759c12d09e9 0x345c542c9913e 0x291c0098eb590aa 0x172c2cf8eb78982)))) (q (q (q (w 0x1b9275cc5c51106 0x17ac4c14ebb8c96 0x117c67487348bd7 0x13cc27c8a830e12) (w 0x1a439382509307 0x1f040b7425180e2 0x9be3f7826e9507 0x33a62c883c50a19)) (q (w 0x2da235dc3e50d75 0x3af60a68b698492 0x39225b3c2ed16cd 0xed43384e498072) (w 0x3ac24280e29d7f 0x3afe75f8d4c9d83 0x1cac12483c915cd 0x93c71181749d87))) (q (q (w 0x15d47494e2380d2 0x3a4e2e285c90ad6 0x14642a384871cb9 0x146a762c4e11166) (w 0x1502763c489091a 0x1fbc5ba454180f6 0x15cc00647ef80f6 0xf945d74ec98b06)) (q (w 0x3b2e2e78830975f 0x71a766c5751b9d 0xbfa07fc0f701fe 0x69a767c11506ce) (w 0x139443f454b8a96 0x3b461af893690ff 0x10561f180850829 0x1052769c3b510fd))))))) (q (q (q (q (q (q (w 0x19046d34415899e 0x92416583249dab 0x8647654ed785da 0x3b662ce80be9d97) (w 0x32da08ec5d30239 0xf7c1384cb78a5a 0x3ace1db8eb284e3 0x2bea76dc57309e5)) (q (w 0x18842e788af0492 0x2bec1d48e0c95f7 0x3b7639482ed17ee 0x13ca76fc1290ec9) (w 0xdf2770c4e5024a 0x3ec1cf4ee386e2 0x1a7c6e94ee5806a 0x1a5c32d86e69ba7))) (q (q (w 0x2d362938b4c9dcf 0x3ba621784390b11 0xa4614883d90019 0x18ec71c80db1371) (w 0x115c5d04eeb8d86 0x3bbe2a384811ddb 0x2e825c6c3bb1719 0x12f45d04ef18ad6)) (q (w 0x15d45d04ef3898e 0x57c0ae88bc9deb 0x3be659f86169def 0x19ba77dc1bd1395) (w 0x2e846528a6507ca 0xe04494855d0ae2 0x1cd41a788f30536 0x3bec27089cb0e72)))) (q (q (q (w 0x1722494c9cb18fa 0x4e277dc3890906 0x2e940614efd8012 0x34d463d8ac89dff) (w 0x3c06270858509e2 0x2e8241cc1f91071 0x2e82781c4bb098a 0x1d2c7794f058afa)) (q (w 0x172c2ce8f029e0f 0x2f9c77a4f098b8a 0x3c26784856b1e12 0x15e46c64f0b8712) (w 0x3c3e2b58ef29e1b 0x3c1e3b88f070b91 0x167c5d08ef30401 0x81478385a50403))) (q (q (w 0x136c3a18cfc9e0f 0xf141d485d9042a 0x11d41378a7d0f82 0x79c746844314fe) (w 0x16942cf89631742 0x1ec4e189b50b16 0x1c6c0a685270e56 0x151423f8d3a88eb)) (q (w 0x258c22b81e709aa 0xe2438385c90b8a 0x26fc39c84750ee2 0x264c0a689c10382) (w 0x1ec1f989290a4e 0xb5c6b889230c7e 0x17664e38f071202 0x17242e2847f1dd9))))) (q (q (q (q (w 0x1d2c28a87390712 0x1d0e2d1877114e6 0x1d0c25685d91375 0x17664e38f071202) (w 0x1f2c67f8f0d1289 0xb5c23a86d3118e 0x38fc0a68527095a 0x7044df868704ba)) (q (w 0x35c449189931382 0x3c3c2e244759252 0x81410082050b92 0x1afc4e384751202) (w 0x248c4c989c10d72 0x32cc74042019ae2 0x11d62d187091b52 0x1b02369c3890b91))) (q (q (w 0x1cd439c84751df6 0x135223ac5a30ea6 0x172464d8ef308ae 0xe2435f86090b8a) (w 0x1ce4785834f0cde 0x18263a185a30e6a 0x2074463c30d12c5 0x2a9c4e085391152)) (q (w 0x26fc3048d91132e 0x1ac44d98d711246 0x19ac23a46098e86 0x11d63a186090382) (w 0x2e62304c777138d 0x24a23a1c5bb1082 0x186c1d548418eee 0x32ce42089c88757)))) (q (q (q (w 0x26fa6d4c7391391 0x18fc31989b90ea6 0x264c0e089c09c7f 0x26ec5e487531372) (w 0x248c1a789970fce 0x3bb64e48da906a2 0x24da779c1e70a19 0x32e43b08efb85e6)) (q (w 0x15143e0821b14da 0x1d40f38e8d04de 0x3c1e0a6872b05ae 0x3c2e18f8efb1971) (w 0x1c0410d8dc90a75 0x1cac65c87611e16 0x13344dc4761829a 0x3726030807b01d6))) (q (q (w 0x69c354800b1be9 0x7440e3856f0afa 0x1d8412f8b90834f 0x2254536831f1972) (w 0x42c0b987c30f82 0x240405b8dc9034e 0xa6c4b1829d1e0e 0x270c4da8381070e)) (q (w 0x5343958bc90e9a 0x1f9c4dd83511246 0xd3c4cb8e3f03fa 0x26fc343871b1b52) (w 0x1b0c65989bd1dda 0x3ae20d3c9c91252 0x26e44de857903fa 0x1b0c0d385270a46)))))) (q (q (q (q (q (w 0x36a41a889231376 0x3c142e541a79392 0x34a426585a50b3e 0x264c3ff89c084bf) (w 0x2f240fe825f1372 0xd3c4cb87e71376 0x27246d483511246 0x73212fc1a7138e)) (q (w 0x16ac15e83890aa2 0x255c36f8eef0902 0x192c2e988251d76 0x1435c87bd0332) (w 0x383a2b7c9290e9a 0x15bc4e0857d9326 0x26ec0d389c704be 0x265c1a889230fce))) (q (q (w 0x27245e48da9069e 0x97e53688c6834f 0x66432588eb1781 0x383a2b7c6b90f7a) (w 0x1ec2a245ab8a5a 0x92457a87619372 0x15bc4e08bc9028a 0x26f42d5896303d2)) (q (w 0x1ef64e481a708ea 0x27243de87e70e71 0x37622dcc9c90b72 0x16e44918e990332) (w 0x69c23a89bd0c12 0x258a0d3c9c91252 0x21044de45b9828a 0x1d823dec9c908ea)))) (q (q (q (w 0x7bc5e48af50b72 0x248c2d581a7128a 0x92423a89bd06a2 0x15bc4e0834f132e) (w 0x36a43f387bd138e 0x15f449141a79392 0xd3c1a887e7132e 0x1ffc4e08bc90e72)) (q (w 0x11d60d389bb1392 0x2f242ec86b10401 0x1f9c23a81a71376 0x69e4e4834f132e) (w 0x151c2ba85a51741 0x8142668eb90b92 0x240416b8d148403 0x2f2412f87eb0402))) (q (q (w 0x92423a89c71c7e 0x69c4dc8aa71382 0x265c3f38d711246 0x1ce44de89c9069e) (w 0x11d44e387771392 0x35b20d3c9c91252 0x130c67d42018216 0x26f45768f0884bf)) (q (w 0x2e741d88ba088eb 0x9c62708baf04e2 0x176c1328abb1de1 0x9c627082711c5e) (w 0x3b622b7ce9f1741 0x22f42b7856b1a36 0x2ebc4cb86131c9e 0x37cc63286410ba6))))) (q (q (q (q (w 0x186427082711372 0x145c2a7871284e3 0x1c4a2a7c0f701f6 0x13d42a48ec50202) (w 0x174c270854f09e6 0x16ae34b81508afb 0x1aec5d085d99cba 0x184c72788bd0afa)) (q (w 0x18ec2e98997138e 0x18644dc8df30c82 0xf7c77784108c27 0x1dd44e5476181b6) (w 0x1d8471c82651cd2 0x186430983b50bb6 0x2e1c1d88bc08c27 0x2f023b0c3df01b6))) (q (q (w 0x302c06d87610986 0x184c63289fb1c5e 0x2ebc2ce856e81b7 0x271c71c89fb1dd6) (w 0x138406d89bd04e2 0x9c6005857c81b7 0x145a2b7c7791379 0x1a43c1457d9782)) (q (w 0x2c6c4e5406980e2 0x3bbc2bb89bd0eea 0xfaa038ce690906 0x3194309c2cd1d36) (w 0x2e745d047619be6 0x1dcc4e547bd896a 0x271a3f3c9c700e2 0x15ac78148418ee6)))) (q (q (q (w 0x1dd44de47e78fce 0x1c603889cb0fce 0x11fc3f3ca7314c9 0x1a640a848bd8906) (w 0xed43868dc0918f 0x1c40d349b59a9a 0x10e42ce868c80e3 0x26fe2d188aa8b3b)) (q (w 0x31f24e0c0951a05 0x15bc63e8bdf1952 0x15be3a689291392 0x154e3a38e690aa5) (w 0x16a42b789c7035e 0x2c6a0d7c55318fa 0x190c35d456f8b52 0x172403885c48d77))) (q (q (w 0x27ee1f485189387 0x1e0604583dd0f01 0x2fd2574c3b515d1 0x4b45fc4b87825a) (w 0x2f062d189c29723 0x1dd43b98475138d 0x9844e34475834e 0xba40754bc98ef2)) (q (w 0x2f247344bdf83fe 0x272c6c98d35137a 0x69c77b84e108ea 0x2fd660989bc88eb) (w 0x11d45fa4bf98ef2 0x2d742be4bf589c2 0x271c5fa87751396 0x69c23a84e117f2)))))))) (q (q (q (q (q (q (q (w 0x2c4c07b839e88eb 0x3bf22bec1051ace 0xdc2ab4bf5801e 0x7cc66e403789e2) (w 0x26f40f4896297f3 0x11d449181df1782 0x38a422a84d49817 0x29fc0858c4b09f2)) (q (w 0x3a8c29880771796 0xf0c39689231372 0x312e480849508fe 0x2e84632c74b0d81) (w 0x312c26087bd0996 0x4ec2e1847f040a 0x168c08289c30fa6 0x36c23a84e11826))) (q (q (w 0x2b6a3decc0b034e 0x302e2708d350afa 0x1ef4625c56b1de9 0x11d4491852f137a) (w 0x1822659c4e1194a 0x26f40d789cb15ea 0x32cc4e48c0b1896 0x69a0d7c4e1194a)) (q (w 0x248c0d789b90a62 0x14bc4c341af88ea 0x182664386e488eb 0xa6a282c46b0a09) (w 0xc423342af855e 0x119e74481728063 0x26ec4968115129d 0x26e467f8900930f)))) (q (q (q (w 0x1dcc49c4901822a 0x26762fe899c990f 0x1e0a00ec01d0759 0x2c3a09ec13d0286) (w 0x49418b414389d6 0x17dc5b7839c875b 0x21e65c5887889d7 0x183a275c4eb046e)) (q (w 0x282a587c39f0d72 0x30f45148d7d0a62 0x1a9611986a49967 0x112635f84490021) (w 0x28d466ec7731471 0x296a67fca8b19f7 0x39742f94d039cee 0x13c42b98bf49a2b))) (q (q (w 0x47268dc4e309ea 0x174c72e8d151b1e 0x15d4431411d8c8a 0xed44634d6d8ad6) (w 0xec4261841a918f 0x330e1028cc29b1f 0x1e0a635c33318d5 0x13ca63bcc771c22)) (q (w 0x249c54a4da98b06 0x1462493c721034a 0x15d44724dc187da 0x38b46774dc98ad6) (w 0x335e2bb8cd699df 0x39e26f9c6491c9d 0xaac0574df5968a 0xaae2cf856c815f))))) (q (q (q (q (w 0xa222b6c1691965 0xdb46374289865a 0x2f162ba8bc498df 0x264a659c72b1a91) (w 0x4dc61349938666 0x139e2738eac984f 0x105212fc65904bd 0x169470c44158c9a)) (q (w 0x22f62d488bc9a93 0x3202555c72b1555 0x1c9c6b44c818e56 0x181e39086069ad3) (w 0x2d32109c71d0425 0x1ca457d4b4d8c5a 0x383e19f8ed495f7 0x2fe23f3c5a90fcd))) (q (q (w 0x148c6354bf98a5a 0x3be17680ee98d7 0x2c524bec33312f9 0x1ca44c54b15865a) (w 0x1b1612e86c49317 0x141229ec32f0a79 0xcb476e45058e4e 0x150631685409c33)) (q (w 0x32ea716c6211d95 0x1ca46234cbb8e46 0xb1639382c4988f 0x243a70ac7191c29) (w 0x14b4674490f829a 0x38e63168ec299d3 0x33ca233c16908cd 0x1c9c5734cf39aaa)))) (q (q (q (w 0x32563948c9495cf 0x388a067c531019d 0x1ec1284e238292 0x2fb60f18bec84a3) (w 0x27ca71fcc9d07dd 0x187401f4397872e 0x1f6393807c807f 0x27ce50d86291499)) (q (w 0x393e526861d1485 0x39a64e8862913b1 0x39de4d8863d14b9 0x24f273cc6231499) (w 0x39e452e4c87990e 0x174c685829a9cf3 0x16ae1d985aa9a17 0x26c2596c74b1659))) (q (q (w 0x26aa744ca430c6e 0x6641494b039606 0x124e25d84929d33 0x3ab650d863b14b9) (w 0x3aee50d86411361 0x3b0e51688af145d 0xbb4197871d0605 0x1c741b38a909d8b)) (q (w 0x5740af88b69523 0x12f42638e029d97 0x3b5605b81cc9c07 0x2bfa76ec5a30fa5) (w 0xb946ef4aff8246 0x3bae0a089b09bbf 0x203a776cd711279 0x9245cb48019002)))))) (q (q (q (q (q (w 0x70452e8c39149a 0xcbc10c8a430cd6 0x3bc645e85c89ddf 0x15ac59188bd0da5) (w 0x168c60587390aea 0x24a641a89289deb 0x172277bc5a31789 0x26c277ec5c508ae)) (q (w 0x1c1c69d4f0596c6 0x3bd677a8a2a9e0f 0x204e5cb8813063d 0x138472e8e9d1645) (w 0x3bbc5218cc30b3a 0x20643bf854116ea 0x272c1768cf5064a 0x1ec4c98a2b106a))) (q (q (w 0x35c449e817907e6 0x3c1412487290bfa 0x1d1408b80ee9d3b 0x22943bf881515c6) (w 0x3c261928eef9032 0x1d4c521892905da 0x1ca46b8893d02f2 0x3a7450d8f050492)) (q (w 0x3a766b8893d19ea 0x3c2e74e8aa71499 0x13e422a84e31cbd 0x15e42e5888309e6) (w 0x42c08a895d03fa 0x3bd42938b669cbf 0x290c10c871f1cbe 0x29340bc81c11252)))) (q (q (q (w 0x3c147858a1b1d3a 0x2bf25b3cd71127a 0x2d9c4f14e5f89a2 0x3a761df8b8e96cf) (w 0x3bd62988a8f1435 0x1df2782cdc71725 0x8c3c987e11912 0x322644a85cf183a)) (q (w 0xfbe007819b07dd 0xc5c771c6591dc5 0x272c11b83b91a86 0x25741ee811510ea) (w 0x15e4388870d1646 0x2e341f78d4d0ad6 0x17e21f7c10b1b4a 0x1c3458b83171dc6))) (q (q (w 0x2b5454782370e22 0x350e1da887f10ea 0x3b8e271856b1a39 0x39e433086ab1361) (w 0x14a42fe88d30836 0x297c7718b33076a 0x2a144e546ab96ce 0x1f042178a6d1a86)) (q (w 0x184028897f07e2 0x1c9c2fe83ef0d56 0x28ac5b38a5f029a 0x360c39943ef8786) (w 0x2e4c6a1ce4f0d57 0x1c9c2fe83c307de 0x2d9c52f83370a52 0x17f46a143ef9456))))) (q (q (q (q (w 0xcdc3938b930a52 0x2de26a1cb6714be 0x15ac27185c503be 0x167c5b38a5f066e) (w 0x17f4727814d1666 0x297c3938b930a52 0x167c2e14b7996ce 0xc7a785cb790ad6)) (q (w 0x273c4d88f0f8492 0x17240ef80f100c2 0x1ccc470881d029a 0x2e4c29485fd1c9e) (w 0x2d9c52f83370e4e 0x97464449cf96f2 0x104c20c83a50cda 0x34bc0788e1500c2))) (q (q (w 0x238440e88d70bfa 0x1722644c3370e66 0x15e44ae8c8903be 0x2de41e8814d140e) (w 0x2e4c2948a43139e 0x297c72783370e4e 0x2de42e185fd16ce 0x104c3448acc939f)) (q (w 0x3c474a80610736 0x235c44a88e10f96 0x2b3639385290e66 0xe6c00d802312fd) (w 0x173c2f085dd0d12 0x235c44a88e10f96 0xcdc39385290e66 0x42c3b2895c8037)))) (q (q (q (w 0x18448c897f03da 0x6c1d28413102e 0x23843e58a57159a 0x13646598b791a86) (w 0x2354432814d0a12 0x14a42fe8e4f0e66 0x26c419b87271726 0x297c4e7858b132a)) (q (w 0x2c8a00dca4316ce 0x10441d88b03091a 0x26c400d8a5d0cce 0x3c2c4e7858b132a) (w 0x2d9c52f8a4316f2 0x8e40e831e8037 0x1c9c657448d91c2 0x297c29483370492))) (q (q (w 0x2b022f0c14d16ce 0xc9440c877f0d96 0x92462385e10dde 0x198432c89b114ba) (w 0x104c20880610c32 0x6c1da8ee31666 0x297c294833707de 0x28ac0a6872716ce)) (q (w 0x1bbc288886a8037 0x28f414243ef8dda 0x272a2f0c341045e 0x1b2e38c8b93045e) (w 0x272c2f0865b1515 0x32ba3b2c7191726 0x53419b872507de 0x1d942888be087df))))))) (q (q (q (q (q (q (w 0x53419b83ef0482 0x196c2f043ef9362 0x144638c8b931396 0x1d9604e8b1d1ae5) (w 0x205e12487291701 0xb9c4f786990535 0xfae1f5887a90d7 0x9d243dcc6b1231)) (q (w 0x1d944f84095812a 0x622093c347024e 0x2efc18942759ae6 0x3aec63687428ecb) (w 0xe942ac80891436 0x2e1c60c8a9910ea 0x164c3b2871105ee 0x77c0ff891912f6))) (q (q (w 0x14844d881870312 0x25fe0938c071472 0x25fc4e7c1c914bd 0xed45fe8a4292ff) (w 0x4ec4d8839913c6 0x25ec2c989cf0a42 0x80c51c812712fe 0x2f8c2dd4ac1870a)) (q (w 0x21945ab88851732 0x15643a14acd90d2 0x135c60c8a99074a 0x3aec6368acd0a12) (w 0x1c8c2908ac11436 0x24644bd8593139e 0x77c10181ff1472 0x25fc09d81271362)))) (q (q (q (w 0x49c5df8cea824f 0x2c9c3c58ab6824f 0x8e23a1c3310e32 0x393404888751da6) (w 0x3a241da8415118e 0x18ac5268e771d76 0x18641da841b1362 0x39dc75d84cf1d12)) (q (w 0x138c01a8d4c8123 0x12dc1f18b2310ea 0x1c1404a841b082e 0x10562d583b51c9a) (w 0x28e40f980f913c5 0xed40a884cb0dae 0x24448c8075067e 0x293420a893d0a52))) (q (q (w 0x3a2475d89b10c56 0x25ea0a8c6191cee 0xcfc16683c30dea 0x24f4048891900ea) (w 0x26c43158a4d082a 0x186473b8e891d76 0x3b8c2de8b228123 0x16ac0a880911472)) (q (w 0x3a2473b8619076a 0x26c43158a4d1d76 0xf7c2e98ddc8123 0x18ac52680911456) (w 0x26c430c8e891d76 0x57c0ae88748123 0x4bc10189e482a3 0x28aa0f9c3431472))))) (q (q (q (q (w 0x6345ea8151024e 0x61e1a1812f030e 0x6246bd84250129 0x2e6a04ac343025e) (w 0xbc14780a30a8e 0x28ac6cc8c2909c2 0x16b40ff81f512fe 0x4bc0c4818703e6)) (q (w 0x9d2017c0950686 0xbc0978347163a 0xe1469f402f812a 0x49c5158c2902be) (w 0x61c017817d025e 0x2560af8856805f 0x90412486811499 0xaf423286ae824f))) (q (q (w 0x61e3ba81a682fb 0x61c4e58bc90aa5 0x398c2014187834e 0x22e445d87b300d2) (w 0x2b0c4e141f38d6e 0x61c63e42759d9a 0x1dcc0d341879396 0x105637f8cc4868f)) (q (w 0x9aa1acc3c506b1 0x331410d85cd1a76 0x2dc4191421b8c72 0x11963958a6d10ca) (w 0x172a1dec3bd09f1 0x2c0b04553898e 0x13842be80c28b7b 0x19c40168b168deb)))) (q (q (q (w 0x1cb40d3478b8e1a 0x1ece3058612834f 0xa7a161c6410585 0xf0c10d429f80e6) (w 0x271a039c29f00e6 0x86e63e89cb068e 0x14a44dd85a3035d 0x260474a839a835f)) (q (w 0x164c0f48a61028e 0xd1e0a38506853f 0x27244de8775030d 0x193c1494187834e) (w 0x9d40c3439b85ce 0x168c65e89ba84eb 0x215e0c389b30b16 0x279a45cc04f04b5))) (q (q (w 0x26cc0d389c9066e 0x272c54989cc918f 0x69c4e487150e2e 0x6bc4e4497f830e) (w 0x24020d7c187034e 0x34bc4a288db0f96 0x7f41028c4b11c2 0x138439985b903be)) (q (w 0x1c9406d8bc10f7a 0x69c4e48337030e 0x76206dc1af1366 0x124c3ae80c50356) (w 0x235c1e187df11ce 0x1ccc65d8d8311c2 0x186439f868503c2 0x1b943b886e312c6)))))) (q (q (q (q (q (w 0x1af42d289450332 0x15640388c4b0af2 0x272419b81870e4a 0x6bc361897f034e) (w 0x3c2038c9b3029a 0x77c10286191b86 0x171c0cc86e51372 0x12ec35e85a51a4a)) (q (w 0x272419b81870e4a 0x1b0c4bf89b3034e 0x38a44cb40c5835e 0x2a8c4dc88c700f6) (w 0x3c442b81af030e 0x53463e89cb00e2 0x1ccc46a80db1376 0x1b0c4bf81af066e))) (q (q (w 0x69c4e489b30e4a 0x124e34f829a8357 0x1ae47818ba10dc6 0x2b2c4638199165a) (w 0x1c9439981ab03be 0x3140d78337030e 0x272463e89cb00e2 0x36c4dd814d034e)) (q (w 0x6ae4d986c312fe 0x6be0d387611391 0xec47178b1f11dd 0x2a8c2cf8ba10842) (w 0x6ac30c81af0996 0x5340c38071018a 0x31f44e589b31376 0x2724361897f01b6)))) (q (q (q (w 0x2bb413a4071834e 0x61c2d680711246 0x1dc0f380f080e3 0x27240388840818b) (w 0x1c410d41ab834e 0x6be21c8c6480e3 0x6f44918c6101b5 0x272c0c380710692)) (q (w 0x1c60d389c90356 0xc8202bc48b00ad 0x2f9206dc243103a 0x15ac20f41878b4a) (w 0x6ae1a18a24834f 0x15ac10dc5a50839 0xaac20e42758b92 0x27342e5888308b2))) (q (q (w 0x32e44b642ab8aee 0x28ac1558a1c8693 0xaae51387790ee6 0x1c2245c5a51a6d) (w 0x373c15541ab8356 0x122c20f841c8b73 0x10722dcc2ab0b72 0x12ec22b841d8ad6)) (q (w 0x9d62ba82748b8f 0x9d23b0c3671c11 0x9d615585b90b8e 0x25b22dcc199037d) (w 0x190c30845c7861a 0x34e23dec6b90ba6 0x1c2420c56b0b3e 0x34c430348579096))))) (q (q (q (q (w 0x3a4438748c7861a 0x1dd44798a2a91b7 0x9d61558275143a 0x396c50e42ab94ea) (w 0xaae1558a270ef2 0xc4463782331d1d 0x343465c807105d6 0x1f0c3e08ae314da)) (q (w 0x1c543968d2f02e2 0x3a62477c145066e 0x171a480c4cb0c9a 0x200e4e980751006) (w 0x1dbc34f841d1545 0x26846808c530d7a 0x15b44808a211006 0x1dcc513872d11de))) (q (q (w 0xe241c282051216 0xcdc558829b0716 0x253c4b689d3028a 0x2bbc4968a1d03fa) (w 0x77c1558a2b0eea 0x924510441d84ea 0x15b43bf890104d6 0x3a3c1a480f11032)) (q (w 0x84411982eb00ea 0x262418c83131342 0x51420e810b130e 0xa6c4e98ab1066e) (w 0x77c39683850712 0x24b43b98a270e2a 0x242c4b681fd15de 0x28ac3ba8a1d040a)))) (q (q (q (w 0x1c21a4c2750556 0x167c10d441d86e2 0x534120831e8437 0x2932401c8e1103a) (w 0x19843248a1b07f6 0xcdc29488030bc2 0xcdc399802f127a 0xbc49e85290e46)) (q (w 0x4944db48038282 0x1784146804f10ea 0x28f44018619184e 0x200e1a08141045e) (w 0x212c4c48ad30ac5 0xb9c58088ef8682 0xd047278a0918ce 0x248c1f78a389247))) (q (q (w 0x97427d88030036 0x504017893d0a52 0x6e0a08a4d13c6 0x6c5c986610bc1) (w 0x1b24300401b8282 0x21a45ab88a50806 0x29744f180610b0e 0x1bb436585111712)) (q (w 0x24f429487230dd6 0x286c1e489f3005e 0xfbe0a08a4d0036 0x14460a0880313c5) (w 0x13643c18e5503e5 0x142c3c284771c42 0x21942f188450a0e 0x235c46a88df112a))))))))) (q (q (q (q (q (q (q (q (w 0xf441628733049a 0x290c4f1814d066e 0x27cc1e483ef0a22 0x1c8c526801b1436) (w 0x24f42948a0714ae 0x178200dc141005e 0x23ba1f7c01b0c92 0xf2452685e184ae)) (q (w 0x1bb41f7824116c2 0x53429485110dde 0x504017893d066e 0x180665d897a8a23) (w 0x2e4c017893d066e 0x4d44ae810b1246 0x2572364c1411312 0x262408581350c02))) (q (q (w 0x17841f789231726 0xbc49e89e3066e 0x34b450d43ef8282 0x23bc364804f0a22) (w 0x278c1f7801b0282 0x4942b1401b8282 0x237c5a5873287df 0x1c943e087c914da)) (q (w 0x158e0f0897a8a23 0x53429485111c26 0x158c0b845e18666 0x78428881708ac7) (w 0x1806199897b028a 0x2c8a364c02f127a 0xf845468abb140a 0x14bc2988a391436)))) (q (q (q (w 0x178451584e10d92 0x42c09a83ef12ba 0x28e2364c02f127a 0x28ac270852f1dba) (w 0x42c09a895d0bc2 0x1d941f7802f127a 0x1b2e4d889e30122 0x4ec36585110ac5)) (q (w 0x42c09a86c912ba 0x26c44f183330eca 0x158e048802f127a 0xbc49e810b0c01) (w 0x1ccc7828a1a8c03 0x29b40ba88d500f6 0x5140f08cb90a22 0x25ec364c7250666))) (q (q (w 0x1806017893d0c02 0xc645bf82330535 0x257418e81351472 0x24f427d8601100a) (w 0x8145db4601805e 0x3a3414d8a391232 0xbc49e897b0b26 0x17844ae46cb9456)) (q (w 0x1424365810b026a 0x1e3c46a87330dda 0xc8c288881b14da 0xccc3008a2b029a) (w 0x1786392802f127a 0x139c7558abb0021 0x14a451c8a1b1456 0x24f42f0852f0a62))))) (q (q (q (q (w 0x3bd449e45e1805e 0x32e44bd4601805e 0x1bae017893d0666 0x1b2413a86cb0a11) (w 0x25ec4028385028a 0x1bb45c982370632 0x1f243c788d50e66 0x1804375881b14da)) (q (w 0xbdc2f083ef10ea 0xccc2b182eb0e22 0x244017893d1362 0x4213ac9e30e4a) (w 0x36ea2b1c4e71d56 0x16a464945e189c2 0x1b262ba83bc8c03 0x3bea365c15f13f5))) (q (q (w 0x72403846eb85ea 0x1d961a28a248393 0x2922401c83500e1 0x334c42a4805954e) (w 0x169c0d748359c76 0x3bbc33b897691df 0xcbc17687290492 0x364440289ad13be)) (q (w 0x285c49c8753147e 0x3c22402c8031ae2 0x12942dd49238492 0x3bbc33b896a928b) (w 0x283c17687290492 0xcac4e88a11133e 0x1ce43ff86650cae 0x214c40288030e6a)))) (q (q (q (w 0x201457a8d71100a 0x214e0f3816c900b 0x45454881451001 0x8144a6896b119a) (w 0x258e17681df03fa 0x248a4bfc1411279 0x248e176832f0e52 0x15dc6548d2710a9)) (q (w 0x381c28849978d3a 0x26ce4df81bd168e 0x7a469781bd1c0d 0x1c6439289b3146a) (w 0x289c4bb81450662 0x333456d49b38282 0x265c51a49b78216 0x289c4db89b30a5e))) (q (q (w 0x329442a49978282 0x168c27088ef178a 0x14bc51389b3946a 0x67456b49b98a52) (w 0x26ca0cec74b0b4e 0x24524d9c9971516 0x162c4ddc5c9099a 0x26142ff81df03da)) (q (w 0x34341b38807123e 0xbb41988725022a 0x130471d49bd829a 0x7f42bc85cb0b8a) (w 0x2a2c51a89bd12b2 0x29744dc89b3144e 0x296c50b8a49132e 0x169c42a4997900a)))))) (q (q (q (q (q (w 0x1f045368cb89367 0x25dc0a281e902e2 0x2a2c0a08a27136e 0x296c19887250a5e) (w 0x391a4dbc2ed100a 0x361451385a30fca 0x26ea3f2c5fd0282 0x1f246a081df03da)) (q (w 0x3c344ac8d0d101e 0xd9c4ac49b98662 0x42c0ef81fd130a 0xec42ba84f90b96) (w 0x14a44dc8e3b0982 0x29747418a27029a 0x296c4db8a350fca 0x1f964cb8a17100a))) (q (q (w 0x265e4028a8b14b5 0x13845898ca51365 0x3b1c3f349b39952 0x2fe2d380be936f) (w 0x265c0a089b3144d 0x32a451349b3942e 0x17b442a49b98282 0x5045138c9b1372)) (q (w 0xf6428986c09373 0x1d1c4d989b907be 0x285c4cb8141144e 0x1b062b58d388a27) (w 0x20d24cbc8411271 0x265c41aca3517ba 0x24e42898a350406 0x2b12289ca170fca)))) (q (q (q (w 0x25443c49978aea 0x21e204ac12b023e 0x1f5461d8425179e 0x1c41a182030256) (w 0x16b40d38834823f 0x42c53c412b942e 0xec45e284f90b16 0xe245aa41a78aea)) (q (w 0x2154692829b09da 0x289c29481a71c76 0x1c4426b84e109c6 0x5140ef83370e4a) (w 0x1d4078442592ee 0x26244d68309106b 0xf7420843099a9a 0x32ec43c86191367))) (q (q (w 0xc24085812509de 0x1c546528a270a52 0x17042b58a5d10aa 0x7f44ac81df0aee) (w 0x2a3c102891512ee 0x6ec1f343099576 0x349427988790022 0x2a3c71d83091dc2)) (q (w 0x1c439284251576 0x24e44bb8145066e 0x285c289812b023e 0x2a2a08fc80514b6) (w 0x47c51a8a270282 0x2972095c80514b6 0x2520ddc1410eea 0x34fc5c740958686))))) (q (q (q (q (w 0x26b40de8a9e8613 0x13ec52d8a8b173e 0x285c04a8939066e 0x144c038880514b6) (w 0x256095811f146a 0x1f2c57b803f00fd 0x2354089810d0b9e 0x3c46978a4911c2)) (q (w 0x285c30c86550e66 0xfe38b825d13fe 0x28fc01f87e91bbd 0x34b419b852f028a) (w 0x7e404d893912b2 0x1c9450b80d703fe 0x47c51a880514b6 0xd0404a81df12ee))) (q (q (w 0x262201fc51300e2 0x10960b48207026a 0x285c2128c3b1271 0x144c0388095023e) (w 0x6f4545403f807e 0x26b419a84fb153e 0x1f546e3409594b6 0x1c451a80951272)) (q (w 0x1fa66398318884b 0xdc455e8aa50faa 0xd0c51a8a5b1516 0x1fa455247d580e2) (w 0x1f521b8c371157a 0xfc04a8939084a 0x1c408f8a350256 0x277c50b88050a26)))) (q (q (q (w 0x25623186ae807f 0x288208fc3d90bcd 0x374a095c7230e42 0x336c47c442585c2) (w 0x144e0a38e7102ea 0x179e2e485470b95 0x1f562738a8d0021 0x4123f4c2e91d2d)) (q (w 0x128c64c48559c7e 0x73c384855509ee 0x28ac00d8274839f 0x9d6017893c8037) (w 0x1b8a155c1410555 0x50450e44a38332 0x23e62258b208aab 0x110460e844b0039))) (q (q (w 0x26ee2258c1a9373 0x896181810f0449 0x27524decb671471 0x2b7c4a349c38eee) (w 0x29424e3c10b022a 0x172c5c58d3509c6 0x2d244ea857915fe 0x251c0b3803d008e)) (q (w 0x3b3c1c18903190a 0x1e644228b7504aa 0x177c44e889b0fe2 0x18cc4ed80710432) (w 0x1ec38d86870656 0x11e4eb83451332 0x21f4441855315b9 0xff448183a5040a))))))) (q (q (q (q (q (q (w 0x1d7444c82550ab2 0x27dc408880d0fda 0x18cc1b381151522 0x59e10c871b0d0e) (w 0x154c48181e714f9 0x25944e98add064e 0x162c44185a30b3e 0x251c0fe85791e1a)) (q (w 0x270c4eb807102ce 0x1bcc37c86ff068a 0x26642fe80470e02 0x7044ef832b0de2) (w 0x11c55389d0808f 0x361c187845c808f 0x2a7c4ea85eb0bc2 0x1f0a0b3c9d30656))) (q (q (w 0x7bc0bb85b315d6 0x3c044ea89470a5a 0x1c40bf8219138e 0x1ec4e984e102ce) (w 0x18cc55389d10282 0x275c4ef86f11332 0x11c4f1832b0382 0x1afc1f287e6808f)) (q (w 0x11c1a8892482cf 0x2d443a240478e72 0x25ec0f48cb6861f 0x1d540e7445d9436) (w 0xddc2c288a31592 0x17860858a2b130e 0x143a3aac1411341 0x71a3f3c39707ea)))) (q (q (q (w 0x1ffc02341c78a96 0xde61bc81d0808f 0x34d22a5cb091049 0x192c5b248119d92) (w 0x21f615d86ae904b 0x20c21d6c2f70759 0x39aa44dc2ed0432 0x351c62e458d8b1a)) (q (w 0x25f24c3c2190e8a 0xd9c2c7497d8a4e 0xef22c7c71f0d0e 0x141a1dec00d1d92) (w 0x21e20acc1590796 0x35c449c43cb82be 0x7366b281cc9387 0x55c37983a90fcd))) (q (q (w 0x34642c5891d125a 0x1bfc3ae85590b8a 0xff42ef83a50df2 0x1e64432889911da) (w 0x24d45fb8807101a 0x86417686870e36 0x2fc422d81cc8de7 0x3c3444185cb0b3e)) (q (w 0xd9c48d857915fe 0x354c02386f306b6 0xd1403886f11242 0xd9c58a41cd8e72) (w 0x7f44668c351236 0xd1403881cd040a 0x2484498892b0e72 0x186437880471ae2))))) (q (q (q (q (w 0x2c9432886450c96 0x73639a864b1386 0x2a9c39a86450719 0x7344de8d71125e) (w 0xe365a98c5c839b 0xc19186eb063d 0x1afc23f8ef88ca3 0xf2e1e588b28de7)) (q (w 0x1e6406d8c811cf5 0x1f9e1768003103a 0x3b42184c30900e1 0xc044e3c00306ca) (w 0x272e3bb81cc9393 0xf2e1e5815d1165 0x24f2425c84b13b9 0x10cc08e48b38eee))) (q (q (w 0x112617c811d8892 0x24f44e587b31271 0x13ec1f98d710282 0x1a144748814939f) (w 0x1ae436f8cb50b9a 0x1c6c31c8199000a 0x11c73f8141127a 0x273c49880710432)) (q (w 0x163788d711242 0x14474c7771271 0x35c40a0893d039a 0x1432588e8800b) (w 0x35c40a0893d039a 0x1441288e8800b 0x7346b88141127a 0x35c44e58938800b)))) (q (q (q (w 0x15745a08c8a839b 0x24b427089c51c8e 0x7346b8893d000a 0x2a9c49540058ffe) (w 0x3b6a002cd71000a 0x4bc03841cd89c6 0x20960a68bcc825f 0x130425a8a471be1)) (q (w 0x162c0ef8a7a8983 0x36e2474c5c30b96 0x272e65681371c92 0x273e00980111d69) (w 0x26922a9c1fb0aa5 0x279641189ad0c62 0x28aa2b7c6bf0add 0xd624f3ca270eee))) (q (q (w 0xd662c883c514d2 0x11722c8c13500e1 0x446f849ff828a 0x246f983ea940b) (w 0x1f240b94a3d8ba6 0x1ec1874a519036 0x1d140b58324861f 0x1fb43f58ae314da)) (q (w 0x1ec19782ed16ea 0x29a66f7874482d7 0x2b2416c813318f5 0x1ffc1bb8aa71306) (w 0x1216cc5d70b0a 0x16044e74983997e 0x59c7238a758ae2 0xc3a53dc7ff14f3)))))) (q (q (q (q (q (w 0x282c2f089a10a5a 0xbb43788aa714f6 0x5043a68047065e 0x140b4880305f6) (w 0xb644c185d70ffe 0x17861978a7085b3 0x2a9c0bf8a791439 0x200c17d81410e72)) (q (w 0xb6616c85d70ffe 0x5040e08a79143d 0x29a216cc2d90ffe 0xc924c1c11700de) (w 0xbb440e87991392 0x1dc40249c98e3a 0xd5c3ae8777015e 0x1c3be87cf0f46))) (q (q (w 0x51409f8149002e 0x5dc0b88b07036a 0x1e643e4879511da 0x2a441b38565101e) (w 0xcbc17680030e3a 0x7bc4018115008e 0x39743d64007800a 0x302c50a856b0aea)) (q (w 0x2ebc55381051626 0x5b200bc5a309c2 0x25b44d081e100f6 0xcbc39a8653104a) (w 0x200c0028115008e 0x203c3e48aa71416 0xcbc1768a91002e 0xd5e4018005008e)))) (q (q (q (w 0x163c1d285591a31 0x226408a8219130e 0x2a443cc88ed101a 0x11c401832f05da) (w 0x1bc44d1458f800a 0xb644de86310b1e 0x28b22c7caa7141a 0x28740d1858f0382)) (q (w 0x68e16c89bd06ae 0x1ffc1abc777142d 0x2a9c00280070a5a 0x163e37889b0800f) (w 0x70452187ad861e 0x454023832f05da 0x286c29681ef1006 0x1416c8aa7000e))) (q (q (w 0x1f3e3ff8a5c800f 0x3552003c0070345 0x2c004881102c2 0x68e270800502d2) (w 0x42c4bd81e90f59 0xcbc1768a430186 0x286c29680471006 0x138400282d9154e)) (q (w 0xb644ae81c10346 0x21e409d89fa8f5b 0x30c085812314d2 0x26b40d1852d00f6) (w 0xbb44ac87e5147e 0x140238803065e 0x1bc43ff84e1154e 0x204603d8a688fcb))))) (q (q (q (q (w 0x7043d687770fc9 0x1fbc08789c68f5b 0xbb40a281e91022 0x2b8c72947e5865e) (w 0x260c65b87c30fca 0xcbc176814503d2 0x1eb600387ac8fcb 0x34642c18167139d)) (q (w 0x261c45b83a51a36 0x28d44f2810b0246 0x1bc43ff80c31346 0x254451684e10346) (w 0xbb417d8169141a 0x140238803065e 0x70416c89bd154e 0x5e00387ad002e))) (q (q (w 0x42c48589f717fd 0x346c00884f90aa6 0xbec0b488811cae 0x68e50f857915fe) (w 0x34d409984e30779 0x289c50f86870346 0x220c30c89a118aa 0x1bc43ff81c10b96)) (q (w 0x200c19785790e6a 0x28ac5538005008e 0x5c4a781fd05b2 0x1ecc5134007800e) (w 0xb645158aa70eee 0x68e00b8007143a 0xd3c4b687e51341 0x11c3bb8a271752)))) (q (q (q (w 0x288c16c8a2b1006 0x140038a1d0a5a 0x68c50f8aa71416 0x122408e4007802e) (w 0xbec00482f91756 0x1914183800f1006 0x174c00384fb154e 0x5c44048ec4802f)) (q (w 0x37bc548411d865e 0x167c4e741a3822a 0x154c2e28883060f 0x1eb622a89ce8aa7) (w 0x4543d9c3670a79 0x1c742bc894d1013 0x42c4fb87ec92db 0x115448484f904aa))) (q (q (w 0x220c2cf89cf1c06 0x8644b685cb0b8a 0x70450788231686 0x2834378899f12c6) (w 0x11c401832f02d2 0x1b0c0038aa7000a 0x131c18341c18eee 0xc1e10285cb0b8a)) (q (w 0x53429388d908cd 0x1eb44744467865e 0x13e427984d709c6 0xc1c5af84670216) (w 0x1b0c0a6872b065e 0xe2444143078a4e 0x144c49f4307860e 0x2b8c3e48b5f1522)))))))) (q (q (q (q (q (q (q (w 0x172440a881b097a 0x273c2d283891a12 0xc1c2bc85750ad6 0xbb439a87390ca6) (w 0x2a9c0238803065e 0x1c0e085270d86 0x78408e4307800a 0x271c0b587ee88cf)) (q (w 0xf1442685370eba 0x1bfc6f2850b0f06 0xff42ef83a70df2 0x21b444e88ed072e) (w 0x260c10c810f1392 0xbb400186871022 0x1c740a6872b065e 0x11221fec63f0a4e))) (q (q (w 0x182c51e83eb001e 0x28b42e986451a26 0x28c437889a307fa 0xbec3bb81c1060e) (w 0x2a9c00280471006 0x11720e0c00709f6 0x904192881b0f92 0xcbc176825d002e)) (q (w 0x11c0a6872b1006 0x344c0038aa7000a 0x163c16c81c1137a 0x179200bc2d90382) (w 0x1a241d3883f112a 0x16343c1884d1b9a 0xc53688651902 0x18c41ac84a90e56)))) (q (q (q (w 0xc1c3e0845c860f 0x20444c18219021e 0x1c7c37889b100f6 0x295c29680171486) (w 0xbb40e089bd1436 0x2a9c16c8803065e 0x11c0028007029a 0x70616c87cf002f)) (q (w 0x5c32586531359 0xc1e3ff8a1685b3 0x23a46a484551c81 0x73447e84f909e6) (w 0x28fc3958aa70af2 0x5340e081a312b2 0x11c176832f000e 0xfae00b80051006))) (q (q (w 0xfac51a87e512ed 0x42c08789c9113a 0x1ec40889830432 0x191416c8a4f147e) (w 0xcbc17686190c96 0x11c0a6872b1006 0x1c29381c1002e 0x5c1838735000a)) (q (w 0x13942604005954e 0xed47718d1d0836 0x3ae47138d6c800f 0x372c0048ebe802f) (w 0x1427a89c1170a 0x11e38283b50cba 0x13ca0e0c3b71b95 0xde3a48571006e))))) (q (q (q (q (w 0x16f216cce450ec5 0xc1e58986f51ace 0xfae331865702d2 0x14b40f4810b0bc1) (w 0x25844d187bb00e2 0x168c2d385a9068a 0x198c32b84e10e72 0x269c39486c3100a)) (q (w 0x34240384449800a 0x21b440e8739068a 0x268429383c90a0e 0x269c36188050892) (w 0x11264cc858b000a 0x11221b7c36f00e1 0x248439a8999028a 0x2582289c9611ae2))) (q (q (w 0xd14425453794c2 0x23fc0fc8d0900e2 0x21b440e87cb17f2 0x269c1e485f10a6e) (w 0x5343618805000a 0x345a29bc9a31342 0x76c62f81dd08f6 0x258444987db0b26)) (q (w 0x173c14e84650f8a 0x269414d89b1049a 0x186432b88f3058a 0x1c9c4d4899b16ca) (w 0x17c40f7814d0a4e 0x269c36188050792 0x4542f041dd800a 0x250c0f781dd00e2)))) (q (q (q (w 0x269c39389a30a6e 0x1b0c4028527000a 0x83a0eec9a1029a 0x68c08e8b5f03be) (w 0x11240bf89b106ce 0x45439a87390cae 0xfcc2f882fb05da 0x53436188050a4e)) (q (w 0x83e40181dd1342 0x250c39a84491e19 0x26840a681dd041e 0x77639685af1332) (w 0x144c39a83eb1241 0x1c20eec1dd1ae2 0x3974278420f868a 0x124400b43eb9ada))) (q (q (w 0x10cc721401783ba 0x142cf81ae8893 0x144e5368d6e88f7 0x1ca42f88a91100e) (w 0x14de1768005134e 0x16360f384d714f9 0x168c47f83eb1342 0x3c342a988830b16)) (q (w 0x14dc4a181fd0af2 0x51403881bd1362 0x11ec55c83450cde 0x5c4cf87390e6a) (w 0x1cb42f889990e52 0x25840ee8005134e 0xd1630d8c02802f 0x7744d6801719e1)))))) (q (q (q (q (q (w 0x8861108830802f 0x218a1f5c5710891 0x138465483eb194a 0x1cd40ee80050cde) (w 0x26c20eec0171362 0x1d540ee8017037a 0x2c6a00bc0171362 0x7762d48a650912)) (q (w 0x13840ee8e451c8d 0xb621f5c1411342 0x26c43a389c504c2 0x26bc3bc8775135a) (w 0x1dd477542d9802e 0x5c4d782d91342 0x7e4174834a85b3 0x32947648cec8697))) (q (q (w 0x1c2427a444989c2 0x163e3b989b08a6f 0x172c2dec5a51ad9 0x1c9474245e58b92) (w 0x26bc1f5858e8c17 0x51c062458f802e 0x1ef446846318e46 0x16f42e446459196)) (q (w 0x268c268820519a2 0x16f62c789ad05b2 0x12ec6b6841f10c5 0x31220fcecd0bca) (w 0x232c325c725028a 0x25842f88b2d1332 0x23fc1f589b10e2a 0x80c49085310b7a)))) (q (q (q (w 0x268c2c789ad083e 0x5c4d7899f05b2 0x268432286308ca7 0x26c438a89610be2) (w 0x14c42de88ff07d6 0x26b420f82031242 0x267c16c89a30b1e 0x2cd2318c017135e)) (q (w 0x31430c88cb0d72 0x4ec4cc82e10e4a 0x36b427085150536 0x14c432986310b46) (w 0x23fc20f82031242 0x25844d887150b7a 0x5c4d785f107d6 0x163c4d682d91346))) (q (q (w 0x80c20f40c5933e 0xb644d1858f135a 0x16f626585e4883f 0x168c551811f1ad9) (w 0x18c660a80708bcb 0x1b8c54e860b056e 0xa6c1c583850712 0x132c2dc86bd0c32)) (q (w 0x38aa1c2c52903be 0x42c26b8cbb1a3a 0x167c4318997034e 0x14a41c28d6d1546) (w 0x26c438a85e51342 0x7f40a2894307d6 0x24842de81df12c2 0x269c4cc8721083e))))) (q (q (q (q (w 0x163c4d680c51202 0x26bc2f882d91346 0x2ab46864017802e 0xf6427440c59ade) (w 0x38c0288ea2834f 0x38e02b80b716ee 0x1c216cc3b51885 0x1c746d5431d863a)) (q (w 0xf662d08c2a870b 0x1a321f5c1930f2d 0x1c220fc4390b4e 0x4d41bc42f785ee) (w 0xde609686c8826b 0x27521a1c34300e1 0x10e612e8d53066a 0x3682274c8bd0bdd))) (q (q (w 0x89c038458f82be 0xbe617d82f8844f 0x1c2188c31100e1 0xc4c0384315862a) (w 0xdb61b680708627 0x1c218bc31700e1 0xbec09c43198632 0x4c609880708273)) (q (w 0x1c2092c12500e1 0xd040384137826e 0x8b611680708683 0x1c21bfc2fb06fd) (w 0x8cc038422f845e 0x8de11b80708467 0x8e21aac2fb06a9 0xbec11e423985f6)))) (q (q (q (w 0x8fe17d823e847b 0x1c22d0ca9900e1 0xbec5ad45b9960a 0x179662d80708b7b) (w 0x1c22f8cc1900e1 0x32ac038464596aa 0x16c62d880708ca7 0x1c2344ca8f00e1)) (q (w 0x2a7c038468d954a 0x1bc64fc80708d93 0x1c237aca2500e1 0x2d9403847499b66) (w 0x19c617d86708eab 0x1c23b1c87700e1 0x2b540384783931e 0x1eb663f80708f2f))) (q (q (w 0x1c23d2c7a500e1 0x2e7c03847c59a5a 0x1a8e17d86a28f9f 0x1c21dcc3b900e1) (w 0xbec0f547db94c6 0x5fe17d817e83d7 0x1c21ccc39900e1 0x262403847ed984e)) (q (w 0x183617d860c8fdf 0x1c23ffc2fb1749 0xbec758443f887e 0x208e5bf80709023) (w 0x1c2418c87f00e1 0xbec77f486395a6 0x21fe685807090ef 0x1c2275c4eb00e1))))))) (q (q (q (w 0xbec01846a58d4a 0x22f617d8d1a8063 0x1c2468c2fb17e9 0xbec3c5402f805e) (w 0x23a667c80708f17 0x1c213ac27500e1 0xeb4038401b8036 0xfbe1f78070875b)) (q (w 0x3afa23cc47900e1 0xdc403848ed85f6 0x212e425807086e3 0x1c247ec9cb00e1) (w 0x1d9403848ff98ea 0xb6617d82d88ecb 0xc5a038c13500e1 0x160c4e741358422))) (q (q (w 0x171c4e942fb8ae6 0x14510834f1342 0x3bbc0de8a1e8b8f 0x83c176832b0b8e) (w 0x28841a789a113a6 0x1d4c50545c7800a 0x201c5368b2a927f 0x1ca4107832b1287)) (q (w 0xd3c4d089d30492 0x1faa4b0c0051442 0x31545be83830d26 0x84c38e8249143e) (w 0x201433589a105da 0x25840028a21144e 0x171c515832b13a6 0x349c20f069e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3813588059840100953665745196412329075820142596),(1,67),(2,2040039),(3,8560320698225723515016),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1376296),(13,9298122884633263546420),(14,1459208065542299657),(15,93393873249063318258499606),(17,1950089428668301334),(20,130868728892618215167950853),(23,138548733771828),(24,4787215711312213236697871265628213),(27,9335052420824927101062),(31,16107044936),(32,999917324575228036),(33,886396201694690895436865437737),(34,779206857906569349),(35,75264081843677257551519892),(36,129659876868988179732037639),(43,126457260597391),(52,14647043593583743614985),(56,990879889488969780),(57,32522069155759020605016793342036459773631039610885),(62,32704913009175648984887211630271354934821810012176),(63,178283314408939000453610389508),(64,74959046177398833338679416),(72,1134999473396588649),(74,1135037413527888044),(87,1207024624592855044),(88,222108194734179),(95,14698602646),(97,1026936177184374916),(98,309521584181067739771414224921),(102,123709957996697),(103,20106967047816327436869298547765444625),(109,130870573657116822674464809),(113,569512871704852527901645709457),(119,886454532439467932373360123908),(120,20106967047813607907177487843408920584),(122,129660504112334830194294803),(124,39549238965584192134289525294189715464),(127,6936696433976968110220),(129,67963718123630520544414784668303507460),(130,14899929286),(131,1040449724912705683),(132,138554573168781),(142,2535519096039289704697708442468372),(143,123709488226505),(146,10000425012),(147,76171218997757654090457127),(149,126458199482487),(151,10268876852),(152,86321663090740),(154,846774596413063205),(155,10000310324),(156,5756068780064155664437),(158,14647012049144898576388),(160,2072663),(161,1017935026518900883),(165,103366958029716727928135687),(168,9298127371192272715900),(169,14647106643980540108804),(172,103366625961301252696891399),(173,3088743),(177,14362542231),(178,1139543212245459092),(179,15503909071),(181,2393574419183758345369718553321497),(188,15099961385),(190,138554371768461),(191,9335079445720555003957),(193,76171219011327288455594156),(195,132506252337312),(203,8892371093253386739848),(204,1974449),(205,125907571474579),(206,66499000721093323551645828),(208,1013431975908999325),(209,2535519094830290084594336280002568),(210,13208413748962578186278),(211,7933032307332046069895),(213,132501889818676),(214,16710549528),(215,131956832190683),(216,120960709066900),(219,16712081577),(221,1080930438539386967),(222,2072805),(223,1085495067438293168),(224,70126184003803228830482565),(227,66800088230142238669291660),(228,16711360564),(230,14698127508),(231,5091471663012079732910647523049612),(235,1459210814321369092),(238,139102651039951),(245,9224389971330935062581),(248,92362802389045),(249,245448970716099484315695084093870213472595122262843410),(256,14428971029),(260,13208413752811003355174),(261,13872496534515737878569),(262,14430101654),(263,16711622708),(265,93091900048575593386975273),(269,1013432526067826774),(272,2109620692288900960889202582650885),(273,10773132750418941878276),(274,3434472668208656014158568672651578567322443782),(275,95119098552372),(278,92919806599220),(279,125905424130100),(281,125905692565556),(282,8707908163811694452869),(283,125905155432500),(284,774711505958502453),(286,1026913085091250229),(287,1026915284114505781),(290,2150190453584585897409895756611588),(293,93698355485967695105744921),(296,68623504908040331697814292930874253321),(297,252559716987521837668862312452),(298,732894659248524227467590967313),(303,1085493418036633776),(304,139104395911375),(305,107602773289988398068310052),(306,1085493418707771593),(307,9150670547930928717944),(308,8892375602350102462660),(311,17281748935912820717339926705188552712),(312,1040457422702567571),(313,14905446623357811671084),(314,138546787024920),(315,1396172513025105961),(317,83571205636120),(320,693273020434019437374643249160),(324,3984960646211910934569),(327,9298167939327006572692),(328,981902929958609095),(329,1085495069048963248),(330,139104395829405),(331,1751958533056086060),(332,89464347826477860678443013),(333,172),(335,31242719762906735710799059937718888048079111708697),(337,13171245515396144726036),(338,2072669),(339,120960708747417),(340,1085494517279801510),(341,16980295801),(343,1548465),(352,14610298719827592028177),(353,812125239024240087946303447065),(354,2109625641027444592700574591664153),(356,13245257667273902309390),(357,93997782959210404992327709),(358,132506655170758),(359,14610330271413866733609),(361,9335137994714801275044),(364,70126147137336681323241525),(375,3991994021428548795075370103158827757202644996),(379,12013690932),(380,12013682741),(381,131956228079773),(383,11363464596172608667668),(387,1026942775261200536),(388,7932946729590055813172),(389,83568722632727),(390,11437445226700862644249),(391,16783288479585856895128070774587596820),(392,846777896962129972),(393,846777896961998900),(394,828760198978109492),(395,846774597487591476),(396,846777896022474804),(397,8376892688969619483514553105850423),(398,123709487816756),(399,1396146674501730326),(403,5838675991),(416,12416524340),(417,12416393268),(418,13134644792563942072388),(419,103366625961301252495368217),(420,14362288214),(421,8892267504960976068744),(426,1116994423688986677),(427,1080973870121099336),(428,257520847869503565512575205384),(437,30226798351064124178899015),(438,12684992564),(439,12684861492),(440,9335133490564276846644),(442,139104395952301),(444,123708816695429),(445,139103053652156),(446,1135039063399170237),(447,1135011021490192437),(449,93091900318794869966807076),(450,93091900066591641499508756),(454,89767354301368582885900324),(455,8376890210369236453171560085528607),(457,80273342496835),(459,3969998171224803875597914686913573309043097604),(460,107764757241908),(461,132506654998697),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(469,107598678099293235598630980),(470,103365100068916),(471,6653432566578965880628686281580614),(476,8560320698774203703348),(478,981897979001733253),(480,1026932878649892996),(485,8855477608954727702660),(486,108202919607636518232317959),(488,257522661258232974810745610247),(489,12027664488512367419398),(490,12027736547755672788998),(491,2353014560199572512209739983388680),(492,1085491220020125903),(499,1013430877135978650),(501,124826092151012864009953309),(502,1035941177416278150),(503,1134989028707237940),(504,1035945575865442438),(509,933437922708050614251583627289),(510,20771479608898340068388040859938267161),(515,76171182117838041390915780),(522,107598678045236294161080325),(526,16980090932),(527,126458535796936),(528,132506654974153),(529,9150634525732254580777),(530,1085495067304075437),(531,76170591758966837843533957),(532,936861435925414024),(533,9150670546281123864696),(534,15053020595190753755202),(536,112709740839044),(538,114852565071885135562367005),(539,113809252466820),(540,66526896398377),(541,101165607100566),(542,120406322233476),(543,846766900167999540),(544,36573991003988746660413476),(547,15827729771202034712590),(548,968384431340593285),(550,703177750449056501326776868884),(551,8265132252398890303584),(552,76171218578922891765350472),(553,126941195970631135958433804),(558,5679698671253133760505471154987030),(562,124824837894019089416249366),(563,20770972434753861260879126160298131476),(566,1393949038524403711302006833300558317315342344),(567,108203214755541699263078479),(570,20106967047813608239218893816242364441),(572,16980475956),(573,136905305628891),(574,126941269766614630185615374),(581,1085491220020060320),(582,1697887849535553558),(584,2039969),(585,16175177933),(592,126035128835749417312296977),(593,132507124990160),(599,15620214017937585642841472216059789332),(601,2271892347914856037619194541916176),(604,1121519466007363680),(608,8302016733900569125010),(622,262470492037476336092465086468),(623,1837518131762454546),(627,123709756727431),(628,123709488226457),(629,72544109497576520995094580),(642,886468435123296014099766976591),(643,12617996333166656798742),(646,1906764406486890619787100750528520),(648,84931503408416280751300630),(649,15237542059880246140953),(667,16845930644),(668,13208364209366676987945),(669,732891939054749633958316810245),(670,35062058772539289297428500),(671,1139547059999326328),(672,732891635790277066021579030553),(673,1040449725517078678),(674,217894373905014535678446452744),(677,76171219038349435975631013),(678,69521425950599287018160262),(679,8338914727846705537171),(681,8855450586253760897169),(682,139103255052384),(686,16980222140),(689,1013428127752880263),(692,84930876002923001273434120),(694,1117010368754556953),(695,139103724822735),(702,122060220309636),(703,123709823778969),(707,103366404595866019574505497),(710,35060781945919411260652900240966467601),(711,1040449724912705671),(712,10537312308),(714,1085481871217647725),(717,1116958684795379737),(718,1035951624051941576),(720,120960373170228),(725,1085494519158907081),(727,136897251049496),(728,125357748543540),(729,17281748935912820717339926705188536328),(730,107899876279781799720288264),(732,1044930232648269876),(734,12013756469),(739,9335174015264408387609),(744,9298244508218461790415),(746,15436906723),(748,8892371100950639263949),(749,125908847091913),(752,292180447668761823200202113044),(753,1022571721747150195846537592854),(754,1085468676877189172),(755,123709756670112),(756,47152571545458569151684633),(757,1139547611030364308),(758,14430101705),(759,123709488234649),(760,115461875507252),(767,8376895164849698054275101964558358),(768,1117015317564457080),(770,1022614034150836707867652309014),(771,113643491678315167663718441),(772,1085498367650955433),(773,20106926453279002777112930517992546324),(774,616566985794377865345715175477),(776,1071984270166999208),(777,8892371100950370828488),(791,8855464099249048592480),(792,846777896021688341),(802,828760199582089268),(805,20106926453279003404306745268128391185),(808,6287839163019889684014624204308484),(809,9335169512215610851380),(821,16712081637),(824,70126147096801535897665589),(826,93089354384378223936118804),(827,767558489734897463723427094553),(829,36573843357952170841579545),(830,15827698258648691277843),(831,15089733919008555704326),(832,132506655170726),(833,886400735498763035595321565225),(836,115462210887732),(838,16980344884),(841,9187442420739956457497),(846,139103322202327),(849,626467786025566774629265080373),(850,8449626711987856973876),(852,1135039063399366860),(853,20106967047813607907317120324658978841),(854,1135039063399170220),(855,1135037413527748780),(859,1648379043718479918),(861,1085494519158989007),(864,123709958086809),(866,35667481106718509660282921),(867,2821343733379026939720365128847938325047312392),(868,68912350773724520380702745),(869,1040449725516685447),(873,123709957996729),(874,72846599224890719823233164),(880,8892402627796626940069),(884,1022566885453503851782761398294),(885,262463237633895815541051154436),(888,16980516916),(889,1040453573740716198),(890,132503500488756),(891,1052280468710870499102741045273),(894,1085495069048881318),(897,103366958002694579468787734),(898,125907571515539),(903,13872496536165005320245),(920,113945538413550667857018916),(929,51177732271744540592822693277680771078),(930,93091014604860055328464916),(932,1031445274437034036),(937,16711983305),(938,16712007732),(944,93091900341310668878880788),(945,118210989957172),(946,136905372205108),(958,1751936540138848260),(959,3481897),(960,8449545648294411444359),(961,990907380098187316),(962,12618036865012607426579),(963,1022563257273840241868556894227),(964,13208332683068297371689),(965,574473397017020715467392753717),(966,1842008532686258180),(967,3514711),(968,4464359792956691103764),(969,59156568563266547544185103954687098884),(970,3514653),(971,109411407282228),(972,3547445),(973,124825944559043676800860182),(974,812120101089506725772176728089),(975,1008926177124515936),(976,1031448572972048548),(978,123705326993460),(979,124259780935858),(980,93091014604860055328366597),(981,8486529217774857560160),(982,139098421887000),(983,3481873),(984,3547409),(985,309520071880095088914819391508),(986,14942340130748496445506),(988,1035953266741813289),(989,8412697197792869286036),(990,132506655170728),(991,2941239),(994,1031434826928947252),(996,3514649),(997,3547417),(998,13245293700469504753702),(999,11342708788),(1000,3416349),(1001,122060220809351),(1002,8302003219252859027591),(1003,3547421),(1004,74960817064825511073480744),(1005,103366039642164),(1006,3514655),(1007,3547423),(1010,170158797780176938802504859635158383583257),(1011,71946858858665619433460171223322664989),(1012,8892344067803103477896),(1014,1044961019980455988),(1015,11342610484),(1016,3547433),(1017,122407650373614628820762655),(1018,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,130567973429475023482552332),(1022,1080990367828746281),(1023,5756068781163868618805),(1024,93391585744695292663595016),(1025,2039860),(1026,16711024712),(1028,37783211899425670033547289),(1029,16712007833),(1032,343044507402265591544174252189366109904949),(1033,2292093041385365256074415816515606),(1035,272377942209133271887645114409),(1038,3547447),(1039,124826092304153396034289690),(1040,126035128804232467466305562),(1041,68913236266996147014672409),(1042,117651435364375),(1043,3187015),(1044,17281748935912820717348933904443293704),(1045,76171182117838041390874820),(1046,3252549),(1047,2941237),(1048,13154541620),(1050,164716274055689075975598020949451015897105),(1051,125731864331660682236395552),(1052,1085470876638617745),(1056,15101288601),(1057,99438502491269246541676566),(1058,3514697),(1060,126035018231867610875183154),(1061,101165808361524),(1062,14610298737421724516418),(1063,108202698242201285109932073),(1064,1785000614852978234564148115701768),(1065,693263348105098293408602136584),(1066,4665511348960878653061069817397382),(1067,1548340),(1068,118210788761747),(1069,1013431976714698909),(1070,138554572021814),(1072,80273342496875),(1073,103366442246196),(1074,3383639),(1077,132506655170729),(1080,1026900988382969956),(1081,900800198816596040),(1082,1134987379439861884),(1083,564564133899063447984381394997),(1084,131951194325124),(1085,5679698654328172285917706078986265),(1086,1135037413527748797),(1087,1085495069049135156),(1088,963850593599782998),(1089,123709823770784),(1092,1860034478551244825),(1093,3514721),(1094,80273342496822),(1096,1035908187637710950),(1098,3416421),(1099,3449189),(1100,3481957),(1101,2109620692288900960890302295777300),(1103,3449191),(1105,16980590749),(1106,3481959),(1109,1139542662556926158),(1110,684627416702812184),(1111,13134545706772720951337),(1112,88517128732696),(1113,1134990676565172248),(1115,1008886589873487968),(1116,15436406921),(1118,986396080735313973),(1119,657604719426961424),(1122,14942159953224739758086),(1123,2454458795264053063786886586425369),(1124,124826092412252981700476978),(1125,1035937876733272169),(1126,900803498021822473),(1127,136902687924377),(1128,702645114753835061),(1129,1085493419378811016),(1132,1265559327738339353),(1133,299617156656059772975054233638),(1137,136354877857879),(1138,1117012568181407864),(1139,3416445),(1140,68912350773723970624888857),(1141,1085498367650930864),(1142,70126147051750145118994485),(1143,131956832166103),(1144,16980336836),(1145,2072817),(1148,32945885226422772210769926),(1150,120958628175924),(1151,120960373202996),(1152,132506655137993),(1154,36573806527533662142373929),(1155,123710025072775),(1159,1906764406486374106452736260382740),(1161,15237402448841687867423),(1167,2454463747326441678224943078383636),(1169,31133566345106709893292054),(1171,7424248316578778289887558092046406),(1172,16711122996),(1179,2150098843603716459575852614696964),(1183,1121522215658635336),(1184,108202919607636519910301769),(1185,11400619293098549616678),(1186,871539107576435633693263134737),(1188,13208364209366677250121),(1189,9335178533160573698252),(1195,1548445),(1199,833250053770608776),(1200,1391749188417953878),(1203,139103322128580),(1204,80273342496798),(1210,1033125766064871882756),(1214,84628017435285879810891796),(1215,83571205922840),(1216,103367511432038939214684179),(1218,2454389457624683023001919437324308),(1221,299612622593791787319033012246),(1222,2089338279360887753966861708214294),(1224,120410953269398),(1225,3800421132487614603289),(1226,299612623073582792313586130969),(1227,123708817088660),(1230,59485224696296771090072243376925253698),(1237,76171219038349435975893196),(1241,8560226112736668975239),(1242,76171514195260163705348244),(1243,118211393142934),(1244,3969973671392906908725544295314732710537494537),(1245,4021714505176413519878),(1246,138555176222816),(1247,9335133491666540486862),(1248,950370032562618505),(1249,136905304703000),(1250,2072765),(1254,16980476129),(1255,131956026753228),(1262,103366442352785),(1267,1135039061854789718),(1269,1085497268139516080),(1271,1085497268071956649),(1272,1013411081496985736),(1273,9298194951023394496617),(1274,8892344075503711551645),(1278,1080989268317249641),(1279,46528091514905671766060827399308959769),(1280,1026930674324283446),(1282,981900731069595794),(1284,9298240002412830990441),(1305,886468435123296014099766763527),(1315,1013429776953188487),(1320,93997229354209715719143432),(1322,123707407597725),(1324,88520954478620),(1328,12618009843414641926169),(1330,118211594543302),(1331,2810185),(1333,2089320948503085798949074168365064),(1334,3383607),(1335,2547993),(1337,15973728467),(1338,139104328851662),(1339,14094540948),(1340,139104328933591),(1342,19608019699756604890786126845876289553),(1343,17281748995341499459411999600389832712),(1344,16846127252),(1345,124522606191392711323582472),(1346,11437526326129711292438),(1347,11437373169657520234527),(1348,16980476124),(1349,138554572218465),(1350,1013428127551529110),(1352,93091900048575593386844185),(1354,108203214782563847118823494),(1355,16980345020),(1357,1135043461646319713),(1358,36573843362474463777431583),(1360,101715094208552),(1361,1085491220154384585),(1364,1085494519158849702),(1365,36573806464465124410597401),(1366,2548021),(1367,76171182113334440287084740),(1369,1697913688058929193),(1370,8707894651363880632489),(1371,11363739315200122454036),(1372,101712878960664),(1373,123709152665801),(1375,999917328266346631),(1379,16644751479),(1383,1139543212245614780),(1384,262470492037476332793191841836),(1387,968384434159108228),(1388,3088693),(1389,14765711508),(1392,1080987064260829280),(1393,3416373),(1394,1116972980930379896),(1395,17282053251296826103403107055718154262),(1396,1031445274437066899),(1400,8892375579807966331016),(1401,1117024657372807265),(1402,16712081609),(1403,3383655),(1404,586820152427797783963521949737),(1405,31133566412668951580811305),(1406,123709018079389),(1407,14765236371),(1411,703187724824897537175839735820),(1413,103367622126017478889357334),(1414,1085478022457639065),(1415,72846340961487377543512196),(1416,112713432014996),(1417,14899929238),(1418,257522055762161382530610438152),(1419,1044961022799585444),(1420,130306893521044),(1421,16980492510),(1423,72241878047169870420320452),(1425,1135026966690889852),(1427,93091568025198314727579684),(1428,9335097462319832735945),(1429,11437512781245968719910),(1430,132506655138011),(1431,732891939054749636707565772838),(1432,2454429081983027260147209089753119),(1435,1085498367650955437),(1436,1035947774888738918),(1437,8117414155484147056661),(1438,63143218449827566906698596972170543164),(1439,15973769438),(1440,127008023134415),(1442,1008916275814670423),(1446,99135717629532080812924953),(1447,66498484090639526938181777),(1451,3481929),(1452,2695449),(1454,16980517069),(1457,2039977),(1459,138555177050236),(1460,767558491468895913001538101270),(1461,6653175107089099628750256309059592),(1462,1080990367828877417),(1463,1044961022799282309),(1465,693273020434118525363209576453),(1466,732891031327367257607480066056),(1469,125908846616709),(1470,732891031327367257607480066073),(1473,123709823778973),(1475,115458989695109),(1477,80273342496881),(1478,125909182554260),(1479,14430011540),(1480,120956547833989),(1481,138553766912117),(1482,89765988985562362099695624),(1483,732894658104826098746225115161),(1484,812120101089506725772176728081),(1485,122060220211335),(1486,1040455223679312073),(1489,812122821762932697843678453768),(1491,2150128559605231334346751075393563),(1494,66497856833787026402869393),(1495,1040455223410835663),(1496,123709756727494),(1497,103367511418528140332621849),(1498,14430027926),(1500,1085493417432424617),(1501,123709756686484),(1502,108202661339699891323461673),(1505,136904567234744),(1506,123709957972169),(1507,8053530678),(1509,17281748995341499459303909360840900616),(1512,299612018352391546369300832287),(1513,828754151395762311),(1515,131948912238615),(1516,940872213290279999756806357052),(1517,47522051017481405818504279895360806916),(1518,123708817088672),(1519,8892267476372868399240),(1520,2454458795566506023752209663451158),(1523,1085491219684516000),(1524,132506252288157),(1525,47522051017484428944768603606655090705),(1526,386578382959305066761281567924922548912145),(1527,1071983720074371111),(1529,828750302635278469),(1532,84628386370167902683971601),(1533,108203214782563847118823462),(1534,299612018352391546369300832278),(1536,33853833920188962826453008),(1538,1035937873579024425),(1540,11275657367),(1541,14899970263),(1542,107598678076772488547999780),(1543,103366404595866019775832071),(1544,8855401035659521876039),(1545,123709488251030),(1547,1044962122310688903),(1550,107598678058758090038738980),(1551,14362534021),(1552,66497856797758229383905413),(1553,812122821762932697843544236040),(1554,886400735277397600364078424137),(1558,14647012062339038109700),(1559,1008928926910300366),(1560,881451091183166767883663024196),(1561,13208332683068834390054),(1563,262463237744553761983627837444),(1564,9298239956233342033961),(1566,1117002664724062233),(1567,8855337954475728314409),(1568,1116976278525124649),(1570,9150620954450769551431),(1571,2454443940286366640565195148410902),(1572,136343267483689),(1574,1116976274297233449),(1575,1013430876397756615),(1576,936859236566106183),(1578,8412679160296561352741),(1579,1080973869852729385),(1580,138546787311639),(1583,107599010100150317097787465),(1585,76473782543656368075407570),(1587,9298185943824139755625),(1588,287228385464646362625552408596),(1589,84628386433217748785111057),(1590,9298059812248247607377),(1592,1117002665260949529),(1595,540414923435370218672915406966763999666194),(1596,113643491687314119574593577),(1597,1067478469435760772),(1601,136351321096208),(1602,88514310144016),(1603,1135039057694236696),(1606,1117018059497611305),(1607,9150485859658302169097),(1608,13245293700469504778278),(1610,6937351638406315094647375040798742),(1611,1080973869852729398),(1613,14698602694),(1614,8302003222548105543814),(1615,113643491687322916674248729),(1616,7674777890300112208007),(1617,693273021577830175329086578713),(1618,118211594543305),(1619,1139547058992545912),(1620,139102650998985),(1623,2454463750953809558981628477620246),(1624,53199119357155448965939336),(1625,12617996333166656675859),(1626,11437665920675796656152),(1627,693275741144415467583859531798),(1632,767597786243794613547288485913),(1633,123709488226449),(1634,107598678045244540498288645),(1635,3088737),(1636,14094467093),(1637,1135043453593198689),(1639,762626982627302111829073002516),(1640,132506252443793),(1642,1035950524204638342),(1643,139103053660256),(1644,8892393620598513279152),(1645,85764121763857),(1646,1135030259520774240),(1647,1139548160853319900),(1648,1040453574143393993),(1649,13429788193594314162225),(1650,8744747577974843482260),(1651,1126026365042745478),(1652,1967609157000026101533576614035464),(1654,120959769190533),(1655,1080990365681393769),(1657,569517405582612531626422485140),(1658,1134975279509479447),(1659,5679698648282214837606074665869320),(1661,1135039062526074976),(1662,1022566885453503851782761398297),(1663,138554573062265),(1664,8892402623947866505385),(1665,1135043461647171704),(1666,8486470663288422318214),(1667,9298172442926566572048),(1668,1396163716932083737),(1670,93091900341310668878880793),(1671,103366958029716727928528918),(1672,2072733),(1674,8707908163813708087502),(1675,2231322579063310946033274303594518),(1676,14765711556),(1678,125908847050953),(1679,812122821762932697843544301585),(1680,812122821762932697843678519313),(1681,107598678099293235598630948),(1682,1013431976714690761),(1684,1085491220154228896),(1685,20106967047813607907172984243781550100),(1687,20106967047813607907177487843408920596),(1688,3088695),(1689,1126026915805282482),(1690,14765670533),(1692,123709958095001),(1694,255044967753976253774043537433),(1698,107599010140683813456879657),(1699,2924853),(1701,124523824063861177390399544),(1702,125908175888532),(1703,9150598490336890331256),(1704,120959769223301),(1705,15100870713),(1706,118211594543254),(1707,8892344075504718160017),(1708,11437512780696078458902),(1709,1085494518957596873),(1710,1044962122311262409),(1711,968375085223272584),(1712,137455128600798),(1713,9150337241971252297848),(1716,108203030288100962368938063),(1717,103371385721188871769309206),(1719,11437512780696078508057),(1720,2039961),(1722,15436669095),(1723,1071984270166999175),(1724,139104060407965),(1726,900803496478711895),(1727,2393557082885273603167948818825238),(1728,108203030288100962167349295),(1729,113944505517487426843893785),(1731,139103322169540),(1732,9335137996365948010660),(1733,118211594215559),(1734,123709958095005),(1735,1085495067304075400),(1737,139103322169477),(1738,2150190453584401461496005454520324),(1739,139102650605721),(1741,8892375592454497796232),(1742,8892375571561427705991),(1743,930991361441941879978006487064),(1744,127008023060630),(1745,8560329692229227577479),(1746,125908846977172),(1747,732891938021731965830582009881),(1748,115462479519892),(1750,15101255830),(1751,6789122479188201316487),(1752,2048738789671607946269317837168671),(1754,8486204919017993150497),(1755,1085494517682479280),(1757,9335079445721226248392),(1758,1085493418036633764),(1759,1117016417612955768),(1760,69521167673662057521266822),(1762,8265123243003834048608),(1763,125908511432852),(1764,1117016417478754424),(1765,70126184003803232857030790),(1766,245448422574926069058715598029328151317532899547348996),(1768,9150233644879191466009),(1770,15436013655),(1771,1121528810715267126),(1772,101166882201753),(1773,136347495620631),(1776,1062975420302393508),(1777,1031438677367398553),(1779,99136086568917154631327761),(1780,1121524407031365686),(1781,8855337961076086874140),(1782,136902620020760),(1786,1117015866312695895),(1787,9150666049822886010953),(1788,8412724196295184293984),(1789,92367097372725),(1790,8781695141206782714022),(1791,1116958684124225559),(1792,4427119891651573693960647503465179189317148693),(1793,8302016732800453058632),(1794,1044949476249731207),(1796,11363739317949035880468),(1797,1085495618804056136),(1798,93393320049403090404974596),(1799,89464975092337560468619289),(1800,693273021577830168732083888135),(1802,2454463747326441646688199405412374),(1803,84930507212178156641771545),(1804,255046176163273525740431646761),(1805,108202919607636518030991401),(1806,1085487370991116421),(1807,2231322579062277757210215699496982),(1808,812120101569158100485778120709),(1809,19608202243916197124102777795615334407),(1810,762606125114837128110189740037),(1813,1035953269896061033),(1814,255046175978743030759926603796),(1816,8486529178192438960152),(1817,1035937873579024485),(1818,1035953272043544681),(1819,124809201172684),(1820,2089306092919866334079714331009046),(1821,1080987620593991792),(1822,693273020434019439573867872264),(1827,2072796),(1829,1044961022799741061),(1830,127008962584740),(1831,9298194966416557285481),(1832,130306893562061),(1833,93091014622876103441031209),(1835,1026935627428962436),(1836,9150292207624044707960),(1837,2072801),(1838,125908712800453),(1839,1085491215993118865),(1840,232759326963745275909612183559),(1842,1139542662221209748),(1843,123160269340877),(1844,1035937873579024438),(1846,1008890439170834528),(1847,8264789925497070297129),(1848,693273021577830163234324422664),(1849,1117015861279785073),(1850,83573018345605),(1852,9298240003512342618217),(1854,14765744276),(1856,123709488251078),(1859,83571004350517),(1861,1044962122311327951),(1862,693273020434064476669653205009),(1865,8486515705881766191264),(1866,84628054252200188107210757),(1869,132506655170695),(1870,125908510998661),(1871,8449622215535994978509),(1872,1013428123457339524),(1873,1035942826683719814),(1874,1837510434241421316),(1875,123709152592029),(1876,123709756727456),(1878,9298239987019668201577),(1879,136347764326487),(1881,115462211051653),(1883,8855450585157538005193),(1886,6287839162114339021945870062264345),(1888,7637744768020833730696),(1889,881482829618542753614930550825),(1890,93091900066591091609247764),(1892,121509860581509),(1893,8265109703064537825376),(1894,132506252320928),(1895,93091900048575592447320089),(1898,66497856833787026402918545),(1899,2393579379406433126695166317666326),(1900,123709756727446),(1902,123709488251015),(1903,123708212748441),(1905,125909182669001),(1906,896314743211597958),(1907,8892362082205639770281),(1908,1135030266232430748),(1910,138555176222744),(1911,6308084432911205518516986419945497),(1912,1013431976379146400),(1913,15620214017940607957291425748702339080),(1915,123709488210121),(1918,123709957972128),(1923,1130534363857469479),(1924,160630393045790721424480726408645058961430),(1926,15101313181),(1927,11437445227251558064150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a3f5ca510649 0x7e43bb8a1d0af2 0x253c5cb82d71216 0x171c51589611522) (w 0x20643bf86930d86 0xcac10782ed064a 0x26844e982490e52 0x24fc0028a21069e)) (q (w 0x24fe4e988251217 0x287a4b1c1171c49 0x1fd435a8817127e 0x27a45118c2d059e) (w 0x1451086930426 0xe0c1a789a112c6 0x25842e38a2b0e3a 0x274c10782ed0656))) (q (q (w 0x248c4858a1e859f 0x83c0028a21059e 0xb3e1a789a113a6 0xd3c167893f18a9) (w 0x171e39c82cf841e 0x2492349cbc3143d 0x24f4343820f0512 0x24cc49c85eb0e72)) (q (w 0x24c45b18921000a 0x14e240bc93b0ea6 0x1f3639482490f9a 0x297a2f5c5eb16cd) (w 0x14f22f5c5eb1cca 0x1c74404490b822a 0xa6c4f086451243 0x28a440b85c90712)))) (q (q (q (w 0x66c26087111b8e 0x15e44ad8dbf1dc6 0x1d344da8d4d1b4a 0x23920cdc9970bd6) (w 0x24fe4cb8dc91cfa 0xafc108838d04a9 0x26bc646829b0716 0x20243f788571aa6)) (q (w 0x81448b8a410e36 0xe941db80c113c2 0x12d42e4820512b6 0x3c3449f811f1452) (w 0x19b21c6c9971b7e 0x1afc40484110fde 0x14dc3b889e10912 0x1aa408f8a29071a))) (q (q (w 0x3c344ad8a5b0e9a 0x290438d893f096a 0x17ac40b89971b7e 0x12442e4411f8336) (w 0x11ec4e785a5096a 0x351c767419b932e 0x47e0cd811e871b 0x6ba0cdc4b51d6d)) (q (w 0x1724694819b173a 0xf8c27543b78b46 0x20c42e986470822 0x13ac3868d4c896b) (w 0x104420d80510f2e 0x4246f045eb9062 0x8dc09b803b09ea 0xa7a01dc83115ca))))) (q (q (q (q (w 0x199c4d741098a46 0x1ddc33b8a5b0492 0x104c1ef8a4b0e52 0x5140b680610836) (w 0x203c53687c912f2 0xcbc1768a91100e 0x8de0f78a291432 0x104c14fc04d1769)) (q (w 0x4943b18ae507c2 0x32a422b8a5f046e 0x13bc0858a291432 0x180211bca290c02) (w 0x28a4270823714ee 0x115c472423792b6 0x354472c466d8a8e 0x2344015839e8fdf))) (q (q (w 0x369427284c10822 0x3b8c68e83b5000e 0x354409184309013 0x24fe3b98a48902f) (w 0x14624b0cd350ffd 0x158c0b08ed90522 0x4a0b0cef709c2 0x3bdc07b8a8d1db2)) (q (w 0x57c3ea416182c2 0x33b409084f1073a 0x13cc0b08ef709c2 0xf4c427416189c2) (w 0x15ac2f6801287a7 0x3a022b1c1610aea 0x17b4008800d073e 0x5842b585750ac6)))) (q (q (q (w 0x1c04427416189c2 0x207457b83210ac7 0x6aa190c8e111aa 0x169c3b841ab83fe) (w 0x29bc65b47018e96 0xbb419883248fab 0x25b62d18ef092c7 0xc8612487290641)) (q (w 0x260e48b8c831961 0x71e1b981c703a1 0x55612381550649 0x168c2f784571a71) (w 0x1a5c32c85f2848f 0xd4449643b38766 0x387420d42cf859e 0xb3c39c43518cb2))) (q (q (w 0x2fca4c3ca29125b 0xabc36f4989983e 0x22bc01280ee855f 0x261a012c2ed0e8a) (w 0xb1c46d40ef8692 0x3072163c3310e4a 0x1c5c2ef8ab711f2 0x353247cc5cf0c3a)) (q (w 0xf74673498f8252 0xed4209841b0c8e 0x1c2427087051382 0x266e0a08ee89333) (w 0x16c09783430311 0x191c270899907e2 0x27041da84130836 0x257c0c4499f8e0a)))))) (q (q (q (q (q (w 0x13841f8805b09da 0xed4209841b0c8e 0x13b638289991382 0x2a2c3b9857f1471) (w 0x2f724afc3f3007e 0x26863bb8a370406 0xcac4d2c38513c1 0x257c4d08a5e934f)) (q (w 0x13b401886a1007e 0x19644cc8a05133e 0xfcc6f1841b0cba 0x2704271870d076a) (w 0x115c2c444ed8e0a 0x197432c8d0292bf 0x13b4260895f05b2 0x1ab24ccc70509c6))) (q (q (w 0x2ad4115826708b2 0x1c341da87a1119e 0x340a3d0c4ed09c6 0x2664094804704ce) (w 0x1c1427184ed0982 0x2b82023c7a109c2 0x130467f42678eea 0x138c22b8a05096e)) (q (w 0x1e8602384ed0e0a 0x1e8416c865919fd 0x1c1427184ed0982 0x11fc5024047808e) (w 0x198455a841708b2 0x2704271870d076a 0x261a16cc4ed0e0a 0x11c27082ab0282)))) (q (q (q (w 0x12043b8404785b2 0x1d2422b8a050906 0x1c2427184ed008e 0x32844e740478e0a) (w 0xed47718575148e 0x1c1443c80891a3a 0x368a16cc0471d66 0x151c4af44c18c8e)) (q (w 0x69c28d841314ea 0x69e044815f07c2 0x69c1a4814119fd 0x3acc382887905b2) (w 0xed4023898f1a3a 0x273c2a381ae89db 0x21e404484c108fe 0x115c1da8eb30e0a))) (q (q (w 0x332a0d7c0471a3a 0x1c2652d8a3714ea 0x6bc20b865d1336 0x69c27689870112) (w 0x3acc382887905b2 0xed4023898f1a3a 0x19741ee8708834f 0x13b40d3841b0826)) (q (w 0x1c1443c808905b2 0x11c68e8eb3076a 0x1044044839e834f 0x27430641af8836) (w 0xe7c57283a3082e 0x3acc1da85f10e0a 0xb660d38659008e 0x13b60d386590e69))))) (q (q (q (q (w 0x9240ab801f0709 0x25e44f08c4905da 0x42c4d7895b06ce 0x297c4c388e31496) (w 0xf8402e84ed161a 0x4426084170ae2 0x263c2f882d90112 0x12dc68e84571a9a)) (q (w 0x11c7598659035e 0xb660d383b50e0a 0x196420b805d1619 0x13b61da8089034e) (w 0x244303832113c5 0x5c3ba8521149a 0x37ec1e187190692 0x201c53689628123))) (q (q (w 0x25bc1248e0902ae 0x28bc4a8836713aa 0x24450e89a308a2 0x15c41f0812b09da) (w 0x22400884c1082e 0x42c4c783f30bae 0x132c68e84571a9a 0x3acc32c81af096e)) (q (w 0x17c416c81a70e0a 0x1a8a044c3b5008e 0xe8c20b8589013a 0x132c044839f087a) (w 0x69c32c81af08ae 0x17c44c78d1d1d66 0x11e1da8705008e 0x162471b86951a29)))) (q (q (q (w 0xed45dc829a8113 0x138c6a6802b013e 0x132c26784b70112 0xed420b841108ae) (w 0x34ca048c659008e 0x138c2a48d4d1dca 0x39342d58589034f 0x5040d7cee907e2)) (q (w 0xb662d6809109f6 0xed465488f10111 0x8e2132c2650cb2 0x97c212803505ce) (w 0x8d2228c6591b7a 0x2fc14d87ff0d32 0x371c13284510b12 0x16b432c8047076a))) (q (q (w 0x155211ac2d90692 0x6bc04842d98aee 0xe7a0d7c23505b2 0x39346ad802d0026) (w 0x132c30442358ba6 0x172407086e485b3 0x11c16c809f01c3 0x19642658b1f19aa)) (q (w 0x3b8c2ba8235076a 0x8d604881af11a6 0x25c015878b1a99 0x234c11a82d9876a) (w 0x8e20d7c659035e 0x36f412f82ad04f2 0x1ffc58985470b12 0x9946e3865905b2))))))) (q (q (q (q (q (q (w 0x8d60d78161008e 0xab66e380f71625 0x13062fd86d70e01 0x151c156843d006a) (w 0x99411a841b12be 0xed40d78dc702c2 0x130420d41af8cb2 0xed4015803506a2)) (q (w 0x145a01acdc70cb2 0x371c02380350ffe 0x11446e3403589c2 0x58413285470b12) (w 0x16ac1f84035806a 0x9e46804235885e 0x3ba424486e10472 0x372c1f8840b05b2))) (q (q (w 0xd40488659076a 0x37240d3808884cb 0x8d432c826507b6 0x50401a81af0122) (w 0x69e01a81af1452 0x12240708609013d 0xfc420582d91dd2 0x39341698dcb19aa)) (q (w 0x196402383b5034e 0xd657a80350122 0x22c1d988d30b11 0x35340b288ed0e1a) (w 0xd400488d1117a 0xd632c8047076a 0x1c342728e4b0271 0xed401a84f109f2)))) (q (q (q (w 0x4201ac659008e 0xe841d9808b1b36 0x2bfc38684e30ce2 0x19641da84f116f6) (w 0x12dc3c04091806a 0x139450286710742 0x26ca070c659076a 0xe420b2c011096e)) (q (w 0x133c36d809f04fa 0x105c2088b170be6 0x7140e1839f0746 0x11c0708d4d0246) (w 0x2442c1857302ca 0x3861da8659006a 0x15cc07082d906a1 0x19641da80350122))) (q (q (w 0x5941dc8436806b 0x35340e6870d140a 0x20c432c85911622 0x222048c3b5006a) (w 0xe8420884f10996 0x19641cf8431086e 0x2441da80351062 0x5942618e048113)) (q (w 0xee438686888123 0xed4048808881c3 0x22632c803501c2 0x246193882513a5) (w 0x1b5c2fd82330535 0x13c42a485470ee2 0x22421e8e0509c6 0x196401a883101c2))))) (q (q (q (q (w 0x138c5024035876a 0x53408e408989ca 0x7bc1b3811501c3 0x66c0ef8afc823b) (w 0x59601a8a371dc6 0x256c0d3c1e112f1 0x166c023893b02ca 0x332a0b2c0471276)) (q (w 0x28dc01a8a5b0b0a 0x1ddc75741af8af2 0x7144418a36838b 0x176c514803514b6) (w 0x71451441af835e 0x6bc17d8da4839b 0x204458b4235806a 0x99601a83b51652))) (q (q (w 0x297c3bb85cb146d 0x99420780310d42 0x2b940458051076a 0xbec574813314b6) (w 0x8d42c88035035e 0xc445e89ce8063 0x2b942c88047076a 0xbec57482350266)) (q (w 0x28da018c035035e 0x1c3468e4235838a 0xd40d782fb0062 0x296c6e381cc8063) (w 0xc40fe8a37006a 0x70c2ed81cc835f 0xc40fe8a37035e 0x296a018c03514b6)))) (q (q (q (w 0x70e01a81af838a 0x3dc6aa853f1995 0x13842ed803514b6 0x9960e18a291b8e) (w 0x21e45cd823713c1 0x371c2ed802b04ca 0xd41f981c31452 0x99601880471276)) (q (w 0x534124856902d9 0x186448b82d713c2 0x12d42f580851496 0xac09c87d910f2) (w 0x24ec52d83b50216 0xc40308165008e 0x28a401a8ee30336 0x47c1328a3702c2))) (q (q (w 0x99451b8035008e 0x20ac66a8b3e8063 0x27c3308b1f0822 0xd4771819b01ae) (w 0x2aec007800b02c2 0xc42728967008e 0x17f41328a37076a 0x5966df85c8810b)) (q (w 0x66c0428917040a 0x139455d80351dc6 0x2161328a370062 0x259c0428aaf1495) (w 0x28dc01884e51576 0xc601a83b504ca 0x26ba042c32f13c1 0xc402386611882)))))) (q (q (q (q (q (w 0x11c62087d884cb 0x21441842798062 0x2c5c016827984f2 0x11c49d83b504ca) (w 0xac13c402d8062 0xed4016870d1a9a 0xb601880471276 0x1644018c2370a29)) (q (w 0x28a46e385db09c2 0x24ec1f9805b0386 0x21e202dc04713c2 0xd46e38763024a) (w 0x296c02d81cd04cb 0x8dc55f405b806a 0x371c2ed82650b22 0xfcc02d81c31452))) (q (q (w 0x16e4f080471276 0x15dc6e483dd0075 0xd4771819b0826 0xc9201dc02d076a) (w 0x21a440e88a50ac6 0x70e2c5850f10da 0xe841ee8011178a 0xec68e88fd09ae)) (q (w 0x18641e18a4b0492 0x17ac20984b5029a 0x66c4188a29158e 0x16c51b8ee302c2) (w 0x1f144d789e11882 0x11c49d8035076a 0xec11a4237805a 0x278213cc03514b6)))) (q (q (q (w 0x9941f085910062 0x9e45148dc709c2 0x24ec1f9803b146e 0x9240e14031808e) (w 0xcac4f08bc5029a 0x26bc04488e31496 0x19841e1879707ba 0x104c25a84d70c32)) (q (w 0x66c68e8da5000e 0x28a402d8a371dc6 0xed411b80310bb6 0xb4023893b006a) (w 0xfc45c188d0800f 0x313c0444031885e 0x11c68e8da50062 0x191c2098161000e))) (q (q (w 0x28dc771819b0836 0xb61da802d006a 0x1c741b3853d13c1 0x15dc4ad8a5f022a) (w 0x584514802d0af2 0x1c023893b146e 0x148c5d98108805b 0xb401a8af28063)) (q (w 0x17b429f403b94be 0xb40e6803b0bb6 0x232a016c03514b6 0x2d3a01dce2b006a) (w 0x142ce405b8b06 0x1c3c56c8ab68213 0x8de0058e748387 0x9e650c8d0f1451))))) (q (q (q (q (w 0x62c13ec34d002d 0x2ce2156c06100f2 0x2a22169c8e5000a 0xb666dd857b0d36) (w 0xbee00482371b81 0x25ac4bb80cf11f5 0x33e19b87250c16 0x3a921a8c3c90d05)) (q (w 0x20c57243b38f1a 0xeba1dac017011e 0xebe42684b3105a 0x38c431480351255) (w 0xd3457843b98bfa 0x45c0378850869b 0x1ec5ca8540822f 0xf760db801687b7))) (q (q (w 0x624207c0511769 0x106e097834302be 0x5a1b8c6f106e1 0x21fc438428d851a) (w 0x186431486351122 0xdbc18c443d90f2 0x10741bd868c88a3 0x8be117801686f7)) (q (w 0xd0c097841b0611 0x12ce3df884e8837 0x2b9225ac7bf0651 0x36ba260c15d02be) (w 0x215c20d44ed83fe 0x1c2c189441b81de 0x106c0e482348627 0x12d429c41c98f4a)))) (q (q (q (w 0x1ac435c8a4b0492 0x120461785a0896b 0x5c25a87710dc6 0x8cc15b82271482) (w 0x27840cc81570536 0x13ec4bc8a5b158e 0x1e941a183130836 0x1c4417581c9087e)) (q (w 0x120426941c98fb6 0x1dc43718e67096b 0xd0c39c81c88a73 0x28bc19a87cc8393) (w 0x1dd4516454993aa 0x1bc43ba802e8ac7 0x1ac435c85490392 0x89c00b856305d6))) (q (q (w 0x1bc4017829b0466 0x10fc3d281c90fb6 0x14e420683988a93 0xadc2a486df0dc6) (w 0x13ec0d581990536 0x1e941a183130836 0x99c01741ab887e 0xd0c14d823306e2)) (q (w 0x6ac0e4843f0f4a 0x924623402f90ae 0x72601a8a0c8357 0x33ba119c02d1481) (w 0x21c00b403b8076 0xbe097802e810f 0x352097c6870511 0xb7c02280eb090a)))))))) (q (q (q (q (q (q (q (w 0x1d7a022c08d03fe 0x3a7c169426798c6 0x275470c8a2c85a7 0x277c5ae89e285bf) (w 0x27844ea87790eea 0x35c405f8d550022 0x1b8a189c88d02be 0x80c18943438d32)) (q (w 0x357c446815f0316 0x5c17382828627 0x70c52e82110432 0x286c521852b0ef2) (w 0x137a1b8c02f0eea 0x6d4464878d032a 0xea43ab874f029e 0x84460e85df0f22))) (q (q (w 0x5c51a82e70506 0xb7c44c87950ee6 0x173c403880d101e 0x2964516876106ce) (w 0x28e45178a0d1162 0xc3928e3506e2 0x77c01782ed02d2 0xbe43d343998406)) (q (w 0x3b9a206c02f0baa 0x250c1c2443f85ce 0x10fc00b81f10492 0x13c4336877714b6) (w 0x2fc300840d1cba 0x42c6af802f06ce 0x1ca421d895b0312 0x28dc18986cb1496)))) (q (q (q (w 0x57c6b8818b0406 0x117c54441f1890e 0x14fc27885a70022 0x35c424381f114be) (w 0x57c28b815f176a 0xec6ce8b6c83e3 0x57c28b403b8c32 0x117c5448370881b)) (q (w 0x2fc2d480111cba 0x42c36583130076 0x13c40f8815f0312 0xe621b8cd8b081a) (w 0xe6601787191cba 0x2a4055824d186d 0x6e40c981911656 0xe642788559036a))) (q (q (w 0x2ed453687950786 0x16a4403880f1b16 0x28e41b38761017e 0x77c01e84fb0006) (w 0xcc439281890216 0x29640b488b1005e 0x28bc51884ed121a 0x1b2c0af818b0406)) (q (w 0x335c7288a888733 0xe6405f85a90f3e 0xe660af818b0406 0x14ac3998cc70b75) (w 0x16043ba8c6d1436 0x16a46c580110076 0xe641b885590a8e 0x77c27686cb0b16))))) (q (q (q (q (w 0x1c64392815f0316 0xbc18981f10662 0x16042b880108077 0x57c01d85168317) (w 0xec56b8bb48077 0x1b9201dcd5f02be 0x1ae4309819908fe 0x25ba0f8c643059a)) (q (w 0xc4e2928641153a 0x1aec32188eb0f3d 0x25bc0a7832286e3 0x1fd43db8e010236) (w 0x28c41c18367052e 0xbb43a2821913da 0x115c371411b9ca6 0xa6c3cf86a706ea))) (q (q (w 0x1ae4380819904c2 0x36c109811a829f 0x1e6444a884500e6 0x235c46f881d0fe2) (w 0xbb43928c7911c2 0x28dc32083310e32 0x39b43dd4073800a 0x59c49784e10d96)) (q (w 0x1451b83f30a62 0x1ae40cc870106e2 0x3a2c3838d608237 0x11643cf82138b52) (w 0x6644f7839b0c9e 0x185a1c1c6b90e02 0x29cc383851d1812 0x1ae42d483e51ac2)))) (q (q (q (w 0x2434325892e8733 0xcd403984c90836 0x1a7c4ea896f0dc6 0x1c5400b84fb0536) (w 0x37e4516814f1472 0x1451b819906e2 0x1e7c2108a0d0236 0x1ae438083830732)) (q (w 0x3584783831e80e7 0x360c2c5881d0786 0xcdc3998be111c2 0x18d454e802f125e) (w 0x1c5439186b90a4a 0x1451b85551472 0x1cc50e896f02ae 0xcdc07c411b93aa))) (q (q (w 0x1f3c497806103be 0x28dc14d802f0b72 0x25420a7c9d5000a 0x3140f3890f1676) (w 0x155451c8a1d0e46 0x2741a643718662 0x9041b8892f069b 0x1e3c28383c30552)) (q (w 0x5c0a78a851036 0x25bc0ab872317fa 0x21f40be89d5143a 0x1b7c15b85d70aaa) (w 0x1451b829b0d72 0x193414984cf121a 0x15440398c2f0b16 0x36dc3cf874b1ac2)))))) (q (q (q (q (q (w 0x46c50684210332 0x184410c8262829f 0x22541a680171bf2 0x24bc0178a85102a) (w 0x1a1415b814f0a52 0x46c506864d0dbe 0x1c8c0cc86b90bae 0xa6c2aa8a390e2a)) (q (w 0x25bc0ab8005146e 0x1ce4ea8073143a 0x28b408dc86b0f79 0x55c374407380e6) (w 0x173c3c483d2829f 0x32a401b829084c7 0x206a1a6c3e109c2 0x164c5438157088e))) (q (q (w 0xe0e17082be86e3 0x1ca456380051441 0x189431d8a4a8733 0x2dc2bc80708737) (w 0xf4e2668e0280e3 0x273a1f2c13b1769 0x39a2206c5a70b52 0x106e5008c9703e2)) (q (w 0x70c09f81491375 0x864144898b120a 0x4fe31b88e90a5e 0x5842d184e110a9) (w 0x5c0db88788293 0x70e3ba88b6836f 0x10ee43a88f310f1 0xe6221fc667002d)))) (q (q (q (w 0x14c06a43998e56 0x66e265819a80a7 0x1eb2223c1411259 0xbc13d4459805e) (w 0x86e2d1821a84f7 0x35a20e2c7790389 0x1c9454244858c36 0xef609983bc890f)) (q (w 0x1762266c4d10fd1 0xcb472944df885e 0xd2e264834a89db 0x398229fc72512c5) (w 0x1ca436245498a4e 0x150619985408ac7 0xb0a2b4c0351369 0x120437942c38a62))) (q (q (w 0xd6628f83588af7 0x2dca2cec33916f9 0x2402245a18672 0x3f607e854e808b) (w 0x13722a7c32d1ddd 0x1c9446d4395872a 0x16ae196889a89bb 0x154a01bc4e3006d)) (q (w 0x1c94062455383f6 0x16e63948e22818b 0x204a2ecc61d124d 0xcdc30545eb8666) (w 0xc3e19c830e8be3 0x92304c5310c95 0x35c44d34025865a 0xf6e19983da8c17))))) (q (q (q (q (w 0x1f9223ac72508e9 0x1cac3f3460d8a5a 0xc639380308c23 0x184e38586450535) (w 0xd4e39e8353002d 0x5a31dc665002d 0xb7400b42db85b6 0x8a6114801685bb)) (q (w 0x5a113c227002d 0xb9c00b42e585ca 0x191632f801685cf 0x5a323c669002d) (w 0x192400b464b8cb6 0x193e32780168c93 0x5a32ac655002d 0xd0400b434f869e))) (q (q (w 0x26604c80168683 0x5a04dc09b002d 0x24c00b409d813a 0x23e04780168127) (w 0x5a041c083002d 0x8b400b408b8116 0x95e12b8016845b 0x5a115c22b002d)) (q (w 0x25c00b42318462 0x9fe13f8016812f 0x5a142c285002d 0xa2c00b42838506) (w 0x5e14380168517 0x8ea12cc25d04b1 0x97411c423b84ba 0x8f612e823c8473)))) (q (q (q (w 0x19ba143c25d0ce5 0x974051465984ba 0x27e12e809e8147 0xd52052c25d0149) (w 0x19e40f9425d84ba 0x2e3c753813883e7 0x196e3ba843a86ab 0x196c32ecea1116d)) (q (w 0x195c330cae50cbf 0xd4439466590f2 0x19a611785f68ccf 0x2232336c73515c9) (w 0x90455488910a82 0x84443c839f04d6 0x19941ce83a30bee 0x19be01788ad00f6))) (q (q (w 0x1c54338c5310c0d 0xb343aa889115ca 0x22b4337877f11ba 0xe7c21d8879005e) (w 0xadc11c466f8cca 0x19bc339c5f30bee 0x19be332839d0746 0x2b943908cc91a5d)) (q (w 0xe8428c813b0e6a 0x21e41cf82cd1122 0xe7433286690e3a 0x7a4296843b0746) (w 0x198233cc969115a 0x19e21a9c66506a6 0xb3444846618cde 0xe7c43c86610c52))))))) (q (q (q (q (q (q (w 0xcf4334465d8cba 0x19743334661867e 0x21e41ce83a30cc2 0x19b232ec8ad0cca) (w 0xbc32e46618cca 0xe741d186730cc2 0xd4c32e46658cca 0x39a1a9c6650cc2)) (q (w 0x1b9c0be820501aa 0x134421b843b0e9a 0x10fc20b40d590f2 0x192c2fb4437813a) (w 0x198613e8dd88cbb 0x196c45b466585ce 0x80c1bf83908cdb 0x9f417381c31dbe))) (q (q (w 0xe7443c865d0456 0xdfe21d874d0746 0x14944b48a9d1119 0x220410d81048cbb) (w 0x18d432d88b70cba 0xe7c218843710e6 0xe7443c837f10e2 0x91c10d804086ff)) (q (w 0x10621d81c31102 0x18dc320866710e1 0x85c177421b90f2 0x42c17f83030cea) (w 0x3b7c00a84f506ce 0x1e6457b865b116e 0x238446a83a10792 0x149432187331122)))) (q (q (q (w 0xe4c01a88730ce6 0xe8c1ce887910c2 0x86c19d843b0e2a 0x85e020872306fe) (w 0x1ccc47086111119 0xcec38a88610a4a 0x104391837f0436 0x3b7c00a821710e2)) (q (w 0x14fa177c43b073a 0x25a444881570492 0xbbc439888d1202 0x29b41bf804110f2) (w 0x2c9a020c43b0386 0x3b7c446801506ce 0x1044038775116e 0xcec10b88710432))) (q (q (w 0x10ec38a839d06fe 0x192c3344041805e 0xbbe31d873c842f 0x1060208d7115c9) (w 0x21e21bfc6570ce5 0xd521d0c3a3161e 0xd562708041073a 0x14b45728af510e5)) (q (w 0x21e41aa88b70a5e 0xf6a1aac041115a 0x2234394824902d6 0x86439a866310e6) (w 0x42c0db837f10e2 0x21e40028b8f1122 0x10445683a3073a 0x193c1d0435586aa))))) (q (q (q (q (w 0x196c572437f90f2 0x1ffc29b435586aa 0x168c6098d611e1a 0x22dc2708041073a) (w 0x22dc0a4887906aa 0x13c21aac04106aa 0x7f476688830112 0xe8643c839d0af2)) (q (w 0x25a40a381e1095d 0x162c1aa88810a52 0xd9c02088ad022a 0x264c31d43db8876) (w 0x2014448888d0e6a 0x1044568b8b000a 0xcf41ed443190f2 0xe8400a843115ca))) (q (q (w 0xd544408041115a 0x17241e988be8743 0x247c0ef81ed0c52 0x224444682ed01c2) (w 0x2b9439185291ac2 0x10c408a83670ad6 0x4e400a84f90a6e 0x21e421d83a11e1a)) (q (w 0x220402088ad073a 0x1b642fc401586aa 0xb9c17086730472 0xe8600a866c81c3) (w 0x22441ee8d3d12d1 0xe845728005100a 0x10445688791716 0x5445b83551102)))) (q (q (q (w 0xce41778ae4802b 0x21e400a832b067a 0x2b9200ac041115a 0x6dc57242ef8862) (w 0xbbc1a98880836f 0x22dc2708c9c86a7 0xd4c0db888d11d2 0xbbc4408041115a)) (q (w 0xbbe32f81b7802a 0x86c30e837f1121 0x30944ce421b836e 0x5342c3850709b2) (w 0x173c57b83c910ca 0x136408188c286a7 0x2bdc294899d0bb2 0x40e43287850792))) (q (q (w 0xd4c128840308de 0xe4c1e48c5f1c42 0x2bdc46b88951716 0x22442e788df108a) (w 0x86c39988d506fe 0x1c5402088ad0a52 0xbbc44087230876 0x9a40e14353836e)) (q (w 0x21cc21f839d0786 0x6dc21d835310f2 0x14a410d87331b06 0x10ec38a8041115a) (w 0x6dc17788810e46 0x3a3445f41c3911a 0x1bd4102826992d2 0x2204294801510f2)))))) (q (q (q (q (q (w 0x22dc02088ad05de 0x1f2c0db843b0eea 0x1c54294873311c2 0xbbc440814d0e46) (w 0x6dc21d8041115a 0x1ae40be86e286a7 0x1d34052842301d6 0x21e4268872d0082)) (q (w 0x10ec3ba88b7040a 0x162c4ca417d836e 0x5f448085c91122 0x22dc268820501aa) (w 0x223443c81990eea 0x10445688710386 0x6dc17788810876 0x1ccc47087cb04d2))) (q (q (w 0x1c8c38a85290436 0x22340a688710386 0x10445682ef1102 0x3c3a06ac1b70876) (w 0xcdc446417d829a 0x6dc02088ad01aa 0x22441cf82cc81ab 0x85c439888d1326)) (q (w 0xbbc44080d5006a 0xe8c02088ad002a 0x2e4a06ac879073a 0x14420e1c7330556) (w 0x14c452e863d067e 0x1a9414d4217829a 0x9a61a0801a8437 0x290c399815b0411)))) (q (q (q (w 0x6a0adc7211726 0x53a104c32b067a 0x10fc00b89e30482 0x5f44f142cd85ce) (w 0x20cc4dc8211059a 0x640a589810f1a 0x164c0788d2f00c2 0x290c0a38a0703d2)) (q (w 0x235c44a88e1103a 0x82439988d510ca 0x2e4c2fe8e4f0a52 0x1c9c27d8a1b006a) (w 0xb741158016859b 0xd5615b89ea85df 0x183c30b82590c9d 0xdfe6b086b90e0e))) (q (q (w 0xe4e52980051489 0xe760028d711265 0xd1a0e0c0090381 0x2864514856d0792) (w 0x4400681b6873f 0x2f9c69481090026 0x17ea084c72d1dfa 0x1b9a1d0c6970776)) (q (w 0x2e8a1d1c2e70c96 0xf4e50c8917191e 0xe8e26286970745 0xf6e2c58dff0a19) (w 0x12e075804b01cd 0x274c4ec8d0f13a1 0x10c62c8845081cf 0xea21dc56b139d))))) (q (q (q (q (w 0x48406a4451810e 0x383c29d83b2895f 0xbc418243b38c6e 0x3dc27c42f1821e) (w 0x25c3cf88b70a8e 0x105c26184b70116 0x326c3cf40978822 0xf7c1d885ed01ef)) (q (w 0xac2a384f88a1b 0x133c026809f0f3e 0x105c04b84c3096e 0x33841ef850d0822) (w 0xae270864d1b42 0x2ed442c804d01a9 0x151c3cf84570826 0x287427084f109ea))) (q (q (w 0x1da4251409f941a 0x1c4c2c4895f08c6 0x3ee2a380fb0246 0x27c02684b70825) (w 0x3ec56b80d5176a 0x27e5068a1d09c2 0x3ee4b781451245 0x1754270809f09e1)) (q (w 0x5a42948a1d0056 0x14bc2988a0d006a 0x14a468c8a1c8057 0x20c445b409f8a5e) (w 0x3b246a844178ec6 0x1dcc0158a348947 0x2c442c188170fa6 0x17b425184e10762)))) (q (q (q (w 0x14c45068529143a 0x15cc0ce402b8e9a 0x6762f684a31936 0x1e7c0158ca91471) (w 0x287450685ed033a 0x1e7a015c5290a62 0x28d2251c19d0bda 0x63225bc77300e6)) (q (w 0x2740c6c1f504fa 0x207429f450d8252 0x28bc7618249113a 0x14fc55684ec8a6f) (w 0xa2412481570eb2 0x12dc517896f13aa 0x28740238a2d0a1a 0x2c4425185551472))) (q (q (w 0x24bc01784a38252 0x2f40e3450d8056 0x1c043588e1e817b 0x275431583350492) (w 0xf0c1ef813b145e 0x6322a3cc9b017e 0xefc516418d8126 0x206445281a5171e)) (q (w 0x63421c8249063e 0x4ec7658a2f13aa 0x29946aa8b410786 0x24bc50e812909c2) (w 0x1e7c039841e831b 0x33ca0c6ca1d031a 0x365c51c84b703ea 0x10cc21783bd1d96))))))))) (q (q (q (q (q (q (q (q (w 0x28740c6812909c2 0x365c67d418d925e 0x14345a28a1d031a 0x28da015c02b125e) (w 0x10ce015818d9ae2 0x25ba21cc6470e69 0x1ca4124854f0cee 0x1d4c4ea82ed145a)) (q (w 0x14517834f041e 0x24bc286c7390656 0x161e0158a370866 0x2fc14889b70f3d) (w 0x16261a787388523 0x28b42c48afb13a9 0x164427883a51cba 0xf0c3cf8a770b06))) (q (q (w 0x107c5178bb5041a 0x16222fcc4e1000a 0x275430f85cf0b56 0x13c41d28e5d145a) (w 0x1e7c53b85830216 0x13840028a2f0b52 0x4ce099857c8b57 0x15f62eb82370185)) (q (w 0x9242f580e91cdd 0xd3c1c48387014a 0xefc51a89d50e72 0x28bc2be8a2d0cd6) (w 0x15c09d8a0d125e 0x41427087d31d46 0x16ac0998b8f000a 0x17e4002841f141a)))) (q (q (q (w 0x161c02bca371006 0x26f2052c02b0866 0xa244ea4133888e 0xa263438005145e) (w 0xe1e57a8a350872 0xe1c1dfc7531459 0x10ce51b8591070f 0x15f60158735146d)) (q (w 0x28d43238289041d 0x28b439c8a3715ea 0x28dc3a68b110ad2 0x283409984330afa) (w 0x29450e892f0a4e 0x213a052c02b146e 0x29b457b83250a06 0x292219c2490e4e))) (q (q (w 0xae0158a371ae2 0x397442785cd0ce5 0x3b2c4038d5515ee 0xa3c085812d0ec2) (w 0x138420f81bd1472 0x1cd451b8df5143a 0xb7c2fe802b12a2 0xa3a052c62d07e6)) (q (w 0x57c29b8e6d037a 0xf0c1fa8bb50276 0x107c2708a37014a 0xac39a8df5143a) (w 0x2964ea83f30bfa 0x28e454b81dd19ad 0xb7e270835b06ce 0x1cc51a8a7919b9))))) (q (q (q (q (w 0x140e66b84f287eb 0xb7c05283f5145d 0x1cd451b8df5143a 0x296015895107e6) (w 0xfd600283f5146d 0x14de2aa84b71471 0xfd60028a3707ea 0xbb42768433100d)) (q (w 0x10ce4ea86210b9e 0x28740238a2d0676 0x29450683f5145e 0xac4a88a3906ce) (w 0xfd639a8a370aaa 0x1dcc51a84250535 0x151c3cf8ca91472 0x1cd451b83f50bda))) (q (q (w 0x98a052c0a5141a 0xb2c0aa880715ee 0x209c4ea82ed09da 0x108c1f9853310de) (w 0x1cb430c81690bae 0x28bc39084fb0676 0xe144178e1a82ab 0x66437189d50d62)) (q (w 0x397434b84f108ae 0x2ed46aa83c30f3e 0xa3c085812d1d96 0x28b40238287083e) (w 0x29430c8a2f02aa 0xb7c270833b0e5a 0x28e44b7802b12a2 0x113a0aaca39096e)))) (q (q (q (w 0x13845a086cb19ae 0x17b4130828684c7 0x39741f08422850f 0x39b476580bf176a) (w 0x335c27984f11a6a 0x13840aa8263050e 0x28ba052c72d014a 0xd9c51684b70866)) (q (w 0x15545a28a39008e 0x254419d80a5143a 0x296017818d0056 0xa320aac4570ecd) (w 0x95c30a4263813a 0x155467d428787c6 0x32421facd71146e 0x1ac44ea8bfb0662))) (q (q (w 0x8fc12082b70dbe 0x1eac0e0828b051a 0x1cc173843f145e 0x11c04e8a2d07ea) (w 0xbc50e8df50e46 0x35c451b80a504fa 0x10940af82908867 0xa2c039829b04b6)) (q (w 0x9f4173809d087e 0x113e6c5825a884b 0xa0c114803b116d 0xb9c6af829b089e) (w 0x10cc052827d09c2 0x3b2c682453380e6 0x13842998093010e 0x10cc0528073084a)))))) (q (q (q (q (q (w 0x174c1188b6e814b 0x335c13342318c92 0x13843a381dd037a 0x10cc0528a3519ba) (w 0x1e7a052cd71146e 0x28e453c8ca911de 0x99e36185ed0ee6 0xec4278895f0825)) (q (w 0x138464d879f1952 0x17540a144338bda 0x335c17b828f07be 0x1e0c56b879704ca) (w 0x1384344843307c2 0x99c51b41438bda 0x10ce506858904cb 0x28e44ea80c512dd))) (q (q (w 0x326c2d383e1006e 0x28d421f8d8f0f3e 0x24bc4a881430866 0x28342f68589146e) (w 0x27c2318290806f 0x22a43e5816d0276 0x1b9c37286b1152a 0x1841e184090816)) (q (w 0x10fc04d890d03da 0x14c45068035145a 0xac4a881150e42 0x26e052892f067a) (w 0x2ed428a8dc5012d 0x10fc2f684e11936 0x102404d8416812f 0xd451787ab012e)))) (q (q (q (w 0x22c51a807305ce 0x162451b8531141a 0x3da04bc0a5125e 0x26e2f683b10812) (w 0x283401b8267012d 0xac2c48a370a62 0x275201bc0a5125e 0x20343bf826b0492)) (q (w 0x1ee4516821905fe 0x28d40398035145e 0xce408a82df04ce 0x25e030850d146e) (w 0x25c20b83e1053d 0x165460640978136 0x203457b8899152a 0x66410c82ff100e))) (q (q (w 0x28d401a84c3145a 0xf0c390862b04ce 0xa442a18519145e 0xb7c08a833f09c2) (w 0x26e2868a370e32 0x275204fc50d04c9 0x28d401a8a2d1246 0x4ec1ef8a2f013e)) (q (w 0x130c570409b8136 0x1e7c2148ca91472 0x25c0a1809b1936 0x25442f6850d146e) (w 0xbec3ff8a76812f 0x13845da8a650f3e 0xfb204dc005083e 0x27e2178a7711a2))))) (q (q (q (q (w 0x16a40ee8ee91815 0x83c04d809f0f3e 0x28dc0028739083e 0xdc04b8a0d0a62) (w 0x1384052892f0056 0xde14483be8057 0x28e204bc3871419 0x149c4018097088e)) (q (w 0xac50e8529146e 0x1b8a015c0a5125e 0x9f422840978d3e 0x9da04dc00909c2) (w 0x191c39d409f8966 0x3162708d04814b 0xa32026c04d081d 0x1cb40c640f785ba))) (q (q (w 0x636198802e8287 0x50c51b84fb0a6d 0x11605a8044841f 0x2d628584710a11) (w 0x28b402383131419 0x1e643f889d5004a 0x2bdc46b889511c2 0xbc19d860711aa)) (q (w 0x1c541078a2f0056 0x28dc27d85551472 0x1c8c19140258286 0x238440e82ed031a) (w 0xac0a18a370e1e 0x55c4b74265805e 0x1eaa132c9d504ca 0x83c0a18a37008e)))) (q (q (q (w 0xd9c1088730808f 0xa340c682ed0e1e 0xb9c21f89d512a2 0x27402383f50946) (w 0x28e438a802b141a 0x50c51b84fb0aaa 0x96012827d005e 0x28bc012862904c9)) (q (w 0x960a18a37041e 0x177a023c78500d1 0x1a638e8691043a 0x239c2ef82fd0eb9) (w 0x1bfc37d86ed112a 0x18a40e48a348287 0x72651787ab0c46 0x1a6c36e82af02a9))) (q (q (w 0x358435c85a70f3e 0x18ba0aac56f0e8e 0x28e42aa8155037a 0x5560e48619096e) (w 0x4ec2438d310e1d 0x1554015851d13aa 0x83e2ae879e8393 0x1dcc51c8a790aa9)) (q (w 0x92c188421d946a 0x6ac4708341103a 0x1c5c19b81450e66 0x28b44ea82b70d62) (w 0x16a40de829b1636 0x11e41bd841d0f3e 0x15544b7802b08b2 0x13840e441ab8e42))))))) (q (q (q (q (q (q (w 0x6ac2d48b1b0912 0x874517855511de 0x55451a87731472 0x874477820f0393) (w 0x28d43b98a390aaa 0x42c2708502841f 0x1e64107835b0606 0xcc4176870f11c2)) (q (w 0x23bc0d587190056 0x28e410e8a2f0aaa 0x7240aa8a350ee6 0x90426e41ab93aa) (w 0x98466b8a968393 0x9ac0328c00841f 0x1d0c0888937165e 0x1d1406d836306ba))) (q (q (w 0x1ea43f884ed0432 0x6aa032c2ed0f32 0x36e4e28555041e 0x904173827d0505) (w 0x3b2c1928b690126 0x44601782ed0276 0x83e212809b0189 0x2fc6aa8a770f3d)) (q (w 0x42c108811109c2 0x20743cc8e090602 0x634176870f11c2 0x28bc39087150056) (w 0x2754017835b00e6 0x446085828e817f 0x215c686895712a1 0xcdc39988e10f32)))) (q (q (q (w 0x2fc49789d5031b 0x1c8451c87150056 0x356205fc073145e 0x1c3c470881d0e42) (w 0x5144b7421d8056 0x1cc517821d0497 0x83c559870e84cb 0xac0398a2f0276)) (q (w 0x20741328487125e 0x83e015870f11c2 0x25bc11386310be1 0xd0437a829b03be) (w 0x996017892f0056 0x9243908337195d 0xbc49782650496 0x28bc38a802b041e))) (q (q (w 0x28e405f89d500e6 0x23841248022817f 0xcdc10e873304ca 0x1c5401589d5029a) (w 0x24bc0398a2f0e42 0xac0c6420f804a 0x1cc51787210e2a 0x28e41078025125e)) (q (w 0x36c05f8a1d13aa 0x391a039c1ab02aa 0x15c41ba40bf8ae2 0x3545ae80130536) (w 0x8a414640db84c2 0x55614d82e704fa 0x98405f8b5d0019 0x2fe0a0834901b6))))) (q (q (q (q (w 0x2fc130818b1c8d 0xa6a05fc1410692 0x1c0400840db844e 0x2be20c5c6b90842) (w 0x293452186e30676 0x62c12f84c3087e 0x62e380801111d6 0x84413e88f91279)) (q (w 0x22ea0c6c0170516 0x62c35b80ef02a6 0x69435882c708e6 0x634120815b0a7e) (w 0x1e6444a8af70f52 0x238446b88d5103a 0x281c17683310e1e 0x6fc04583f3007a))) (q (q (w 0x290c30e82e7087e 0x24f404d834882a7 0x56e3ba852f0a42 0x6344bd82410ced) (w 0x20743cc8895127a 0x257447088d70cc2 0xf430e81530e1e 0x22c21f83f305ce)) (q (w 0xcc417687251486 0x1ae4143415393c6 0x1645da418b887e 0xd04134828b15ae) (w 0x22c0c58a4d02a6 0x240078035087e 0x89c146415385ce 0x33da0c5c04f0536)))) (q (q (q (w 0x1f2c0c5828b00c2 0xcdc5c9873311c2 0x13c142418d84ea 0x634117804f851a) (w 0xd044f186f503be 0x1384227418d85ce 0x2464304897a834b 0xa2c0438083127a)) (q (w 0x17f44f18331034a 0x53a0d2c7190c52 0x25ec120814f8b26 0x360c4bf80870516) (w 0x278c198870f11aa 0x18a40d280ef0792 0x20746b7897a834b 0x18a4390873311c2))) (q (q (w 0x24f44f181ab8e32 0x694195820f84fa 0x18a439082e7031a 0x1de40ad81531436) (w 0x83c1a0418d8eea 0x56c0a98a1b0656 0x35ba0d2c7750ef2 0x30942dd420f8e42)) (q (w 0xfdc27b85d90ab2 0x23043c983a507f2 0x7e44ae88c50fc6 0x2bdc445820f0dea) (w 0x235446f881d112a 0x6448c88e111ae 0x182439980f10216 0xcdc0f481450be2)))))) (q (q (q (q (q (w 0x173c3148721140e 0x6404d893c8033 0x6601e84e113c6 0x164c107cb3113c5) (w 0x6407782690792 0x290c0a98a1b0c52 0x192c0d2897b1726 0x1dd43bc815b031a)) (q (w 0xadc02880168033 0x95c0c186df0dfa 0x293435c8e9b0c9e 0x663ba82e70032) (w 0x169c077852117a1 0x162c240897b1c6e 0x23ac38389e31ac2 0x66435c82931aee))) (q (q (w 0x2ff2028ce9b1486 0x164c0a9c9e318b2 0x3a6c52180ef02b7 0x1443268a1b0a56) (w 0x6362708d8a80a3 0x1b8c22b845509e1 0x35842d48e370d3e 0x63430b87070536)) (q (w 0x14427083e90e02 0x1464bd81990d72 0x2acc40e817d04e9 0x5f619a820b11c2) (w 0x9ea0c6c77512f5 0x164c295862b041e 0x82469e41a58792 0x1e6a0d2c0ef034a)))) (q (q (q (w 0x117407887c10dde 0x1ec4f18249028a 0x18ac390833f03d2 0x1b8a105ca1b0a56) (w 0x1ac4094895f01c2 0x1a5c53b84f10b9a 0x39741e1884f1c36 0x146457b89e30022)) (q (w 0x57c46a841f1aaa 0x82c13d893d18f2 0x286c29581a509c2 0x1c840048a43006a) (w 0x3860288a4d0c56 0x2acc50d852b0c0d 0x57c28c89e315ae 0x3c13d893d0676))) (q (q (w 0x2627087170012 0x1e341d988b519c5 0x1e6422585a105e2 0x238422087cb0fe2) (w 0x7a448286070432 0x24297833f1046 0x175c01e8a0709f6 0x5f44f140098e2e)) (q (w 0x38400480ef0a42 0x640288a4d031a 0x1cc05f87750ef2 0x164c1c789e28013) (w 0x148419d860711aa 0x54a00cc97b0e32 0x2c8c3a58d610b16 0xd46db84211486))))) (q (q (q (q (w 0x56c4bd40518332 0x1440f88a430a42 0x148413d8019149a 0x1f2c62c845c8033) (w 0x1c8c0f881c311c2 0xfcc32082090a42 0x29344c989e280a3 0x3bc00c805101c3)) (q (w 0x1460398775017e 0x278a0a9c2cd12f5 0x19344d584cf10f6 0x54c52686b90842) (w 0x18dc39988e10f96 0x286c01a8a431726 0x148400c820900a2 0x1dd405f80ef0e46))) (q (q (w 0x1c04591401980e6 0x278a028c6b90842 0x4fe52184fb027e 0xcec3038ab313c5) (w 0x144526813f04f6 0x286c01a85ed1726 0x207409d8b68827f 0x31e447089e3018a)) (q (w 0x1c841f9827b0676 0x27fc4bd4153949a 0xcfc1f988e10f96 0x29bc4ff415b82a6) (w 0x181c377897b0cee 0x1c841f9824902b6 0x278c0a9833f149a 0x2e4c093867682a7)))) (q (q (q (w 0x1f040788a6d0dde 0xcd439289ff03d2 0x49e32083f300f6 0x137c4ae80651485) (w 0x23845a0800d077a 0x9ec49e870f02a2 0x295c503813b024e 0xcd4392864109c2)) (q (w 0x42c6d4415b92f6 0x290c032874512ba 0x35543cc8b2309be 0x9ec38782ed11c2) (w 0x1c942708a57140e 0x5140934065866a 0x278c4bd815b00ca 0x19040a986b90e02))) (q (q (w 0xf0c04f4065827e 0x257204fc5cf0a32 0x54429f84490596 0x1384124809f0276) (w 0x290c0288a4d13c6 0x24f450d80350bda 0x14bc295872f04f6 0x1dd43bc801900ca)) (q (w 0x660048073017e 0x96c14d82270509 0x6aa028c2e70682 0x1dd450d852f067a) (w 0x193c21f8a4d13c6 0xd44f940658eea 0x1dd467a409f9c9e 0xa341aa825a824f)))))))) (q (q (q (q (q (w 0x1f240ba80610516 0x35644bd881b03d2 0xcf429782e70536 0x4a09fc9e30e4a) (w 0x393c0e385731b6e 0x1a6415e8ce518ce 0x393a0a9c6df11d6 0x54c35c825b05de)) (q (w 0x1f244ae817500c2 0x206c085811508ea 0xe246ac85e112f6 0x1c6429782e70536) (w 0x278c1768725067a 0x54c0f4897a82a7 0x1944f18127027e 0x1dd405f80090032))) (q (q (w 0x36c18c406580e6 0xfbc42b80db8682 0x64004877500ca 0x14e2032c073017e) (w 0x1b7c21f827f1abe 0xe440ff876d0ede 0x145a093c27d05ce 0x2b8c3a1413f82a2)) (q (w 0xdc440a80c9018e 0x49c09f80ef150e 0xadc11480d509ca 0x79452b8a070422) (w 0xa6c330895d12f6 0xcc41c881ff1232 0x49e13e82e713c6 0x1e3c1bf83c31615)))) (q (q (q (w 0x2a1c54e881b013e 0x25ec2908c590b26 0x96a0a9c9e30662 0x24c0aa82830c9e) (w 0x54c1a484e1027e 0x4fe3ba82e704fa 0x1a7c15f845b0dc5 0x1b8c21f84b482a7)) (q (w 0x98c63341558dbe 0x27425a415b8c32 0xd220afc28d0dca 0x14ac0bd8a9d018a) (w 0x10fc12d8a1b0506 0x1a640ad815f0c9e 0x4fc3b7815302aa 0x7fc14d89e3024e))) (q (q (w 0x25ec13d80090722 0xb9c032893d04fa 0x2fc03987750032 0xd240a880c4824f) (w 0x237c42284030792 0x26463689e30e1e 0x14ac52680610126 0xa0a09fc7751436)) (q (w 0x193c21f813f04b6 0x546173827d0c32 0x27435c809f027d 0xaec0a8828d0dbe) (w 0xa6c13e82e70eea 0x546159829a827f 0x24f40048127027e 0x1dd4032827b0032))))) (q (q (q (q (w 0x73a004c0bf00e6 0x117c0f540198066 0x1d1c346894b1512 0xcc0ee8a748067) (w 0x19653c85d509c2 0x2a2c15580bf837a 0x8e2004c0730012 0x7744df40398072)) (q (w 0x240a0834909c2 0xf6472e82d880e7 0x5842bb84e100e6 0x5041a4869d1b0e) (w 0x31ec4e640738012 0x13840398baf1cba 0x361c6c981610d3a 0x1ce00481410692))) (q (q (w 0x192c34c82dd0dcd 0x168c76e854c824f 0x100c2828102827f 0x9444228c5f1c42) (w 0x237c44a886515ee 0x18a41e488d711aa 0x331400041038b9e 0xfc3b98a1a8003)) (q (w 0x91c4e7415580e6 0x231c4bd415b91de 0x57e526893d13c6 0x240ef8205019d) (w 0x5ee102884a819f 0xf2c26a80450535 0x168c27485ef048e 0x5f60398c86808b)))) (q (q (w 0x32520adc4e902b5 0x1f420182ad0276 0x80c0b485c9092a 0x3164283407d8792) (w 0x2bdc422807d0b16 0x235446f881d10ca 0xf24198870f11c2 0xd242928a4d13c6)) (q (w 0x636004807302b6 0x1f42c58bd70a0d 0x20744328af7108a 0x1c3c47088d511be) (w 0x29244ef8c110662 0xd24292818d0ee6 0x2db40aa800902b6 0xfb)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17879282284589851341294028131688178508545904571088041083740185),(1,67),(2,2040039),(3,1117018615159128116),(4,1835129),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496821),(11,8560081975006121230376),(12,41709335863394957172044573948503031941),(13,9298122884633263546420),(14,1459208065542299657),(15,93393873249063318258499606),(17,1950089428668301334),(18,123155570753623),(20,130868728892618215167950853),(21,15033172057),(22,136354811420792),(23,1253428),(24,56830176156968597781772357289642287129),(25,9335133490567096008914),(26,16175112393),(27,616561846826171925847058325545),(28,887303695665373225),(29,64987511265543729355743364),(31,16107044936),(32,84122438516868),(33,886396201694690895436865437737),(34,8855477610603995529369),(35,983027758150590121552694681609),(36,129659876868988179732037639),(37,7674638256168252833927),(38,14429528199),(39,8560118009300698325032),(40,8892375605094384042024),(41,13825663119),(43,67707778899177176229150816),(45,7564011834922329342097),(50,139104328909015),(52,107599010100150317097590829),(56,8301814043876300824628),(57,2072697),(62,72544035579955703110344744),(63,178283314408939000453610389508),(64,74959046177398833338679416),(65,79723788034088),(66,1116958682111189017),(67,84121834545192),(68,14161658060),(69,110510113611816),(71,79723788017704),(72,14361501719),(73,84121834528808),(74,1135037413527888044),(75,8892402614602286104749),(76,84122371432488),(77,118207768748072),(78,110511187370024),(79,9298244507111969988713),(81,7379346223155702169641),(82,136902688047144),(87,1207024624592855044),(88,222108194734179),(90,103367511405016791359545366),(94,6383294111765480226949),(95,16980508887),(97,1026936177184374916),(98,1035946125218201734),(102,123709957996697),(103,39880896754121473457247840152785723412),(106,9798992004),(109,103364025548840),(112,76170812696489731849265177),(113,569512871704852527901645709457),(115,846820508001935184364661293078),(119,1753174),(120,20106967047813607907177487843408920584),(122,129660504112334830194294803),(123,72846340749789059206938664),(124,39549238965584192134289525294189715464),(125,554628271166380118549740199961),(126,1017933926738600083),(127,6936696433976968110220),(129,4203860631213328252579852863207912199814561817),(130,14899929286),(131,1040449724912705683),(132,9187564039927511048352),(136,9298167939327006572565),(139,1785000614852978257084345745612805),(141,16175128805),(142,309514329519489523862856769561),(143,8855450575807863488632),(146,10000425012),(147,1085493418237730856),(149,126458199482487),(151,37783101291044110716018729),(152,86321663090740),(153,136903559970912),(154,846774596413063205),(155,10000310324),(156,5756068780064155664437),(158,14647012049144898576388),(159,8486515702034146640072),(160,2072663),(161,8458074322377402419131193340895253),(164,8486515702030253834374),(165,103366958029716727928135687),(167,1022567792147868562754642427935),(168,1548453),(169,72846562205301783039156388),(170,131954818097224),(172,103366625961301252696891399),(173,1080990369507369113),(175,5111736718482048704646682021134377),(176,15101255881),(177,14362542231),(178,9150598484838996770936),(179,15503909071),(181,2393574419183758345369718553321497),(188,15099961385),(189,123707407343668),(190,131951596871704),(191,9335079445720555003957),(193,76171219011327288455594156),(195,132506252337312),(197,70124486732192969946202152),(203,8892371093253386739848),(204,1974449),(205,123709689569481),(206,120410953293981),(208,1013431975908999325),(209,2535519094830290084594336280002568),(211,1116958680500379673),(214,16710549528),(215,1117024657037074519),(216,120960709066900),(219,80273342496888),(221,1080930438539386967),(222,2072805),(223,1085495067438293168),(224,8560325195776761331845),(225,930999826210075464567865671736),(226,136347025940567),(227,6383294111765480226956),(228,50477117549399349272174645),(230,1117010363386044513),(235,1459210814321369092),(238,139102651039951),(248,1085494519158980808),(249,29962032558117280240548112107304732894605932175378),(256,14428971029),(262,14430101654),(265,1085495069049020623),(267,46694245113413990278587562296825159705),(269,1031448573240705076),(272,2109620692288900960889202582650885),(273,10773132750418941878276),(274,3434472668208656014158568672651578567322443782),(275,95118829191208),(277,125905692565544),(278,90718635196456),(279,125905154768936),(280,127008962027560),(281,136352931709028),(282,1117015860944183383),(283,10201784453),(285,1026915284114505769),(286,1026911433608568873),(287,1026915284114505781),(290,2150190453584585897409895756611588),(291,123709488210073),(293,1008859096780316695),(297,252559716987521837668862312452),(298,732894659248524227467590967313),(299,127004801294376),(300,11208278057),(302,1116994422614433833),(304,139104395911375),(308,9298122851647712821288),(311,17281748935912820717339926705188552712),(312,1040457422702567571),(313,14905446623357811671084),(315,1396172513025105961),(316,6937198167393267421107041015103510),(318,12416393256),(320,693273020434019437374643249160),(321,6789194543930004275240),(322,8560118009300832780328),(325,8560118009300832550952),(326,8560118009300698333224),(327,9298167939327006572692),(329,1085495069048963248),(330,139104395829405),(331,1751958533056086060),(332,89464347826477860678443013),(333,172),(337,13171245515396144726036),(338,2072669),(339,120960708747417),(340,1085494517279801510),(352,14610298719827592028177),(353,99136381680793537099407385),(354,2109625641027444592700574591664153),(356,13245257667273902309390),(357,93997782959210404992327709),(359,136903560470614),(361,69219305189670870863249510),(365,11879686184),(370,11879456808),(371,16174686248),(379,12013690932),(380,12013682741),(387,1026942775261200536),(388,7932946729590055813172),(389,83568722632727),(390,11437445226700862644249),(391,2048741269480584727788373781192724),(392,846777896962129972),(394,828760198978109492),(395,846774597487591476),(396,846777896022474804),(397,8376892688969619483514553105850423),(398,123709487816756),(399,1396146674501730326),(400,113945095885355379587473449),(403,5838675991),(416,12415565864),(417,8892402626147359522989),(418,13134644792563942072388),(419,103366625961301252495368217),(420,14362288214),(421,1085480220675416200),(422,1139532765945471175),(423,16711622696),(424,7261394825205866787606221319233577),(425,455606065193757819211090419753),(427,1080973870121099336),(428,31435650370187261385031688),(437,30226798351064124178899015),(438,12684992564),(439,12684861492),(442,139104395952301),(444,123708816695429),(446,1135039063399170237),(449,8892393596405767504012),(450,93091900066591641499508756),(454,107901241338854799837470745),(455,8376890210369236453171560085528607),(457,8053940326),(458,32039854985043498058162180),(459,3969998171224803875597914686913573309043097604),(460,14362271799),(461,1117019159009239113),(462,16710942744),(463,6937198167393267421107041014636569),(464,1085495068914720932),(465,1085493419378843688),(469,107598678099293235598630980),(470,103365100068916),(471,245448970660344898395940860252269840549778775014391824),(474,9150242665829321605160),(475,123709488177312),(476,8892015257198864949272),(480,1026932878649892996),(486,108202919607636518232317959),(488,257522661258232974810745610247),(489,54503378359982797874707006628448223257),(490,12027736547755672788998),(491,2353014560199572512209739983388680),(493,41210591143806215389094098511211995144),(494,16712081448),(498,14430027799),(499,1013430877135978650),(501,124826092151012864009953309),(504,1035945575865442438),(509,933437922708050614251583627289),(510,20771479608898340068388040859938267161),(515,76171182117838041390915780),(518,131956362371276),(522,107598678045236294161080325),(525,963880279541096502),(527,126458535796936),(528,132506654974153),(529,9150634525732254580777),(531,76170591758966837843533957),(533,9150670546281123864696),(534,15053020595190753755202),(536,101166076895284),(538,114852565071885135562367005),(539,8892235975917911089192),(540,16711753768),(541,1080987620459790540),(542,44130736737887397350023220),(543,132506789158952),(547,16980582614),(550,703177750449056501326776868884),(553,126941195970631135958433804),(562,124824837894019089416249366),(563,20770972434753861260879126160298131476),(566,1393949038524403711302006833300558317315342344),(567,108203214755541699263078479),(573,136905305628891),(574,126941269766614630185615374),(578,13208377720165559361615),(579,1396182408629755926),(581,1085491220020060320),(582,1697887849535553558),(584,2039969),(585,16175177933),(592,126035128835749417312296977),(599,84122639843460),(604,1121519466007363680),(608,9150553418602596302968),(614,1085491214986363016),(623,1085494519159013581),(627,123709756727431),(628,123709488226457),(629,72544109497576520995094580),(630,11363649245956488470569),(642,886468435123296014099766976591),(646,1121519466007232537),(648,84931503408416280751300630),(649,15237542059880246140953),(669,732891939054749633958316810245),(670,35062058772539289297428500),(672,89464311009554755215458329),(674,217894373905014535678446452744),(676,28412966823206172338888711),(677,76171219038349435975631013),(679,770029838001851637697752670233),(681,1080987620392280209),(689,4169428086949006450729),(694,1117010368754556953),(701,127007620456614),(703,123709823778969),(708,2039848),(710,35060781945919411260652900240966467601),(711,1040449724912705671),(712,10537312308),(717,1116958684795379737),(718,89464237222577360865640473),(727,136897251049496),(728,125357748543540),(729,17281748935912820717339926705188536328),(730,107899876279781799720288264),(732,2089306088687998771623656480251911),(734,12013756469),(739,136903559659545),(744,9298244508218461790415),(746,15436906723),(749,125908847091913),(752,292180447668761823200202113044),(753,1022571721747150195846537592854),(754,1085468676877189172),(755,123709756670112),(756,47152571545458569151684633),(757,279796513804061952542343634966),(758,14430101705),(767,8376895164849698054275101964558358),(768,1117015317564457080),(770,1022614034150836707867652309014),(772,2454458795565731116368331922415633),(773,762626982664218128420459421716),(774,20771337619650504671431755893536186393),(777,138001058529332),(802,136904835899432),(803,136904835670056),(804,128108608659496),(805,132506789388328),(807,132506789404712),(808,6287839163019889684014624204308484),(809,9335169512215610851380),(810,128108608430120),(812,8855486620552901754921),(816,96767560589352),(818,132501688492072),(820,8560320698773867495464),(821,16712081637),(824,930967483828757845254844260377),(827,767558489734897463723427094553),(829,36573843357952170841579545),(830,15827698258648691277843),(831,15089733919008555704326),(832,132506655170726),(836,115462210887732),(841,9187442429540881432662),(852,1135039063399366860),(853,20106967047813607907317120324658978841),(854,1135039063399170220),(855,1135037413527748780),(861,1085494519158989007),(864,123709958086809),(867,2821343733379026939720365128847938325047312392),(868,68912350773724520380702745),(869,1040449725516685447),(873,123709957996729),(874,72846599224890719823233164),(885,262463237633895815541051154436),(890,132503500488756),(891,1052280468710870499102741045273),(896,15973703895),(897,103366958002694579468787734),(903,13872496536165005320245),(930,93091014604860055328464916),(937,16711983305),(946,136905372205108),(958,1751936540138848260),(959,3481897),(962,12618036865012607426579),(963,1022563257273840241868556894227),(966,1842008532686258180),(967,3514711),(970,3514653),(971,109411407282228),(974,812120101089506725772176728089),(983,3481873),(984,3547409),(985,309520071880095088914819391508),(986,14942340130748496445506),(988,1035953266741813289),(989,8412697197792869286036),(991,2941239),(996,3514649),(997,3547417),(1000,3416349),(1001,122060220809351),(1002,770028023580109044627605233686),(1003,3547421),(1006,3514655),(1007,3547423),(1013,19607897928538539447156311339269521416),(1014,1044961019980455988),(1015,74961518288809287799062648),(1016,3547433),(1017,122407650373614628820762655),(1018,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,130567973429475023482552332),(1022,1080990367828746281),(1023,5756068781163868618805),(1024,93391585744695292663595016),(1025,2039860),(1026,16711024712),(1028,574473397533615120672154124341),(1029,16712007833),(1038,3547447),(1039,124826092304153396034289690),(1040,126035128804232467466305562),(1044,17281748935912820717348933904443293704),(1050,164716274055689075975598020949451015897105),(1051,125731864331660682236395552),(1052,1085470876638617745),(1056,15101288601),(1057,99438502491269246541676566),(1058,3514697),(1060,126035018231867610875183154),(1063,108202698242201285109932073),(1064,1785000614852978234564148115701768),(1065,693263348105098293408602136584),(1067,1548340),(1069,1013431976714698909),(1070,138554572021814),(1073,103366442246196),(1074,3383639),(1083,564564133899063447984381394997),(1084,131951194325124),(1086,1135037413527748797),(1089,123709823770784),(1092,1860034478551244825),(1093,3514721),(1098,3416421),(1099,3449189),(1100,3481957),(1103,3449191),(1105,16980590749),(1106,3481959),(1109,1139542662556926158),(1111,13134545706772720951337),(1113,1134990676565172248),(1116,15436406921),(1122,14942159953224739758086),(1126,900803498021822473),(1128,702645114753835061),(1132,1265559327738339353),(1137,136354877857879),(1138,1117012568181407864),(1139,3416445),(1140,68912350773723970624888857),(1141,1085498367650930864),(1145,2072817),(1151,120960373202996),(1152,132506655137993),(1155,123710025072775),(1157,35062058772539289297461273),(1161,15237402448841687867423),(1167,2454463747326441678224943078383636),(1168,4612077861835095908377),(1169,31133566345106709893292054),(1172,16711122996),(1174,16711860310),(1179,2150098843603716459575852614696964),(1183,1080990362795712614),(1184,108202919607636519910301769),(1185,11400619293098549616678),(1186,871539107576435633693263134737),(1188,13208364209366677250121),(1189,9335178533160573698252),(1195,1548445),(1200,66498668413960677508685877),(1206,123709488226464),(1210,1033125766064871882756),(1214,84628017435285879810891796),(1217,614070551430912195864778702864),(1218,2454389457624683023001919437324308),(1219,14362280022),(1220,963871486065713285),(1222,2089338279360887753966861708214294),(1224,120410953269398),(1225,3800421132487614603289),(1227,123708817088660),(1230,59485224696296771090072243376925253698),(1234,762646022212836839718472032276),(1246,138555176222816),(1249,136905304703000),(1250,2072765),(1255,131956026753228),(1262,103366442352785),(1267,1135039061854789718),(1272,1013411081496985736),(1274,8892344075503711551645),(1278,1080989268317249641),(1284,9298240002412830990441),(1305,886468435123296014099766763527),(1322,123707407597725),(1328,12618009843414641926169),(1330,118211594543302),(1331,2810185),(1333,2089320948503085798949074168365064),(1334,3383607),(1337,15973728467),(1338,139104328851662),(1339,14094540948),(1340,139104328933591),(1342,19608019699756604890786126845876289553),(1343,17281748995341499459411999600389832712),(1344,16846127252),(1345,124522606191392711323582472),(1347,11437373169657520234527),(1352,93091900048575593386844185),(1357,1135043461646319713),(1358,36573843362474463777431583),(1360,101715094208552),(1361,1085491220154384585),(1365,36573806464465124410597401),(1372,101712878960664),(1379,16644751479),(1383,1139543212245614780),(1384,262470492037476332793191841836),(1389,14765711508),(1393,3416373),(1394,1116972980930379896),(1395,17282053251296826103403107055718154262),(1401,1117024657372807265),(1402,16712081609),(1403,3383655),(1411,703187724824897537175839735820),(1416,112713432014996),(1417,14899929238),(1418,257522055762161382530610438152),(1420,130306893521044),(1421,16980492510),(1423,72241878047169870420320452),(1430,132506655138011),(1435,1085498367650955437),(1436,1035947774888738918),(1437,8117414155484147056661),(1438,63143218449827566906698596972170543164),(1440,127008023134415),(1446,99135717629532080812924953),(1451,3481929),(1452,2695449),(1454,16980517069),(1460,767558491468895913001538101270),(1461,6653175107089099628750256309059592),(1462,1080990367828877417),(1466,732891031327367257607480066056),(1475,115458989695109),(1478,125909182554260),(1480,120956547833989),(1481,138553766912117),(1484,812120101089506725772176728081),(1491,2150128559605231334346751075393563),(1494,66497856833787026402869393),(1495,1040455223410835663),(1496,123709756727494),(1497,103367511418528140332621849),(1501,123709756686484),(1502,108202661339699891323461673),(1506,123709957972169),(1507,8053530678),(1509,17281748995341499459303909360840900616),(1513,828754151395762311),(1515,131948912238615),(1516,940872213290279999756806357052),(1517,47522051017481405818504279895360806916),(1518,123708817088672),(1519,8892267476372868399240),(1520,2454458795566506023752209663451158),(1523,1085491219684516000),(1524,132506252288157),(1525,47522051017484428944768603606655090705),(1526,386578382959305066761281567924922548912145),(1527,1071983720074371111),(1532,84628386370167902683971601),(1534,299612018352391546369300832278),(1536,33853833920188962826453008),(1538,1035937873579024425),(1541,14899970263),(1542,107598678076772488547999780),(1543,103366404595866019775832071),(1544,8855401035659521876039),(1547,1044962122310688903),(1552,66497856797758229383905413),(1553,812122821762932697843544236040),(1560,881451091183166767883663024196),(1561,13208332683068834390054),(1564,9298239956233342033961),(1566,1117002664724062233),(1567,8855337954475728314409),(1568,1116976278525124649),(1570,9150620954450769551431),(1572,136343267483689),(1574,1116976274297233449),(1576,936859236566106183),(1579,1080973869852729385),(1580,138546787311639),(1583,107599010100150317097787465),(1588,287228385464646362625552408596),(1589,84628386433217748785111057),(1592,1117002665260949529),(1595,540414923435370218672915406966763999666194),(1596,113643491687314119574593577),(1597,1067478469435760772),(1602,88514310144016),(1606,1117018059497611305),(1607,9150485859658302169097),(1615,113643491687322916674248729),(1616,7674777890300112208007),(1617,693273021577830175329086578713),(1618,118211594543305),(1619,1139547058992545912),(1620,139102650998985),(1625,12617996333166656675859),(1626,11437665920675796656152),(1627,693275741144415467583859531798),(1632,767597786243794613547288485913),(1633,123709488226449),(1637,1135043453593198689),(1639,762626982627302111829073002516),(1640,132506252443793),(1644,8892393620598513279152),(1645,85764121763857),(1647,1139548160853319900),(1650,8744747577974843482260),(1652,1967609157000026101533576614035464),(1657,569517405582612531626422485140),(1662,1022566885453503851782761398297),(1665,1135043461647171704),(1667,9298172442926566572048),(1668,1396163716932083737),(1672,2072733),(1675,2231322579063310946033274303594518),(1676,14765711556),(1679,812122821762932697843544301585),(1680,812122821762932697843678519313),(1681,107598678099293235598630948),(1682,1013431976714690761),(1685,20106967047813607907172984243781550100),(1689,1126026915805282482),(1690,14765670533),(1692,123709958095001),(1694,255044967753976253774043537433),(1698,107599010140683813456879657),(1701,124523824063861177390399544),(1703,9150598490336890331256),(1706,118211594543254),(1707,8892344075504718160017),(1710,1044962122311262409),(1711,968375085223272584),(1712,137455128600798),(1713,9150337241971252297848),(1717,103371385721188871769309206),(1719,11437512780696078508057),(1720,2039961),(1722,15436669095),(1724,139104060407965),(1726,900803496478711895),(1727,2393557082885273603167948818825238),(1728,108203030288100962167349295),(1732,9335137996365948010660),(1734,123709958095005),(1735,1085495067304075400),(1738,2150190453584401461496005454520324),(1743,930991361441941879978006487064),(1744,127008023060630),(1747,732891938021731965830582009881),(1750,15101255830),(1752,2048738789671607946269317837168671),(1754,8486204919017993150497),(1759,1117016417612955768),(1764,1117016417478754424),(1766,245448422574926069058715598029328151317532899547348996),(1768,9150233644879191466009),(1770,15436013655),(1771,1121528810715267126),(1773,136347495620631),(1779,99136086568917154631327761),(1780,1121524407031365686),(1781,8855337961076086874140),(1782,136902620020760),(1786,1117015866312695895),(1787,9150666049822886010953),(1790,8781695141206782714022),(1794,1044949476249731207),(1797,1085495618804056136),(1798,93393320049403090404974596),(1800,693273021577830168732083888135),(1802,2454463747326441646688199405412374),(1803,84930507212178156641771545),(1804,255046176163273525740431646761),(1808,812120101569158100485778120709),(1814,255046175978743030759926603796),(1817,1035937873579024485),(1818,1035953272043544681),(1820,2089306092919866334079714331009046),(1821,1080987620593991792),(1822,693273020434019439573867872264),(1827,2072796),(1830,127008962584740),(1835,1026935627428962436),(1837,2072801),(1838,125908712800453),(1839,1085491215993118865),(1844,1035937873579024438),(1848,693273021577830163234324422664),(1849,1117015861279785073),(1852,9298240003512342618217),(1859,83571004350517),(1862,693273020434064476669653205009),(1865,8486515705881766191264),(1866,84628054252200188107210757),(1869,132506655170695),(1870,125908510998661),(1873,1035942826683719814),(1876,123709756727456),(1878,9298239987019668201577),(1879,136347764326487),(1881,115462211051653),(1886,6287839162114339021945870062264345),(1888,7637744768020833730696),(1890,93091900066591091609247764),(1894,132506252320928),(1895,93091900048575592447320089),(1898,66497856833787026402918545),(1899,2393579379406433126695166317666326),(1902,123709488251015),(1903,123708212748441),(1905,125909182669001),(1910,138555176222744),(1913,15620214017940607957291425748702339080),(1918,123709957972128),(1924,160630393045790721424480726408645058961430),(1926,15101313181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743024 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21dc050822b0505 0xe241c5800b0536 0x3a4c661814904b6 0x414786813f1dba) (w 0x242d184e11b5a 0xfec4f1400b80fa 0xfec4ef40a1949a 0x327c05087731492)) (q (w 0x14c400583490256 0x1cc03e817d1d0e 0x1dc2005cb6d02aa 0x3b7424487970c26) (w 0x168c2708105027e 0x304419b86aa80fb 0x1dcc38a8a4913be 0x1f41a4812b04d2))) (q (q (w 0xbc1a0817d0a62 0x55403980090016 0x1c8449f400b96da 0x14c403d80f102be) (w 0x4ec749817d03be 0x168c6d6810502b6 0x5e45b6815500e6 0xc82050c0090016)) (q (w 0x29344f1815b8792 0x3044190415f82f2 0x57c3b98a4913be 0xd24095852518f2) (w 0x55403987190142 0x24005817916da 0x1f41c48e928143 0x28400485a3020a)))) (q (q (q (w 0x6364c989de82bf 0xd2407087731492 0x284017817d02be 0x2e0aa80730016) (w 0x7b42e48ea91a0d 0x1c9408a8e15019e 0x3c3475689e312ba 0x14c46d6813b0b46)) (q (w 0x1cc005804502fa 0x28638c81550012 0x3aa42e98e5d080d 0x77c30c89fd0b92) (w 0xd9c08a8985123e 0x277c4ac872505da 0x3c340b380a10ee6 0x14c46d6813b0b46))) (q (q (w 0x1cc005804502fa 0xc22050c1550012 0xd043cb829b06da 0x13840828edd0142) (w 0x121a067c0090b46 0x207403989e318b2 0x278c387815f91c2 0xd2429280731d5a)) (q (w 0xe420d2c155019e 0x37aa0d5c27d0406 0x6ac0be8ca31e1a 0x17d41dd837d1c76) (w 0x1f242e9822b0bee 0x2a7440d861913fa 0xb6c5eb8977090e 0x1dcc4ef83310536))))) (q (q (q (q (w 0x2c0398009034a 0x55406783490a4a 0x186412b8284834b 0xeb43048137087a) (w 0x89c1b6897701b6 0x5ec48a829b05b6 0x1dcc38a89df066e 0xbc1a0801b02fa)) (q (w 0x1cc00480cf034a 0x31e200dc00b02aa 0x14943968ac702be 0x2f5c5f040cf8692) (w 0x149438c8d390b16 0x57e004857513be 0x1dcc4ef8d0902f9 0x273c0e4857a834b))) (q (q (w 0x38ec69c85c90ad6 0x277c0d2820302be 0x238440e80cf0ee6 0xd24563852518f2) (w 0x2c0aa872d0142 0x6c62b800902f2 0x13cc53b843a8143 0x4140b38edd0f2e)) (q (w 0x2572067c5a309c2 0x3a34738891900e2 0x5d40ef829b12f6 0x5e44f18217029a) (w 0xbc0be807b0a62 0x33c1a4801b02aa 0x24039800b0142 0x3a34600829880e3)))) (q (q (q (w 0x25dc17986eb0486 0xa6c191831f053a 0x20743e587f112fa 0x277c399814d11c2) (w 0x2b1c3b98715149e 0x14c4067834900e2 0x315c050802f02fa 0x1cb4001801b02f2)) (q (w 0x2e00581550012 0x3400980110029 0x1c60fe89f48037 0x91c274841f0035) (w 0x1b941a184228143 0x1f20aac4bb0d7a 0xe2c11b834310ee 0x3a8c35e84e90712))) (q (q (w 0x4fc7868e930536 0x13846d681051dba 0x57e00580090b46 0x3b3442081870035) (w 0x251a0c3c02f0406 0x39c33d858b1e1a 0x32d4684832712ca 0x238446a881d10ca)) (q (w 0x35f409580090e66 0x3a1c38c815f0692 0x1fcc06487f681cf 0x79c3fd81db03b2) (w 0x24241af87590eb6 0x18a41128a1312d6 0x69638c800b0772 0x25cc48880770501)))))) (q (q (q (q (q (w 0x6920e4ca111266 0x5d40ec806301b2 0x18a44b5890903ce 0xf9c0c781c90772) (w 0x2b8c3e487dd0ad6 0x207400d8089074a 0x13442fd88151036 0x1a6424384950976)) (q (w 0xc2c1d1822b024e 0x27c71a8e3305da 0xa7407386190836 0x35f40018e870536) (w 0x24039800b030e 0x2a0a031c15f0692 0xc9c1e480770c0a 0x24944e889d91206))) (q (q (w 0xa1204fcd7d1cd2 0x1b543b840d98316 0x1002060c0c1120e 0x10b43c683a900da) (w 0x20f42cb859901ea 0x25243028d17114e 0x23dc49883c90b9e 0x24cc495891d1236)) (q (w 0xc2c6be8d2b126a 0x110c0a986b10c32 0x27c06c864b0182 0x354175870b007a) (w 0xc440ef810b026e 0x29540bd80db075a 0xa6c1b682270bca 0x18c1a082690e2a)))) (q (q (q (w 0x1cc00482e7030e 0x4ac1a480030016 0x210400d406382be 0x24aa036c2031d9a) (w 0x1b204fc93306a2 0xa6c07382e102aa 0x301400580090e5a 0x2ecc1d7406d80c6)) (q (w 0x14144b283271d1a 0x21145a682c3088a 0x40c3e5886515ee 0xf2447088d511be) (w 0x27444ec87150ce2 0x16b44ed89e3124a 0xc00586c300e6 0x301400481790256))) (q (q (w 0x1b40178d7d00c6 0x367a06dc15f0692 0x5e4499892b02b6 0x352a073cc050012) (w 0xc7c50d8a6d0e2a 0x2ce207ac2491326 0x179c2c5895500e2 0x8142688be11ce2)) (q (w 0x25cc0e4871500f6 0x144407a8a4d1422 0x55406d80e70616 0xbc6be829b05c2) (w 0x18c0bc8c0500da 0x1cb40af83490256 0x18e00580730012 0x4c008800d01a9))))) (q (q (q (q (w 0x23ac008c4bb001b 0x2cb432782e70526 0x131404b40138d72 0x32d419380f080db) (w 0x77c102881d119a 0x9740e1839111c2 0x186443e80cd1afa 0x1b8c1a18349158e)) (q (w 0x12ec2d281670526 0x1ae459680730036 0xa6c170801302f2 0x2c396800900c6) (w 0x1b4c188401b8e32 0x1b8c6b082b70e16 0x6c25d85a506da 0xa6c170806d001a))) (q (q (w 0x240318b2d0d72 0x3b34006400b8016 0x12ec2b5800c8037 0x80c0668ecd0b8a) (w 0x2f9c754801a80c7 0x17142b5819a8037 0x167c006406d8b92 0x25e5ee806d0b4a)) (q (w 0x273a066c00b0012 0x20247718d5d0aea 0x186473c8a090ba6 0x1dcc4bd895d0cf6) (w 0xfcc039803f02fa 0xd24066820303fa 0x36e004800b02c2 0x342b5859f1545)))) (q (q (q (w 0x6fc3728b1f0762 0x132c480843f05ce 0x2c004816101b6 0x3d62f4892481cf) (w 0x246c4998ed71261 0x2aac70a89548207 0x3d418581030a52 0x240401a87230f72)) (q (w 0x5e40b080db0692 0x7f40ef800b01ce 0x33600480cd0406 0x1abc11380d900a1) (w 0xd040098b1f0762 0x336426586e5006a 0x1dcc01f843f05ce 0x1cc004816104d2))) (q (q (w 0x14600583f3019a 0x2e4c1248e4d1499 0x278c07888290422 0x30e40a3807504de) (w 0x18f4294897b1232 0x1cc01f817d0ee6 0x1c8c066802f07e6 0x5e400581610692)) (q (w 0x2410281df00a2 0x14a4193883481b3 0x33401789251206 0x5e40b083490e46) (w 0x2410281df00a2 0x2c06c80351726 0x12340e140db80e6 0x36401a81790e46))))))) (q (q (q (q (q (q (w 0xbc0b083490616 0x25c06d8249019a 0x39e02880090016 0x1ac430180231151) (w 0x24c42e7824902f2 0x1c2c0604023806a 0xadc43183530622 0x29cc04a887d0d12)) (q (w 0x7f40bc8aa3178a 0x25601a8097040a 0x16942cf84930019 0x33403986e3012a) (w 0x36c06c84cb00a2 0x664004800b012e 0x2c004809701b2 0x8c14d8389166e))) (q (q (w 0xc2c26587231266 0xd402887b901b6 0xbc0b0834901b2 0x240058097019a) (w 0x1d407389108047 0xc2c011852901e2 0x33401787b901b6 0x5e40b083490e46)) (q (w 0x2e4c10281df00a2 0x2404b80d9006a 0x36448080730016 0x260058009012e) (w 0x2e04380930029 0x5615882b70519 0x273a011c0251439 0x12c07480b901a2)))) (q (q (q (w 0x131c25e89ce804b 0x89c07b4025804a 0x8e011892e8097 0x1ae438082130019) (w 0x1ae432788eb00a3 0xedc022407385ce 0x308418b40458406 0x25b400640878262)) (q (w 0xbc49240939dfa 0x1a0474d8258812b 0x33601789308183 0x32a4206834d0209) (w 0x20c047887881a3 0x391c2b8800c811f 0xbe206ccb5d04c2 0x1224389851d0202))) (q (q (w 0x1d1c0de8b1b0baa 0x22cc49c40db89c2 0x8dc43b40e7925e 0x36e06d88aa81d3) (w 0x102078c1451c79 0x17540194041825a 0x2d742c08a79037a 0x4a453b403389c2)) (q (w 0x10fc04e8d8e81eb 0x24cc312892a81ef 0x186c1198a188203 0x6da081ca4b0736) (w 0x4ae27081210d96 0x3f600685d501f9 0x6743f78b1111c9 0x4c6270842b194a))))) (q (q (q (q (w 0x23920a9c6490be9 0x22ba0aac6bb09be 0x10320adc2190546 0xe42f9415f8cd6) (w 0x1a5466f87071b12 0x191439a40398cae 0x12f4263800c82cf 0x176c1d880fc82fb)) (q (w 0x1ffc09c80c51aaa 0x346456d8d3511a2 0x57a07ec00509c2 0x2cc0db41398776) (w 0x23c0fd8ec1004a 0x3ac05c800c804b 0x23c0fd8d4f004a 0x23e0fb801a804b))) (q (q (w 0xc3a059c96109e5 0x1ec2da40b985da 0xa6a0afc339115e 0xf0423089570706) (w 0x19ac11e8af518f6 0x156407e8d351a32 0x4e4605418b89c2 0xec432c41399a32)) (q (w 0x62c09c840d0e6a 0x142ac8c0b1a32 0x18e436341398b12 0x62e50c8c7100f6) (w 0x6961b981f91da9 0x4e451b82a51535 0x120c05b84d2839f 0x49c36f82bf0742)))) (q (q (q (w 0xb9c1b986990456 0x49e098829b0c96 0x514216867f0bc1 0x2394029899083b3) (w 0x7e41a580e31306 0x29fc0308077191e 0x7642348497078e 0xbb40a287290b72)) (q (w 0xb9c5018a5313c2 0x1cc5258c711432 0x323a029c97903d2 0x29fa0edc0610696) (w 0x16e40ec83c7092e 0x7a417681450e52 0x1584029829a83d7 0x290430f893b0ab6))) (q (q (w 0x256c0988a19024e 0x28dc1528a5f0aca 0x73c0398a4b0ab2 0x4e449d80850272) (w 0x7ac0608a4a80a7 0x31345018a5313c2 0x31c450c893b00f6 0x2164bc893b0262)) (q (w 0x49e520860d13c1 0x286449d8a53010a 0x156c2b089790262 0x15944ad80531536) (w 0x156451b82a514be 0x66447540858272 0x292c028c6b900a2 0x286404286190c5a)))))) (q (q (q (q (q (w 0x256c0298a9b0262 0x28dc1528a5f0aca 0x36b2029c5590272 0x14c2ac84e10166) (w 0x14c2ac85a31b1a 0x34d404d84ae80a7 0x14c2ac84e109e6 0x38b40de8a40810b)) (q (w 0x292c4f08c4905da 0x13c4085812b074a 0x156427084f31a6a 0x2160428a5f00a6) (w 0x2142b282a712b5 0x2160298559146e 0x584096812b0141 0x1384279808500a6))) (q (q (w 0x14e0298d710ab2 0x1d1c01981bd1295 0x36a019ca371536 0x29e40198a750b52) (w 0xce52d8a371996 0x2164e28261194d 0x201c5368d6f12f1 0x1ca406c8a5f1522)) (q (w 0x27844ad82ed065e 0x1cc019893b1496 0x7a42f040b38066 0x1cc52540d9828a) (w 0x3206cc0d90e52 0x1fd206dc5830ae6 0x32095c35f06ca 0x4c42f6819d0b06)))) (q (q (q (w 0x2fe428987c08263 0x28640a2832f122e 0x180407f851a8273 0x2dc071805b038e) (w 0x4e40fc829b06e6 0xb9c06c810b0262 0x25e40398a4b0e52 0x3640988c7081b3)) (q (w 0x2cc0198a371276 0x641e0403393c2 0x2b3c6bc81b11146 0x6614a858506ee) (w 0x6f452080b913c1 0x25e40f48a1918e2 0x1ddc52f811501a2 0x256a059ca3714b6))) (q (q (w 0x1ddc52f80b31a22 0xcc51b893b14b6 0x297c1b389a48167 0x5dc3e18ae3010a) (w 0x4540f78a1900f6 0x36604280b28173 0x20cc45784430039 0x2c4c3c68a4b0c02)) (q (w 0x133c09d80f3032e 0x1e5448b8171036a 0x1d403388990f92 0x45c406880f00c2) (w 0x290410c8ecf10a2 0x4545018053005a 0x36452f836707e6 0x2cc0198c4d0172))))) (q (q (q (q (w 0x24ec4ad8a3703de 0x75416080dc803b 0x1d4054816d027a 0x8412240b98326) (w 0x18840ad806904d6 0x4ec6d08a4b0b9e 0x8645018a5302da 0x3032010c02d1482)) (q (w 0x1df452587a3015e 0x1840378067032e 0x2e448b84cf0042 0x6e44bc81930322) (w 0x22643e48795036a 0x203440787af0efe 0x36452f83671d9e 0x31345018a5300a6))) (q (q (w 0x256c08a81ef0166 0x290410c871f0b6e 0x28dc00e8c71005a 0x62a00ec0331276) (w 0x25e40858a4103d2 0xddc00c8585159e 0xcc6268a371276 0x330200cc01d0166)) (q (w 0xcc49d89e10182 0x1f0453680b312f2 0x32dc0a289e08043 0x28640198c4d0042) (w 0x28dc49d897903d2 0x6452f8979024e 0x28dc50c803314a6 0x4c405940199276)))) (q (q (q (w 0x172a00cc019003a 0x3aa46e4801d9a9e 0xe12010c2051986 0xd9c08a832f1002) (w 0x336c09d89e10067 0x8448b8c8f1b5a 0x6472d8a5f1276 0x168c786402192b6)) (q (w 0x214a010c0190042 0x514019406780ea 0x640b080208067 0x8613881b68033) (w 0x31420f84270981 0x2fc681406989c2 0x2be0968e9c80df 0x26c6af8eb301a9))) (q (q (w 0x1d12059c09d09c2 0x6205cc2ed065a 0xb9414140a18142 0x6402280a0817f) (w 0x116037816100de 0x114042809b00d1 0x250c305409b8032 0xa3c026803b0216)) (q (w 0x292c39480af00d2 0x297c1b3841f09c2 0x256c00c8045010a 0xf0c1f28b688077) (w 0xec5208e190596 0xd9c04d8c490492 0x1144ad808514be 0x278452587291432)))))))) (q (q (q (q (q (q (q (w 0x13603980448077 0x82034c0850089 0x13843658155015e 0x2ac05489368043) (w 0x6042318b1880e7 0x7fc26480eb0dc6 0x1e40398b74810b 0x1b8c15d829a80e7)) (q (w 0x7fc26480850722 0x6440c98073122e 0x294c58381b5014e 0x1e54406877f1406) (w 0x7941b384ed101e 0x1c044bc800d0222 0x290435c81991682 0x6402984e10042))) (q (q (w 0x297c51b804512b6 0xec0268c4900d2 0x6a010ca1913c2 0x11400c80210406) (w 0x2ae400c80b30043 0x9da01dc01902d2 0x256c01a8a410596 0xec4f08021008a)) (q (w 0x3acc572403b9496 0xec083858f09c2 0xa6a010c0190042 0x33cc0ae84c1017a) (w 0x640fa812909c2 0x4c4010403b8042 0xea026c06f0076 0x239201dc04d02c2)))) (q (q (q (w 0x1ae45a080f50e02 0x64010803b09c2 0x23c022403b80de 0x6601080190076) (w 0x860a287d50ced 0x1ca4124824b0fd5 0x1451789d505da 0x162400c403b8672)) (q (w 0x1360b38064808b 0x6f4029c6590e69 0x5143f54065800a 0x25ec17687290492) (w 0x143bb8a4d13c6 0x1a603d83390a5a 0x25cc4b2872916d1 0x20743e58cb703d2))) (q (q (w 0x1e7410688470276 0x42c27a83a51cba 0x1ff4270841f00d2 0x12a419c852d000a) (w 0x1ca40a28b6880d3 0x14034805280df 0x7a44bb406980ca 0x277c037897680e7)) (q (w 0x14b40bb87c114da 0x14524807b0672 0x2d6465b406f80e6 0x8341e1813b0802) (w 0x13d41d28e5d14ca 0x107c039806f0216 0xce429680050ffa 0x1402984e100f6))))) (q (q (q (q (w 0x194459406980d2 0x6402280691272 0x1be1ab8a1a80d3 0x1360348019009a) (w 0x1bc02680650031 0x15d4006404d80d2 0x254408a803a80cb 0x24bc03d802b00ae)) (q (w 0xee00c804d008a 0x168c39c83890125 0x283202bc005083e 0x6402680570076) (w 0x10e401dc0191ae2 0x19dc4bd404d8032 0xbb412487290a9e 0x144f18a4d1486))) (q (q (w 0xfc3bb80578672 0x1a63a980d107e6 0x1d4c49285631261 0xfcc01f80051266) (w 0x1a40b0850c80e7 0x6401d804d00e6 0x88201dc0191ae2 0x22e4146404d8752)) (q (w 0x8041874069850a 0x14b403d816b07ae 0x1ca4124832d05da 0x1dfc2ce40738432) (w 0xea415087c71b2a 0x21442d98177061e 0x1ec19c821902be 0x16fc0748b12810b)))) (q (q (q (w 0x138400d81fd01fa 0x9845ae800c8037 0x27643068972811f 0x82049ca451476) (w 0x1ca4039897103d2 0x832010c2ed0492 0x138406187bb046e 0x212039c005083e)) (q (w 0x276c4eb896503d2 0x15c38e80930042 0x8600180050a5a 0x173c176804d1c19) (w 0x24cc4988925199e 0x23c039810b0042 0x19ac20f832b0c32 0x11400287390e6a))) (q (q (w 0x6401d86c3100a 0x28bc07d8a2c8043 0x19ac002801b13aa 0x168c24881088037) (w 0x13400d892e809b 0x11401d80190042 0x35c400c803b15ea 0x7b40b740198032)) (q (w 0x28a200dc917191e 0xe52010c0191d5e 0x323c140403b804e 0x7443e480b7122e) (w 0x25e41b9881b0216 0x11614d8d090a7a 0x64514871d1215 0xcbc2b6804480af)))))) (q (q (q (q (q (w 0x11600c8a29029a 0x15e02b8f0d12b5 0x256a039c11508cd 0x6451485791216) (w 0x23e2c98978810b 0x24e00c8a29146e 0x16f415f8d330d51 0x694108874b09c6)) (q (w 0xc140be84c7016e 0x20540f38ae3122e 0x34242f0897905b6 0xcbc1768ac70536) (w 0x6451489e1029a 0x25f204dc57910b6 0x64514809b11b2 0x26e4f0871d0e9a))) (q (q (w 0x245c64787c90501 0x34244bc80b71036 0x26c08581d10536 0x162c049857903fa) (w 0x534197856d1432 0x64514893b13c2 0x841b3895b06b6 0x13641e281d88127)) (q (w 0x79c53e854907b6 0x294c5018917191e 0xcbc563856d1432 0x6451489e1029a) (w 0x2866df844312f2 0x48c12e82e50049 0x36fc05089dd00b6 0x960fe893b0b3e)))) (q (q (q (w 0x25e405b8dd11afd 0x72c0e8818f0536 0x7f4012809b0216 0x24c02b40258af2) (w 0x292c010893b0b16 0x6451481c5146e 0x7202dc9e114b6 0x15c2cf80a1040a)) (q (w 0x24ec4f0871d010a 0xd9c012895a803b 0x286402d801d06b6 0x28dc52580210ada) (w 0xbb45638a5b038a 0x24ec4f0814d065e 0x11200ec0191452 0x1cc4ad81fd0af2))) (q (q (w 0x28a40a6871d0ada 0x11c20140258032 0x119440d883d0f1e 0x4ac568849f1a12) (w 0x1664012835f06ca 0x294c50189790b2e 0xb14126814d0042 0x24ec19783c90ada)) (q (w 0x278400e8a190c4a 0x6451481c5146e 0x2074684402594b6 0x9413c804590da) (w 0x64514856d029a 0x764f0801d1276 0x9600c81af1451 0x7f408587b312b5))))) (q (q (q (q (w 0x71451b8097023e 0x28a4010871d14b6 0x7649d801d0032 0x1664065849b08f9) (w 0x2782023c6b3079e 0x174c0a9401d803a 0x5cc23287c080af 0xcbc543405b865e)) (q (w 0x28a44bc893b010b 0x21b440e89e10032 0x164c49d8a4b073e 0x24e00c8a2912f2) (w 0x16ec1e2856103b1 0x1e3c4458a611766 0xa4c24a83231036 0x2b1c176832f0a92))) (q (q (w 0x51c5298a0313c2 0x164c49d81e90a46 0x50452f8a1912f2 0x193c17380191452) (w 0x2782049c093003a 0x313465b87c11112 0x7a40a38a190126 0x6451489791276)) (q (w 0xcbc48987c08127 0x50c25288368137 0x14242b0868f00fe 0x2bdc2ff80311466) (w 0x3a540ba859310ca 0x148c04d8171021e 0x2860f48147065e 0x52c2b0894500fd)))) (q (q (q (w 0x3a540ba85930062 0x1140f48523028e 0x5c408780a1110a 0xd452080210136) (w 0x745298a03065e 0x24ec0f48523028e 0x292c04983f312f2 0x278400c8a2911c6)) (q (w 0x154459d85e08063 0x36c15e874b1ac2 0x60c4ab88e50dbe 0xd421086b9037e) (w 0x2784563811d12b6 0x24ec0f48523028e 0xb9c049843f12f2 0xc40a08a5f003a))) (q (q (w 0x2782018c0191452 0x292c01a8a411246 0x25e449d8147003a 0xc404980191452) (w 0x245c03a80f8808b 0x256c35c89571072 0x148c4f0825d023a 0x31344bc893b03d2)) (q (w 0x24c1f98e0b0062 0x1140a08a5f003a 0x1ca018c0191452 0x2d5c5b5404586ce) (w 0x5d402d87c70216 0x355c0448495191e 0x15e424580710342 0xcbc50c83c9003a))))))) (q (q (q (q (q (q (w 0x51c022895b03fa 0x297c4bc80191452 0xc451b893b1cb6 0x36fc0ed83da80b7) (w 0x28641e4801d00b6 0x51c022895b065e 0x297c4bc80191452 0x24ec0188a371cb6)) (q (w 0x256c2bc8cd080b7 0x645148147008a 0x79c48b8e5b14be 0x28dc4bc893b00b6) (w 0x292c4f0801d0062 0xc451b801d0026 0x256c0cc8a5480b7 0x51c4f0825d008a))) (q (q (w 0x24ec00c8a2912f2 0x28dc72d8a5f003a 0x256a02dc05b0062 0x51c00e804517d2) (w 0x24ec00c8a2912f2 0xc451b8e5b14be 0x1062022c9e100b6 0xcc03080171aea)) (q (w 0x1abc15b81e113c2 0x297c4bc8b1f0762 0x2fa44ad80351cb6 0x132c17386e519b2) (w 0x7421f8031146e 0x645148045187a 0x30f400e89011276 0x24ec00c8a29008a)))) (q (q (q (w 0x372200bc031146e 0x814668806d091e 0x19c0308917099a 0x3b3c40787c902da) (w 0x78400b8c4d0432 0x2fa4520895b022a 0x297c0228c3d006a 0x51c0188a371cb6)) (q (w 0x24ec00c8a2912f2 0x1c0c1814017803a 0x1f0c3e08ae310ca 0x924573401d82e6) (w 0xa32018c2ed065a 0x193c35c81f10a96 0xae414d403385ce 0x245c0ff89dd17be))) (q (q (w 0x22142dd84950956 0xcc525827910ca 0x16b45148df51432 0x193c35c8b3c8067) (w 0x9e42848a4b0df6 0x221c44288e710ca 0x245c56384ab0b76 0x15940f280330132)) (q (w 0xb9c38e874d002e 0x164c2d68df51432 0xce00c8a2912f2 0x5c019866512b5) (w 0x60c00a86de8067 0x155a022c2e70d72 0x67c0c4843709de 0x96c007805900ba))))) (q (q (q (q (w 0x8fc00a86df0ede 0x2243a580450382 0x6401680f711ca 0x6fc04e828d0516) (w 0x5c332843f05ce 0x5c55080250066 0x2eb2007c0210e9a 0x201a00ac29b0702)) (q (w 0x36c452040339226 0xbb471c8a4b03e2 0x11650c80191452 0xf24316803113c1) (w 0x645148df51432 0xcb402240318b5a 0x28a46fa897913c2 0x13b2022c5ad0032))) (q (q (w 0x25e44f08c490066 0x94022802d1482 0x3e00c8a29001e 0x3c00c8ddb1451) (w 0x142420a8974801f 0x1e3c05c8cb302b2 0x205440d8ae3112a 0x292c0f88a410646)) (q (w 0x23c4bc81570062 0x27845638c4905da 0xd9c4ad80250cca 0x28646fa80210e3a) (w 0x5c0b480191452 0x2da2018c00f0b5a 0xce19680430f7e 0x1b7c0df80db19c9)))) (q (q (q (w 0x382c35c81990306 0x25e40ab80331496 0x28a401681291482 0x2b1c4f0866507e6) (w 0x256c00c801703ea 0x1d341b3835f06ca 0x3c01880250042 0x860908040801f)) (q (w 0xa0a012c08d0101 0x484010800b17a6 0x8610181ab02a2 0x1984016c2db0535) (w 0x308c1b588428063 0x21243ae86cd0d16 0x18541cd403391ce 0xca461182410c32))) (q (q (w 0x2082020c815107e 0x1dc2021c597032a 0x10c01980458e7e 0x31c06482528067) (w 0x37c06e89410152 0x20743d88af70652 0x1b3c6118847107a 0x1bfc3ae8bd90d9a)) (q (w 0x10447380330df6 0xce0f181571406 0x37c1e680a90f19 0x211c41e87b115ee) (w 0x10b41b580b107fe 0x1b34367868b0f6a 0x10c424875d17b2 0xffa020c1e311ce)))))) (q (q (q (q (q (w 0xa1430c8649188a 0x205441f83290482 0x280c022804080b7 0x1f7c423404194a6) (w 0x1b3434583ff17d6 0x1bec27f84fd0eba 0xcc02d88e70082 0x11a427a8559074a)) (q (w 0x34e424a848308fe 0x239407684e5122e 0x2c04c8dbf02ca 0x2e3414e884100c2) (w 0x8414d82b313e2 0x2b1c5298a030356 0x55c38e820305da 0xd9c00c8a2913c2))) (q (q (w 0x296c00b8aa112f2 0x3c51b8e5b14be 0x82005c02d0bae 0x15fc72b84f9005a) (w 0x3c51b80171542 0x30c16d80208067 0x5942418a730536 0xcc6e485750b4a)) (q (w 0x80c50c89890016 0x3c51b8aa10032 0x80c04b895b002e 0xc400b800f146e) (w 0x28dc00b8187002e 0x11546df400b801e 0x37f2010c5c50b96 0x8476f40318d7e)))) (q (q (q (w 0x131c2bf40218af2 0x1c740bc8c688067 0x6451489e112f2 0x2c72d8a5f06ce) (w 0x2e1a020c00f146e 0x36fc6e4848314e6 0x28c1bc8b9102ca 0x5c101800b01ae)) (q (w 0xca022c00f146e 0x2eec0be40338aea 0x94272803302ca 0x14045ed40258406) (w 0x1f746f3805b87fe 0x206440d83a516ae 0x29cc543829d09ea 0x241c26a84830536))) (q (q (w 0x2c545208b8d02ca 0x245c16b84ad008a 0x4640c28061004a 0x280c1b380410216) (w 0x296c31f817914a6 0x396c52f82031432 0x28dc005897902ae 0x28a44f08017001e)) (q (w 0x844ad40258032 0x28dc10180250043 0x28a2012c017001e 0x2c0bc801918d2) (w 0x396c52f83670e3a 0x2e62020c00f146e 0x206c5ab87dd00b6 0x2a1c14e83a51032))))) (q (q (q (q (w 0x120c539829b09ea 0x2e340b28dbf09aa 0xb5c2568b151482 0x294c501891700f2) (w 0x18fc0bc80191452 0x297c1b382030016 0x10408c810b1cb6 0x3c51b801712f2)) (q (w 0x5f2005ca1914b6 0xcc0b28dbf0d82 0x2c01040338406 0x28dc00b82030066) (w 0x9409d89e1001e 0x3b346df80628017 0x5c0078a370406 0x167c0be400b8016))) (q (q (w 0x297a010c5c50b96 0x80c04b40259cb6 0x2c0078a37002e 0x17d416d86ac8017) (w 0x5344ec400f851a 0x111a00bc005073a 0x279a019c00b0032 0x5342f040418032)) (q (w 0x35c428f80e7022a 0x35c445940458016 0x1046ea804503de 0x11600580050066) (w 0x11452e811d1385 0x2c01980410a3e 0x2572020c03310ba 0xcc02089590eee)))) (q (q (q (w 0x2752020c03300de 0x28744a889bd1242 0x6401980410046 0x6449640418016) (w 0x35c449840458016 0x191c4918a4280b7 0x3bb439a8753029a 0x140a08a4d13c6)) (q (w 0x18e02280410016 0x1041f98777007d 0x1d4c4a9406380c6 0x29b45b4843880db) (w 0x1451787270f82 0x25ba037c14d065e 0xac197806f1946 0x64099406f93aa))) (q (q (w 0x2874037895080e3 0x6402080630046 0x16b403840418016 0x1be005804100c7) (w 0x1f245b4897d1421 0x3b14403880f14da 0x24400e4071829a 0x27444ec852700f6)) (q (w 0x45400c817900e2 0x2c00280451baa 0x1bc2c483670e3a 0x2a00ec0410016) (w 0x16bc005404580c6 0x162c540877080c7 0x1bfc5ec850f0ab2 0x213c08586b10df2))))))))) (q (q (q (q (q (q (q (q (w 0x22943c78385013e 0x206440d8ae311ce 0x5e41858b69102a 0xd9c38e872700c6) (w 0x24ac1e480050202 0xe7400c89871ae2 0x2c6b889250016 0x270c020801d008a)) (q (w 0x2a00ec00b003a 0x4bc34940458872 0x6451089d3059e 0x2442031c00b000a) (w 0x86412a8097040a 0x1dfc3a98a3b0c66 0x144ec8385101a 0x1c608a817906ce))) (q (q (w 0x9241c2814d003d 0x37a439a401f85da 0xe346a2407387e6 0x1c400f80730432) (w 0x37540bc8367022a 0x1d4c02d401f800a 0x35c41ce8925025e 0x2c0228063003e)) (q (w 0x10400e83f3007e 0x1b44a6401d80de 0x251c2c48993025e 0x35c448d800512aa) (w 0x644a78e5b12ba 0x744ac80410016 0x142238a4c803b 0x10640e8084803f)))) (q (q (q (w 0xf24530886d13c6 0x26f47768a1b12f6 0x24b400e801f1a22 0x10e4022c0190016) (w 0x6400f405b8016 0x3444776401f8016 0x5347848a4280c7 0x278c3a982ed0492)) (q (w 0x7c39383390066 0x2c496805b008a 0x2c00e80630032 0x2874019c777003f) (w 0x1ddc51740458032 0x19f440d405b800a 0x74c33f878d0646 0xea41d381d9085a))) (q (q (w 0xbb42cc8597028e 0x11944494063865e 0xcbc1e880630756 0x27b4393871d13aa) (w 0x1a1c30c8a310056 0x18e1e4896f028e 0x2754020c04110d9 0x28341e48063068e)) (q (w 0x1cdc0528a2d12de 0xcc015834f02ce 0x2c00f804500b6 0x298402089de808b) (w 0x145248c1112ee 0x28d400c8a270016 0xfcc01f4041808a 0x106022804100b7))))) (q (q (q (q (w 0x11639383391d79 0x28bc506899313a9 0xcc50e8037000a 0x104005801f0032) (w 0x285c69e8976806f 0x2c0028a490672 0x28d402d8019144e 0x8a01bc041006e)) (q (w 0x270c00c80370066 0x3c34019c00b006e 0x16240054037803a 0x2c00c85c68083) (w 0x25cc2c6891080c7 0x220c23d855305a6 0x28441fe81fd1476 0x15e400f8005148a))) (q (q (w 0x641cc8179003a 0x18c0a680370b16 0x7e00580330082 0x154c4668c3f04d9) (w 0x1144c988190efe 0x15e4031801f0492 0x1ff40198179003a 0x5a400580050082)) (q (w 0xde00289d8803f 0xc9c4b28ef31205 0x15e4786858b0aa6 0x5e4293807b0792) (w 0x644e989d1006e 0x2c0208033003a 0x35c4185401f803e 0x247201bc2ed1c72)))) (q (q (q (w 0x162c6c640459ae2 0x1e3c42786ff0a1e 0x2da440c881b114a 0x15e41e4804502ae) (w 0x6b41ce872702f2 0x261c00287fd1bda 0x2c00c8041003e 0x25a00fc01d0066)) (q (w 0x74019801f03fa 0x270c0c68588803b 0x2c50b80051492 0x16c00c801d144e) (w 0x148c015401d803a 0xae1ba8038803f 0x2c0028e5b145d 0x15dc015817e8067))) (q (q (w 0xcc4c989d50e72 0x104031801d0016 0x397c481402b87e6 0x25940f081e7128e) (w 0x2364031403383be 0xe6005800513b2 0xe465b81e912e5 0xce40058005002e)) (q (w 0x259202dc0630082 0x18c02d89931a7a 0x72202dc0410672 0xe42bc81fd0042) (w 0x28bc17681a312aa 0xce40b489d9002e 0x38403d852707e6 0x14031805b0056)))))) (q (q (q (q (q (w 0x11b200bc0410016 0x19ac01989d70122 0x264c4ea80030d86 0x16c01580e1002e) (w 0x7400580050032 0x10403d833900c6 0x2c00e86c3100a 0x36264800c802f)) (q (w 0x2c1ce832d006d 0x249400b8019130e 0x1040058d71002e 0xae452899c8043) (w 0x2c00e86c31009 0x19ac49840218042 0x9240228157131a 0x8c0bc81ad05da))) (q (q (w 0x1b0c40283dd0a3e 0x8400c8987003a 0x35c400b800b073a 0x38141f8400b8016) (w 0x131400840178822 0x2e004800a8023 0x2a8c2e8856b00c9 0x113200cc43f006a)) (q (w 0x3b0406d401d8ace 0x8605b82e303a2 0x352011c00b005d 0xdf40078863182e) (w 0x15c118866908be 0xd0411785d30c92 0x15e400a402f8016 0x244948a5e802b)))) (q (q (q (w 0x24ea019c1bd0016 0xbac09a40358012 0x11945f7831e806f 0x8142c880148073) (w 0x9ca00ac00b02f6 0x1ed418f83230486 0x157c02140418006 0x8c01a404389b2)) (q (w 0x10b4089878c806b 0x49418a4045821a 0xd04218405b85ee 0xb9c03440638016) (w 0x296c325811b0682 0x1960058009045e 0x240198a370eee 0xd04017807c80d3))) (q (q (w 0x28a403480650d86 0x2400380330e9a 0x2c02d402f8016 0xa346b1828480b7) (w 0x16c32582e70fda 0x196005822f0682 0x5d41e98061017d 0x2c1a087c1107a)) (q (w 0xf24162824108ca 0x53450c839b1496 0x305c0074069987a 0x15c33484eb08be) (w 0xcc3a685d30c92 0x2c117834100b6 0xb941da8282801f 0x7b416289170482))))) (q (q (q (q (w 0xe6c52580690792 0x16c4ad8a5b001e 0x30f41a0806300ca 0x240038a19005e) (w 0xbe0058035045e 0x1dfc19280370a81 0x1ca43e087c714da 0x7a40ba800b0492)) (q (w 0x164403d8979028a 0x256c1b7831d146e 0x190c02840378016 0x286401780371496) (w 0x256c18e8a3718e2 0x2c0048007006a 0x256c18e8a3715e6 0xde00580090066))) (q (q (w 0x1ec4bc81450a89 0xd401b81ef18e2 0x240038a190492 0x2bca01bc00b005e) (w 0xcc01b8a4b0182 0xde0048a29005e 0x10bc03e838902c9 0x3b7409f81051d46)) (q (w 0x138400385fd0b46 0x245148037146e 0x1e5c5d840518016 0x372416984f309ce) (w 0x28dc0288a4b175e 0x2451484e1006e 0x7c452540378016 0x13ec50c802f1326)))) (q (q (q (w 0x240038035006e 0xcc57980518016 0x9042f540578012 0x245c26a857b05ae) (w 0x296c6df801510b6 0x28dc2bc8b8d00a2 0x292c0a6859100ae 0xbc01a80371326)) (q (w 0x2c00480071432 0x1dac0448d32802b 0xc8c01c82eb0d7e 0x14653685d30e56) (w 0x1f0402883bb0435 0x544ad81a702ea 0x30f44c98a4b0ba6 0x286403d8037029a))) (q (q (w 0xd40178009000e 0x1f473940158016 0x296c00780330656 0xcdc003833300ca) (w 0xbe0058035002a 0x42c14d836d0631 0x245c64784ad1796 0xcac3bb8a3702f6)) (q (w 0xde0058a190792 0x28dc028c00b02f5 0xdc0f681ef122e 0xbc514856d029a) (w 0x296c1cd8a4b12b6 0x8bc032800f00c6 0xcdc19980071432 0xcc01a80150656))))))) (q (q (q (q (q (q (w 0x244f040078016 0x200a003c007001f 0x1e00380158016 0xbe005857911fd) (w 0xc5a019c00b06d9 0x2c18c40378016 0x16e005859080af 0x4da032c00b0249)) (q (w 0x2c11140698016 0x1be005885680db 0x16c2038c00b0ca5 0x2c36440738016) (w 0x1e600586f480eb 0x23a203fc00b10c5 0x2c3b240818016 0x2360058340810b))) (q (q (w 0x89a049c00b0459 0x2c02540998016 0x26e00580ce8097 0x1f204ec00b0199) (w 0x2c04a407d8016 0x2e0058086812b 0x21e51489931431 0xe4204fc009146d)) (q (w 0xb64ab81fd005a 0x3607284bf0019 0x196032806901a9 0x23416d80990505) (w 0x1a404980568143 0xa6a034c07f01aa 0x1fe2031c0630132 0xc1a03fc36906c2)))) (q (q (q (w 0x23452a4093800e 0x8c49d40a385ce 0xdc15a823a814b 0x1c02d81d10016) (w 0xde0048a5a8017 0x1b614b87e100d9 0x7f40058711005d 0x5a005c9570af2)) (q (w 0xf0c15440178762 0x121401d8d22805f 0xa6a01dc687068a 0x1bc034808b0096) (w 0x2450c808d087e 0x1c4665404b807e 0x12c0048a19039a 0x3405d86008097))) (q (q (w 0x16402a89910a36 0x20c14d80a100ba 0x1bc173808d00d2 0x2940b48063040e) (w 0x2672006c08d00f2 0x221462f85bb092e 0x219444a8043114a 0x164c530886710d2)) (q (w 0x173c30f83c912f2 0x15940ef852d1482 0x13c0344055800e 0x193c0c180330132) (w 0x23cc52f80551496 0x34514806312b6 0x296c046807905ce 0x16b40018009014a))))) (q (q (q (q (w 0x774653400d800e 0x1ddc2708a5f138a 0x12c0068009039a 0x36fc2d28016801b) (w 0x58400c843f0996 0x11dc4ce401791e6 0x187c57b85e30636 0x31c02440198792)) (q (w 0x10b4453878d049e 0x100c0868499133a 0x1f0441e801b1c42 0x294c02184a10032) (w 0x187c6478145122e 0x1c50c83c91482 0x11bc12681f28033 0x2ecc3c28c331292))) (q (q (w 0x20fc43388a10806 0x15b41e4846d0032 0x323c03e861f1452 0x173c39480171432) (w 0x25e44ad8a4b028a 0x94051801303be 0x28dc046807900a2 0x290405289e114b6)) (q (w 0x1c00680030012 0x2b425384528027 0x17a00bc68b0ace 0x95c1f1803101a6) (w 0x241c69280888033 0xec1d2844309e2 0x32846e44031868a 0x6440d940338b82)))) (q (q (q (w 0x10b41b480ab0f1a 0x195400c404995a2 0xda403640198116 0x9c2b3801d086a) (w 0xe5444f8046803b 0x1c6c69180270076 0xb22013c3450d0e 0x93435a82d10192)) (q (w 0x74013403b9b02 0x239c02183451a46 0x1a1c38d87d1112a 0x66c628850e803b) (w 0xc429a84d90b2e 0x294c1a283a50066 0x5845148a410e36 0x2e9a013c0071432))) (q (q (w 0x1ac01481b3043e 0xa63eb81ed0152 0xa402482f307d5 0x10b403f8bed0ea2) (w 0x5e3eb81ed002e 0x66c2e18d6b0825 0xcc27884d709c6 0x207a014c1611452)) (q (w 0x1d040ca855f0b2e 0xa41d2801709b2 0x9c44e8893112e 0x7443388a1090a) (w 0x292c08185cf0076 0x19401e808b0032 0x28a40b1830b0216 0x58408f8979158e)))))) (q (q (q (q (q (w 0x1b0c0018a19012e 0x27845208a530026 0x245c0f6802502d2 0xb44ad80a500a2) (w 0x24046800d146e 0x168c0494017800e 0x2d4022816e8033 0x1bfc3e58865181e)) (q (w 0x347c2ee8847107a 0x760a6807703da 0x373417a84db0f0d 0x1f043e383c516ae) (w 0x2904529801b1796 0x245c03b83f303da 0x1a200dc007029a 0x10b43c6803d00de))) (q (q (w 0x299c1e94027811a 0x9c2cc83c5072e 0x741d4801b021a 0x1a1c38d8a530086) (w 0x12b43618df707e6 0x128444a80a5029a 0x6e00389171482 0x44c1d383c5004d)) (q (w 0x347c6908bb3021a 0x1f0c41f886702de 0x15b40a689790036 0x1dc00c8ac71452) (w 0x7b400b83f31bee 0x94016891712b6 0x28dc0b4808d00a2 0x294c52080a513c2)))) (q (q (q (w 0x3400986c30012 0x362c480070006 0x1d2009c8050069 0x340038081178e) (w 0x7e4010829a802f 0x31ac0ba891700c2 0x166c02d814d0666 0x292a00dc00d12ae)) (q (w 0xd1c00ec241005e 0x1f044328cfd071e 0x2bd404789790036 0x60a00dc00d0666) (w 0x224a010c0070c9a 0x845258c0d071e 0x1d3414e8691042a 0x1c0068a410e36))) (q (q (w 0x12c43108c308043 0x1bfc1ea81d708d6 0x222c1a385090b76 0x205440d88950f1e) (w 0x294c2c980210ca2 0x53427d83990666 0x217c48b82e90026 0x1c0068a410e36)) (q (w 0x20ec3bd856512f2 0x31dc3c688f51066 0x3a540b8810d118a 0x5341998c6b1c22) (w 0x2bd400d895b03de 0x298200dc00d0026 0x164c0a7838f003a 0x25e400688650666))))) (q (q (q (q (w 0x5c001801b0f82 0x2bd44f08af50026 0x4c00b801f007e 0x12e451b401b8012) (w 0x286200dc0090036 0x6c00ec009100a 0x1b8c15b80568037 0x1bc14d83890716)) (q (w 0x36fc5518dc90d7a 0x25c2658af5132e 0x1f04536830c803f 0x245c00f810b00ce) (w 0x53448082051496 0x25c00489e112f2 0x4c01f80ef15ea 0x3400d816102f2))) (q (q (w 0x540524013803a 0x5d200ec0090037 0x7e0f485931c2e 0x5a462089e112f2) (w 0x8600684fb0122 0x1ec4c9801f12e5 0x7e00680050a5a 0x9e4b28d3d13b1)) (q (w 0x1427d8091003e 0x12ac37b401f801a 0x2145308c8510d2 0x375c4b286190792) (w 0x7c19583330e6e 0x7e006852d0352 0x16ec37f849d0001 0x10c432888f0a12)))) (q (q (q (w 0x1f0c3e087cb112a 0x164c078856519d2 0x25cc4aa8db50e36 0x5a44c983931476) (w 0x1c006852d00f6 0x13ec0488003004e 0xaa000c00d1baa 0x219c43483a70086)) (q (w 0x164c1ac8a6114d6 0x25944a386190792 0xccc39b8dd713ae 0x24400180010656) (w 0x8400f800509f6 0x1c006807b0a5a 0x447980e08003 0x14b403d8021000a))) (q (q (w 0x60048017001a 0x240008015146d 0x202000c013003a 0xe003800d1326) (w 0x296c40580050cb1 0x3400389390012 0x5e000801307e6 0x292400281bb14b5)) (q (w 0x4c00b80810006 0x1c0068001146a 0xe2000c00113be 0xe35c8d610e0e) (w 0x3bc004804d0149 0x2ff42c58002802f 0x2bdc5de89330616 0x70c47088d5103a)))))))) (q (q (q (w 0x13ec31c81790a4a 0x6c003800d0e56 0x27404a8023002e 0x5e0008013000e) (w 0x292a001ca6d0005 0xfcc00a89e1010e 0xc3e0401b801a 0xa6c34f8e711b7e)) (q (w 0x2c4bc86e312b6 0x27840cc8011029a 0x6c00286b9165a 0x6407785270012) (w 0x1ec0b4817907e6 0x5c0008013001a 0x1c00280528003 0xfcc0008037001a))) (q (w 0x1451d40018026 0x3464686330c4e 0x2040074003800e 0x16003800d013e) (w 0x400280090469 0x1f4c0a44005806a 0x168c270809b00e6 0x7c00702c2)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,112),(1,925801),(2,2031840),(3,229),(4,121),(5,15100780585),(6,40),(7,131956496588952),(10,249),(18,136354542354552),(26,2031640),(32,421969743245059792974715917573713610219542),(33,15385147557460805148701),(51,693263348474060198129959075857),(75,15101141152),(143,8855450575807863488632),(188,15099961385),(298,732894659248524227467590967313),(669,732891939054749633958316810245),(808,6287839163019889684014624204308484),(959,3481897),(1334,3383607),(1379,16644751479),(1451,3481929),(1566,1117002664724062233),(1747,732891938021731965830582009881),(1848,693273021577830163234324422664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2743024 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x4629d82150ca1 0x1f1c536877f04aa 0x19c4f08ac70f82 0x42c48b814705ae) (w 0x25c08f820512f2 0x290452981790006 0x5a4002800f1452 0x2400086c3006a)) (q (w 0x102009c007001a 0x100c20283c5074e 0x3400182d50da2 0x5c0088da6802f) (w 0x10c536877f16ae 0x39c43e187c10f8e 0x340a6807b0006 0x5e44f08ac712f2))) (q (w 0x256c0128a4114a6 0x4c61e8a190016 0x5a4002800f1452 0xd400480010d86) (w 0xa8007001a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h81 h95 h96 h106 h108 h122 h123 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z821,Z4096,Z821,Z821⟩,Z1842,Z2615⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,Z1034,(R u101 Z1986 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3901,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1310,Z2175,(R u57 Z2927 57)⟩,⟨⟨Z605,(R Z3985 u91 91),Z605,Z605⟩,(R u96 (R u95 Z1633 95) 96),(R u106 Z2372 106),Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z903,Z4126,Z903,Z903⟩,(R u37 Z1875 37),Z2651⟩,⟨⟨Z189,Z3786,Z189,Z189⟩,(R u21 Z1078 21),Z2024,Z2796⟩,⟨⟨(R u106 Z489 106),Z3922,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1363 u31 31),Z2229,(R u57 Z3001 57)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4024,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2413,Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z4145,Z936,Z936⟩,(R u101 (R Z1904 u69 69) 101),Z2667⟩,⟨⟨(R Z295 u69 69),Z3824,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1130 21),Z2048,(R Z2855 u87 87)⟩,⟨⟨Z516,Z3941,Z516,Z516⟩,(R u96 Z1431 96),(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨⟨Z707,Z4043,Z707,Z707⟩,Z1761,Z2476,Z3432⟩⟩,⟨⟨⟨Z141,Z3694,Z141,Z141⟩,Z992,(R u101 Z1938 101),Z2689⟩,⟨⟨Z396,Z3864,Z396,Z396⟩,(R u96 Z1223 96),(R u121 (R u106 Z2093 106) 121),Z2908⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z3963 u79 79),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1510,Z2343,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z778,(R Z4062 u91 91),Z778,Z778⟩,Z1800,Z2565,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4100,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1848,Z2626⟩,⟨⟨Z176,Z3760,Z176,Z176⟩,Z1039,(R u101 Z1996 101),Z2765⟩,⟨⟨Z455,Z3906,Z455,Z455⟩,Z1314,Z2193,(R u121 Z2940 121)⟩,⟨⟨(R Z615 u108 108),Z3999,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u96 (R u95 Z1638 95) 96),Z2379,Z3324⟩⟩,⟨⟨⟨Z61,Z3632,Z61,Z61⟩,⟨Z921,Z4130,Z921,Z921⟩,(R u37 Z1882 37),Z2655⟩,⟨⟨Z258,Z3792,Z258,Z258⟩,(R u21 Z1085 21),Z2028,Z2800⟩,⟨⟨(R u106 Z498 106),Z3927,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1367 u31 31),Z2233,(R u57 Z3014 57)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,Z1728,(R u127 Z2425 127),Z3385⟩⟩,⟨⟨⟨Z113,Z3661,Z113,Z113⟩,⟨Z945,Z4150,Z945,Z945⟩,(R u37 Z1910 37),Z2677⟩,⟨⟨Z308,Z3833,Z308,Z308⟩,(R Z1154 u31 31),Z2053,(R u64 Z2867 64)⟩,⟨⟨Z520,Z3947,Z520,Z520⟩,Z1435,(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨Z719,Z4047,Z719,Z719⟩,Z1773,(R (R Z2486 u108 108) u128 128),Z3437⟩⟩,⟨⟨⟨Z150,Z3721,Z150,Z150⟩,Z1011,Z1958,Z2693⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,(R u96 Z1228 96),(R u121 Z2106 121),(R u57 Z2914 57)⟩,⟨⟨Z565,(R Z3968 u79 79),Z565,Z565⟩,Z1520,(R Z2354 u42 42),(R u127 Z3251 127)⟩,⟨⟨Z784,Z4083,Z784,Z784⟩,Z1811,Z2574,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4107,Z883,Z883⟩,(R Z1865 u108 108),(R Z2642 u123 123)⟩,⟨⟨Z180,Z3773,Z180,Z180⟩,(R u21 Z1048 21),(R u101 Z2000 101),Z2771⟩,⟨⟨Z465,Z3911,Z465,Z465⟩,(R Z1336 u122 122),Z2209,(R u121 Z2944 121)⟩,⟨⟨Z619,Z4009,Z619,Z619⟩,(R (R u96 Z1658 96) u128 128),Z2387,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z925,Z4135,Z925,Z925⟩,(R u101 Z1890 101),Z2659⟩,⟨⟨(R Z272 u5 5),Z3814,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),Z2034,Z2806⟩,⟨⟨Z502,Z3932,Z502,Z502⟩,Z1398,Z2243,(R u64 Z3070 64)⟩,⟨⟨Z689,Z4032,Z689,Z689⟩,(R u106 Z1749 106),(R u64 Z2443 64),Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z957,Z4155,Z957,Z957⟩,(R u37 Z1915 37),Z2681⟩,⟨⟨Z333,Z3841,Z333,Z333⟩,Z1192,Z2057,(R u64 Z2879 64)⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,(R u96 Z1439 96),(R u101 Z2317 101),(R u64 Z3161 64)⟩,⟨⟨Z723,(R Z4053 u91 91),Z723,Z723⟩,Z1785,Z2511,Z3452⟩⟩,⟨⟨⟨Z156,Z3733,Z156,Z156⟩,Z1016,(R u37 Z1969 37),Z2697⟩,⟨⟨(R u1 Z411 1),Z3887,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1245 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2919 57)⟩,⟨⟨Z588,(R Z3973 u79 79),Z588,Z588⟩,(R u96 Z1539 96),(R u106 Z2361 106),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z792,Z4087,Z792,Z792⟩,Z1817,Z2586,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3577,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,Z4111,Z898,Z898⟩,(R Z1869 u108 108),Z2647⟩,⟨⟨Z184,Z3780,Z184,Z184⟩,(R u85 Z1064 85),Z2018,Z2792⟩,⟨⟨Z476,Z3916,Z476,Z476⟩,(R Z1340 u122 122),(R (R Z2220 u108 108) u123 123),(R u57 Z2950 57)⟩,⟨⟨Z634,(R Z4018 u91 91),Z634,Z634⟩,(R u37 (R u1 Z1677 1) 37),Z2400,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u81 81),Z4139,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u101 Z1895 101),Z2663⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,(R u85 Z1110 85),Z2044,(R u127 Z2837 127)⟩,⟨⟨Z506,Z3936,Z506,Z506⟩,Z1408,(R u37 Z2284 37),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z697,Z4038,Z697,Z697⟩,Z1754,(R u64 Z2454 64),Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),Z4159,(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,(R u101 Z1934 101),Z2685⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,(R Z1206 u32 32),(R u57 Z2076 57),Z2898⟩,⟨⟨Z532,Z3957,Z532,Z532⟩,(R Z1470 u31 31),Z2329,(R u64 Z3173 64)⟩,⟨⟨(R Z745 u31 31),(R Z4058 u91 91),(R Z745 u31 31),(R Z745 u31 31)⟩,Z1796,Z2551,Z3460⟩⟩,⟨⟨⟨Z160,Z3750,Z160,Z160⟩,Z1027,(R u37 Z1973 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3896,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z593,(R Z3978 u79 79),Z593,Z593⟩,Z1543,(R u106 Z2368 106),(R u64 Z3281 64)⟩,⟨⟨(R u96 Z817 96),Z4092,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1831,(R Z2592 u122 122),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z822 96),Z4097,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1843,Z2616⟩,⟨⟨Z173,Z3757,Z173,Z173⟩,Z1036,(R u101 Z1987 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z447 65),(R Z3902 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,Z2179,(R u57 Z2928 57)⟩,⟨⟨Z612,Z3990,Z612,Z612⟩,(R u96 (R u95 Z1634 95) 96),(R u106 Z2373 106),Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3604,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,Z4127,Z904,Z904⟩,(R u37 Z1878 37),Z2652⟩,⟨⟨Z190,Z3787,Z190,Z190⟩,(R u21 Z1079 21),Z2025,Z2797⟩,⟨⟨(R u106 Z492 106),Z3923,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1364 u31 31),Z2230,(R u57 Z3002 57)⟩,⟨⟨(R (R (R Z668 u69 69) u79 79) u93 93),Z4025,(R (R (R Z668 u69 69) u79 79) u93 93),(R (R (R Z668 u69 69) u79 79) u93 93)⟩,(R u101 (R u65 Z1704 65) 101),(R u127 Z2414 127),Z3372⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z941,Z4146,Z941,Z941⟩,Z1905,Z2674⟩,⟨⟨(R Z296 u69 69),Z3825,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1132 21),Z2049,Z2859⟩,⟨⟨Z517,Z3943,Z517,Z517⟩,(R u96 Z1432 96),(R u37 Z2296 37),(R u57 Z3112 57)⟩,⟨⟨Z710,Z4044,Z710,Z710⟩,Z1765,(R (R Z2482 u108 108) u128 128),Z3433⟩⟩,⟨⟨⟨Z146,Z3706,Z146,Z146⟩,Z995,(R u101 Z1939 101),Z2690⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,Z1224,(R u121 (R u106 Z2096 106) 121),(R Z2909 u128 128)⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R Z3964 u79 79),(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,Z1517,Z2344,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z779,(R Z4063 u91 91),Z779,Z779⟩,Z1801,Z2566,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4104,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1851,Z2630⟩,⟨⟨Z177,Z3762,Z177,Z177⟩,Z1040,(R u101 Z1997 101),Z2767⟩,⟨⟨Z459,Z3908,Z459,Z459⟩,Z1317,Z2194,(R u121 Z2941 121)⟩,⟨⟨(R Z616 u108 108),Z4001,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u96 (R u95 Z1640 95) 96),Z2382,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4131,Z922,Z922⟩,(R u37 Z1885 37),Z2656⟩,⟨⟨Z261,Z3810,Z261,Z261⟩,(R u21 Z1086 21),Z2029,Z2802⟩,⟨⟨Z499,Z3928,Z499,Z499⟩,Z1394,Z2240,(R u57 Z3015 57)⟩,⟨⟨Z677,Z4029,Z677,Z677⟩,Z1731,(R Z2430 u79 79),Z3386⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z946,Z4151,Z946,Z946⟩,(R u37 Z1911 37),Z2678⟩,⟨⟨Z309,Z3835,Z309,Z309⟩,Z1182,Z2054,(R u64 Z2868 64)⟩,⟨⟨Z521,Z3948,Z521,Z521⟩,Z1436,(R u101 Z2311 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z720,Z4048,Z720,Z720⟩,Z1774,(R (R Z2487 u108 108) u128 128),Z3439⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,Z1013,(R u37 Z1959 37),Z2694⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,Z1235,(R u121 Z2109 121),(R u57 Z2916 57)⟩,⟨⟨Z566,(R Z3969 u79 79),Z566,Z566⟩,(R Z1526 u32 32),(R u106 Z2356 106),(R u127 (R u95 Z3252 95) 127)⟩,⟨⟨Z786,Z4084,Z786,Z786⟩,Z1813,Z2579,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4108,Z894,Z894⟩,(R Z1866 u108 108),(R Z2644 u123 123)⟩,⟨⟨Z181,Z3775,Z181,Z181⟩,(R u21 Z1049 21),Z2009,Z2777⟩,⟨⟨Z470,Z3913,Z470,Z470⟩,(R Z1337 u122 122),Z2214,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z621,Z4011,Z621,Z621⟩,Z1659,Z2389,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z4136,Z927,Z927⟩,(R u101 Z1891 101),Z2660⟩,⟨⟨Z284,Z3816,Z284,Z284⟩,(R u85 Z1107 85),Z2035,Z2812⟩,⟨⟨(R u106 Z503 106),Z3933,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1402,(R Z2245 u42 42),Z3076⟩,⟨⟨Z692,(R Z4034 u91 91),Z692,Z692⟩,Z1750,(R u64 Z2445 64),Z3401⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,Z4156,Z959,Z959⟩,Z1931,Z2682⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),Z3854,(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,Z1194,Z2059,Z2882⟩,⟨⟨Z528,Z3953,Z528,Z528⟩,Z1440,(R u101 Z2320 101),(R u64 Z3162 64)⟩,⟨⟨Z728,(R Z4055 u91 91),Z728,Z728⟩,Z1787,(R u121 Z2516 121),Z3454⟩⟩,⟨⟨⟨Z157,Z3735,Z157,Z157⟩,Z1017,(R u37 Z1970 37),Z2698⟩,⟨⟨(R u1 Z417 1),Z3888,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z2920 57)⟩,⟨⟨Z589,(R Z3974 u79 79),Z589,Z589⟩,(R u96 Z1540 96),(R u106 Z2362 106),(R u64 Z3275 64)⟩,⟨⟨Z795,Z4088,Z795,Z795⟩,Z1818,(R Z2588 u122 122),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3578,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z4112,Z899,Z899⟩,(R Z1870 u108 108),Z2648⟩,⟨⟨Z186,Z3782,Z186,Z186⟩,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),Z2021,Z2793⟩,⟨⟨(R Z481 u42 42),Z3918,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1349,(R (R Z2221 u108 108) u123 123),(R u57 Z2951 57)⟩,⟨⟨(R Z644 u5 5),Z4020,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2408 u63 63),Z3341⟩⟩,⟨⟨⟨Z87,Z3651,Z87,Z87⟩,⟨(R Z932 u81 81),Z4141,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u101 Z1896 101),Z2664⟩,⟨⟨Z289,Z3821,Z289,Z289⟩,(R u85 Z1111 85),Z2045,Z2838⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,Z1409,(R u37 Z2285 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z698,Z4040,Z698,Z698⟩,(R u106 Z1755 106),Z2457,Z3424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),Z4162,(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,(R u101 Z1935 101),Z2686⟩,⟨⟨Z375,Z3861,Z375,Z375⟩,(R u96 Z1219 96),(R u57 Z2080 57),Z2901⟩,⟨⟨Z538,Z3958,Z538,Z538⟩,Z1500,Z2332,(R u64 Z3174 64)⟩,⟨⟨(R Z747 u31 31),(R Z4059 u91 91),(R Z747 u31 31),(R Z747 u31 31)⟩,Z1797,Z2560,Z3463⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,Z1028,(R u37 Z1974 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z440 65),(R Z3897 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,Z2170,(R u57 Z2924 57)⟩,⟨⟨Z596,(R Z3979 u79 79),Z596,Z596⟩,Z1544,Z2369,(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩,⟨⟨Z818,Z4093,Z818,Z818⟩,Z1839,(R Z2593 u122 122),Z3539⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3551,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z823 96),Z4098,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1844,Z2618⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,Z1037,(R u101 Z1988 101),Z2753⟩,⟨⟨(R u65 Z449 65),Z3904,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1312,Z2191,(R u57 Z2929 57)⟩,⟨⟨(R Z613 u108 108),Z3993,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 (R u95 Z1635 95) 96),(R u106 Z2374 106),Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z4128,Z906,Z906⟩,(R u37 Z1879 37),Z2653⟩,⟨⟨Z191,Z3789,Z191,Z191⟩,(R u21 Z1080 21),Z2026,Z2798⟩,⟨⟨(R u106 Z495 106),(R Z3924 u91 91),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1365,Z2231,(R u57 Z3003 57)⟩,⟨⟨(R (R Z669 u69 69) u93 93),Z4026,(R (R Z669 u69 69) u93 93),(R (R Z669 u69 69) u93 93)⟩,Z1712,(R u127 Z2416 127),Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z943,Z4148,Z943,Z943⟩,(R u37 Z1906 37),Z2675⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,(R u21 Z1133 21),Z2051,(R u64 Z2861 64)⟩,⟨⟨Z518,Z3944,Z518,Z518⟩,(R u96 Z1433 96),Z2299,(R u57 Z3124 57)⟩,⟨⟨Z716,Z4045,Z716,Z716⟩,Z1770,(R (R Z2484 u108 108) u128 128),Z3434⟩⟩,⟨⟨⟨Z147,Z3716,Z147,Z147⟩,Z999,(R u101 Z1941 101),Z2691⟩,⟨⟨Z402,Z3868,Z402,Z402⟩,(R u96 Z1225 96),(R u121 (R u106 Z2100 106) 121),(R Z2910 u128 128)⟩,⟨⟨(R (R Z563 u79 79) u91 91),(R (R Z3965 u79 79) u91 91),(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1518,Z2345,(R Z3209 u122 122)⟩,⟨⟨Z781,Z4079,Z781,Z781⟩,Z1808,Z2567,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4105,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1856,Z2639⟩,⟨⟨Z178,Z3763,Z178,Z178⟩,Z1041,(R u101 Z1998 101),Z2768⟩,⟨⟨Z460,Z3909,Z460,Z460⟩,Z1322,Z2195,(R u121 Z2942 121)⟩,⟨⟨(R Z617 u108 108),Z4003,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u96 Z1644 96),Z2383,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,Z4133,Z923,Z923⟩,(R u37 (R Z1888 u5 5) 37),Z2657⟩,⟨⟨Z262,Z3811,Z262,Z262⟩,(R u85 Z1103 85),Z2030,Z2803⟩,⟨⟨(R u106 Z500 106),Z3930,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1396,Z2241,Z3052⟩,⟨⟨Z683,Z4030,Z683,Z683⟩,(R Z1734 u42 42),Z2435,Z3390⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z954,Z4152,Z954,Z954⟩,(R u37 Z1912 37),Z2679⟩,⟨⟨(R Z323 u5 5),Z3839,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1188,Z2055,(R u64 Z2870 64)⟩,⟨⟨Z522,Z3949,Z522,Z522⟩,(R u96 Z1437 96),(R u101 Z2313 101),Z3158⟩,⟨⟨Z721,(R Z4051 u91 91),Z721,Z721⟩,Z1775,Z2488,Z3445⟩⟩,⟨⟨⟨Z154,Z3724,Z154,Z154⟩,Z1014,(R u37 Z1960 37),Z2695⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,(R u57 Z1239 57),(R u106 Z2150 106),(R u57 Z2917 57)⟩,⟨⟨Z586,(R Z3971 u79 79),Z586,Z586⟩,(R u96 Z1537 96),Z2358,(R u127 (R u95 Z3253 95) 127)⟩,⟨⟨Z788,Z4085,Z788,Z788⟩,Z1814,Z2580,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3574,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z896,Z4109,Z896,Z896⟩,Z1867,(R Z2645 u123 123)⟩,⟨⟨Z182,Z3776,Z182,Z182⟩,(R u21 Z1052 21),Z2011,Z2790⟩,⟨⟨Z471,Z3914,Z471,Z471⟩,(R Z1338 u122 122),(R (R Z2217 u108 108) u123 123),(R u57 Z2947 57)⟩,⟨⟨Z622,Z4013,Z622,Z622⟩,(R u37 (R u1 Z1666 1) 37),Z2391,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,Z4137,Z928,Z928⟩,(R u101 Z1892 101),Z2661⟩,⟨⟨Z285,Z3817,Z285,Z285⟩,(R u85 Z1108 85),Z2042,Z2813⟩,⟨⟨(R u106 Z504 106),Z3934,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1403,Z2276,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z694,Z4036,Z694,Z694⟩,(R u106 Z1752 106),(R u64 Z2451 64),Z3408⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z962,Z4157,Z962,Z962⟩,(R u101 Z1932 101),Z2683⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z3858,(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,Z1195,Z2060,Z2886⟩,⟨⟨Z529,Z3954,Z529,Z529⟩,(R Z1444 u91 91),(R u101 Z2322 101),Z3167⟩,⟨⟨Z735,(R Z4056 u91 91),Z735,Z735⟩,Z1788,(R Z2537 u81 81),Z3456⟩⟩,⟨⟨⟨Z158,Z3739,Z158,Z158⟩,Z1018,(R u37 Z1971 37),Z2700⟩,⟨⟨Z429,Z3891,Z429,Z429⟩,(R u57 Z1251 57),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z2921 57)⟩,⟨⟨Z590,(R Z3976 u79 79),Z590,Z590⟩,(R u96 Z1541 96),(R u106 Z2366 106),(R u64 Z3276 64)⟩,⟨⟨(R u96 Z815 96),Z4089,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1820,(R Z2589 u122 122),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z4124,Z901,Z901⟩,(R u37 Z1873 37),Z2649⟩,⟨⟨Z187,Z3783,Z187,Z187⟩,Z1076,Z2022,Z2794⟩,⟨⟨(R Z484 u42 42),(R Z3919 u79 79),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1355,(R Z2222 u123 123),(R u57 Z2953 57)⟩,⟨⟨Z651,Z4021,Z651,Z651⟩,(R u101 (R u65 Z1692 65) 101),Z2409,Z3347⟩⟩,⟨⟨⟨Z88,Z3652,Z88,Z88⟩,⟨(R Z933 u81 81),Z4143,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u101 Z1898 101),Z2665⟩,⟨⟨Z290,Z3822,Z290,Z290⟩,(R u85 Z1112 85),Z2046,(R u127 Z2840 127)⟩,⟨⟨Z513,Z3938,Z513,Z513⟩,Z1410,(R u37 Z2287 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z700,Z4041,Z700,Z700⟩,(R u106 Z1756 106),Z2463,Z3425⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z4163,Z989,Z989⟩,(R u101 Z1936 101),Z2687⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,Z1221,(R u57 Z2083 57),(R Z2906 u128 128)⟩,⟨⟨Z542,Z3959,Z542,Z542⟩,Z1506,Z2333,Z3183⟩,⟨⟨(R Z749 u31 31),(R Z4060 u91 91),(R Z749 u31 31),(R Z749 u31 31)⟩,Z1798,Z2562,Z3465⟩⟩,⟨⟨⟨Z162,Z3753,Z162,Z162⟩,Z1029,Z1983,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3898,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,Z2171,(R u57 Z2925 57)⟩,⟨⟨Z597,Z3981,Z597,Z597⟩,Z1545,Z2370,Z3317⟩,⟨⟨(R u96 Z819 96),Z4094,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1840,Z2594,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z825 u79 79),Z4099,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1847,Z2619⟩,⟨⟨Z175,Z3759,Z175,Z175⟩,Z1038,(R u101 Z1995 101),Z2764⟩,⟨⟨(R u65 Z450 65),Z3905,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1313,Z2192,(R u121 Z2939 121)⟩,⟨⟨(R Z614 u108 108),Z3997,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u96 (R u95 Z1637 95) 96),Z2375,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z4129,Z920,Z920⟩,(R u37 Z1880 37),Z2654⟩,⟨⟨Z247,Z3791,Z247,Z247⟩,(R u21 Z1083 21),Z2027,Z2799⟩,⟨⟨Z497,Z3926,Z497,Z497⟩,(R Z1366 u31 31),Z2232,(R u57 Z3013 57)⟩,⟨⟨(R (R (R Z670 u69 69) u79 79) u93 93),Z4027,(R (R (R Z670 u69 69) u79 79) u93 93),(R (R (R Z670 u69 69) u79 79) u93 93)⟩,Z1724,(R u127 Z2420 127),Z3382⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z944,Z4149,Z944,Z944⟩,(R u37 Z1908 37),Z2676⟩,⟨⟨Z305,Z3832,Z305,Z305⟩,(R u21 Z1142 21),Z2052,Z2863⟩,⟨⟨Z519,(R Z3945 u91 91),Z519,Z519⟩,Z1434,(R u101 Z2304 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z718,Z4046,Z718,Z718⟩,Z1771,(R Z2485 u128 128),Z3436⟩⟩,⟨⟨⟨Z149,Z3718,Z149,Z149⟩,Z1001,Z1957,Z2692⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,(R u96 Z1226 96),(R u121 Z2102 121),(R Z2911 u128 128)⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z3967 u79 79),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1519,Z2349,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z782,Z4080,Z782,Z782⟩,Z1809,Z2573,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4106,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1863,(R Z2641 u123 123)⟩,⟨⟨Z179,Z3764,Z179,Z179⟩,(R u21 Z1046 21),(R u101 Z1999 101),Z2770⟩,⟨⟨Z462,Z3910,Z462,Z462⟩,Z1326,Z2196,(R u121 Z2943 121)⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,(R u96 Z1646 96),Z2386,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,Z4134,Z924,Z924⟩,(R u101 Z1889 101),Z2658⟩,⟨⟨(R Z270 u5 5),Z3813,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),Z2031,Z2804⟩,⟨⟨(R u106 Z501 106),Z3931,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1397,Z2242,(R u64 Z3069 64)⟩,⟨⟨Z688,Z4031,Z688,Z688⟩,(R Z1737 u42 42),(R u64 Z2441 64),Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z956,Z4154,Z956,Z956⟩,(R u37 Z1913 37),Z2680⟩,⟨⟨(R Z326 u5 5),Z3840,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1189,Z2056,(R u64 Z2874 64)⟩,⟨⟨Z524,Z3951,Z524,Z524⟩,(R u96 Z1438 96),(R u101 Z2316 101),(R u64 Z3160 64)⟩,⟨⟨Z722,(R Z4052 u91 91),Z722,Z722⟩,Z1782,(R u57 Z2490 57),Z3446⟩⟩,⟨⟨⟨Z155,Z3725,Z155,Z155⟩,Z1015,(R u37 Z1961 37),Z2696⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u106 Z2161 106),(R u57 Z2918 57)⟩,⟨⟨Z587,(R Z3972 u79 79),Z587,Z587⟩,(R u96 Z1538 96),Z2359,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z790,Z4086,Z790,Z790⟩,Z1815,Z2583,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z4110,Z897,Z897⟩,(R Z1868 u108 108),(R Z2646 u123 123)⟩,⟨⟨Z183,Z3778,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),Z2016,Z2791⟩,⟨⟨Z473,Z3915,Z473,Z473⟩,(R Z1339 u122 122),(R (R Z2219 u108 108) u123 123),(R u57 Z2948 57)⟩,⟨⟨Z631,Z4017,Z631,Z631⟩,(R u37 (R u1 Z1672 1) 37),Z2395,Z3338⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z4138,Z929,Z929⟩,(R u101 Z1894 101),Z2662⟩,⟨⟨Z287,Z3818,Z287,Z287⟩,(R u85 Z1109 85),Z2043,(R Z2830 u63 63)⟩,⟨⟨(R u106 Z505 106),Z3935,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1404,(R u37 Z2278 37),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z695,Z4037,Z695,Z695⟩,(R u106 Z1753 106),(R u64 Z2452 64),Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z972,Z4158,Z972,Z972⟩,(R u101 Z1933 101),Z2684⟩,⟨⟨Z353,Z3859,Z353,Z353⟩,Z1201,Z2064,Z2888⟩,⟨⟨Z531,Z3956,Z531,Z531⟩,(R u21 Z1467 21),Z2325,(R u64 Z3172 64)⟩,⟨⟨Z742,(R Z4057 u91 91),Z742,Z742⟩,Z1791,Z2541,Z3458⟩⟩,⟨⟨⟨Z159,Z3746,Z159,Z159⟩,Z1022,(R u37 Z1972 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3895,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R (R u106 Z2168 106) u122 122),(R u57 Z2922 57)⟩,⟨⟨Z591,(R Z3977 u79 79),Z591,Z591⟩,(R u96 Z1542 96),(R u106 Z2367 106),(R u64 Z3278 64)⟩,⟨⟨Z816,Z4090,Z816,Z816⟩,Z1822,(R Z2591 u122 122),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z902,Z4125,Z902,Z902⟩,(R u37 Z1874 37),Z2650⟩,⟨⟨Z188,Z3784,Z188,Z188⟩,(R u21 Z1077 21),Z2023,Z2795⟩,⟨⟨Z488,Z3920,Z488,Z488⟩,(R Z1362 u31 31),Z2228,(R u57 Z2955 57)⟩,⟨⟨(R (R (R Z665 u69 69) u79 79) u93 93),Z4022,(R (R (R Z665 u69 69) u79 79) u93 93),(R (R (R Z665 u69 69) u79 79) u93 93)⟩,(R u101 (R u65 Z1698 65) 101),(R u127 Z2411 127),Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z934 u81 81),Z4144,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u101 Z1901 101),Z2666⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,Z1128,Z2047,(R u127 Z2849 127)⟩,⟨⟨Z515,(R Z3940 u79 79),Z515,Z515⟩,Z1414,(R u37 Z2290 37),Z3105⟩,⟨⟨Z701,Z4042,Z701,Z701⟩,(R u106 Z1758 106),Z2465,Z3427⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨Z990,Z4165,Z990,Z990⟩,(R u101 Z1937 101),Z2688⟩,⟨⟨Z379,Z3863,Z379,Z379⟩,(R u96 Z1222 96),(R Z2086 u42 42),(R Z2907 u128 128)⟩,⟨⟨Z547,(R Z3961 u79 79),Z547,Z547⟩,Z1507,Z2339,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z777,(R Z4061 u91 91),Z777,Z777⟩,Z1799,Z2563,Z3467⟩⟩,⟨⟨⟨Z164,Z3754,Z164,Z164⟩,Z1031,(R u101 Z1985 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z443 65),Z3900,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1309,Z2172,(R u57 Z2926 57)⟩,⟨⟨Z603,Z3983,Z603,Z603⟩,(R Z1551 u93 93),Z2371,Z3318⟩,⟨⟨(R u96 Z820 96),Z4095,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1841,Z2604,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
