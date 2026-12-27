import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 8855234388183685070992) (lf 69825364418591) (lf 141304359002305)) (node (lf 6493974569610265067656) (lf 9298023808194401697964) (lf 62129454243881) (lf 3506497)) (node (lf 999887088878043278) (lf 13490495625) (lf 69826438291503) (lf 3391869)) (node (lf 1044931881915957384) (lf 14430134419) (lf 8121131109) (lf 125359358771296))) (node (node (lf 11074183301) (lf 103366241173652) (lf 1585320401457348688) (lf 9482770506747171700960)) (node (lf 29139004465171) (lf 106115557105825) (lf 128108608659625) (lf 3359055)) (node (lf 123708011454609) (lf 14027432077) (lf 62129856946257) (lf 1277980)) (node (lf 12685025453) (lf 9076798001593970114710) (lf 17114783959) (lf 139654620758136))) (node (node (lf 11208417415) (lf 4228358203) (lf 107598678076773038304034852) (lf 3522833)) (node (lf 10671546503) (lf 125907571875973) (lf 8855486620552901755048) (lf 3473761)) (node (lf 810742502202318980) (lf 14027448463) (lf 141303419347153) (lf 117658213859356)) (node (lf 7449600047) (lf 68725987057755) (lf 16980598971) (lf 7449600047))) (node (node (lf 1155085) (lf 106115557187765) (lf 131407277777063) (lf 3309867)) (node (lf 33537319477275) (lf 963883583378350214) (lf 132507057823917) (lf 3408241)) (node (lf 1035923583082487942) (lf 62127843385361) (lf 1007699) (lf 125357211287616)) (node (lf 91882494582086001678942224) (lf 16980353181) (lf 1153060608667254972) (lf 91882494582086001678942224)))) (node (node (node (lf 9798992004) (lf 12148170899) (lf 140202833862863) (lf 141304358904001)) (node (lf 7674638256168252850312) (lf 69823350956091) (lf 66528037642341) (lf 3227973)) (node (lf 18144022470673) (lf 1695949) (lf 132507192058063) (lf 3506557)) (node (lf 1433773) (lf 1613973) (lf 7852564533) (lf 139653010145376))) (node (node (lf 1543577607) (lf 12013854871) (lf 1585320401323032608) (lf 3219847)) (node (lf 12147925139) (lf 140750441906336) (lf 136904835915977) (lf 3408215)) (node (lf 55528894341157) (lf 1695823) (lf 62129722499121) (lf 1572928)) (node (lf 15906218149) (lf 1843401) (lf 2039929) (lf 15906218149))) (node (node (lf 40134925950983) (lf 1126003273486450842) (lf 130307497435301) (lf 3359007)) (node (lf 1269787) (lf 1026932878649892996) (lf 68727060930661) (lf 3375461)) (node (lf 56627600613383) (lf 16040845519) (lf 9445818464107210014896) (lf 139648446742556)) (node (lf 16040452263) (lf 53332555702301) (lf 1144052860663316666) (lf 16040452263))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 9076870068535266394310) (lf 3211569)) (node (lf 88521223397517) (lf 1646665) (lf 139104127590573) (lf 3359091)) (node (lf 26940786663433) (lf 114912858284177) (lf 2056439) (lf 138551351017536)) (node (lf 106114751783057) (lf 69825498701915) (lf 14093884496544902398014) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 140202699579551) (lf 141304224751809)) (node (lf 1812111379) (lf 69823216607263) (lf 66527500738601) (lf 3457353)) (node (lf 53328528777233) (lf 5436448837) (lf 132507191861423) (lf 3441023)) (node (lf 1417261) (lf 12618104422856248672326) (lf 8121147479) (lf 138553766936676))) (node (node (lf 2617434119) (lf 135251876954262) (lf 17248821409) (lf 3326211)) (node (lf 12147925125) (lf 1613893) (lf 132506789388489) (lf 3359067)) (node (lf 125905692598437) (lf 7449731143) (lf 13577312604388730732592) (lf 1867876)) (node (lf 1433647) (lf 6376104027) (lf 2056315) (lf 1433647))) (node (node (lf 110510650499207) (lf 68723570860061) (lf 1062975421309026468) (lf 3227943)) (node (lf 87421711769747) (lf 56630687899719) (lf 68727060930605) (lf 3359079)) (node (lf 96218610196615) (lf 53331750412361) (lf 9445818463007429755056) (lf 139648580960286)) (node (lf 62125695688745) (lf 12839492372788972978204) (lf 14020088513050675216444) (lf 62125695688745))) (node (node (lf 87420906365063) (lf 139101174472885) (lf 9076870067985174806694) (lf 3506485)) (node (lf 1302559) (lf 12101424440460528091144) (lf 1135037413527748780) (lf 3424633)) (node (lf 7046832169) (lf 132505178546321) (lf 2056419) (lf 126457259802696)) (node (lf 97318390276241) (lf 53332690001951) (lf 1153061709118619886) (lf 97318390276241)))) (node (node (node (lf 11074084997) (lf 93091568025196665124454420) (lf 9371954918371161194654) (lf 141303956250849)) (node (lf 12013723795) (lf 4362592305) (lf 62129453998121) (lf 3195211)) (node (lf 106113677910173) (lf 7315497029) (lf 1080995317645164718) (lf 1179664)) (node (lf 4094009381) (lf 12618104422856248573974) (lf 17114800375) (lf 139653412798566))) (node (node (lf 13355786375) (lf 8120705077) (lf 1876069) (lf 3547567)) (node (lf 47830836371463) (lf 1459208065542299652) (lf 136905372803273) (lf 3318163)) (node (lf 99517413499013) (lf 100949364644900102929432590) (lf 132507192074449) (lf 2064508)) (node (lf 7449485359) (lf 14832853147) (lf 8523833435) (lf 7449485359))) (node (node (lf 110512261111941) (lf 68723570810925) (lf 108203214782563847118798918) (lf 3522857)) (node (lf 837756402579759250) (lf 113812943986823) (lf 68726792233005) (lf 3309933)) (node (lf 127004935774343) (lf 62127843418185) (lf 974947) (lf 139650057355316)) (node (lf 62126769446953) (lf 15101305037) (lf 1153060609606910172) (lf 62126769446953))) (node (node (lf 113811198713999) (lf 103915996946589) (lf 57731273498697) (lf 3309887)) (node (lf 88521357615255) (lf 13490512069) (lf 62129856897071) (lf 3539321)) (node (lf 97318121808009) (lf 5839151123) (lf 1859763) (lf 123159664394326)) (node (lf 106114751733905) (lf 69825364451415) (lf 1148555360443678942) (lf 106114751733905))))) (node (node (node (node (lf 1106053) (lf 1466419) (lf 69825364353055) (lf 141304358969585)) (node (lf 7674566190327676371080) (lf 9298023808194401697948) (lf 66527500755017) (lf 3522881)) (node (lf 999887088878010510) (lf 14027399305) (lf 13503521126143398363182) (lf 3416479)) (node (lf 1044931881915941000) (lf 14698569875) (lf 8121131061) (lf 126458870415456))) (node (node (lf 13221798021) (lf 99517749035156) (lf 12986944728738600452128) (lf 9482770506747171569856)) (node (lf 29139004465157) (lf 141300197728433) (lf 136905372803303) (lf 3211601)) (node (lf 1008894837821505680) (lf 15906480325) (lf 62129856913457) (lf 1294366)) (node (lf 11879686285) (lf 1843415) (lf 2089207) (lf 139654889193596))) (node (node (lf 13355901063) (lf 12685107379) (lf 130307497681061) (lf 3211543)) (node (lf 14429708439) (lf 15369609413) (lf 9150634525732254580904) (lf 3490145)) (node (lf 1026915284316102788) (lf 14966972615) (lf 141303419347121) (lf 123155772080156)) (node (lf 11879702695) (lf 53332555816989) (lf 17114816731) (lf 11879702695))) (node (node (lf 9887797121270329483268) (lf 106115557187741) (lf 128108608413863) (lf 3326251)) (node (lf 51129237069845) (lf 1035941177416278150) (lf 139104396091597) (lf 3441009)) (node (lf 1384489) (lf 62128917192721) (lf 1007667) (lf 126456722931776)) (node (lf 106114751783081) (lf 9298167940976811278492) (lf 2089087) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 1532083) (lf 140202699612375) (lf 141304358772929)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 62129454227529) (lf 3375433)) (node (lf 53328528793629) (lf 1794253) (lf 132507192058031) (lf 3359103)) (node (lf 1532077) (lf 120960373522580) (lf 2023543) (lf 126459138850916))) (node (node (lf 2617319431) (lf 11946737814) (lf 15101321437) (lf 3227907)) (node (lf 99516339626117) (lf 1153027620096835744) (lf 136904835915945) (lf 3424599)) (node (lf 55528894275589) (lf 6376005711) (lf 13577312605488510992464) (lf 1638472)) (node (lf 12684992653) (lf 2040033) (lf 1693419988264583272) (lf 12684992653))) (node (node (lf 40134925950981) (lf 1548349) (lf 1062977070778040516) (lf 3522847)) (node (lf 32437673631771) (lf 1630279) (lf 62129722662989) (lf 3391845)) (node (lf 1324083581899038726) (lf 14966972559) (lf 8892402629997261095088) (lf 117658348077086)) (node (lf 16040452239) (lf 68725987057693) (lf 2072701) (lf 16040452239))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 9076870068535266394278) (lf 3326257)) (node (lf 8117288054694580748428) (lf 44535120453701) (lf 130307497500845) (lf 3252619)) (node (lf 2751782921) (lf 132505178595473) (lf 2023651) (lf 139650862661696)) (node (lf 132504104607919) (lf 53332690034719) (lf 14093884496544365527102) (lf 132504104607919)))) (node (node (node (lf 4630683653) (lf 4094074931) (lf 140202699514015) (lf 141304224686305)) (node (lf 5570224147) (lf 11732417495893935505438) (lf 57731139051561) (lf 3490121)) (node (lf 53330676293661) (lf 6241787981) (lf 140203773452495) (lf 3473791)) (node (lf 3288703013) (lf 12617996332616565440534) (lf 8523800679) (lf 131956831289446))) (node (node (lf 4764917767) (lf 16510140566) (lf 6913040483) (lf 3350935)) (node (lf 810733704834072708) (lf 55530505183301) (lf 132506789388457) (lf 3391835)) (node (lf 99517145063557) (lf 5302181903) (lf 132507192107241) (lf 1884262)) (node (lf 3288719399) (lf 104576584825608357357961242) (lf 8523849851) (lf 3288719399))) (node (node (lf 110512261111943) (lf 68723839311925) (lf 1062977070777794724) (lf 3309863)) (node (lf 102815008792731) (lf 47833655336967) (lf 62129722466349) (lf 3408231)) (node (lf 127005338443943) (lf 62127843434569) (lf 1007733) (lf 139649252048936)) (node (lf 62125695672361) (lf 15101305051) (lf 14020088513050138345532) (lf 62125695672361))) (node (node (lf 96216999387271) (lf 106115557073053) (lf 1908841) (lf 3522869)) (node (lf 34636831121431) (lf 12101532526851584983048) (lf 1957999) (lf 3449251)) (node (lf 7046766601) (lf 8855446076609906966728) (lf 2056403) (lf 131954818023496)) (node (lf 132503030833321) (lf 69825498701903) (lf 1153061709118619870) (lf 132503030833321)))) (node (node (node (lf 13221568645) (lf 99517816152213) (lf 9371954918370892693662) (lf 141303956250817)) (node (lf 14161207443) (lf 4362592289) (lf 132506789404901) (lf 3244363)) (node (lf 106113677910161) (lf 7315628109) (lf 1144046262788145326) (lf 85771570872336)) (node (lf 7315365933) (lf 14967038103) (lf 16712130791) (lf 136355548954736))) (node (node (lf 10134610055) (lf 8120606761) (lf 107598678076773038304280644) (lf 3383707)) (node (lf 1252017190627065862) (lf 1459221259950268420) (lf 136905372803241) (lf 3375457)) (node (lf 125906229502117) (lf 14027448519) (lf 132507192074417) (lf 2080894)) (node (lf 4228243495) (lf 14967070875) (lf 8523833403) (lf 4228243495))) (node (node (lf 110512261177481) (lf 68723570810909) (lf 108203214782563847118798886) (lf 3162411)) (node (lf 981886983818403986) (lf 127007083520135) (lf 13429734148748914294828) (lf 3211631)) (node (lf 11745419399) (lf 62128917192781) (lf 974931) (lf 109964048269376)) (node (lf 62125695639569) (lf 16980386013) (lf 1153060609606910140) (lf 62125695639569))) (node (node (lf 113811198828687) (lf 139100905971885) (lf 57731273498665) (lf 3350935)) (node (lf 122606352326807) (lf 14027399367) (lf 69826572574799) (lf 3187075)) (node (lf 792726454291169416) (lf 1761491) (lf 1728691) (lf 126458199326806)) (node (lf 132504104607913) (lf 52232909938719) (lf 141304359002361) (lf 132504104607913))))) (node (node (node (node (lf 1204357) (lf 1482931) (lf 140202833862875) (lf 141304358969569)) (node (lf 7674638247921714299016) (lf 9298023808194401632412) (lf 66527500754985) (lf 3547567)) (node (lf 999886538786652302) (lf 8560226109437932765320) (lf 13503584177088541343790) (lf 3441021)) (node (lf 483375) (lf 1728661) (lf 8389566565) (lf 131956428636256))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 1585320401457348640) (lf 9482770506746634698944)) (node (lf 99516339626131) (lf 106115489988768) (lf 132506789404873) (lf 3293521)) (node (lf 1351717) (lf 15906611405) (lf 62129856716849) (lf 1376296)) (node (lf 15906250925) (lf 1761481) (lf 2023655) (lf 15906250925))) (node (node (lf 13356032135) (lf 12685107355) (lf 130307766132901) (lf 3326235)) (node (lf 14429642887) (lf 13758931077) (lf 9150666052578913616040) (lf 3514795)) (node (lf 1026919682631049348) (lf 16040714439) (lf 132507057660081) (lf 125354795368476)) (node (lf 16040468655) (lf 68725718605853) (lf 17114816699) (lf 16040468655))) (node (node (lf 86321394720901) (lf 139101174472891) (lf 127008828350631) (lf 3391789)) (node (lf 85837127537679366701088780) (lf 1035945575462789254) (lf 139104396091565) (lf 3457393)) (node (lf 2751782949) (lf 101553901283135817486237712) (lf 811091) (lf 131954281152576)) (node (lf 97318524493969) (lf 1826911) (lf 14093884496544902529118) (lf 97318524493969)))) (node (node (node (lf 1409359877) (lf 1466515) (lf 140202699612319) (lf 141304224751857)) (node (lf 1204243) (lf 69823350956063) (lf 62129454227497) (lf 3408201)) (node (lf 53328528793617) (lf 1794255) (lf 140203907735759) (lf 3383707)) (node (lf 1532079) (lf 1761367) (lf 8523817079) (lf 131956697071716))) (node (node (lf 1543626759) (lf 16510238886) (lf 17248821471) (lf 3252619)) (node (lf 10537312389) (lf 140750441808032) (lf 128108608430249) (lf 3473751)) (node (lf 99517413531813) (lf 7449747535) (lf 13577312605488510992432) (lf 1753174)) (node (lf 15906349229) (lf 2040009) (lf 17249018089) (lf 15906349229))) (node (node (lf 40134926016521) (lf 33539064504349) (lf 1062977070778040484) (lf 3162407)) (node (lf 50029859676187) (lf 47834058006599) (lf 62129722662957) (lf 3424613)) (node (lf 1324114368627269638) (lf 16040714383) (lf 9445818464107209818288) (lf 123155906297886)) (node (lf 1071953480082833550) (lf 68725718491165) (lf 14020088513050675347548) (lf 1071953480082833550))) (node (node (lf 918828892453707908) (lf 106115557138605) (lf 9076843046387410583718) (lf 3375413)) (node (lf 8117414157133615939732) (lf 44535120437257) (lf 1080994217999302828) (lf 3375481)) (node (lf 2751766537) (lf 132505178579145) (lf 2023635) (lf 123158724870216)) (node (lf 132503030849681) (lf 53332690001999) (lf 14093884494345342271550) (lf 132503030849681)))) (node (node (node (lf 4630814725) (lf 4094074917) (lf 9371954918371161194702) (lf 141304224686273)) (node (lf 10134659219) (lf 1581121) (lf 66528037642313) (lf 3539273)) (node (lf 53330676293649) (lf 7315529805) (lf 140203773452463) (lf 3506559)) (node (lf 4094042157) (lf 12618104422856248672278) (lf 8523800663) (lf 136354877866086))) (node (node (lf 10134560903) (lf 135251876954262) (lf 15504023779) (lf 3416479)) (node (lf 1237015) (lf 42336097181701) (lf 136904835899561) (lf 3440987)) (node (lf 125906229469349) (lf 7449862223) (lf 132507192107217) (lf 1966192)) (node (lf 4228259887) (lf 14967087323) (lf 8389615707) (lf 4228259887))) (node (node (lf 92918464454789) (lf 68723839311917) (lf 1892455) (lf 3326247)) (node (lf 120407194837147) (lf 56630687948871) (lf 68726792429645) (lf 3424615)) (node (lf 11342766215) (lf 53331750412305) (lf 958547) (lf 105565196386356)) (node (lf 35737416605713) (lf 16980353243) (lf 14020088509751603462204) (lf 35737416605713))) (node (node (lf 96217938927759) (lf 139101174472877) (lf 62129454243941) (lf 3178809)) (node (lf 86441664369572614550798358) (lf 12101532530700077023240) (lf 69826572574823) (lf 3473785)) (node (lf 89464347790445215167578120) (lf 1728595) (lf 2056371) (lf 136352864600136)) (node (lf 106114751766673) (lf 53332689936415) (lf 1153061709118554334) (lf 106114751766673)))) (node (node (node (lf 11074117765) (lf 103915996881045) (lf 1843297) (lf 141303956119745)) (node (lf 7748434236364146507923) (lf 4362575921) (lf 136904835916005) (lf 3293515)) (node (lf 123708011454623) (lf 14027432133) (lf 1144045712428351662) (lf 86871082516496)) (node (lf 90673421238059478307602444) (lf 14430036119) (lf 2040055) (lf 138554572243056))) (node (node (lf 11208351879) (lf 8120705065) (lf 107598678076773038304280612) (lf 3293453)) (node (lf 10671546515) (lf 125907840344261) (lf 132506789159081) (lf 3408225)) (node (lf 125905692565637) (lf 14966989007) (lf 141303419347177) (lf 86871887822876)) (node (lf 3154436111) (lf 9224371956933029675162) (lf 17114833147) (lf 3154436111))) (node (node (lf 900799099506311300) (lf 68723570745373) (lf 108203214755541699262988326) (lf 3195179)) (node (lf 981886983952621714) (lf 127008023109831) (lf 139104396091621) (lf 3342703)) (node (lf 15503581351) (lf 62128917192777) (lf 974899) (lf 117660629778496)) (node (lf 62126769446929) (lf 16980353229) (lf 1153060609606779068) (lf 62126769446929))) (node (node (lf 927837191354310790) (lf 139100905971869) (lf 66528037642343) (lf 3375425)) (node (lf 122606218076311) (lf 13490512009) (lf 69826572574767) (lf 3219847)) (node (lf 1044931881915957412) (lf 1794259) (lf 1126035161941164210) (lf 138552827412566)) (node (lf 132503030800529) (lf 69825364451359) (lf 141304359002353) (lf 132503030800529))))) (node (node (node (node (lf 1204359) (lf 12550840499) (lf 140202833862871) (lf 141304358969537)) (node (lf 7674638256168252850316) (lf 9298023808193998979228) (lf 57731273269289) (lf 3178821)) (node (lf 1318945) (lf 181425459019852) (lf 140203907735783) (lf 3473789)) (node (lf 163831125229612) (lf 1810581) (lf 8389566517) (lf 136354475212896))) (node (node (lf 1105927) (lf 103366241058964) (lf 1585320401457250336) (lf 3195139)) (node (lf 10537312403) (lf 140750441906352) (lf 132506789404841) (lf 3359063)) (node (lf 55528894308389) (lf 15906480269) (lf 62129722695729) (lf 1474612)) (node (lf 12684992677) (lf 2040023) (lf 2023639) (lf 12684992677))) (node (node (lf 1122313) (lf 16845873339) (lf 128108474179749) (lf 3522845)) (node (lf 963857191810515078) (lf 15369543813) (lf 1941613) (lf 3539297)) (node (lf 1368103) (lf 13893165199) (lf 9445818464107210014928) (lf 126454307012636)) (node (lf 11745419407) (lf 68725987057741) (lf 16846119099) (lf 11745419407))) (node (node (lf 95117487743109) (lf 103916399665309) (lf 131407143297191) (lf 3178801)) (node (lf 85837127663781805736280084) (lf 1035945575865442438) (lf 139104127590605) (lf 3482023)) (node (lf 3288670247) (lf 132505178595529) (lf 111830139851395718072385586) (lf 136352327729216)) (node (lf 132503030849705) (lf 53332690034775) (lf 14093884496544902529086) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 12550824083) (lf 140202699579599) (lf 141304224751841)) (node (lf 1543675923) (lf 69823216705567) (lf 66527500738633) (lf 3424585)) (node (lf 53330676293663) (lf 14631420108) (lf 140203907735727) (lf 3408255)) (node (lf 12483674284) (lf 47834326425623) (lf 8121147495) (lf 136354743648356))) (node (node (lf 2617368583) (lf 16510238870) (lf 15101321377) (lf 3293443)) (node (lf 12147990677) (lf 1153027620096835744) (lf 136905372803301) (lf 3490135)) (node (lf 95119098552453) (lf 6375989319) (lf 13577312605488242360368) (lf 1835104)) (node (lf 15906218125) (lf 136354475983048) (lf 140754200477928) (lf 15906218125))) (node (node (lf 92918464454791) (lf 68723570860085) (lf 1044961022799544484) (lf 3211559)) (node (lf 10404369013426366930962) (lf 56630151028807) (lf 68727060930637) (lf 3457381)) (node (lf 11745435815) (lf 1712209) (lf 9445818464106941382832) (lf 125354929586206)) (node (lf 1450033) (lf 12839366271999406604316) (lf 14020088513050675347516) (lf 1450033))) (node (node (lf 9961593105864873598982) (lf 106115557138589) (lf 9076870068535266164902) (lf 3391797)) (node (lf 8117414157133615890572) (lf 12101532530700077023300) (lf 1135039063399170220) (lf 3408249)) (node (lf 3288670217) (lf 114912724066449) (lf 2023603) (lf 125357748158536)) (node (lf 106114751766697) (lf 69825498701911) (lf 9445881521099734106334) (lf 106114751766697)))) (node (node (node (lf 10000343173) (lf 3557072917) (lf 8265145767599913156766) (lf 141304224555201)) (node (lf 10403111059) (lf 4362592317) (lf 66528037642281) (lf 3162443)) (node (lf 88521357631633) (lf 6241755205) (lf 131407143362735) (lf 3539327)) (node (lf 7315267629) (lf 12618104419007622332438) (lf 7986798679) (lf 138553901154406))) (node (node (lf 11208302727) (lf 4362510377) (lf 15436906723) (lf 3449251)) (node (lf 47830836371475) (lf 55530236715013) (lf 128108474212521) (lf 3178845)) (node (lf 125905424130181) (lf 7449731087) (lf 132507192107185) (lf 2031736)) (node (lf 3288719375) (lf 16846135515) (lf 8389615675) (lf 3288719375))) (node (node (lf 110510650499205) (lf 68723839311901) (lf 61029942616135) (lf 3424553)) (node (lf 120409073901723) (lf 127007486189767) (lf 68726792429613) (lf 3457383)) (node (lf 15503532199) (lf 53331750395977) (lf 1007735) (lf 131953475846196)) (node (lf 62126769446957) (lf 14832853149) (lf 139104127525053) (lf 62126769446957))) (node (node (lf 113810124972175) (lf 139101174472861) (lf 66527500755045) (lf 3178813)) (node (lf 86441664369572614550798350) (lf 12101532530700077006856) (lf 62129856897103) (lf 3506553)) (node (lf 92919941079177) (lf 6107619411) (lf 1859795) (lf 138551887888456)) (node (lf 132504104607917) (lf 69825498701855) (lf 1153061708850118878) (lf 132504104607917)))) (node (node (node (lf 13221601413) (lf 103366241173668) (lf 53332690051105) (lf 141303419248833)) (node (lf 1220629) (lf 11806208975238779502624) (lf 128108608659657) (lf 3342667)) (node (lf 106113677893777) (lf 15906513101) (lf 1974385) (lf 123154966773776)) (node (lf 11879686309) (lf 122609976533143) (lf 17114783975) (lf 138555109113976))) (node (node (lf 13355835527) (lf 171528109326376) (lf 107598678058756990325784612) (lf 3293455)) (node (lf 14429642899) (lf 15369576645) (lf 136904835670185) (lf 3440993)) (node (lf 125906229436549) (lf 16040730831) (lf 132507057856689) (lf 109961632350236)) (node (lf 7449468967) (lf 1810525) (lf 16980599003) (lf 7449468967))) (node (node (lf 900812293645844612) (lf 95507501207548606221221916) (lf 108203214782563847118569510) (lf 3244331)) (node (lf 1286173) (lf 127008023044231) (lf 132507057823949) (lf 3375473)) (node (lf 15503515783) (lf 53331750363153) (lf 1007715) (lf 123158187999296)) (node (lf 91880723694654925561987088) (lf 14832738461) (lf 1139548160517701820) (lf 91880723694654925561987088))) (node (node (lf 82209907429036952849072136) (lf 139100905906333) (lf 62129454243913) (lf 3408193)) (node (lf 720663361889681550) (lf 15638012101) (lf 69826438291535) (lf 3375485)) (node (lf 1044928033423917192) (lf 1728659) (lf 8389599349) (lf 139652339056726)) (node (lf 132504104607889) (lf 69825364418639) (lf 141304359002337) (lf 132504104607889))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ca3d2c2d10721 0x8ba115c22b0ade 0x16cc2f44233840a 0x156c2b085e88f4f) (w 0x1eae38186ca8f53 0x156c1c947ad8dc2 0x1c3435343938732 0xe4c3d7c68b0733)) (q (w 0x1ece38187008f63 0x10942e687b58d7a 0x15bc2bc846a8f6f 0x1eee27a85e68f73) (w 0x3ac077824501b9 0x1ef62de85d881bb 0x1bfc3dfc70d0e15 0x10042e885e90f83))) (q (q (w 0x1b823e1c5b30b2a 0x1f1629585cd0f66 0x1f1e106820b01b5 0x1ce439486010f79) (w 0x17ec3de47c98e76 0x1844307875e8f97 0x1f3621984588c1f 0x1cdc3e7c3ad0e55)) (q (w 0x1c2c38686ec8fa3 0x16f430085dc8fa7 0x181c2fd87688fab 0x1e8c308876a8ed3) (w 0x1bf434c47698ed2 0x1f6613887d48faf 0x1c2c3edc70d0d75 0x159a3efc4270fbb)))) (q (q (q (w 0x14ba2b3c63b0dd2 0x18043b346e988fa 0x1da63b4879f0f42 0x1e7e36b86e70d59) (w 0x1a9a3d0c5a3045d 0x1f861c887db8fb6 0x1a04361c6c50d85 0x8ba3f1c29f084e)) (q (w 0x15842f247e58b4e 0x176a3f4c3910fcf 0x190c05d47eb8b7a 0x190e0f7818e8177) (w 0x17823f6c70d0dbd 0x1ae434e47ef89ba 0x1fc60c383070cc2 0x8c23f9c50f031d))) (q (q (w 0x82411047f582aa 0x223fcc0a90fef 0xcdc3f447fb8152 0x7ec15343378666) (w 0x61c31986628fd3 0x1ff60aa822a8cc7 0x8823ffc20d045d 0x1c0c3374801840a)) (q (w 0x1cd424487308cdf 0x20162d2846e9007 0x1cc2403c14f0455 0x1bcc37848098992) (w 0x203638686d09017 0x8c2407c5b90bd1 0x8c2408c56d0af6 0x19840c348138b46))))) (q (q (q (q (w 0x1fb63f6870a8cc3 0x56625681590301 0x116240ac3450a39 0x7ec15648178da2) (w 0x13940f985509033 0x20762d382309037 0x207e25e81fb0301 0x1fea410c6f30e09)) (q (w 0xf2c2e848238162 0x209e3e085ce904b 0x1052414c1c30549 0x3fc1a1882b8776) (w 0xafc227482d8206 0x171e2e3857c905f 0x1b6a418c10f0e45 0x1f5e28183070fae))) (q (q (w 0x20ce08380890e31 0x1c4441ac6f30d55 0x1bcc34748378722 0xbd441dc6bf1073) (w 0x13441fc427107b 0x16f42f74841822a 0x11c02688329087 0x1a2c35d82f5084e)) (q (w 0x18dc34782f49067 0x109c38c86bf009a 0x211608181070236 0x211e1478291030d) (w 0x7d4424c04d0e31 0x212e345883305ea 0x197c426c6eb0c55 0x24c05c88470002)))) (q (q (q (w 0x1c2c1c883930bd2 0x644425863b0d4e 0x1c8c004818f0016 0x8bc422820d0416) (w 0x21161f785950596 0xac4298844b1011 0x212c17781cf09de 0x147c34586df1066)) (q (w 0x202624c873906ba 0x1a9c1c980b51089 0xb2c24c88090c76 0x16cc1ae83ef008a) (w 0x6a427748098e72 0x1c92419c44b089e 0x574404884582ae 0x16bc18487290c22))) (q (q (w 0xb841a3833b0686 0x11423283ad0e56 0xe9c39684630b36 0x211e13d818e9013) (w 0x1c9441182370e4d 0x211e13488469097 0x8140ae884f8442 0x11442582370e4e)) (q (w 0x147c2f182950c4a 0x1c8a312c725083a 0x55c312482d905a 0x118c2cd85af1012) (w 0xa34083882c8c4b 0xe4c3d38427016a 0x18dc353870b0d7e 0xbbc345868f0c76)))))) (q (q (q (q (q (w 0x16542f1841d0596 0x402404c72d07de 0xecc21280c9020e 0x1a6418383c106ee) (w 0x140c39186db0c52 0x1e9c2f2828d0516 0x165435a86bf0e22 0x1a6a064c5b307de)) (q (w 0x24c1838001109a 0xe4c024804b06ee 0x1a3c35582f30722 0x20241ab80c90c6e) (w 0x1cb41f785950596 0x179414585028093 0x1f1a025c5b30f4e 0x8bc0818105022e))) (q (q (w 0x2d400080b90e46 0xa7426385ce820b 0x5439881750896 0x18ec37f8105056e) (w 0x1b6c315804b0e16 0x1a6434d86290c5a 0x15541bb8093060e 0x195c35583910726)) (q (w 0xbb406487190c6e 0x16540a3835706be 0xac439c85b307de 0xbd441c80c8802b) (w 0x173214ec011056a 0xc5c18c863b0dfe 0x1a6c02583070e16 0x18ac314862d0db6)))) (q (q (q (w 0xddc04981050c4e 0x1ce42d985950aaa 0x32418b84208097 0x1aac31d86370d76) (w 0x1c62049c3ef0d4e 0xe4442083930096 0x12400a829d0126 0x1cb41f785950596)) (q (w 0xa5c2e740158e72 0x18d438587010f4e 0x109c35d86bd0c76 0x272024c5b3022a) (w 0x2a4104806d01d2 0x17c0a08089010a 0x1c64025800b0012 0xdd42aa80b50092))) (q (q (w 0xe4c26384e10a86 0x24c225844f0722 0x165402282cb0562 0x1cc439c873507de) (w 0x12639587250926 0x1afc06483c70841 0x5cc178404b87de 0x12402586370d1e)) (q (w 0x1c9439c872b0596 0x2c3ff80088093 0x1a6c316862b020a 0xddc1bc80b5060e) (w 0x18dc35583910726 0xd5c1af80c90e32 0xb2c39280150092 0xca418683090e56))))) (q (q (q (q (w 0xb841a1833b068e 0x1cb41f78595008a 0x183439481570e72 0x115431287350c36) (w 0x11941d683a70b5e 0x174200ac4630b36 0x1742024c6350e02 0x17e214804b8f6a)) (q (w 0x20ca049c1390445 0x1ec417740c9858e 0x2d4391849907e2 0x55c3ff80bd0e4a) (w 0x324158800906ba 0x118c02282cb1066 0x1a6a074c73508ca 0x157c21e41058dd6))) (q (q (w 0x88412585ce8273 0x10f441182050abe 0x161411b816d0e4e 0x5ce102822282db) (w 0x1c04347816d05e9 0x1b8c31a86370d96 0x1c940ec85310dc2 0x1cc4264848b02ae)) (q (w 0x1ca439a835d01d2 0x17ec30386030e72 0xc242d780150e76 0x1cac1d3872d05c2) (w 0x1142cd82cb075a 0xfbc1c8401588c6 0x139c22540e98b2a 0x9ac13f818e82db)))) (q (q (q (w 0x9fe319863084d7 0x15f214bc2090139 0x1b14357429d8416 0xbb605287f6856b) (w 0x63a178c0bd0e45 0xd74213433b8416 0x139e3da842888cb 0x10922a1c7e10849)) (q (w 0x1f6c212404b8096 0x18a62e2818e8c4b 0x1a4a318c4d10b9d 0x46415646338d8a) (w 0x18de1b184268c6b 0x118c31dc59b0b5d 0x18b431580008caf 0x18b60e182a68c57))) (q (q (w 0x15242a7831f09e1 0x1aae263854a8d1f 0x152a357c3190b99 0xcec11746cb869e) (w 0x87a385c15d0e03 0x18e432c47b1840a 0x1ed60a9818e8cb3 0x1f1e1ae849905e9)) (q (w 0x61a31cc6390ce5 0x124c3c6465f8cbe 0x1a6e34d83068ce7 0x63a3f0c261031d) (w 0x1b92133c27904ce 0x1b9636082798dce 0xef23fbc3e50bf1 0x3562e1840d01aa))))))) (q (q (q (q (q (q (w 0x882346c7ab0d19 0x69c11048098042 0x1a463738690905b 0x17a2274c4e90899) (w 0x2d41c945638ac6 0x1fde2d887f69083 0x17c2425c20b0491 0x814427484d8b7a)) (q (w 0x2146163844e909f 0x214e1c987db084d 0x21561bf820d0af9 0x27605380d10139) (w 0x161c12d810b0095 0x215e26485cc81a3 0x216626882590b9d 0xa0242dc7db0841))) (q (q (w 0x9b43f04281848a 0xa0c0c5828690bb 0x17943f6852c8507 0x181400a872e850f) (w 0x17a2302c6570e76 0x152232bc401051a 0x1f823f6c54f063e 0x1162049c2210126)) (q (w 0x217e1cb87e18aca 0x176c2ba819f043d 0x1ec0804861834a 0xf4c215830f01b6) (w 0x634137838b07b2 0x88c04982210046 0x1ee004811d1046 0x814049c8090f61)))) (q (q (q (w 0x40627a85e481b7 0x32e06580cd0fe1 0x8b21e9c6f30e21 0x10ae10283d98b4a) (w 0x11b230cc6190b5d 0x20262cd849d086a 0x218e0028003018d 0x1b32432c515031d)) (q (w 0x22433c5cf1042 0x101c2f94869817e 0x10b4081486b8b4e 0x63a216c11d0552) (w 0x208a436c26304e6 0x114118486f8082 0xd1428d48718086 0x13fc28087f090e7))) (q (q (w 0x21de2b2845c90eb 0x11aa3d7c7af05e5 0x1bcc3714879886a 0x14ba371c6d50a5a) (w 0x1b8c22d487b8dbe 0x1b8e21984f50992 0x21f621e87ad0a59 0x7ac43fc86d0551)) (q (w 0x1b3637986cc9103 0x1614264816510f9 0x59627a84330dc6 0x1b5a1e9c3d30da9) (w 0x164c0b246e38dce 0x21f626485ce82cb 0x220e27982cb08e1 0x22162f884610459))))) (q (q (q (q (w 0xab2367c6e70d9d 0x57411648878386 0x1ab41ba83969113 0x1443186e700f6) (w 0x88c22e81430dae 0x1ccc411843305a2 0x2d40a3815d02b6 0x9b41028233045a)) (q (w 0x1ab6396843910ba 0x1a3c38684f3102d 0x16ac30f81eb0dda 0x59421982d10e6a) (w 0x169439d87330986 0x1cb42c886ad0b46 0x9b40b182e90746 0x9c439c857f10ba))) (q (q (w 0x124421c823b0e4e 0x208437841658e6e 0x1ab62d584c38ba2 0xab236bc57f0b66) (w 0x70c2fb86e7885e 0x168c305822d0392 0xb4443b8396902f 0x1a9c368872b0e5a)) (q (w 0x1bb438683a90746 0x57439984850b56 0x8cc11680b5028e 0x20862c6857f040a) (w 0x1cd4223861f0a91 0x208c27a82230716 0x7240ad81c308be 0x1ea445c205028e)))) (q (q (q (w 0x100439180c1017a 0x222c11580b50726 0x59416884c70e62 0x1a9c368872b0b9e) (w 0x1bcc38683a90e0a 0x16ac1df86f10dda 0x1ccc39684850dae 0x20842b685a50b4e)) (q (w 0x205c39d858d0b66 0x15fc42e824b040a 0x8ec39382710e72 0xe64376407b8e6e) (w 0xb442d5839302cb 0x1f4e3e985aa9117 0x10c631684311051 0x20a62d581650729))) (q (q (w 0x222c446c3a90e55 0x1772447c0b50afe 0x1ce4448c61707b6 0x3043918401111e) (w 0x1ccc3968009090a 0x36c11080950e76 0x162c2d185a50b4e 0x162e116822b0ad2)) (q (w 0x8ec39382050862 0x223e37685aa8863 0x1e9a449c5a30459 0x162a44ac58d0fa6) (w 0x162e11d8727040a 0x10fa44bc3a30e59 0x182c43548998562 0x169404a823290d7)))))) (q (q (q (q (q (w 0xe4244dc1610012 0x1c3435386d110ee 0x1cac16885ab0dda 0x1c8c2bf84010752) (w 0x10b439d872d0e72 0x15a42d185a71122 0x1ccc11984850b1e 0x226c0af8041007a)) (q (w 0x51c3d882210042 0x81403d84310b16 0x1ca439b823b0e4e 0x176a01ec3ab02c6) (w 0xe4236407b89ba 0x10c62bc821e885b 0x22c5c32700d9 0x7ac42e427f84fe))) (q (q (w 0x221e443822c8d4f 0x117a448c15f0461 0x165432b489b85a2 0x227e0c68284913b) (w 0x8b2450c13f0445 0x16f42f888a38392 0x15a411948a58b46 0x22a6219845a914f)) (q (w 0x88a444c5a51111 0x51c115482d905a 0x22b62d182329157 0xa7c341c6850d05) (w 0x70c11548af8e2e 0xd861b085309163 0x165c168843308b9 0x185c13882a69167)))) (q (q (q (w 0x814437822c916b 0x22de020822c90df 0x208a45cc1cf1169 0x22ee42e822b02b6) (w 0x22f638c81db0e69 0xa9415381210c3e 0x208442e48bf839e 0xac416882f29043)) (q (w 0x23061d4838b0e56 0x169c1df87330e5a 0x20842e8856d0b4a 0x1c142d988010496) (w 0x1b1434986f10de6 0x1ce42bf85ab0dee 0x230e2c681cf116a 0x22cc398486f90de))) (q (q (w 0xe24263872b08a2 0x92c10e85cf0752 0x169c399872d117e 0x230c437856b0b4a) (w 0x1bcc38687050da2 0x16cc2d586f10dda 0x22d439c857f0b1a 0x2174153421d839e)) (q (w 0xe26102860b102e 0x1ccc39688bb1181 0x15b42d285a7077e 0x16cc12588210ba2) (w 0x1a4c37886f30e0a 0x15fc2d586f70d8a 0x22e439c88bf0b1a 0x1ca41c4873b043a))))) (q (q (q (q (w 0x59c0b8816f039e 0x2294423403d807a 0x18a42f84167840a 0x8761d5873682e3) (w 0x8f410e403d807a 0x1bcc36a403d807a 0x1a4e0e286288713 0x1b1613a8265031d)) (q (w 0x2132368c57f1129 0x17c236ac6c5038a 0x22c415646f18aea 0x192e342864a8de7) (w 0x1cda40bc8270f4d 0x209e39388218476 0x195a01ec03d0756 0x143c31446578b66))) (q (q (w 0x1a22437c5f70be6 0xaa2082c307020a 0x17da353c2ad0d4e 0x1e9a2fac5f50ad2) (w 0x167411945f78802 0x22c62ce85ae912b 0x56245ac0c10ff9 0x11e4459415980a6)) (q (w 0x1e962cb87a49167 0x218232bc5950cad 0x163436b486184f6 0x17de2ca85f68daf) (w 0xcda385c5a50e15 0xf2c068433787fe 0x222e2cb888a81a3 0x2212151c2a30da9)))) (q (q (q (w 0x18bc00046d58b46 0x631380008c5f 0x61a313c65b030d 0x19940ce41878cba) (w 0x196e34b8306833b 0xc1a32ec699060d 0x1a7c18346658d3a 0xce63508338860f)) (q (w 0xeca34bc6b10765 0x1ad41d946998d66 0x192638686488767 0x1a5a19cc70d0671) (w 0x1c0c0ce46978e1a 0x1a663818698833b 0x1902323c6850c8d 0x1bec32646418d0a))) (q (q (w 0x189e37d86268c9b 0x232dc6fb0cb5 0x1bf40c340018dfa 0x197637e865c830f) (w 0x1a22328c6eb0ca1 0x1ae431e46858dd6 0x18fe35c863e8c7b 0x18ba344c6b90d49)) (q (w 0x1ae4332462f8d72 0x191633d86448ccb 0x19aa32ac67b0ca9 0x1c2c115466b8cf6) (w 0xcde2ca83368cf7 0x21f234ec4831115 0x1694236469f8b0a 0x1772352c1570d43)))))))) (q (q (q (q (q (q (q (w 0x882358c4ed035a 0x15d42e2882d050a 0x7742648360850b 0xde4169862a86c3) (w 0x88a2e2c3950726 0x1ad610286b38266 0x1ae623b84890f25 0x2044375c1550011)) (q (w 0x1ac635885d88df7 0xab2349c1a10d25 0x7a415642a38546 0xe2a37ec2a90d8a) (w 0xa8c15447038562 0x10f42af85cc8547 0x1c2e2c287ab0f66 0x87c19281a909d9))) (q (q (w 0x15a42b785db0bba 0x20462de85f28e1b 0x88401081a90285 0x17842ee8575043e) (w 0x7d40f4818e90fb 0x203e1f4880e83eb 0x17ba442c5b90d2d 0x8ba445c4f307ca)) (q (w 0x22e62d382050186 0x22ee24b848d0f1d 0x177245fc3e90849 0xf0c45f48c18b82) (w 0x230e19285dc917f 0x1162462c6011021 0x17a2463c43309ea 0x132421d48c9851e)))) (q (q (q (w 0x23362d9869e9197 0x174212fc67704bd 0x233e12886778b6e 0x21a2468c5a10bf1) (w 0x6e42f348d3818a 0x18043f541b5836a 0xa9c136886e91ab 0x6542ea48d78c12)) (q (w 0xce019845c91b3 0x22a60dc81b31151 0xca46dc2711001 0x33c07b40338062) (w 0x23761a8869a819f 0xca46fc2710f61 0xdec1c548e18866 0x135c0ca85ce91c7))) (q (q (w 0x23961a882f4832b 0x652473c0230011 0x23620cac4d70272 0xfdc36848d9832e) (w 0x23ae2d3823291d3 0x21a476c6e30de9 0x140a477c07706d6 0x57423546dd8dba)) (q (w 0x7dc43748f18a16 0x235e30485a311ae 0xbde213883b05ed 0x17a42f585930a05) (w 0x23ce2b885f89077 0x17f62de85fd0be5 0x20ea41ec83d0851 0x1fc436d82890b76))))) (q (q (q (q (w 0x155c2f5483b8cba 0x182443745eb8bda 0x7dc0f581708bdb 0x2bc40041718c12) (w 0xf74187486f84de 0x23de2e085da91eb 0x23e63d880db0285 0x12a237c50b08dd)) (q (w 0x23f61fb88fb8b66 0xfa61f983e90cc9 0x1faa47fc0c30f41 0x126433949018bf6) (w 0x240e0d487b08ce7 0x17e2482c4c90a61 0x7ac0c74907868a 0xc4421d41eb83ee))) (q (q (w 0xc462da85cc83ef 0x1722461c8c31201 0x1f742f243b7876e 0x16cc2f247dd884a) (w 0x242e28785f09213 0x1ef627183dd0f79 0x23e2043c075010d 0x99c110490d82ce)) (q (w 0x240c2ed490f815e 0x17ec2de8167121a 0xacc26a843a9207 0xfd421344d58b0a) (w 0x24360a7822c87eb 0x1ab62ad85610d59 0x155c488c80b0b55 0x244e212804b0d7e)))) (q (q (q (w 0x178c234860508d5 0x94c2e746058b32 0xd0c1cf82e0922b 0x1b0c37b439f8086) (w 0x246605a822a922f 0x1f1627a85b30f89 0xee1a5803b00f9 0x213203ec34305cd)) (q (w 0x120c2d5434b8b46 0x247626e85d89237 0xab2151c5a30545 0x247e154826503d6) (w 0x2242490c7150bd5 0x141c0b848918b4a 0xdc21649238b3e 0x249626f8550885b))) (q (q (w 0xe52493c5610729 0x244a3edc4250fb6 0x244e2c183cb04b6 0x24a62d58917084d) (w 0x1b14153853711a9 0x34229bc84d0a1e 0x8aa495c3f70b66 0x1804151492d82b6)) (q (w 0x24be300884c8547 0x247a498c4950b55 0xd74494491f8c2a 0xd8c2984933892a) (w 0x13dc1678458926b 0xfdc27a85ea859f 0x155c2d54937851a 0x1afc3d9880b0b9a)))))) (q (q (q (q (q (w 0x139c2ea49398d7a 0x88c416814289cf 0x24f61be838a9277 0x1e92462c5a31189) (w 0x20340a3887790ee 0x2d4376822b0732 0x16442bf869d0b56 0x16ba49fc2d10906)) (q (w 0x11aa4a0c59b0946 0x248200ac469002a 0x24863d284f5056a 0x250e08783f1084d) (w 0x180c4a2c4af0b5d 0x127421a844a928f 0x1d40e180809293 0x25362ca87a69297))) (q (q (w 0x20224a7c8e70715 0x22dc44a495182be 0x25124a9c2050b3a 0xd404249558c1a) (w 0xe6c091803b018e 0x1bc4449403b81f6 0x255e0ae85150de3 0x16ba4acc04102c1)) (q (w 0x24e24adc5990c0e 0x24e626485850912 0x257613b83e10fa9 0x257e2cd849d0b5d) (w 0xa9a4b0c4fb0bc9 0x9c443e453f8a7e 0x25960d282a692c7 0xb3419bc3370671)))) (q (q (q (w 0xce63df839909f6 0xe4c4b3c79f08b1 0x25ae30d88b092d3 0x232a080c5930201) (w 0xa92465c4330b0a 0x1664408496d8496 0x17cc451862892df 0x181c2f949718bea)) (q (w 0xe64406885e92e7 0x25d60e1816090bf 0x10f2090c1210df9 0x3aa4bbc43308ea) (w 0x239a4bcc0fb01fa 0xe2c11382210412 0x25ee28785f491cf 0x11a24bec10d0c6d))) (q (q (w 0x141c2f742d785ae 0x6a40a0497f8b3e 0x260e13b85e09303 0x17d24c2c2770bb9) (w 0x25ba4c3c50d0826 0x1374226496f8bf6 0x10ec3d6852a9313 0x13ae27581409317)) (q (w 0x23da4c6c1fb0aa1 0x6bc27748f789ba 0x264621a844e931f 0x153a318c2550c61) (w 0x14442a4499386ce 0x265e0ab822a932b 0x15dc22789810895 0x266630685ae9303))))) (q (q (q (q (w 0x8c2476c8ed0b55 0x15e4118499b82ae 0x267e0858912933b 0x26623f5c9650fd5) (w 0x168c2fc49658946 0x268e09a81729343 0x146a4d2c5750f41 0x81c10f41c5838a)) (q (w 0x78c32149a7826a 0x26a62cf84688c87 0xec618d83b1060d 0x50214ec5a50539) (w 0x112c0d380238046 0x6fc0a541a7889a 0x1a924d5c45908ba 0x2bc11149ad886a))) (q (q (w 0x11fc16749af840a 0x9dc30a85e0859f 0xdfc05482969363 0x120c24a8792852f) (w 0x16cc12d88249367 0xd7c0868426904b 0x26b625089ac936b 0x72e0e5834d0a31)) (q (w 0xe4a1a6c6bb0841 0x26de16888b30f3e 0x26e61e582570095 0x1aca4ddc0b51129) (w 0x3143fa46b38162 0x81445b88ac8feb 0x16c426149bd8b46 0x55404b80c68987)))) (q (q (q (w 0x1ace10286b2937f 0xe5243cc15d10f1 0xc6417747e78fce 0x13cc1f285f48633) (w 0x270e30185ae9383 0x27162d983ef0201 0x271e2d983ef0bc9 0x269a0a9c15308dd)) (q (w 0xd14170446f84c2 0xafc1c549c988d6 0x264e28689929397 0xf422b9c5730715) (w 0x169443c43d18626 0xe4c44187e690f3 0x8ac11680b50af2 0x16aa441c3ef0b4a))) (q (q (w 0xf4c08049cd8b06 0x263e193898e87a7 0x25ca00ac59b0029 0x169c3fa49738b32) (w 0x54e25381528feb 0xd82463c475118d 0x16f414243618916 0x230e2de88c2850b)) (q (w 0x17f2412c5871049 0x155435649cf8b46 0x1a9e30486a68d5b 0x4824abc5a512ad) (w 0x165c42f41218c2e 0x6560c9819490bf 0x25c219cc3ff0671 0x16543f349718b46))))))) (q (q (q (q (q (q (w 0x14de30085368fcf 0x220a01dc42f0075 0xc3420d48838b22 0x8f439244198832) (w 0x251e2cc89468837 0x230a463c593118d 0x16544e348c38bf6 0x6562c28194938f)) (q (w 0xce2490c3ef1241 0x2124395433986a6 0x1a6c34282b89093 0x274625d88b08573) (w 0x139a4e9c5a31021 0x11624eac35d0992 0x275e219845985a2 0xe4417783750e05))) (q (q (w 0x1bdc31986ed0732 0x27662d1857c8e07 0x9ec2f049db8b7a 0xac0a5427b89ca) (w 0x16ac48b84288057 0x165c1688396922f 0x208c17c838a93bb 0x23f61e588fc85f3)) (q (w 0x24ca4efc35f122d 0xfc43bf49e18216 0xfbc3a8477f87ee 0x27523a5c77f0e96) (w 0x5dc11547518b0a 0x4e609c869e8eff 0x1c7638e81110e79 0x1c74085810d0e35)))) (q (q (q (w 0x167c43284708e37 0x6cc0df852e8e3b 0x15842ad8960837f 0x15de2bb838a8ab7) (w 0x1cf621383130849 0x1fc2432c3b5082d 0x15742b1496186a2 0x158e1d3872c8abb)) (q (w 0x278e3d289d58e6e 0x1b6c0ea83650a06 0xcb432e87f10d46 0x6e4213873d0a4a) (w 0xe64361867f053e 0x43c33686710cde 0x16ec40785eb0f52 0x75614683f70bd2))) (q (q (w 0x1c9449b81570e65 0x3a44ea466d846e 0xcc421386bb0732 0x17ac3d4850306aa) (w 0x278c3e8435587ee 0x21d439e86bb0732 0x5f433681e106aa 0x8e440787a9021e)) (q (w 0x19a40e782370e4a 0x17ac0dc81870db6 0xa341fb85e90b76 0x1cd4490873286ab) (w 0x12ec25589d50fa2 0x4943d4819306aa 0x8dc39281d50432 0x17a42a9855d0472))))) (q (q (q (q (w 0x1f8a0c9c28d07ee 0x27420eac7d106ba 0x1cd439c83558c1a 0x8e43d381d50a07) (w 0x43c1fb82370e4a 0x8e439b8193051a 0x3dc016827e8327 0x28c07180a101ea)) (q (w 0xc1c32d86b707a2 0x1094213873d065a 0x1a04361867d0c92 0x38e11c8736805b) (w 0x3d207bc2370e49 0x2662048c08f0122 0xe5207ac7390b3a 0x4c17b41d58172))) (q (q (w 0x158c0ea862b001a 0x192c1cc80910fa2 0x109c32f86c70d76 0x43c292852303ae) (w 0x16a42f485bb0f52 0xfdc14685eb0372 0x3dc016829f0a06 0x203c3d385eb021e)) (q (w 0x38c0c9828d07ee 0x16342ca89d4801b 0x1284235400d801a 0x1cd2009c43502ae) (w 0x12ec25f872b08ca 0x3dc38a86c307ee 0x22ca016c10f001a 0x1cb40f084db0366)))) (q (q (q (w 0x65c1d3866b0db2 0xf042e783070cca 0x1cd407a85870b66 0x1cf44da835106ba) (w 0x1ecc3e783f7084e 0x1b0c38883890e1e 0xb411b829f0e2a 0xa3400687170d06)) (q (w 0x2340674091821e 0x7840048185036e 0x1c64322866b009e 0x1cac1a8835f060e) (w 0x173c2948197075a 0x161c2d980d10782 0x16c38c408d87ee 0x1cd41ae81dd0e56))) (q (q (w 0x109c39e808d01ea 0x55c0c0817d0032 0x8dc32580910e66 0x73c07b802d084a) (w 0xa3438b8683053e 0x1c3c3d987150d86 0x1cdc1fb810f001a 0x19440a5400d8472)) (q (w 0xd74297402d8cbe 0xed41a4830e811b 0xc94300892f1022 0x168c13888d50fb2) (w 0x60402c80088123 0x5f2067c4ad02b2 0x1762068c1810032 0x209c39240e38aea)))))) (q (q (q (q (q (w 0x16342c787988297 0x196c35b83ce82b3 0x4f609e8452830b 0x13ec2f2832b0a55) (w 0x1bd413c86ed0f7e 0x2ee00080ba8327 0x6ce1f683e70d35 0x8ac3d0814f0675)) (q (w 0x6e62d2899a836f 0xb820eac5a50025 0x16cc3dd40398072 0x7862d185f083af) (w 0x17c213fc4d10fe1 0x8ba14fc6070b32 0xbba192c22d12b2 0x16cc2e6433b85a2))) (q (q (w 0x119612588cc87a3 0x12fe11a82cb1081 0x8e22680230895 0x1c92281c59f125d) (w 0x1b40414523807a 0x149644c838a80db 0x6660cc819b0879 0xe4a2aec2d110ed)) (q (w 0x20342ae45d99232 0x13e43f8455d8732 0x19162d985ce8bd7 0x1162324c3c110e9) (w 0x20d41c487a50aca 0x164c1f789c70e22 0x19a61f784208c97 0x1a34177466b86ba)))) (q (q (q (w 0x132c3f8466d8876 0x20dc080466f899a 0xe2422c46718b26 0x40433887110aca) (w 0x19c616884f50b26 0x24fa26dc19709b5 0x13fc2f2467d87de 0x2f404e467f87e6)) (q (w 0x18aa04ec37f041a 0x93c2e7468186f2 0x13f432f46838b6e 0x1a8e02182e08d1b) (w 0x14aa38bc5b30201 0x1ecc26785cd0626 0x1ea637a82790dde 0xa2e14582890cc1))) (q (q (w 0x4043ddc55f08b5 0x70422d47e389ea 0xcc448441bb8376 0xb9a407c3ff0722) (w 0xc14044834700e2 0x20de26b85ce904f 0x24439d487784aa 0x1f8a44cc7270e72)) (q (w 0x22f429848d59156 0x24be0af846c9243 0x1c9a464c5bb1191 0x9042f4493791b6) (w 0x74432f45bb8b76 0x18543af493f83a6 0x185c3c449598c26 0x18042ff875e9337))))) (q (q (q (q (w 0x26d44cd876a936b 0x26d62d185f29337 0x112a4e8c5710895 0x2ea24dc4350936) (w 0x474391408f811e 0x30411540bb8e5e 0x7660ec853093c7 0x1e1212fc62704bd)) (q (w 0x21724f2c60b0c12 0x138422649e7829e 0x114a4f4c4b30262 0x27ae259813109c2) (w 0xaa413286430559 0x27be219843c93db 0x92411680f9137d 0x168c0db818f0416))) (q (q (w 0xce01989aa81f3 0x26424dfc2530ba9 0x137422949918942 0x132422049f18966) (w 0x79c0f9818e8883 0x1a4069818e83e7 0x34e13580ef01da 0x1ec24f9c8a90fe1)) (q (w 0x9dc15449f5826a 0x27e644c872893ef 0xa9c0f181ef01f1 0x21341a4841681f3) (w 0x104c18749fb9022 0x2ac00449fd881a 0x1a62052c721014a 0x8140dc40ab8b6a)))) (q (q (q (w 0x6e42bc86a48d33 0x1ca449b873893ff 0x280e0ab83d89403 0x27b2502c5790459) (w 0x512503c617023a 0x28260bd81810966 0x2f4505c0c10011 0x283e05e8008941b)) (q (w 0x200442388b5100e 0x1ad639187390d6a 0x4a400c4fd0bcd 0x4e2d289ad10e6) (w 0xe42296c4fd0a59 0x27fa3d7c2d10f5e 0x13744e849ff894e 0x5f24e8c91d0966))) (q (q (w 0x109a068c0d1028a 0xc4c1774145869e 0xaae0f582aa9423 0x272625589c908d9) (w 0x92509c87308d5 0x14ba4c7c453131e 0x66c12f4a158dca 0x60212fc1c10337)) (q (w 0x12ac31d4a178072 0x4c609884e89433 0x60250dc50b08d5 0x15320a8c1e702a2) (w 0x184c48e4a1d8a22 0x10c4274818e943f 0x60c0e18847134e 0x47c15241c382fe))))))))) (q (q (q (q (q (q (q (q (w 0x113419184ee8863 0x70e09a81c289d3 0x19b23cfc79f13ad 0x14b2336c35d0992) (w 0x4b40c7452d836a 0x4b61108227040e 0x133c13f49a784ce 0x137c15e845284ff)) (q (w 0x9cc287868e9443 0x1ed450d427390da 0x7cc50b468f831e 0x27fc10587b9068a) (w 0x231a0dcc1570372 0x144c17047b585a2 0x27260ab89c893ff 0xd9250bc56b089d))) (q (q (w 0x4944bb4365822a 0x1e7e3cf87a49437 0x216e1ae885b0f49 0xb443d2855f12cd) (w 0xd1401c49678ce2 0x27262ce89c88073 0x1e1a007c00f05e5 0x1d9c3b4861707de)) (q (w 0x16f407c42f38b96 0x45431b40f993da 0x7761b181dd142a 0x18de2ca84f512cd) (w 0x109a135c26b0bb9 0xaa2372c52b0dca 0x12a431d47878232 0x2352254c72b0e66)))) (q (q (q (w 0x20343df8395016a 0x1a5a31dc5950732 0x14ec0b84697819a 0x14ee02687c682e3) (w 0x16f42f883491021 0x1bf608d86fc8f8f 0x18b6116862d0649 0x146222cc59708b1)) (q (w 0x80c11648d58392 0x1e3c245879a92cf 0xc3c1b385509447 0x112c2df81eb057a) (w 0x289e11d8724944b 0x2892514c20b07b1 0x137403d88f70ae2 0x140e28a8502944b))) (q (q (w 0x2642515c4910e61 0x265a4c8c2c1026e 0x1efc3f14a2d816a 0x284c2364a2f901a) (w 0x28c61028a029427 0x2892281c5030d89 0xd402e4a258962 0x3460a780d080bb)) (q (w 0x1e363c6847d0f15 0x5b247bc8f703d5 0x142c0c7416d857a 0x13942b885c1002a) (w 0x1396272818e802b 0x15c42e088f10bc2 0x142416b450b8bba 0x1426287834a85af))))) (q (q (q (q (w 0xd2a478c47b13dd 0x69c03d49ef8a66 0x183426e85690ad6 0x16c414341a7895e) (w 0xa1e2f085dd098e 0x274a28cc5191099 0x1f1c28c45b193fa 0x1eb63d681d88a33)) (q (w 0xd4c19c84fb10f5 0x13ee28a887886a7 0x7622f5c4f70bd5 0x12c451041d984f2) (w 0x21ee2c6890890f3 0xb5a1e8c57f07a1 0x165c4eb42d7894a 0x24c62bf8930894b))) (q (q (w 0x21620ebc59303ad 0x164c33f48598b0e 0x11062c284408cff 0x26fa48ac5871229) (w 0x161442b49bf8b0e 0x25f61fb897c90af 0x27ba00ac4a30029 0x165c2ae453d8a7a)) (q (w 0x274e30a87e88abb 0x25a24ebc593145d 0x164441449698b2e 0x1f8e2c987e29053) (w 0x18da338c47f0ce1 0x180407c463788fe 0x6e625381b881f3 0x13b2139c60904e5)))) (q (q (q (w 0xb2418082ff02a2 0x50c103818f0646 0x112447380030352 0x15d42ef857b0716) (w 0x2bc11383e10442 0x11e4252420784fa 0xbfe2c689cc84fb 0x2592139c27704e5)) (q (w 0x12e44cc43018b36 0x17ec45283248647 0x1e4a252c2050b3a 0x139225cc499090e) (w 0x13962ee85e10b82 0x1a8a3c9c2d90609 0x7544d681b9068a 0x15ac2bc88868373))) (q (q (w 0x221e08987208d47 0x12962fd895f0949 0x10d424e85130c09 0x4b6423812c8c0b) (w 0x229639284850e65 0x1e62473ca2b0e49 0x8ba3a9c753090a 0x11b24b2c56b0af2)) (q (w 0xe5416580b5133a 0xfbc2d2839901d2 0x1cc423b873281d3 0x211c460818e9333) (w 0x123c23b87709183 0x1dbc241878a933b 0x1ae43c6499d933a 0x1e3611c87268d73)))))) (q (q (q (q (q (w 0x27363b9847d0ee1 0x109a4f7c0f70e4d 0x18442d74a15942a 0xfbc462873a9443) (w 0x4443904a2b87ca 0x1bf4154871904ee 0x27dc3904a2f820e 0x41c51787230216)) (q (w 0x1bc31f865293ef 0xbc0de8333029a 0x22f403f853b02ea 0x1c8c37e87191092) (w 0x27dc39a835d0932 0x1be1f08982805f 0x32c33783771109 0x1cec2ca84fd1192))) (q (q (w 0xf7418783290f8e 0x13343df83bf07aa 0x131c03787210996 0x19bc1e180e680ff) (w 0x13f412588c90196 0x1f242f085950672 0x132c037872100fe 0x285429884c7099a)) (q (w 0x1efc36386470b96 0x109c36082790d76 0x1fe1ae87291456 0x18c126863d0cc1) (w 0x1c8406580e501ce 0x1f52031c3bf07c2 0x2dc2e240cb8a06 0x2324330865f0c5e)))) (q (q (q (w 0x18c065873b0b2a 0xb4c16682b70566 0x74c0ed883f05ee 0xbc03f816f03a2) (w 0x19041cc87bf1072 0x1aec35f86590c8e 0x28ac4fb84270d8e 0xd7424e8731024e)) (q (w 0x1cd41d6872f0932 0xc041d584a90b5e 0x1c9c39287290c22 0x52c4f784550b36) (w 0x1fe0ae818e80c7 0x1f1c072c3d511e9 0x19405680ee81cf 0x10d424f882e829b))) (q (q (w 0x40c19e808882eb 0x16a40a5407780ee 0x272402186a4837b 0x13cc3f341db8956) (w 0x1aec40283990f7e 0xfbc42984270596 0x265c50281da849b 0x542ee42d3875a)) (q (w 0xbde3088a18802b 0x6e413a80d10d89 0x16941d4850b03f6 0x2142194c61707b6) (w 0x12fa199c435026e 0x179427988050f72 0x16941f780e90ac2 0xeca074c7bf0732))))) (q (q (q (q (w 0xcf61fc83770b72 0x249a1d9c50301f1 0x1ca224fc89d0802 0x15e41ec44a98f1a) (w 0x1f9c16584f308e2 0x16941cc87bf0726 0x12541948734897f 0x12fc37685ab08e6)) (q (w 0x55c50387230802 0x1cec39385830b22 0x1cc2194c38d0766 0x125424787350372) (w 0x28ac25f86ed05fe 0x1c9c17483290e5e 0xe341d9873b02ae 0xca610680088373))) (q (q (w 0xccc00982db1146 0x169440189ad03aa 0x8341164013895a 0xbfc00981fb019e) (w 0xea439780e90dda 0x1c9c0dc872b095a 0x1cec2c881570b4a 0x2464009c38d0766)) (q (w 0x33e03181570952 0x55c06782d30e6d 0x18e1c680630b4a 0x9aa067c0a70011) (w 0xb0c18741b987c2 0x16540ab80e884d7 0xcce021822a85a7 0x5121d9c6870575)))) (q (q (q (w 0x12343b741458d76 0x26c2254c6730ee6 0x18341f08277002a 0x34e44480d2802b) (w 0xc2e184830b082d 0x1a321cac3770729 0xd64298852f09a6 0x17121acc69b127e)) (q (w 0x1cda20bc62b0172 0x28b400944cd8f1a 0x133439487370296 0x109c45f88dc8027) (w 0xefc06944cd8e7a 0x2482069c7190e42 0x1bc15484c7023e 0x19aa037c73504ee))) (q (q (w 0x20c4089811501a6 0x93435d8579020e 0xb4c39480b503b6 0x12ac17b899702ae) (w 0x1cbc1ae82e9071a 0xf0c34b40d38756 0x105c1ac83770b72 0x232439080a30142)) (q (w 0x20e413c802f00de 0x19041cc87bf0672 0x1aec35f86c10cb2 0x18444fb84270d8e) (w 0x1c944f784990e52 0x1c9c22a821701a6 0xba439d83ef0b2a 0x4c1d5872f06ba))))))) (q (q (q (q (q (q (w 0x1f3c39a8063013e 0xbe00983010026 0x167c30080e70195 0x1be07b872880c7) (w 0x4c2fd8a1900c6 0x1b72009c02f0e4e 0x170415540a18cc6 0x24b436240d38bba)) (q (w 0x175c1508a1c81cf 0x168c3e342178d8a 0x27ec1ea86b0849b 0x16f42d188c50616) (w 0x146407d88068557 0xbde2d189ed118a 0xce618783d50fa9 0xd66287850d0d8a))) (q (q (w 0x1fa41e1c5090d89 0x168c4fd4417944e 0x140e108814a89a7 0x14262b6857b0459) (w 0x142e1ba85650a49 0x1dc07f882b0205 0x14341a5407580ea 0x1f541ea84d280ef)) (q (w 0x3fe20e838d0786 0xc3c0c7840d12f5 0xf0e4c3827504ca 0xce2269c3d5061d) (w 0xce63de89870786 0x1d5c3ec83dd0b61 0x9c43f443398672 0x218447b81428787)))) (q (q (q (w 0x237c10282a70126 0x8aa1e1c2710786 0x14964b782a301f6 0x26da29dc53f0bb5) (w 0x8b41178147016a 0xc3c1b582168a7f 0x73210bc3d507ba 0x1b2403c855d028e)) (q (w 0x138c29988f1061e 0x11cc07183bd098e 0x36410b857b0aea 0x994362853f041a) (w 0x107448f812303fe 0x49c09181ff054e 0x1cc4395891f0b12 0x10643a583230b5e))) (q (q (w 0x1674392841d071a 0x366180873280f3 0x15d4316407980f2 0xf8400a82770bba) (w 0x1ea00ac59d00f2 0x69c4aa40798ae2 0x23a00ac01500f7 0x8641c981490146)) (q (w 0x1a2c31c83990aba 0x14ec17a824b0d2a 0x2124101857506be 0x1bf4168853f0e32) (w 0xfbc2c481270b3a 0x1cc406c872b08e6 0xeb407a873b0e42 0x23e07885cb0e4a))))) (q (q (q (q (w 0xf8408c827701a5 0x5603d8015011e 0x9aa03dc3e11309 0x23e48e89d10b7e) (w 0x28e39d84a51205 0x1392069c5550a15 0x26540c740d98d8a 0x15c42e0813103e6)) (q (w 0x1caa071c4b309ba 0x2822078c73304fa 0x201c25e886300ba 0x281c09080d1029e) (w 0x204202ec18903f6 0x1ef42d1830f080a 0x1dc39d40f58e76 0x38e071808e80ef))) (q (q (w 0x4863d2856508b1 0x2312098c9c110bd 0x27320a4c9ed085e 0x25405941a79366) (w 0x80e0a786c483ff 0x12e43b984810ee1 0x9963d58a1a842f 0x3fa13dc27b1181)) (q (w 0xf0c3ac40ff8672 0x42c39043018ed6 0xe341d74323884a 0xd5c1e484288673) (w 0xc0407f875486d7 0x9ea07fc51f144e 0x27f43e3850f10ca 0x1ef42d189cf0696)))) (q (q (q (w 0xe3407f82110602 0x9ee083891e81ff 0x10941df89630295 0x3fc1f7872904f6) (w 0x12442d586f70d86 0x16442d485810e4a 0x3fe20d872f0e62 0x52a13dc8f7054d)) (q (w 0x1ca413d85a904e2 0x1ca207fc41b01fe 0x1cc20dec1bd04e2 0x1c6213dc5ab0b02) (w 0x27e2180c7210222 0x18ea1e1c5cb144e 0xf5608083c98ac2 0xf7633885610c6d))) (q (q (w 0xa1a202c15f07b1 0x101439984f5070e 0x81400482a7039e 0x52c50080a90162) (w 0x289c3928735092e 0x3fc2c885a90b96 0x1ca40de83c307de 0x6f62d2846881ff)) (q (w 0x3fe397841b01fd 0x231c31d838f0fcd 0x1efc406839909ea 0xe3e279827c850f) (w 0x17621e1c42d0115 0xe642ae82d1028e 0xcc1c9441987de 0x10b63d282d10aca)))))) (q (q (q (q (q (w 0x1ca203ac1ed00e9 0x106c20e80ff0c2a 0xa1c2028732885f 0x86c05486ed0012) (w 0x1cd446f827b0042 0x1cc439489f91402 0x16442d485cb0296 0x86e217841b144e)) (q (w 0x9ee2e583ef13f1 0xdc4eb81450609 0x1b92022c147008a 0xd40218305069e) (w 0x131c22280450456 0x22dc453404589ea 0x1aea0a2c2050ad2 0xefc21287dd0792))) (q (q (w 0x13d42c880450bbe 0xc241b4806c808b 0x40c12483bb082a 0x1c8c0fa80710182) (w 0xc0408582a500a2 0xafc0a28045020e 0x101439983dd0e56 0x237c39080090276)) (q (w 0x9c405880a9040a 0x280439a82070c02 0x86c0a5872913f2 0x10bc2d4838d0b96) (w 0x3fc513841b04f6 0x125c39a4045883a 0x116392842f008a 0x1a6a028c615082d)))) (q (q (q (w 0x15841bb86510cfe 0x20341cc87a5085a 0x18544c6406d8f7e 0xcfc072808e80e3) (w 0x18540fd80710a92 0x20a2038c4dd0966 0x4415d408f816a 0x272a07fc2f505de)) (q (w 0x834431872b0166 0xdf445181b71266 0x1b142c187350556 0x27ec426886504ea) (w 0x27e4083805105ee 0x2574048824d01f2 0x168c15180630c02 0xe342e585e3118a))) (q (q (w 0x28ac022841d0b22 0x206c06840518e52 0x18540fd84bd01b2 0xf5439a406380e2) (w 0x1b4395806300e3 0x109439e834f077e 0x1ccc3df86c3084e 0xbfc01786ed0dee)) (q (w 0x1ca451585910422 0x1140b180510e76 0x1cac40f873480c7 0xd4376869d050e) (w 0x160411585ab016a 0x27d4004873102aa 0x9c435980a90e66 0x164439389371462))))) (q (q (q (q (w 0x14439d87291456 0x247c038406d808a 0x1bb408387330f7e 0x84417f8063005e) (w 0x28ac028873b00da 0xafc182402f8e52 0x8e40174051896e 0x1b625b81c280c7)) (q (w 0x276c1ba808f0df5 0x1cc421b858110aa 0x1c62d185bd008a 0x168c102890d108d) (w 0x27d45018070811f 0x81402286b3011e 0x5543fd812c80e3 0x246359822b100e))) (q (q (w 0x127c39188b5141d 0xe643598091016a 0xbc2c880918f7e 0x1c9c038873b008a) (w 0x1ebc39540d180c6 0x70c15882bf008e 0x1cc409a84b313e2 0x1bb42d585550b02)) (q (w 0x18c393859101a2 0x1cca068c735008a 0x11406880f99406 0x3460318727040a) (w 0x1cc42c08287111d 0x77438c805b00da 0x16441ee84f50e56 0x40e2c085aa80db)))) (q (q (q (w 0x1cec068806d01f1 0x18c393820500e2 0xba031c02f008a 0x22d43fd402f8f1a) (w 0x1c8c01786b30d6a 0x1142e5806307e2 0x18e3df83d4805f 0x274a036c2cb08bd)) (q (w 0x18c376407184e2 0x346009873280c7 0x3e6399847d0e69 0xeba096c999005d) (w 0x80c51241458b52 0x15e43948615045a 0x51415f844b0ad6 0x10741c6812d09ba))) (q (q (w 0x5160178473008a 0x1140a28a310025 0x1ccc241872a828b 0x5163c68144836f) (w 0x211c0f9814f02f9 0x51409a89f504d2 0xbc2398045025a 0x4b45188144825b)) (q (w 0x3e4017412d808a 0x200c0174145825a 0x4d4009402f825a 0x1a64009412d82ea) (w 0xd1409682e10086 0x51401781d5135a 0x1cbc017c38d008a 0x352096c523008b)))))))) (q (q (q (q (q (q (q (w 0x30411a40d586fa 0x3641c6805c828b 0xbc4ac807107b6 0x176022812d0e52) (w 0x16042c888ed01e1 0x3c627a80d98752 0x1ca430b81490e76 0x17435c87310e6a)) (q (w 0x3d202ec12d008a 0x1e3203bc61300ee 0x16442d586ed0122 0x4b403b87310b02) (w 0x36202ec04500ba 0x1cec2ff834b09e6 0x1cd203bc0450e62 0x17403b873101e2))) (q (q (w 0xea44ce405d808a 0xc3a02ec04500ba 0x287a03bc36706da 0x1ca2048c3db01c6) (w 0x266c022873b0292 0x3660968239005e 0x16aa071c9590121 0x1004031c59100c6)) (q (w 0x1ca439a8a070e46 0x11407180d90b06 0x366017812d00ba 0x362048c6130121) (w 0x24439740d98472 0x22d439140e381f2 0x2439d83dd0802 0x1acc4fa80a9011e)))) (q (q (q (w 0x1c9c1d4872b1346 0x36402280910e6a 0x174096802f01c6 0x116009802f8e66) (w 0xba02ec15f0289 0xbe09680451462 0x11630686150ecd 0xf72047c3dd0ec9)) (q (w 0x1dd43ca879b05e6 0x24602285cb0ed2 0xfbc3b1808f0eb5 0x1da4048860f0c22) (w 0x25da022c0450b96 0x2132047c47b0f5a 0x2463de859906b2 0x5206cc3ef07b9))) (q (q (w 0x16742d784c10122 0xbc022806f0e5e 0x199a00ac7270296 0x27bc00a40458c4e) (w 0xbc39b40158a46 0x38e2ce853e8123 0x1cc405183ef040a 0x1ccc00a80910e5e)) (q (w 0x213a00ac5230e56 0x254c116815d1046 0x54009859b040a 0x2282009c5230672) (w 0x14f427640158162 0x240446184450352 0x24645881670f62 0x2062025c25b0095))))) (q (q (q (q (w 0x45421340a38c3e 0x3d61e5875081e3 0xe8c396802f0439 0x10d403f8470825b) (w 0x516148880080ff 0x5262e985530ba9 0xcea06ac3d701a9 0xe74172414b88fe)) (q (w 0x144c16e89a882cf 0x7562d587d08387 0x1b520eec49d089d 0x6840c786290486) (w 0x6864ab82ad0552 0x7aa006c2530019 0x157435d41f38416 0xe4a101c94307e2))) (q (q (w 0x81e1cc885f1116 0x1e9210dc095018d 0x28a121c37707f2 0x17ec28c40a3823a) (w 0xd7442942498b32 0xc5c508424d85a2 0x132429480fe84d3 0xa1e19787f084f7)) (q (w 0x217a151c2e30741 0x21ea155c4f51232 0x1140ef42bb8fa6 0x77e1e08310808b) (w 0x146a172c2eb0875 0xbae23684690392 0xbbe102885d0441 0x17d415686930551)))) (q (q (q (w 0xbde10289d885e7 0x94412e852d0fe1 0x1312188c3cd078a 0xcbe238846902ae) (w 0xce61ae83e70841 0xcee2ab8561072d 0x173a1a5c36f0609 0xd66331827f04ba)) (q (w 0x94412e852d0cc5 0x64c188869e86d3 0x1ecc26485b307a2 0x9e437687bf0dde) (w 0xf1c21443118dea 0xd04040436f86ae 0x186c4a243418116 0x137c22543758b3a))) (q (q (w 0x7a443643af895e 0xf7c1eb830e83d3 0x26ac32a83b08777 0xf2621a86a08763) (w 0xf562bf83cb13bd 0xa06075828101dd 0xf6e1e5810b0849 0x7721eac11107a9)) (q (w 0x7ec0be41dd886a 0x10561f788fa87bf 0x1f32059c0030165 0x1c1440686cd05ca) (w 0xa9a172c4330dfe 0x46444041f383e6 0x74c29844178c6a 0x7a415441d38932)))))) (q (q (q (q (q (w 0xdb449241e9855a 0x10be45787a6885b 0xe8221dc5450305 0x17b2222c0c30b4e) (w 0x18244bf44598b46 0x11c6270849a88bf 0x8a62bd82290741 0x1efc2e6825f10f5)) (q (w 0x1bbc37682410f66 0x16cc2d586d10dae 0x182428e425f8b1a 0x8aa23dc54b0aa2) (w 0x18ac266447d818a 0x83405f82308923 0x21b415244978b4e 0x14c16c80508933))) (q (q (w 0x1e94340869a80a3 0x1fc216cc3ef09fe 0xfdc4f043eb87d6 0x2b4067449f8b1a) (w 0x1fc412a8292819f 0x17a448481c10b76 0x95633286790b66 0x1f8a059c0070165)) (q (w 0x15fc32242939156 0x12e616388e2894b 0x26821fac35107e9 0x161c02544c58fe6) (w 0x8b2025c5b30796 0x13362d185f90aea 0x26e2271c5910b55 0x238416c44e58226)))) (q (q (q (w 0x1e941c982b706ee 0x20d41c484d5087e 0x164c38787110f56 0xb44219858507de) (w 0x3a21fc4790c96 0xc41bb82d9056e 0x1e9413e839309aa 0xb4421f84791166)) (q (w 0x20d438787ab07de 0x10cc38883891072 0x75423b87d0801f 0x1c4440585950b0a) (w 0x123c2d5400f801e 0x77e2c281de83ab 0xe4c1c885650065 0x241a019c80d0732))) (q (q (w 0x24ba15bc2e10686 0x171a16cc5a505b6 0x57411a42db8706 0x91c3fc43438b4a) (w 0x10d42d2837f0afa 0x2a41124383840a 0x63c09d844d035a 0xe0c102843502ba)) (q (w 0x81404a82308713 0x892118c5a50712 0x6b609d844d035a 0x5b60b685bf061d) (w 0x15f40b683b705f1 0xd0c05f809b05c2 0x8c40d6818f09f6 0xe24350846b068a))))) (q (q (q (q (w 0x10d42d280070706 0x10c11a409b840a 0x6b6428800882db 0x4fe0d6813f0011) (w 0x4fc0af816d0d41 0x169404d8205086a 0x169416f892e8137 0x5b612b8720827f)) (q (w 0x26e04d84630855 0x91c0c788a300fd 0x26c10287f9105a 0x10d42d288550152) (w 0x1724186851a80ff 0x1762d2805c8137 0x6b639b841b0e51 0x81400a84050011))) (q (q (w 0x314448407f80fe 0x8c6135844a844b 0x9ac11884eb03b9 0x11c2118c49d086a) (w 0x9040cd4247857e 0x109c1e089608337 0xc62120c73d084a 0x1ecc13483d1062a)) (q (w 0x16ac37b86330dde 0x242217cc57f0b1a 0x59a18cc94d0382 0x161c34141678086) (w 0xe0e06187e48687 0x2421c4c4b10859 0x122408140918bf6 0xede2cb879e8207)))) (q (q (q (w 0xcba191c3f10645 0x11e4172432f8b4a 0x3a62ca80e885cb 0x9ea188c4890621) (w 0x2644004427b8a4e 0x264c187441b841a 0x54c4d3442b8e76 0xf3c1e841538b4a)) (q (w 0x16cc2bf827f06b2 0xd6632d86b7060e 0x227a1e7c3cb0f85 0x2fc151442d8312) (w 0x215a003c5a7000e 0xcb405042a38b66 0x108443a81c10a42 0x21ea050c6d110f6))) (q (q (w 0x113a195c32d0656 0x27a40c7432d8aee 0x11364b28807087f 0x10fe2bc820b087d) (w 0x113e117820b0899 0xd8c08683f11251 0xb8417544638b22 0x11bc321817c85d7)) (q (w 0xadc38e446f826a 0x11c609b8182856f 0x272a1a5c2bd0695 0x81440e44d587ae) (w 0x9d613a87ea89d7 0x13b60d7832709e1 0x1eac26b81990949 0x38412f41998f66))))))) (q (q (q (q (q (q (w 0xf0419e84250dae 0xfbc37b86c31016 0x97e1f7831881c3 0x10a218cc11b0559) (w 0x203a19ec363021a 0xb34472450b8b2a 0x44c12b80f48a33 0x1262b0804881eb)) (q (w 0x26b20edc1db132d 0x150a12bc997073a 0x19b228ec3e706ee 0x66c2e845218b0a) (w 0x66e2d9857f07a2 0xa760c786290539 0x119e1d084670bf1 0x1b42293c351084d))) (q (q (w 0x2772294c28d0802 0x5962c7891b02ca 0xf1c21083150b99 0x11c602c8470862b) (w 0x162a0e9c4d103a5 0x65c02241af835e 0x21f2022c52b0a5e 0x1a9c39341978fde)) (q (w 0x14ce42e87268a5b 0x1aba29dc2710e4d 0xbc39c453d862e 0x15a61d687768aa7) (w 0xeb4164456d8a7e 0xa1439342c98716 0x15f62d98816850b 0x1c9a237c9e708dd)))) (q (q (q (w 0xbc3ce45898d66 0x7ce0f9862c8b17 0x16c62c8858f0ef5 0x16e601b80350455) (w 0x148a2dfc8d70e4d 0x222442e40a38146 0x171630482ac8b83 0x65a2e3c86f0e4d)) (q (w 0x1c630a807104e2 0x1ce0ad80730399 0x1fc20cbc46f13e9 0x2662138c28f0522) (w 0x1c8a237c8e71462 0x1c822e9c72d1172 0x174a2eac72710de 0x2822e9c3f707de))) (q (q (w 0x1efc36183d1062a 0x1bb437b80e10f66 0x16ac12e82510dde 0x16cc2bf858d0dae) (w 0xe9439640a18796 0x65c45280e18142 0x175414a84b100fe 0x3820cbc7270ba6)) (q (w 0x17542e9819708de 0x1b5a070c727052a 0x38439a419792da 0x223439787390e56) (w 0x1fa4491897481c3 0x15c4344251854e 0x13b427880850616 0xdc42a7854d0962))))) (q (q (q (q (w 0x143c0e380578246 0x9bc136885d0542 0x26f444980fb04a2 0x279435388d7115a) (w 0x15a042c2050f12 0x1a9c46b88ad01f6 0x7ac136826f0c12 0x7240e3815b04c2)) (q (w 0x13640c3405790ba 0xcc428286db0cba 0x157c2da845b08ba 0x20340a485d1119e) (w 0xf2c37786ed0f66 0x1e640ac857f0b56 0x15c3a987a30e92 0x21740d88889029e))) (q (q (w 0x92c0428205028e 0x224c39d405784de 0x224a02bc057040a 0x1cec30489bd04a2) (w 0x223439a80e100ae 0x15e39382050e56 0x15c46d838700e1 0x192202bc7350e4e)) (q (w 0x181c28d4085878e 0x13a40ee40e18c36 0x5660a0849d086a 0x56e0af833312a1) (w 0xc3a0c3c2db061d 0x26c2e186050462 0x62421a859b10aa 0x26e03f81590316)))) (q (q (q (w 0xdca011c4ef0045 0x13ec14e4159867e 0x10d412b81da838f 0x32404d80088463) (w 0x384439830912a2 0x181c308849d086a 0x56c170409b92be 0x26c0ae85171012)) (q (w 0xbaa04dc3a7075a 0x6a40a083090006 0x166c4a481dd1066 0x2152064c49d086a) (w 0x24186818b0b92 0xb1c0af82e10046 0x32423584690586 0x10d42cd83ad0136))) (q (q (w 0x18441ba807f093a 0x1bc1d3895f0c0e 0x106a011c07f0e4e 0x8c1188a0305b2) (w 0x76a011c435093a 0x8ac2bc86a5073a 0x12ac0ab859b045a 0xe4a064c3ad0137)) (q (w 0xc840ac40e18c4a 0x566064852282af 0x36c176805d0011 0x176102888904ce) (w 0xbbc2fa80fb0435 0x255c44981a108c2 0x22b4303895b137a 0x170406d40fb840a)))))) (q (q (q (q (q (w 0x25c33d40db840a 0x3b40a680690012 0x1ba034c11f01de 0x4c39c406f8192) (w 0x1fc204bc0230192 0x14c40e8816f0a32 0x77c1a183c703a6 0x1ecc385883904f2)) (q (w 0xd7435e86bf0d82 0x2332076c4c9024e 0x3bc367824b0e0e 0x7e158801f0882) (w 0x53407781a30401 0x3be056886d054a 0xe2c15b801f0e75 0x222428485750af2))) (q (q (w 0x3bc0c4818d02ba 0x16ba00fc003015a 0x3be2cd86070342 0xefc1e5801f0e41) (w 0x166c077873b0cd2 0x1c8c08c8720803f 0x109c21483f10796 0xc741e1415b820e)) (q (w 0xe2c00481f500d6 0x15ec106820b0592 0x1a20aec59b0af2 0x574444840510da) (w 0x15e402186a080d3 0x240af84050456 0x7a42d68069014e 0x1efc12a88cc80d3)))) (q (q (q (w 0xd4c37086df0f66 0x1c6445e810d126a 0xf1c1e0872100d2 0x7c21383bf0796) (w 0x1cec1f785950cd2 0x1324076815b01de 0x1cac1ae84a9012e 0x1cd41d3806f024e)) (q (w 0x1cc42b180230192 0x32439283ad0046 0x2a44a98008803f 0x81406d80699276) (w 0x1b040ec872880df 0x13241f7842700de 0x1cc439c873b06ba 0xeb400984a90e56))) (q (q (w 0x1ec40cf82a48027 0x814444885d11f2 0x814034406f820e 0x174443872880d3) (w 0x140018233018e 0x166c009806f00d2 0x1639385630e4a 0x1cac009c0f50e41)) (q (w 0xeb448787310e52 0x1ce407d82051112 0x7c39380051206 0x1cd40648023074e) (w 0x1eac3d98138800b 0x1cba00fc4c90b0a 0x1cba002c159000a 0x14251859b0c32))))) (q (q (q (q (w 0x1764a080048047 0x1a61028889121d 0x1402e861b0e51 0x25e518872680df) (w 0x174064c60d0e71 0x3dc03740db800a 0x26ec3ed409b8136 0x1c841e584e50aaa)) (q (w 0x26c3938069110e 0xfbc2ca80db0b66 0xeb403780230ac6 0x1402e86030e76) (w 0x8e1f38394800b 0x1c9a02ec2970e4d 0x103c42140698442 0x2bc393406f8a26))) (q (q (w 0x2be07280ca8137 0xeca065c20f030d 0x1f0446640db8cb6 0x85434f40e58e2e) (w 0x3be0d2813c81db 0x3d626484cf01fd 0x3de09d826d043d 0x1c9a07dc4751195)) (q (w 0x115c3eb40938126 0x1aaa011c3930046 0xf0428e40ff89e6 0x4ee44a87268273) (w 0x14ba09ec2090e4d 0x1c9a0acc4fd036a 0x8cc393415d8446 0x5be113872682bf)))) (q (q (q (w 0x1c9a054c0a90e4d 0x4cc39340b18162 0x61e10287268267 0x50209ac1350e4d) (w 0x84414141418422 0x6363d887268317 0x1c9a0cfc2670e4d 0x22b4393417382e6)) (q (w 0x68e41687268343 0x1c9a0d2c8470e4d 0x23ac39341a98e1a 0x74645c8726836b) (w 0x1c9a0e9c90f0e4d 0x8444c041d992a6 0x7764d1872683b7 0x1c9a100c9af0e4d))) (q (q (w 0x29439342059046 0x8264fa8726814b 0x342107c2110f19 0x24439340d18422) (w 0x7fe10881fe8123 0x1c9a10ac2110501 0x1fe4393421f85ee 0x88e4de87268443)) (q (w 0x1c9a03fc07f0e4d 0x844059415382a6 0x5600a87268167 0x1c9a108c4eb0e4d) (w 0x3dc393407180e2 0x100c1fe827081ef 0x8c6379887e844f 0x1eea119c58d0575)))))))))) (q (q (q (q (w 0x158427242518aae 0x16040ea42558aaa 0x170c20585ee84af 0x16340a2425d8b42) (w 0x9863008274828b 0xaf426f84b10895 0x7ce3f481f284cf 0x7ec23881ff089d)) (q (w 0x12c411c85030e52 0xd9c02841ff8b52 0xdfc18781db0012 0x245a028c4b1057e) (w 0x16c439c88a50afe 0xdf404d84d483b7 0x76c281830f0602 0x140a0edc3ad074a))) (q (q (w 0xf2c39c426d875a 0x1dc49e809b0e42 0xafc0ed83bf04da 0xd9c1b68371069e) (w 0x76e017872c80ef 0x6f203bc3a500ee 0x1dc21a849b0a6a 0x1de17d84b1057e)) (q (w 0x6f603b82fb1359 0x1d2c3a087870eb9 0x1cca136c5e307de 0x1aec3df85e5010a) (w 0xabc394426f8b66 0x9b41378427020e 0x15042a285b1069e 0x16cc48a83d10686)))) (q (q (w 0x129412c824b104a 0x4d41d281bd098e 0x56c156426d80ee 0x1b0c11c872d0e52) (w 0x15142a0826d0e12 0x1dc09a83a5069e 0xf1c05a802284db 0x271c12f867f045e)) (w 0x1cb4399866907de 0x1efc40586c305fe 0x1bfc38287090732 0x11c5b30b62))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(2,2040039),(3,69521425950599287018160275),(6,4686035998006323879967),(7,115759333264102050753159255),(9,47152719159951254941671489),(10,125906027847732),(15,126035128889807458127020068),(17,4248626836388779667127157087607561323490705461),(21,1324083581899038729),(22,2140029502325107515398),(23,16979533911),(25,8377363110718388754013192211447848),(28,1076477972109123721),(29,4523492377869821477881241731743884),(30,1843241),(34,61146779990769586458193985707245371408),(36,15385147571205036466236),(37,38388006895683748143300637),(40,596756317982457017844045479989),(43,869261256052768820),(46,84672462872628),(47,309521886338924839761984585760),(49,314473344264683521396938883159),(52,103366039601204),(54,108206203191135883687157798),(55,77380661434359820211380431),(56,1139543211641413684),(57,1071953480082661511),(58,42207877481547380605548880427079573640),(59,72846230181930001064992865),(60,9445872508951536099516),(61,1153060609606557853),(62,1035950524204638342),(63,15504023604),(66,314474553005990655443782287404),(67,62870636662092569238446220),(70,111225344864159682557190192),(71,2353039321117269878901727427895332),(72,140204713123892),(73,103366039478324),(75,15503532084),(77,10537312308),(78,10671595667),(80,21104030033898921098614673870168686621),(81,132506252222623),(82,81922609283100),(84,10000425012),(85,126035128804232467466305562),(87,1148557008704225473),(88,10000310324),(89,85771907293237),(93,106113677393950),(100,141303956250748),(101,9076816011044274528403),(103,10537312390),(104,139095066730549),(105,107602515179684354985713700),(106,140202430685341),(108,4685981958111478079561),(109,3689754181594427990020),(110,544759509646406076895413289100),(112,29319919527919614054105110),(113,75262199775827199991144521),(114,38388006967746293205286972),(115,1139516821281620103),(116,124830151204883445431672919),(118,114852565098909482709590053),(119,8560320682279919001733),(120,12986944728737795022865),(122,6653432572926306143540192479879238),(123,1031430429486719028),(124,131956831363177),(125,13134644792563942072388),(127,8892375593002575192173),(128,14093884496544566927454),(129,1693419988264558693),(130,178676679950412),(144,886468435344661454830715985993),(150,2072801),(152,8377269068681112386913898867507222),(153,92919806599220),(154,125905424130100),(156,37783285731457754636795936),(157,16711335988),(158,12013690932),(159,1044962122311327879),(160,774711505958502453),(162,115457101795697490986917919),(164,1711436585126035516),(165,99136086636478846428848196),(166,8117414157133615865989),(168,8892375574860163776647),(169,72846303919349107078103092),(171,8855513638850856026253),(172,7748791630851748451635522590867503),(173,106392593294448085254725712),(174,97867541938228),(175,16510009396),(178,36574286151886229029330966),(179,126457260597399),(182,85770296107069),(183,103365100077108),(184,9408947495606993559729),(185,11007066164),(186,127008962584740),(194,3542193746400837730332),(195,1466420),(197,1135012671898484789),(198,12617809972),(201,933445177517486532621052477519),(202,114861087508177387602190381),(203,477898053803749959262079352924),(204,8458079279276121550873565743300653),(205,63140905975324750946952262498361131036),(206,126034501461787381667758092),(207,103915527053364),(208,17113989172),(209,97868145918004),(210,139100905914420),(211,1080990367828877417),(212,77380587620358628872519732),(214,16644571304),(215,130302598029444),(217,1783478785128718412),(218,14429634612),(219,126457259958377),(220,1153060609606402205),(221,108203214755541699262930991),(222,72846304058982688711712865),(223,13577312602188096593959),(225,9408884439714182652111),(226,1144046262788145329),(227,77077581330140234291757228),(229,131957436235919),(232,14429708340),(233,97868213100596),(234,13872496543863466139721),(235,14093884498193834369086),(236,16711213108),(237,16980295801),(238,125905423990836),(239,14020088505353087230043),(240,140754603163886),(244,1153027618217631889),(245,132504104681649),(249,9445840983754211336380),(250,106115355779217),(251,881448370804924729788667142221),(255,609139345558552971714128453685),(256,11007139892),(257,2109625643747527731878833028382751),(258,10000318516),(259,68626588210679803741823939762308300822),(260,125906699231284),(263,8120705077),(264,118208641286196),(266,5111711971772292256281481385705525),(267,1080990367828746281),(269,963857191810539654),(270,1843320),(271,1148555359101272116),(272,12617670708),(273,17113866292),(274,127008022872199),(275,4685900878472496381983),(276,9076798001593164652711),(277,1360022),(280,1153027618217631894),(281,38388007003782237653893214),(288,7139717694815128776633433838682144),(289,12618144960200965808201),(291,1085494519158874285),(292,9408979025202901729454),(294,279805582297442755326731616278),(296,13208422760010325221414),(298,4612122919273859915805),(299,1693419988264460361),(302,1153061708313092311),(303,115457101809206639528173615),(304,140204712665261),(306,126036604642849102045700197),(307,1085493419445952713),(308,12101532537847171063878),(309,125908712800453),(310,40047800871136367900230974864811303009),(313,631422266376491898638158921885),(316,3481969),(317,6653432572926306143524798847303729),(318,13208364209366677250121),(319,37783101318059662709833774),(322,9408969986661927780404),(323,28715308972093318854197292),(325,1819524072808636460),(329,945894394409481280728995782750),(334,9408879933364702134444),(335,1148555360645005505),(337,14020097521898996146268),(341,1022588647557220072839063461958),(346,3514711),(348,3320765255824928448516),(359,108203214796074095909396553),(361,124830151204885094699114583),(363,9076883578784056991945),(364,1044962122311213191),(370,7727890247903465320234632484626505),(376,10134642718),(377,9445881521647878938784),(380,38388007003775638369280070),(383,1693423287000694837),(384,85771571437601),(387,224306412503116),(389,1008928926440464542),(392,933445177628180510611306487837),(394,940940819941250617650820399181),(396,1153027619291390097),(401,12987210442765882810399),(402,1108011964117139624),(404,12013584516),(405,14093884498194371059791),(406,8560320695475333529748),(407,614090803816416130059610947782),(409,13356023943),(411,68629144009654251201440942259461283910),(412,106389641527147773230243913),(413,1540298698364862486),(414,12987016787981905420305),(416,7637744768020833730696),(417,1711436585125765173),(421,70126147069782688925884552),(422,1855536379099578448),(426,139104932995241),(428,517250301749860366105474200595580567633966),(432,111225787599526599590420497),(434,6815166954715201037145109479039009),(436,4561022405703231608063906751659594192173637661),(437,12986944719391476154397),(439,12987070831176427577376),(442,136905372770497),(449,14429864095),(452,9445818459157327061168),(455,13208945173718608044105),(457,1540282755446259734),(460,3383639),(463,122608969900183),(471,9187564042126802657476),(472,3991994021927009293503177106326372914431328262),(475,272378244514577835265767391305),(477,14832746653),(484,1044962122512515238),(487,2576175539736011317931827882352669),(488,14020097521899533074524),(489,13245334269153927553118),(490,309521584181288440345229762577),(492,15503605926),(493,12987070831177568083997),(494,4685981958111276752969),(495,8892375584755768672420),(500,1824027674583752780),(501,240189082487614001732624154655),(506,12986944720490987782175),(522,314474553190431071833931874336),(523,1153054008711307421),(524,124826276816636177120157769),(533,633898146455017629239802724478),(534,1135012671898640540),(535,2576175540340363448195508410384416),(536,869298093987963025),(541,72846525433422369961312392),(543,1085493416291582121),(546,999917328870719647),(550,1085493416761303190),(551,1108018014853603478),(556,1148550411030372524),(559,9408965510005369061569),(561,299616552525263439123412410385),(562,14020376746176210149477),(563,5172633493308279950223075567788182),(573,4888645092304779248445423617441966),(574,14429765767),(584,58488607920744742241404834963081183236),(587,14429765779),(588,869291496784003229),(591,314473344264683517546634403869),(594,14020097521899533074492),(604,1031445275376517253),(607,124830114018639879542071318),(609,13909975503810734030908),(610,9408965510004764786860),(614,140203706269862),(617,139103053660364),(621,13429734148748914294833),(625,1693419988130267223),(626,37783433390982036237852701),(627,309520072655047512638869700640),(641,16644374581),(645,115465033918169381509677135),(656,2535581006341135292624876180389956),(658,9408979025199747088543),(659,12986944728737727979552),(660,38388007003775639040303135),(662,1148550409083945012),(665,106115557081140),(667,1148557009711145153),(669,139101174472756),(670,14020088513050675093573),(671,74355505411116228110114889),(673,292183169190877664491053039648),(681,8322490455),(685,14093884491595489370191),(686,124825428261900238379884582),(689,2039894),(691,124826092412252981700476978),(692,138555176222792),(694,5111783788615290571904527354282071),(697,138003474841748),(699,124809335308436),(702,314474553264303625318252920892),(708,11342487604),(709,1080932088410931287),(732,1122439),(733,14093884494344268259387),(735,1148550411030372404),(738,1148550409084076192),(739,12953296948),(757,34156250045217882449068076),(763,14093884498192089202719),(766,1148557009711145182),(788,140204578291884),(792,114852565098911132782436397),(793,3514697),(796,3547445),(805,314474552969101674194794111049),(806,3186983),(808,3252519),(811,14093884498192089227295),(814,216060075294796),(816,222105241501740),(817,224854020571180),(818,222657145061452),(827,14020088509750529458235),(829,15503556758),(830,38388007003775089955758153),(831,14093884496543895789647),(834,3252549),(836,3318097),(839,609139345669368582630597296297),(840,3481929),(845,217709342736460),(846,36574286151890077655572502),(849,1153046312130044064),(854,4612231011163079073852),(865,3514721),(866,139101174472878),(869,8892402629997260832849),(872,4686036011203080994878),(875,4686036011203080978492),(881,3481959),(883,1153045214631829680),(884,111225640025578959729721392),(885,92919940923524),(888,1153061708850118822),(896,135251608567958),(897,62644331797942882655582522572473442374),(901,126035128867289459990429732),(907,14093884498193834369118),(909,711654512695975969),(936,309519165702428384634585186336),(959,92919806738569),(969,70125372315538792245166215),(976,17114218646),(978,12618036868861838114889),(979,14093884498194169839678),(980,933444573054567718107344601165),(981,3416421),(985,3416445),(986,108203546837467422882717769),(987,309521886338974382107604516896),(988,1071984270166614182),(991,3383679),(994,2576175539736601708340871393149008),(997,1148557009912430812),(998,108203214782563847118823494),(999,2039880),(1000,983112),(1003,33854018585810625662386222),(1006,314473646569911886701293961248),(1007,1724931989905735712),(1008,108203214782563847118676038),(1014,9445818464106941358256),(1016,3320765255823988736044),(1018,118209446748295),(1019,1148553160882610271),(1022,11342626951),(1023,16510009491),(1025,131956697145449),(1027,11745435798),(1029,3449209),(1030,3383655),(1033,140199679279254),(1034,1144045712428294318),(1039,8892235973167320187016),(1040,16643432489),(1042,14020097521897922011165),(1043,315820256148460409418912161102249963167880),(1047,1044961022799585444),(1048,86867928686625),(1050,3449175),(1051,114852565098911131977089069),(1052,3449161),(1053,63473212942076378570752009616767696940),(1054,257520848017045989606123896840),(1055,257520848090832965900962103304),(1056,1540314091997552710),(1058,15503515688),(1060,109960826789897),(1061,137451571470490),(1062,1153061709319946478),(1064,1044961022799282309),(1065,29319919505397767626555414),(1066,137455464104083),(1068,14020088513050473570349),(1069,279805582297442758076450619465),(1071,124825649627337670324174870),(1073,117658348609669),(1074,8265145769249180598430),(1075,13171538285660035973180),(1076,118207634522244),(1077,1148555359034204353),(1078,106115557081245),(1080,135253286338695),(1082,38387490413869084560539692),(1083,114852565098911131977130029),(1084,1085493418036633764),(1085,14093884498194371297374),(1089,945889561694751010236433965143),(1091,85768417058849),(1092,15503605935),(1094,1843272),(1097,17114218662),(1099,1843286),(1100,106111328813108),(1101,886400735498763035596462563366),(1102,14093884496542821785631),(1108,108203214755541699464142895),(1112,17181909224),(1113,13208332683068834390054),(1114,11342700679),(1117,1117018059497611305),(1119,12987079838376621506589),(1122,140204712902849),(1123,13208440776058035019846),(1124,14093884494344268242975),(1126,14020097521898996146236),(1128,1148555359906676951),(1129,14429642884),(1130,1080995317645164711),(1132,14020088509750529368109),(1137,120960709066900),(1140,38388007003775639711367199),(1143,72845418376549429549342860),(1145,1148553160883462366),(1150,314474553190431054238054604829),(1151,140202162405535),(1154,111225787599528250737033264),(1156,14093884498194169970782),(1157,9445881521099734130863),(1158,135251877028009),(1160,1896081971496255592),(1161,309521583664748079433361129501),(1162,14020088513050138124341),(1166,9445872513900143747292),(1173,4686035998005518393373),(1176,13872514559911377379401),(1177,299617157098894243277373513760),(1179,139101174136884),(1180,13023964332520402362460),(1182,120960977502356),(1187,140204444623077),(1189,52896666541324006669254792),(1190,14093884498192559169598),(1191,8117513239073593114758),(1194,1139547611433148645),(1195,140754603008175),(1197,140204444549313),(1198,140204712665245),(1202,1859734),(1203,16510140467),(1204,272378244514564324466885181462),(1205,136905372795073),(1207,140204713124062),(1208,1153061707239014572),(1209,1148555360644874433),(1212,67405731727066671241920652),(1213,1153061708514443439),(1214,12987079847173117173777),(1220,9335137996365948010660),(1221,2353039321721917269672125079879748),(1223,5111761501465224958596606862622853),(1228,126459139006569),(1231,309521583664748079433361121309),(1232,140204511707358),(1234,17114816662),(1242,140754603163870),(1243,31133566520765789206003734),(1247,14020088505352482988085),(1248,140754602025055),(1249,1148554810687889640),(1250,115457101809203891151839319),(1251,14093884498193632993367),(1253,1031445275041407124),(1258,983126),(1265,11141374087),(1269,1085493417432424617),(1273,487303957653347352145241991948785217314860),(1275,1153060605780566049),(1279,77077839584549018143350918),(1280,81372182478900),(1282,16510640294),(1285,87421309042820),(1286,10671546500),(1289,628947897750361596845895303334),(1291,1112516666678870180),(1296,1139547611433074881),(1297,9150666049822886010953),(1299,11275280437),(1300,15503679654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c39188b50011 0xf5c2138577021a 0x1cb438c872107de 0x2104117426f904a) (w 0x1ccc1f789c708ae 0x1efc40582ff0e5a 0x9bc35d86bf0732 0xc3c01185790ad6)) (q (w 0x9b4225856b0af2 0xd3c1d284b10a3e 0xafc1b3836d06e2 0x1dc09b8135037a) (w 0x54421f822c8047 0x113c04a80090082 0x116439440418b46 0x1044e583b5041e))) (q (q (w 0xd9c1b684b1061e 0x4d415f89eb0606 0x8c39d8077026e 0x8c21d84528047) (w 0xafc03b83030962 0x8e1d281db0e72 0x1cba020c37d061d 0xdb41b380410046)) (q (w 0x14c3c940238752 0x18241c440418012 0xd411a407783f6 0x1cba01bc305006e) (w 0x15ac47941bd8752 0x1461be805083b7 0x1164262818b1095 0x170c1eb83b50772)))) (q (q (q (w 0x182403b842a8317 0x27ac25885e30316 0x1eda03bc1fb057e 0x3fe2d987dd01fe) (w 0x285c0bb88270601 0x1134115872304c6 0xe4c05a80f3089e 0x25344e3873308ae)) (q (w 0x1bfc1cc87bf05a6 0xa940cb824b0ba2 0xfbc2d980ff020e 0x1ca40fd80770e76) (w 0x16440178739041e 0x8c1d284b10e5a 0xafc2c183bf037a 0x79c40a830480ef))) (q (q (w 0x188c2a8854702f2 0xeb403b850281e7 0x15c0ee81ac80ef 0x3fe1d6851f05d2) (w 0x173203bc077070e 0x25400441778afe 0x5e651388b5089e 0x10341de80d70989)) (q (w 0x168c0bc40d78b86 0x1f428681da82f3 0x20bc182830f00fb 0x8400b817510f2) (w 0xafc06b81790006 0x1dc01183a50962 0x15e419240d7870a 0x27ac12384e10896))))) (q (q (q (q (w 0x168c25882bf0312 0xda06bc0d702eb 0xfc182403790e2 0x79c0a78053039a) (w 0x20bc0c781410a1e 0xafc01b85790416 0x5d42d180230962 0x168c2278140807f)) (q (w 0x35c01f821b02ea 0x1f41734179874a 0x62e304890a80fb 0x86c0bc8965105d) (w 0x35c1d284b1007e 0x20bc03e8304807f 0xfc0018021002e 0x8c1d284b1057e))) (q (q (w 0xc21a81c68007 0xe1c284b102ea 0x1a3c16c80cb0011 0x1c8201fc5a505ae) (w 0xc02025c7390096 0xd1c02581070106 0x1cb41f782fd05ce 0x12c3bf83048097)) (q (w 0x8c04a80a7035e 0xc39d84dd074a 0x13840a0803f037a 0x20bc01082bf0896) (w 0x8400484b104ce 0x1ca201fc4b1105e 0x554029820f103e 0x842708141007e)))) (q (q (q (w 0x12c415f882f0896 0x29c020847a807f 0x7fc07981fb121a 0x110c396802f144e) (w 0xeb425882bf0042 0xe9400180230752 0xfc21a85790ad6 0x29c37583de8007)) (q (w 0x289c10781ff0e52 0xc01f856b0962 0xc05681fe8007 0x140a001c03f0ad6) (w 0x20bc1338051026e 0xafc00185771396 0xe03b83ad0962 0x4d40d6402181fe))) (q (q (w 0xba428f800300ae 0xdc004403f875a 0x2a4058803f142e 0x8c00181870042) (w 0x86a001c4b1057e 0x2a40ae4021941a 0xde17487d08047 0x234c0da40038006)) (q (w 0x20343f08390807f 0xfb427b82d50732 0x12e1f780a08083 0x2322028c35f01e1) (w 0x47c0a6407787ee 0x94203ec3e104ee 0x13d42c98159037e 0x9e437687bf101a)))))) (q (q (q (q (q (w 0x2fc1d040838dea 0x231a04ac5a70702 0x10dc10f40a187a6 0x240ee828506fe) (w 0x25c1168155040a 0x29e2c485a3030e 0x812065c5890011 0x16a40d680d78ffa)) (q (w 0x172078c7290472 0x5540c78009048a 0x3c40d1822b100e 0x61c2d481ad0b12) (w 0x1a202ec7290472 0x16a40d6805d01ae 0x1763948239030e 0x202c1d481d50e55))) (q (q (w 0x195c1e787110e5e 0x29c391873b051a 0x26c39c80c10e42 0x16a40d6802f040a) (w 0x160402e87290472 0x8e404d816d0b22 0x35e01787390e52 0x824398818700d2)) (q (w 0x1ca411c85a9035a 0x1fd405f80ca81e3 0x16a40d680f10e5a 0x1743948239030e) (w 0x125c3fa80088197 0x694017814f0e5a 0x3c611c8589030e 0x224a079c7f510d1)))) (q (q (q (w 0x54c4cc40ff830e 0x20d41c985ab0596 0x195c20087111016 0x1cc42c080ff0e76) (w 0x266436841418b22 0x1cec04b8401051a 0x3c439c814d814e 0x61c079872d0196)) (q (w 0x162400480bd0e46 0x1ca42d481ad0472 0x53c0a0415380ba 0x2f4391815303a6) (w 0x3c439c80b50012 0x3cc39680d70196 0x8e40c3805d0b12 0x1cc439485a9035a))) (q (q (w 0x1cec239852881af 0x61c0e980ff02a2 0xd4391814d02aa 0x3cc39680d70182) (w 0x6b42c480f10e72 0x1ca411c81870b52 0x5fa065c0cb00ba 0x12cc1028155006a)) (q (w 0x17406581dd026a 0x1ca411c85a9035a 0x3e403f8802806b 0x169c079815e80bb) (w 0x138c39640cb830e 0x1ce400f86ef0196 0x92c07881250b02 0x774034815d0e62))))) (q (q (q (q (w 0xd402e8735030e 0x6b439482390b12 0xc442d5401f8b52 0x18c414581d68197) (w 0xffc3d987bf0cca 0x1bbc37687a907f2 0x15fc2c885ab00c6 0x29c39d84f50b66)) (q (w 0xbc39c80970e66 0x81404d87f50e5a 0xd439a805d003e 0x16a40d68239030e) (w 0xffc19b401f8e52 0x1efc1cc832b09fe 0xfa4293830680bb 0x198433188bf06d6))) (q (q (w 0x25e1d2872a80c7 0x1c92053c3a30e5d 0xfd41f540d78412 0xd0c33040f18482) (w 0x11ac4ff846c81e7 0xd8c088842881ff 0x5061aa87248223 0x4ea0a6c1f50631)) (q (w 0x1c92010c1d90042 0x4d439241518306 0x54e1f786d0826b 0x1d343a181090e3d) (w 0xcac38141098e36 0x56637687bf07fe 0x5b630382f312e5 0x1e220bac3750f01)))) (q (q (q (w 0x5220bcc61d0c0e 0x1c920c1c25b0796 0x15c422f417f82fe 0x25e20cbc40f0386) (w 0x14fa0d6c4130776 0x20c439741af87ca 0x70e443872e836b 0x1cba0e3c295003d)) (q (w 0x4ec39b41cd822a 0x252c116413b838e 0x574032819f0032 0x294004859d00d2) (w 0x2f406f81870e6e 0x73438c813b0182 0x8740e38107036a 0x10041ee40a5838e))) (q (q (w 0x1cdc1d581c281bf 0x14da052c0a5038e 0x12f4392413b8b32 0x70e0e68718833f) (w 0x8a20e6c0050491 0x167c03741d58ade 0x76e2c8825680df 0x21da08fc11f03d1)) (q (w 0x61c11641dd8b0a 0x1e1c0800683cf 0x8ca0f4c59504bd 0x11e41db41f58afe) (w 0x826002832e83ff 0x1020ccc5810331 0x167c07f40418b2e 0x6b605681ac81ff))))))) (q (q (q (q (q (q (w 0x1482107c59f08cd 0xb5402e421b8916 0x87e267827a80bb 0x1c92019c5970065) (w 0x7bc39242298976 0x7c60f8872483df 0x1c92097c12f0e49 0x7e439241e383c6)) (q (w 0x7ee0fd872483f3 0x1c92119c4b50e49 0x128439242358966 0x91625b87248483) (w 0x1c92123c4a70e49 0x7f43924249895a 0x7960f2872483fb 0x1c9202dc05b0e49))) (q (q (w 0x13c392405580aa 0x14e0298724809f 0x1c92099c1330e49 0x4dc392414f829e) (w 0x16602c8724826f 0x1c920aac1550e49 0x5ec392417d82fa 0x6060c0872482f7)) (q (w 0x50a0b0c16302c1 0x58c260414382c6 0x5662c8815882c7 0x11b2128c1fb0301) (w 0x168c378425f908a 0x97e2d2825e84c7 0x21b2133c8450455 0x8ac152826d829e)))) (q (q (q (w 0x7ec156426f8186 0x9d62cc89c284e3 0x22019c2d10065 0x22a13dc019092e) (w 0x22e03381f100aa 0x1cca140c1550011 0x21144494283800a 0x137c1618452851b)) (q (w 0xb84021867a852f 0x5c196404384be 0x79404340198032 0xc9c00e8450810f) (w 0x8ac05a84be83cb 0x138c3768733108a 0x1cac200849507ba 0x160c2d488210e46))) (q (q (w 0xabe09b817c8543 0x214215bc15508f9 0xaee1208435026e 0x7bc0f18a29031d) (w 0xaf612488450302 0x8ac161c14f031d 0xa02164c7a10416 0xb4e3d0822b041a)) (q (w 0x60216bc13502e5 0x5da16dc845048e 0x220bbc4cf04d2 0x8a413a40a98152) (w 0x24240dd828684d3 0x10cc43a85e70f9a 0x10f20ddc5b30b26 0xa1e2c384d70252))))) (q (q (q (q (w 0x161c12c84d710ce 0x14cc0a781e685c3 0x143c0a7826283cf 0x9841cd82c884c7) (w 0x1bc0574261918a 0x1e603c898880df 0x63c2f981ef0dcd 0xa344ab85750416)) (q (w 0x55c04040af8b3e 0x72c37481cf0112 0x4bc140408189e6 0x31410840898456) (w 0x51c44d415782aa 0x7cc131886c8397 0x1ce2108c6090e42 0x13cc468412d825a))) (q (q (w 0x7bc0f1808d0c52 0x112a046c2a5039e 0x7e421841cf848a 0x98c136818084c7) (w 0xc3a136c1f900b6 0x141c304825d032e 0xa342ba886a832f 0x1cd424a872a84bb)) (q (w 0x14c02c80088503 0x91c3f6819680a7 0x65e0fd86090a0e 0x9041e4833301fd) (w 0xf6207fc845086a 0x15ec10742c9908a 0x23fc06185750456 0x3c61b780f0841f)))) (q (q (q (w 0x22173c24f0ced 0x17f2027c04f00aa 0xd0c4f942eb8b42 0x13244828287059e) (w 0x2b425c87310866 0xf1c1e083cb0e42 0x1332167c35d077e 0x154040886d029e)) (q (w 0x42c38c808d0e42 0xb3c214833d020e 0xb8c00484450e46 0x1ce415b837b000e) (w 0x1ecc3d5801f118a 0x1b0c376880d0dde 0x16ac37a82790dee 0x69c2c187330b1e))) (q (q (w 0x1cac39a872f06ba 0x15d40b3822e800f 0x2062d0834511a2 0x7e402a80650681) (w 0x41c08587190e42 0x1c8c1678429067a 0x20404a84450012 0xdec397835d000e)) (q (w 0x1ce439a872b056e 0x1ecc3d5801f118a 0x1b0c376880d0dde 0x16ac37a82790dee) (w 0x69c2c187330b1e 0x24c01f40078746 0x1c040c18703ce 0x202003c5a1003e)))))) (q (q (q (q (q (w 0xe9400340818b42 0x91409b8150800f 0x1804037408d80b2 0x204c16f832880df) (w 0x21142d088d30742 0x1ce43a88730812b 0x59e397872b0e6a 0x48c08482a50496)) (q (w 0x6c47183bf0776 0x4bc0bd804f002e 0x144c28a829d03de 0x133410785790576) (w 0x1bc1468095092e 0x21141d2837b003e 0x97400f4017800e 0x2662003c007002e))) (q (q (w 0x5e00381b70006 0x1be00382eb0e71 0x26d412d83cb0985 0x163c30482110b56) (w 0x8e42c187330e52 0x1cbc00385a100de 0x2560cb801e80df 0x25400b800700de)) (q (w 0x4cc4694007800e 0x61c102815f02ba 0xe8c2d0800702ae 0x226200bc23b000f) (w 0x1be00b801f0bc6 0x42c39889390851 0x1c8c00a835d0796 0x74401f87350e42)))) (q (q (q (w 0x61c00f85bf0b8e 0xe94395801700de 0xf400340178e5e 0x98400f4007802e) (w 0x9ac47140178e72 0x1c203872e80df 0x1ecc076843c812b 0x155c2ac86bd0f56)) (q (w 0xd742bf8933084e 0x53c24b40ed8992 0x1ac13180dd10da 0x1c8c083810d0e32) (w 0x33c037873101da 0xc3c20883e50776 0xadc003840f0816 0x5c00f82810e6a))) (q (q (w 0x267c390406b85d2 0xf94391828100d6 0x5c17480070822 0x1ae00384070e5e) (w 0x41c10881b71225 0x7ec0cb85c5012a 0xf942d0806b003e 0x5e00b82e9000e)) (q (w 0x8ec00b8081003d 0x5c1cd81a0802f 0x1c8a003c097000e 0x43438080178186) (w 0xa9438c81ef03c6 0x1ca408385a704c6 0x9dc36b873880d7 0x53c362406f8496))))) (q (q (q (q (w 0x64410582c28103 0x1caa04ac22f0456 0x16ba06ec73308fe 0x25414540ed8466) (w 0x15d446a85f0812b 0x9ba084c7a10456 0x1f7c33f41918232 0x2fc3ff419786a2)) (q (w 0x240e282ae8343 0x4fc24b846b05ba 0x169c21a884504be 0x20415341a78482) (w 0x71606180818456 0x23422980ef09dd 0x4dc4c740ef848a 0x3b630380ec83f3))) (q (q (w 0x1f12107c3a70e6d 0xa8c27a859305ca 0x72c15542118992 0x72e16884f5101a) (w 0x11ac0c485170085 0x9042d288451426 0xc4c4c54043886a 0xffc0504189862e)) (q (w 0xca2050c5b305aa 0x284c0f18889011a 0x2114124843505b2 0xc6c0c4408d8b4a) (w 0x3fe41080fe8313 0xa3410680530579 0x97620481088483 0x97430589a51369)))) (q (q (q (w 0x986304841684bb 0x21141238a0504bd 0x46424c425f8b4a 0x21d412c883684c7) (w 0x161c2d989c700ee 0x7be0f7818e84df 0x14bc07a84f70209 0x12435e40f58a62)) (q (w 0x1261ae842110b6 0x4161688487107d 0x41214ec4870ab9 0x454026c04d06be) (w 0x941628372822b 0x22c033812f0682 0x9542a1402583e2 0x2aa033c1130796))) (q (q (w 0x1e8a045c3fb019a 0x1e742b4879701b2 0x17a055c0050efa 0x17e2c3825b0796) (w 0x1ccc39a80d90e55 0x83c396873b000a 0x1cb2066c72f0e6e 0x25ba068c20f01a2)) (q (w 0x13cc426412f87ca 0x1aec1cc880d0242 0x34423f812f084e 0x17ec396859906ba) (w 0x1cd4066820f0e6e 0xa7c0e4852481a3 0x42c3948723039a 0x16f439b80d10226)))))))) (q (q (q (q (q (q (q (w 0x1cbc3958721019a 0x1241f2816c81a3 0x25a405a81088243 0x26d414f84f30692) (w 0x116a084c53f0aea 0x17ac4068279037e 0x1aec36083ed04fe 0x157c2db84d1099e)) (q (w 0x4e427384290092 0x161c12d83cb00be 0x165c168847f0e72 0x48202fc35d0506) (w 0x1ca42c3825b0796 0x41c08987330e72 0xe3a02fc00500be 0x17c39a4113901a))) (q (q (w 0x3444ea8737019a 0x42202fc72b0e42 0xb442cc80050866 0x17c39740cd8c0e) (w 0x20343df829280bf 0xeac01b805e81a3 0xa0c39b405f8e6e 0x3644ae873a8213)) (q (w 0x424397872b0e72 0x1ca4107872d00be 0x48639a8737075a 0x2b403280250429) (w 0x1964b7873a804b 0x13cc0f0412f87ca 0x81c26386df0a56 0x16642de85fb0f96)))) (q (q (q (w 0x11fc06c835d0e76 0x70a0dfc3e105a2 0xc3c18f8327010e 0x1f2c08380d50826) (w 0x16f42fd81b907c2 0x440004087836a 0x1e94327814b06f2 0x1afc1cc80331072)) (q (w 0x20fc21380290d76 0x61ae847f05a2 0x403280870e75 0x1f4406c81bf025e) (w 0x1cdc02f872d0506 0x1ce4090820f0e5e 0x87439a8121046e 0xb1c00c898e8053))) (q (q (w 0x278a00cc0ad026e 0x274004806582aa 0x6000824c810f 0x92090ca0b05a5) (w 0x45c04e8121009e 0x9601485cb00be 0x1c8c097c11902d9 0x1cdc39d816d8e52)) (q (w 0x1540e1883c836b 0x644c783bf008e 0x4840568137058e 0x172c3988233013a) (w 0x3741f281b50052 0xfbc39d8723000a 0x1cb41f8828305a2 0x1f441ae873700be))))) (q (q (q (q (w 0xaa00cc20f0e5e 0x9f445982f509f2 0x1bfc382880d1072 0xd74168841f137e) (w 0x44c4d0402b8992 0x2b41b085730dbe 0x27401281210e32 0x19440158167077e)) (q (w 0x86c15882b30366 0xb4400c84390866 0x1f4406e87230e76 0x1cdc14185cb000a) (w 0xfbc0da8253052a 0x83c396872f07e2 0x66014805f07ca 0x3b4015c0cd0e61))) (q (q (w 0x36439d85990e52 0x2023c0050e66 0x940e140cd821e 0xefc06687230002) (w 0x11c14a82530092 0x1ccc06e80d90e76 0x161c39b80050fa2 0x83c39780290e5a)) (q (w 0x639b83ad0032 0x661f283f102d9 0x2407586a303c9 0xeec187826b019e) (w 0x104c06080fd10da 0x27409782310552 0x1ca430380d50232 0x1439980d90e76)))) (q (q (q (w 0x1c64086804c804b 0x1ca40028733023e 0x1c8c012802a8053 0x1ca430380190052) (w 0x1439980d90e76 0x17c39b87d1046e 0x4107872f0e5a 0x1cdc0028001042e)) (q (w 0x610e8735006e 0xb0409b834b01dd 0x2f41cb80090596 0x6602d80b50182) (w 0x1c02012c3f3032d 0x7f40a880750112 0x15c44c4402b809e 0x9ac1d74037923a))) (q (q (w 0xeac0ba4047861e 0x406487368093 0x41c01581c2809f 0x1c8c00687388057) (w 0x8a44b58728801b 0x214a02dc7370002 0xa6c27981fd0d96 0x1e9c48484c70e32)) (q (w 0x1aec38a891500a2 0x1aa41cc82b50f66 0x1cdc00082290726 0x16cc107872d07de) (w 0x10bc00784da80a3 0x1b6404a87a70afa 0x105401283c70cca 0x14405a802b0272)))))) (q (q (q (q (q (w 0x147c390859d013a 0x19c2d982530b0e 0x22c42cb804f07de 0x1cdc20e80010452) (w 0x424107872d05a2 0x1cec006805b0e76 0x8a402d88b10c1a 0x1c62006c0010e6e)) (q (w 0x82c0a68301009a 0x16741ba87310a7e 0x4394861b082e 0x1cb41f787370506) (w 0x31a007c73b041e 0x51c279822b00e6 0x10cc16889b712d2 0x2c35d84908057))) (q (q (w 0x39c0a38009053a 0x2d405c80b70456 0x1ec39081230056 0x15d4243841d0d8a) (w 0xfbc2ce853f041a 0x2e1568107054e 0x1ce449580290e41 0x14fc10581eb0016)) (q (w 0x186c2ce83750e62 0xa0c1f780010e52 0x1cdc391820f0e5a 0x8dc006873b001e) (w 0x4134800b801a 0x2704211400d8e6e 0x1a4440686c104fa 0xf2c1af82f50d16)))) (q (q (q (w 0x46c39088490e32 0xb4424382e9082e 0x2cc069400f820e 0x1b4c11587ab02c2) (w 0x9f40ff88650076 0x13cc28685390356 0x62c14f818f10da 0x15d4105820d136a)) (q (w 0x3c39183f10a7e 0x5c439c8127055a 0x9d40f9813b0e62 0x1cb4002872906ea) (w 0x4301841d041e 0x1cdc14184870b32 0x3411b800d0016 0x1cac00187308003))) (q (q (w 0x600087d08017 0x439b83ab0e5d 0x361ba87288003 0x10a007c3650841) (w 0x1b40ea4029834e 0x34411583e5028e 0x13d440683830186 0x47c03e86208057)) (q (w 0x25f424f87190e42 0x220c396801711a6 0x160c2d4872904ce 0x1efc1cc872f0e6a) (w 0xbfc37b86c30dda 0x439d82e90502 0x43998239108a 0x25f403b80448077))))) (q (q (q (q (w 0x13d43df802b0e46 0x364041872d0472 0x1bd436182790076 0xd742c686ed0dee) (w 0x1cd4397873b05fe 0x8ec00082e90502 0x4c434e403b8002 0x10e16880010b06)) (q (w 0x13cc104839f0999 0x1cc42bc84c90a56 0x3fc422828d04ce 0x1cbc39a835d0b52) (w 0x138c37a82790aa6 0x160c01d80070e5a 0x1ccc00082e90502 0x1361e08338808b))) (q (q (w 0x116000823b0089 0x22a410f819501e5 0x199407a80db0d0a 0x4617a80110d36) (w 0x117401881690059 0x157c19d84f911b2 0x5dc173852b0a62 0xbd400883c7099e)) (q (w 0x11402082d10296 0x18cc3618279009a 0x1eac3d98399101a 0x1bbc37686f70dea) (w 0xd742c8855309c6 0xa0439a872f0e5a 0x42c1803b000e 0x53c116401185d2)))) (q (q (q (w 0xc630580ae805b 0xa9410581e303dd 0x225c008403b845a 0xec2328730808b) (w 0x4742d288450052 0x1bbc3d980450542 0xba42f1858d1262 0x4b439987350002)) (q (w 0xc439d40298022 0x7c00887330052 0x216411340298002 0x16cc0eb87a90e46) (w 0x13d4096802b0e2e 0x4439680070e76 0x1efc37787b30e6a 0xa42c785ab0dda))) (q (q (w 0x417482810b06 0x16ac0e586ec8057 0xba414085830b1e 0xac00080290e6a) (w 0x10c05a825c8063 0x115400887290c16 0x160c2c785ab0dda 0x401482e90502)) (q (w 0xc439d85a30056 0x411d80010472 0x4fc2bc82248023 0x7ec128817d04f6) (w 0x1e2014c845048e 0xa4394402b846a 0x8e439687330022 0xe43dc40298002))))))) (q (q (q (q (q (q (w 0x211416d83d904be 0xc639481fb048e 0xba40088733071a 0xa600082390052) (w 0x1dc39081b100c5 0xa9c39182770d8a 0x1efc36181c513ee 0xbfc39786ed0dee)) (q (w 0x120c39c812d0c2a 0x1c39d80290b1e 0x1ca40fd80010e5a 0x1bc03540398022) (w 0xa4443d80f1010a 0x1c8c03b88e907ee 0x1cec41287210322 0x4439481fb000e))) (q (q (w 0x1bb43df86ef0f66 0x160c2d586f70d86 0x4014858f0906 0x8e43968039014e) (w 0x144426940398002 0xa5c01b85490d8a 0x1cc411a84dd0056 0x18540fd81250252)) (q (w 0x27c4a7402b8022 0x1541df821902f6 0x48c0a7842512ce 0x92c13b86c507ee) (w 0xa9c00b80bf0012 0x71413882b713ee 0xdec01585a70102 0x1be437b86390d86)))) (q (q (q (w 0x4b430a82ff0e5e 0xa424185830e72 0x439680070e76 0x4439481fb0072) (w 0xae2d381a0802f 0x1c1201bc43305c1 0x114c26384a51222 0x8d409b81510036)) (q (w 0xac00480370e62 0x5c2d98259056e 0x442c1872903f6 0x1cec014858f0906) (w 0xe4000872d000e 0x9c200bc0010472 0x100439780bb0c3e 0x197432780330832))) (q (q (w 0x4402e82f90486 0x1bb41cc855305a2 0x120c2c1801709c6 0x6e39480010052) (w 0x51c2f884f31135 0x2d43d0822b0aea 0x1cec30485a30086 0x20342c780110036)) (q (w 0x160c00b84e30dda 0x1ca400080290906 0xa72008c0010472 0x5e406889b1382) (w 0x46000823b0021 0x160c26581f70a55 0x9e437787ab0002 0x53c0c0401b8dea))))) (q (q (q (q (w 0xa604e826300a6 0xae1ff855b0a15 0xde3968011012d 0x60a01cc84501d1) (w 0xd3c3908551098e 0xee0f9815b04e6 0x14f421084f30fed 0xae41e3835b0036)) (q (w 0x3ec21e81df0256 0x442c184330992 0x1b0c37787b30f56 0x6e2d180010dee) (w 0x21c02c80ad03f1 0x9b438c84630e46 0x14c04c822c8087 0xaf413385a5108a))) (q (q (w 0x440de872a808b 0x1cac0228998809b 0xc000801f0022 0x1cea022c0110e56) (w 0x7c01cc2410072 0x160c2d586ed033e 0x4022804d0b22 0x13e008872b006e)) (q (w 0xf0413780290e45 0x209436b83150e42 0x1cac0cf83ef0b66 0x2c2a9801f03f6) (w 0x1efc37787b30022 0x16ac37b86c30dda 0x1342c88583008a 0x13c39980370002)))) (q (q (q (w 0x182401d85c48053 0x7c0fd819f0b46 0x4439580030aa6 0x1bdc36186ef0f66) (w 0x16442c180450b56 0x13c01b8001009a 0x159c1bb81ba8007 0xa418a8213049e)) (q (w 0xc39d83ef0b66 0x13c3998433050e 0x1ecc40687bf0d86 0x1bb437b800b0f56) (w 0x160c02285ab0dde 0x1342a985910022 0x232001c0370002 0x1cac07c88030482))) (q (q (w 0xc000801f0022 0x1cac12480388017 0x16ac376801f0022 0x1342c885830016) (w 0x2592014c0370002 0x1c6439181cf0032 0x4443568323098e 0x172c39083cb0306)) (q (w 0x1b0c1cc86ef0f66 0x1cac15f82450dee 0x1cec00d87310022 0x1bb402087bf138a) (w 0x16ac2a980290e66 0x1cd402685910b06 0xdc000800b0006 0x7c2e580428033)))))) (q (q (q (q (q (w 0x6c39882bf048a 0x1043df89c50e76 0x154c01487330dda 0x1342c885830b56) (w 0x400580030e6a 0xe008872b006e 0xc390825b0031 0x8ec00080370aa6)) (q (w 0xb340ac40018002 0xe1df83c10fae 0x2e13e824310e9 0x55c16b80150151) (w 0x8b2008c001030e 0x4d415f8245142e 0xfa00cc001030e 0x1ce400f89370162))) (q (q (w 0x1ce4017872d0002 0x1ccc06c87d08037 0x234c0af4029800a 0xde2d38187002a) (w 0x158a01cc01b0e6d 0x16744aa87350052 0x1ce41d5872f0036 0x24439d401b8072)) (q (w 0x439c80390036 0x66c04d80028037 0x7a44e383150e42 0x16cc1f781530096) (w 0x1efc37787b30afe 0x437b86c30dda 0xddc1e2808a8007 0x409e80228073)))) (q (q (q (w 0x133c1e683d08047 0x8140aa80188077 0x6600082d70e56 0xb5c11581550409) (w 0xec42e7403f8002 0xcec2b286ad066a 0xb440b2802710be 0x6dc12582050d3a)) (q (w 0x35c16b80b50e66 0xe64406803f00fe 0x15fc37786ed0f66 0x6417485910036) (w 0x9e00080110e5a 0x9c271807f036d 0x44396801905d2 0x46000801b0afe))) (q (q (w 0x6600080370e59 0x88c19182f10011 0x1bdc39d86c30f42 0x1c842d583cb0096) (w 0x7c39985c7090a 0x1fc0c3872f002a 0x642c8823d007a 0x400d857f0022)) (q (w 0x5542dc817e8023 0x5141478358804f 0xec2d985f70072 0x9c00440378f66) (w 0x460088736804f 0x8c0134039875a 0x40c38015026a 0x22011c0110466))))) (q (q (q (q (w 0x61c3d080bd03b2 0xe439540278002 0x5c1f2834c8077 0x181c4b883cb028e) (w 0x3dc39d8721045a 0x165c06c835d0b8e 0x6c14187350e52 0x8c10b81870b3a)) (q (w 0xec0088039000a 0x18447740178002 0xa640ce8047022e 0x1e9c41d893d0e46) (w 0x131c2218449113a 0xad41df854b0e2a 0x3841a783570d52 0x2d412588530726))) (q (q (w 0x4940af806903da 0x1c84100809b03a6 0x19c27985010e32 0xfbc3258025022a) (w 0x12bc4a3873b0b66 0xb4409c84870a3e 0x1cbc2ce87cf014a 0x165c00d8187007a)) (q (w 0x6400880050e66 0x412012c0010046 0x1c8c1f8820302d6 0xa41ae873b004e) (w 0x1ccc24380250e6a 0x29400c872f0f9e 0x5401e85a9000a 0x40088023030e)))) (q (q (q (w 0x640068016804b 0x15ca006c0250022 0x111c18585c307c6 0x5e44ad8971053e) (w 0x7243a680df0f12 0x28343b6816102e6 0x1e140ec8021045a 0x1240af80f70072)) (q (w 0x1e0c3bc875f0b8e 0xf41d38025001a 0x16740c38023002a 0x6c2e58011000a) (w 0x572006c0010872 0x40b740118002 0x5e000809a802b 0x8fa00cc0010161))) (q (q (w 0x40c3401b8002 0x8e000853a8043 0x57a012c0010319 0x429940278002) (w 0xee00081a28073 0x6a201fc0010349 0x414240418002 0x11600089368087)) (q (w 0x74a023c0010b7d 0x40ec40498002 0x13e000852c809b 0x802028c0010125) (w 0x450040538002 0x166000809080ab 0x88a02dc0010441 0x4102405d8002))))))))) (q (q (q (q (q (q (w 0x15e000805680bf 0x12a030c00100e1 0x42e3404b8002 0x1a600081d080c7) (w 0x79a035c0010265 0x8401640018002 0x92c092802480db 0x1c6216816080df)) (q (w 0x14602d80510011 0x1ce00c806b0021 0x5203ac01f0e6d 0x16c004801900d6) (w 0x15412588fc802b 0x42c062805f00a2 0x18c391822f0e42 0x160401085a700d2))) (q (q (w 0x3403a82950e62 0x6639b872d0e5e 0x116022838700c1 0x12200cc3a70031) (w 0xb62ce8021005a 0x1cda00cc0190e59 0x16e00c80558aa6 0x2c344800f0849)) (q (w 0x1b0c18a828b010a 0x1ecc0cc8399101a 0x1bb437b828909fe 0x16ac36881f50dde) (w 0xfbc2ca84770866 0x34398857f0b66 0x3e01082c88017 0x2e394800b0e66)))) (q (q (q (w 0x1cda030c14f0455 0x2e00c805b0016 0x53c0aa803f0029 0x842ce856c807f) (w 0x141f787910f2e 0x1a600c8141001a 0x167401fc03f0459 0x2c034879d0042)) (q (w 0x1ae01080e280d3 0x1d143b782d100cd 0x1d1a033c00d0f16 0x1614272873f0a7e) (w 0xb4010859d00ce 0x141f78595075a 0x14fc3ad402d8b66 0x1d8c010859d075a))) (q (q (w 0x641f7802d0ec2 0x1a4005800d000a 0x1ca411e87368017 0xec0a1400b8016) (w 0x1cc40358732805b 0x641f783ad0e56 0x2e006800b000a 0x1ce201dc58b0f35)) (q (w 0x64005803b008a 0x123c00182568077 0x1cdc39880570cfa 0xec00682950b2a) (w 0x1cc2001c0190016 0x1f3c1f7828300d6 0xe00c8003001a 0x1ca2005c00d0e61))))) (q (q (q (q (w 0x16ec18a87f103ba 0x1b0c0e088cd03be 0x1b440fa87b30f7e 0x1bbc37686f70326) (w 0xfbc2ca81030912 0x1cdc26485850b66 0x16c00180190016 0xa62d480288077)) (q (w 0x6201fc021007d 0xee01d80030052 0xfa022c3ad02c5 0x2ac01186110082) (w 0xe342f1805b001a 0xec001851f0032 0xe342f180aa807f 0x11451040678a3e))) (q (q (w 0x19c01186110082 0x6401f805b000a 0x3401d80030a3e 0x12c03187208047) (w 0xa5439b87310912 0xec0018019001a 0xc00c80290046 0x661d180038e5e)) (q (w 0x1cb2011c0350e6d 0xea400140198032 0x3401680108053 0xeac14a80228023) (w 0x1004019402d8006 0xc405187330e46 0x76c24786ed0046 0x19d43268029111a)))) (q (q (q (w 0xf41c687370036 0x2c0018019005a 0x2e39a80030756 0x14200dc3ab0005) (w 0x14026822d00e2 0x1d2011c59d0042 0x154c00c402d852a 0xe405e80608063)) (q (w 0x1d3c03280150012 0xe643df802b006e 0x1ca2015c6ef0dda 0xd6390803380c6) (w 0x18c3a2802b0b55 0x147c20e87611006 0x15fc00c85950016 0x8403981c70062))) (q (q (w 0xae0068003007a 0x1ca403180cb0e41 0xc42bf80190b2a 0x2c0158489038e) (w 0xc602a80188057 0x92c38782650049 0x16142d980e50202 0x1e3c00580310992)) (q (w 0x52012c00d0056 0xda446640018002 0x1b7c3898307030a 0x1b8c0c483f90f66) (w 0x84401286d3101a 0x13d405084330f6a 0x642ca8003083a 0xc426485850b66)))))) (q (q (q (q (w 0x2c28f8a230f1e 0x1e52005c00d0056 0xa43ba800b0592 0xc01e802b0042) (w 0x10c42a40038036 0x1b2004c05f0012 0x168c004400b8b46 0x240aa822c8013)) (q (w 0x168c01080730092 0xc39d40098016 0x1c6408d87228007 0x13c1e583d50646) (w 0x1c39687350e42 0x2402e80008017 0xc2d1800f086e 0x15c00f4001801a))) (q (q (w 0x218a004c7cf0e6e 0x9c4bd801d035a 0x14c00b80490022 0x401086030b32) (w 0x1cdc02c83a70046 0x414a8003038e 0xcc1ed8720801f 0x984005401187e2)) (q (w 0x1b0c00887230e52 0x16440ed87390dee 0x1c397872d005e 0x3c39884930006) (w 0x2e00680010012 0x1ca42b181af008d 0x1cc400587370506 0x168c010800f0012)))) (q (q (q (w 0xf439a800d0006 0x143c540098002 0x445d848d0902 0x71c3e8400b801a) (w 0xc02c802c801f 0x14c00940118e72 0x16141ae808f024a 0x1cc439787330992)) (q (w 0x44007802d000a 0xf400680010012 0x4601a800f8002 0xf2c385806f0291) (w 0xbc39c84c90022 0x1cbc2d586ef0f66 0x1cc42c080090016 0xc003872d0b22))) (q (q (w 0x401e800d0e6e 0x2e0078728800f 0x2428f804512b5 0x34003800b000a) (w 0x30002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h64 h76 h81 h91 h95 h106 h108 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1231,Z2401,Z3294⟩,⟨Z400,Z1548,Z2654,Z3618⟩,⟨(R Z774 u95 95),(R u108 Z1859 108),Z2824,Z3874⟩,⟨(R Z1040 u92 92),(R u121 Z2106 121),(R u57 Z2948 57),Z4133⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1337 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3311⟩,⟨Z465,Z1646,Z2677,Z3680⟩,⟨Z823,(R u101 Z1935 101),Z2862,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u85 Z1104 85),Z2222,(R u121 Z3037 121),Z4166⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),Z2567,Z3399⟩,⟨(R u91 Z555 91),Z1754,Z2696,Z3761⟩,⟨(R Z930 u81 81),(R u101 Z1988 101),Z2899,Z3951⟩,⟨(R u21 Z1144 21),Z2332,(R u121 Z3138 121),(R u21 Z1144 21)⟩⟩,⟨⟨Z247,Z1527,Z2627,Z3524⟩,⟨Z674,(R Z1813 u97 97),Z2792,Z3827⟩,⟨(R Z985 u81 81),Z2030,(R u57 Z2924 57),Z4071⟩,⟨Z1205,(R u106 Z2374 106),(R Z3210 u122 122),Z1205⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1271 121),Z2416,Z3299⟩,⟨Z404,Z1557,Z2658,Z3635⟩,⟨Z779,(R u101 Z1889 101),Z2838,Z3878⟩,⟨(R u85 Z1060 85),(R u108 (R u106 Z2158 106) 108),(R u57 Z2955 57),Z4140⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1381 91),(R (R Z2461 u44 44) u64 64),Z3320⟩,⟨(R u106 Z495 106),(R (R Z1655 u92 92) u95 95),Z2681,Z3718⟩,⟨Z901,Z1958,Z2875,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2260 106) 108),Z3052,(R u85 Z1109 85)⟩⟩,⟨⟨Z151,(R Z1496 u95 95),Z2586,Z3460⟩,⟨Z618,(R Z1761 u97 97),Z2764,Z3775⟩,⟨Z946,(R u101 Z1998 101),Z2907,Z3960⟩,⟨(R u85 Z1168 85),Z2344,(R Z3155 u117 117),(R u85 Z1168 85)⟩⟩,⟨⟨Z287,Z1533,Z2641,Z3546⟩,⟨Z699,Z1818,Z2797,Z3833⟩,⟨Z995,Z2044,(R u121 Z2935 121),Z4077⟩,⟨Z1216,Z2385,(R Z3234 u64 64),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,Z2427,Z3303⟩,⟨(R u1 Z411 1),Z1573,Z2662,Z3656⟩,⟨Z792,(R u37 Z1906 37),Z2842,Z3883⟩,⟨Z1076,(R Z2191 u44 44),(R u57 Z3002 57),Z4146⟩⟩,⟨⟨(R u1 Z102 1),(R (R u91 Z1391 91) u92 92),(R u108 Z2480 108),Z3327⟩,⟨(R u106 Z505 106),Z1712,Z2685,Z3733⟩,⟨Z922,(R u37 Z1970 37),(R Z2885 u64 64),(R (R Z3932 u12 12) u76 76)⟩,⟨Z1129,(R u37 Z2278 37),Z3105,Z1129⟩⟩,⟨⟨Z174,Z1510,(R Z2592 u122 122),Z3501⟩,⟨Z645,Z1773,Z2768,Z3784⟩,⟨Z968,Z2016,Z2911,Z3980⟩,⟨Z1189,(R Z2354 u42 42),(R Z3181 u64 64),Z1189⟩⟩,⟨⟨Z331,Z1539,Z2646,Z3569⟩,⟨Z724,(R Z1840 u44 44),(R Z2804 u117 117),Z3860⟩,⟨(R u28 Z1007 28),Z2056,(R u121 Z2939 121),Z4107⟩,⟨Z1220,Z2389,(R Z3259 u95 95),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1313,Z2431,Z3307⟩,⟨(R u65 Z446 65),(R u28 Z1611 28),Z2666,Z3663⟩,⟨Z806,(R u37 Z1911 37),(R Z2855 u117 117),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u21 Z1081 21),(R Z2195 u44 44),(R u121 Z3026 121),Z4153⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1407 28),Z2541,Z3339⟩,⟨Z530,(R (R Z1734 u33 33) u42 42),Z2690,Z3756⟩,⟨Z926,Z1983,Z2891,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u21 Z1133 21),(R u101 Z2311 101),(R u57 Z3117 57),(R u21 Z1133 21)⟩⟩,⟨⟨Z183,Z1518,Z2615,Z3515⟩,⟨(R Z665 u69 69),Z1798,Z2773,Z3816⟩,⟨Z972,Z2023,(R u57 Z2920 57),Z4049⟩,⟨Z1200,(R u106 Z2366 106),(R Z3205 u122 122),Z1200⟩⟩,⟨⟨Z336,Z1543,Z2650,Z3611⟩,⟨Z751,(R u108 Z1846 108),Z2813,Z3864⟩,⟨Z1027,(R u57 Z2080 57),(R u121 Z2943 121),Z4124⟩,⟨Z1225,Z2394,(R Z3263 u95 95),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1235,Z2402,Z3295⟩,⟨Z401,Z1549,Z2655,Z3619⟩,⟨(R Z775 u95 95),(R u108 Z1862 108),(R Z2829 u53 53),Z3875⟩,⟨(R Z1041 u92 92),(R u121 Z2109 121),(R u57 Z2950 57),Z4134⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1338 u92 92) u122 122),(R Z2457 u44 44),Z3313⟩,⟨Z476,Z1647,Z2678,Z3690⟩,⟨(R Z825 u76 76),(R u101 Z1937 101),Z2866,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u85 Z1105 85),(R u108 (R u106 Z2250 106) 108),(R u121 (R u91 Z3038 91) 121),Z4167⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1478 85),Z2574,Z3424⟩,⟨(R u91 Z557 91),(R u106 Z1755 106),Z2697,Z3762⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),Z2900,Z3952⟩,⟨(R u85 Z1156 85),Z2333,(R u121 Z3143 121),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1529,Z2630,Z3525⟩,⟨Z678,(R Z1814 u97 97),Z2793,Z3828⟩,⟨Z989,Z2031,(R u57 Z2925 57),Z4072⟩,⟨Z1213,Z2379,Z3211,Z1213⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1274 91) 121),Z2420,Z3300⟩,⟨Z405,Z1562,Z2659,Z3652⟩,⟨Z781,(R u101 Z1891 101),Z2839,Z3880⟩,⟨(R u85 Z1062 85),(R (R u106 Z2168 106) u122 122),Z2999,Z4141⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u91 Z1388 91) u92 92) u95 95),(R u108 Z2462 108),Z3321⟩,⟨Z502,(R Z1656 u95 95),Z2682,Z3719⟩,⟨Z903,(R u37 Z1960 37),(R Z2880 u64 64),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u85 Z1110 85),(R u108 (R u106 Z2261 106) 108),(R (R Z3073 u44 44) u64 64),(R u85 Z1110 85)⟩⟩,⟨⟨Z157,Z1500,(R Z2588 u122 122),Z3467⟩,⟨Z621,Z1765,Z2765,Z3776⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1999 101),Z2908,Z3971⟩,⟨(R u85 Z1171 85),Z2345,Z3158,(R u85 Z1171 85)⟩⟩,⟨⟨Z288,Z1536,Z2642,Z3551⟩,⟨Z719,Z1819,Z2798,Z3854⟩,⟨(R u28 Z997 28),Z2047,(R u121 Z2936 121),Z4078⟩,⟨Z1217,Z2386,(R Z3235 u64 64),Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u28 Z1289 28),Z2428,Z3304⟩,⟨(R u1 Z421 1),(R Z1574 u27 27),Z2663,Z3658⟩,⟨Z793,(R u37 Z1907 37),Z2849,Z3884⟩,⟨(R u21 Z1077 21),(R Z2192 u44 44),(R u57 Z3010 57),Z4150⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u91 Z1392 91) u92 92) u95 95),(R u57 Z2490 57),Z3328⟩,⟨(R Z506 u76 76),Z1724,Z2686,Z3735⟩,⟨Z923,(R u37 Z1971 37),Z2886,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1130 21),Z2299,(R u57 Z3106 57),(R u21 Z1130 21)⟩⟩,⟨⟨Z177,Z1513,(R Z2593 u122 122),Z3505⟩,⟨Z647,Z1774,Z2769,Z3786⟩,⟨Z969,Z2017,(R u57 Z2915 57),Z4033⟩,⟨Z1195,(R u106 Z2356 106),(R Z3182 u64 64),Z1195⟩⟩,⟨⟨Z332,Z1540,Z2647,Z3570⟩,⟨Z730,(R Z1842 u44 44),Z2806,Z3861⟩,⟨(R u28 Z1009 28),Z2058,(R u121 Z2940 121),Z4110⟩,⟨Z1221,Z2390,(R Z3260 u95 95),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1322,Z2433,Z3308⟩,⟨(R u65 Z447 65),(R u28 Z1612 28),Z2674,Z3665⟩,⟨Z811,(R u37 Z1913 37),(R Z2856 u117 117),Z3896⟩,⟨(R u21 Z1085 21),(R u108 Z2203 108),(R u121 Z3027 121),Z4162⟩⟩,⟨⟨(R u65 Z125 65),(R u28 Z1409 28),Z2562,Z3341⟩,⟨(R (R Z533 u12 12) u27 27),(R (R Z1737 u33 33) u42 42),Z2691,Z3758⟩,⟨Z927,(R u101 Z1985 101),Z2892,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1140 21),(R u101 Z2317 101),(R u57 Z3118 57),(R u21 Z1140 21)⟩⟩,⟨⟨Z186,Z1519,Z2616,Z3517⟩,⟨(R Z669 u69 69),Z1801,(R Z2776 u53 53),Z3820⟩,⟨(R u91 Z979 91),Z2025,(R u57 Z2921 57),Z4067⟩,⟨Z1201,(R u106 Z2367 106),(R Z3206 u122 122),Z1201⟩⟩,⟨⟨Z346,Z1544,Z2651,Z3613⟩,⟨Z757,(R u108 Z1849 108),Z2814,Z3866⟩,⟨(R Z1036 u92 92),(R u121 (R u106 Z2093 106) 121),(R u121 Z2944 121),Z4126⟩,⟨Z1226,Z2395,Z3291,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z1265 91) 121),Z2411,Z3296⟩,⟨Z402,Z1550,Z2656,Z3620⟩,⟨(R Z776 u95 95),Z1867,(R Z2830 u53 53),Z3876⟩,⟨(R u21 Z1050 21),(R u108 (R u106 Z2147 106) 108),(R u57 Z2951 57),Z4137⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R (R Z2458 u44 44) u64 64),Z3314⟩,⟨Z491,(R (R Z1653 u92 92) u95 95),Z2679,Z3694⟩,⟨Z883,(R u101 Z1939 101),Z2869,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u85 Z1106 85),(R u108 (R u106 Z2251 106) 108),(R u121 (R u91 Z3040 91) 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),Z2580,Z3449⟩,⟨(R u91 Z558 91),(R u106 Z1756 106),Z2699,Z3763⟩,⟨(R Z934 u81 81),(R u101 Z1996 101),Z2901,Z3953⟩,⟨(R u85 Z1159 85),Z2339,(R u121 Z3144 121),(R u85 Z1159 85)⟩⟩,⟨⟨Z284,Z1530,Z2636,Z3528⟩,⟨Z693,(R Z1815 u97 97),Z2794,Z3829⟩,⟨(R u28 Z991 28),Z2034,(R u57 Z2926 57),Z4075⟩,⟨Z1214,Z2382,(R Z3232 u64 64),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1277 91) 121),Z2424,Z3301⟩,⟨Z406,Z1563,Z2660,Z3653⟩,⟨Z786,(R u101 Z1895 101),Z2840,Z3881⟩,⟨(R u85 Z1066 85),Z2170,(R u57 Z3000 57),Z4144⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R u91 Z1389 91) u92 92) u95 95),(R u108 Z2467 108),Z3322⟩,⟨(R u106 Z503 106),(R (R Z1657 u92 92) u95 95),Z2683,Z3721⟩,⟨Z920,(R u37 Z1961 37),(R Z2881 u64 64),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u85 Z1111 85),(R u108 (R u106 Z2263 106) 108),(R u108 Z3095 108),(R u85 Z1111 85)⟩⟩,⟨⟨Z160,Z1506,(R Z2589 u122 122),Z3498⟩,⟨Z622,Z1770,Z2766,Z3778⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z2000 101),Z2909,Z3972⟩,⟨(R Z1180 u95 95),Z2349,(R Z3179 u64 64),(R Z1180 u95 95)⟩⟩,⟨⟨(R Z298 u69 69),Z1537,Z2644,Z3563⟩,⟨Z720,Z1831,(R Z2802 u117 117),Z3858⟩,⟨(R u28 Z1003 28),Z2049,(R u121 Z2937 121),Z4105⟩,⟨Z1218,Z2387,(R Z3236 u64 64),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u28 Z1299 28),Z2429,Z3305⟩,⟨(R u65 Z434 65),Z1606,Z2664,Z3660⟩,⟨Z797,(R u37 Z1908 37),Z2850,Z3885⟩,⟨(R u21 Z1078 21),(R Z2193 u44 44),(R u57 Z3011 57),Z4151⟩⟩,⟨⟨(R u65 Z116 65),(R (R u91 Z1393 91) u95 95),(R u121 Z2516 121),Z3331⟩,⟨Z512,Z1725,Z2688,Z3737⟩,⟨Z924,(R u37 Z1972 37),Z2888,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u21 Z1131 21),(R u101 Z2304 101),(R u57 Z3111 57),(R u21 Z1131 21)⟩⟩,⟨⟨Z179,Z1515,Z2594,Z3506⟩,⟨Z648,Z1782,Z2770,Z3787⟩,⟨(R u91 Z970 91),Z2020,(R u57 Z2917 57),Z4035⟩,⟨Z1196,(R u106 Z2361 106),(R Z3184 u64 64),Z1196⟩⟩,⟨⟨Z334,Z1541,Z2648,Z3581⟩,⟨Z747,(R Z1843 u44 44),Z2811,Z3862⟩,⟨Z1012,Z2064,(R u121 Z2941 121),Z4111⟩,⟨Z1222,Z2391,(R Z3261 u95 95),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1331,Z2435,Z3309⟩,⟨Z455,(R u28 Z1617 28),Z2675,Z3668⟩,⟨Z813,(R u101 Z1932 101),(R Z2858 u117 117),Z3897⟩,⟨Z1102,(R u108 Z2205 108),(R u121 (R u91 Z3029 91) 121),Z4163⟩⟩,⟨⟨(R u65 Z126 65),(R u28 Z1412 28),Z2563,Z3378⟩,⟨(R u91 Z550 91),Z1750,Z2692,Z3759⟩,⟨Z928,(R u101 Z1986 101),Z2896,Z3940⟩,⟨(R u21 Z1141 21),Z2325,(R u121 Z3132 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z189 u76 76),Z1520,Z2618,Z3519⟩,⟨(R Z670 u69 69),Z1808,Z2790,Z3825⟩,⟨(R u91 Z980 91),Z2028,(R u57 Z2922 57),Z4069⟩,⟨Z1202,(R u106 Z2372 106),(R Z3207 u122 122),Z1202⟩⟩,⟨⟨(R Z352 u69 69),Z1545,Z2652,Z3614⟩,⟨Z763,(R u108 Z1853 108),Z2815,Z3868⟩,⟨(R Z1037 u92 92),(R u121 (R u106 Z2096 106) 121),(R (R u121 Z2945 121) u122 122),Z4131⟩,⟨Z1227,Z2398,Z3292,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),Z2414,Z3297⟩,⟨Z403,Z1552,Z2657,Z3632⟩,⟨Z777,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2837,Z3877⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 (R u106 Z2156 106) 108),(R u57 Z2953 57),Z4138⟩⟩,⟨⟨Z88,(R (R Z1340 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3319⟩,⟨(R u106 Z492 106),(R (R Z1654 u92 92) u95 95),Z2680,Z3716⟩,⟨Z898,(R u101 Z1941 101),Z2872,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),(R u108 (R u106 Z2252 106) 108),(R u121 (R u91 Z3041 91) 121),(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R u85 Z1482 85),Z2583,Z3458⟩,⟨(R Z560 u76 76),(R u106 Z1758 106),Z2753,Z3764⟩,⟨Z936,(R u101 Z1997 101),Z2906,Z3954⟩,⟨(R u85 Z1167 85),Z2343,(R u121 Z3150 121),(R u85 Z1167 85)⟩⟩,⟨⟨Z285,Z1532,Z2639,Z3545⟩,⟨Z694,(R Z1817 u97 97),Z2796,Z3830⟩,⟨(R u28 Z994 28),Z2043,(R u57 Z2929 57),Z4076⟩,⟨Z1215,Z2383,(R Z3233 u64 64),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1280 121),Z2425,Z3302⟩,⟨(R u1 Z408 1),Z1569,Z2661,Z3654⟩,⟨Z787,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2841,Z3882⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2185,(R u57 Z3001 57),Z4145⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R u91 Z1390 91) u92 92) u95 95),(R u108 Z2468 108),Z3325⟩,⟨(R u106 Z504 106),(R Z1658 u92 92),Z2684,Z3722⟩,⟨Z921,(R u37 Z1969 37),(R Z2884 u64 64),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u85 Z1112 85),(R u108 (R Z2274 u76 76) 108),(R (R Z3100 u92 92) u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨Z173,Z1507,(R Z2591 u122 122),Z3500⟩,⟨(R Z643 u5 5),Z1771,Z2767,Z3780⟩,⟨(R u91 Z967 91),Z2011,Z2910,Z3973⟩,⟨Z1182,(R Z2351 u42 42),(R Z3180 u64 64),Z1182⟩⟩,⟨⟨(R Z326 u5 5),Z1538,Z2645,Z3564⟩,⟨Z723,(R Z1839 u44 44),(R Z2803 u117 117),Z3859⟩,⟨(R u28 Z1006 28),Z2050,(R u121 Z2938 121),Z4106⟩,⟨Z1219,Z2388,Z3258,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1302 28),Z2430,Z3306⟩,⟨(R u65 Z443 65),(R u28 Z1607 28),Z2665,Z3661⟩,⟨Z805,(R u37 Z1910 37),Z2851,Z3886⟩,⟨(R u21 Z1080 21),(R Z2194 u44 44),(R u57 Z3013 57),Z4152⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1405 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3333⟩,⟨Z525,Z1728,Z2689,Z3742⟩,⟨Z925,(R u37 Z1974 37),Z2889,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u21 Z1132 21),(R u101 Z2310 101),(R u57 Z3112 57),(R u21 Z1132 21)⟩⟩,⟨⟨Z180,Z1516,Z2600,Z3510⟩,⟨Z660,Z1797,Z2771,Z3789⟩,⟨(R u91 Z971 91),Z2022,(R u57 Z2919 57),Z4046⟩,⟨Z1197,(R u106 Z2362 106),Z3204,Z1197⟩⟩,⟨⟨Z335,Z1542,Z2649,Z3598⟩,⟨Z748,(R Z1844 u44 44),Z2812,Z3863⟩,⟨Z1018,(R u57 Z2076 57),(R u121 Z2942 121),Z4112⟩,⟨Z1223,Z2392,(R Z3262 u95 95),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1336 u92 92) u122 122),Z2439,Z3310⟩,⟨Z459,(R Z1630 u64 64),Z2676,Z3670⟩,⟨Z817,(R u101 Z1934 101),Z2859,Z3909⟩,⟨(R u85 Z1103 85),Z2214,(R u121 Z3036 121),Z4165⟩⟩,⟨⟨(R u65 Z127 65),(R u28 (R (R Z1415 u12 12) u27 27) 28),Z2565,Z3388⟩,⟨(R u91 Z554 91),(R u106 Z1752 106),Z2693,Z3760⟩,⟨Z929,(R u101 Z1987 101),Z2898,Z3949⟩,⟨(R u21 Z1142 21),Z2329,(R u121 Z3137 121),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z191 u76 76),Z1521,Z2619,Z3521⟩,⟨Z671,Z1811,Z2791,Z3826⟩,⟨(R u91 Z982 91),Z2029,(R u57 Z2923 57),Z4070⟩,⟨Z1203,(R u106 Z2373 106),(R Z3209 u122 122),Z1203⟩⟩,⟨⟨Z378,Z1546,Z2653,Z3615⟩,⟨(R Z771 u95 95),(R u108 Z1858 108),Z2823,Z3873⟩,⟨(R Z1039 u92 92),(R u121 (R u106 Z2100 106) 121),(R u57 Z2947 57),Z4132⟩,⟨Z1228,Z2399,Z3293,Z1228⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
