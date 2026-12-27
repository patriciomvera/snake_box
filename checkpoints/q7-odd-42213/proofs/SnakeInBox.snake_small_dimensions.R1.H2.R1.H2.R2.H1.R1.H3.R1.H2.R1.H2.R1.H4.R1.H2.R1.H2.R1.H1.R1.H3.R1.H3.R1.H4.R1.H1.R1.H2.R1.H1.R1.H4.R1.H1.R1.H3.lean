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
private def s2739861 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11275165736) (lf 155653) (lf 155653)) (lf 1044931881915957412) (lf 131955422773452) (lf 17114833147)) (node (node (lf 95118293082253) (lf 786518) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 1585320401457348640) (lf 3522845)) (node (lf 10671546515) (lf 139100906021045) (lf 131957033582760) (lf 3440993)) (node (lf 53330676293649) (lf 12101532530700077023300) (lf 13577312605488510992464) (lf 15771762704))) (node (node (node (lf 4630585349) (lf 131953475846196) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 12618104422856248672278) (lf 1153060609606779068)) (node (node (lf 927837191354310790) (lf 17046683744) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550824083) (lf 130307497435301) (lf 3178801)) (node (lf 87421711769747) (lf 69823350956091) (lf 68727060930605) (lf 3211631)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 1007733) (lf 10469859356))) (node (node (node (lf 1543626759) (lf 139650862661696) (lf 1543626759) (lf 1543626759)) (lf 8707709976289488437388) (lf 12839366271999406604316) (lf 141304359002305)) (node (node (lf 1812127763) (lf 983147) (lf 1812127763) (lf 1812127763)) (lf 4362510377) (lf 9076870068535266394310) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 140750441808032) (lf 9298240007368015970476) (lf 3408249)) (node (lf 1026919682631073957) (lf 7449747535) (lf 2023603) (lf 126454441230366))) (node (node (node (lf 40133315338245) (lf 983107) (lf 40133315338245) (lf 40133315338245)) (lf 62125695672361) (lf 53332689936415) (lf 3416479)) (node (lf 1286293) (lf 68723570860085) (lf 66528037642341) (lf 3211601)) (node (lf 86441664369572614550765582) (lf 15369609413) (lf 140203907735759) (lf 3408255)) (node (lf 1035923583082487942) (lf 16040714383) (lf 8523817079) (lf 15435874339)))) (node (node (node (node (lf 548871) (lf 138549740404776) (lf 548871) (lf 548871)) (lf 1044931881915941000) (lf 5839151123) (lf 17114816699)) (node (node (lf 112711552835717) (lf 1925206) (lf 112711552835717) (lf 112711552835717)) (lf 106114751733905) (lf 1859683) (lf 3211559)) (node (lf 1319063) (lf 139101174472885) (lf 909419) (lf 3539297)) (node (lf 10805829777) (lf 12101532530700077006856) (lf 132507192107185) (lf 139647641436176))) (node (node (node (lf 78582687194285503361908741) (lf 12885450816) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315365933) (lf 104576584825608357357961242) (lf 14093884496544902529118)) (node (node (lf 82209907429036952849072136) (lf 131956697071716) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025196665124454420) (lf 1062975421309026468) (lf 3391797)) (node (lf 120407194820755) (lf 69823216607263) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 55528894341157) (lf 7315497029) (lf 974947) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 1597526) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 16980353229) (lf 141304291885248)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 171528109326376) (lf 9076870067985174806694) (lf 3375433)) (node (lf 121508719730843) (lf 581699) (lf 62129856897103) (lf 3506553)) (node (lf 1368103) (lf 7449862223) (lf 1859795) (lf 10604183582))) (node (node (node (lf 9731907719) (lf 17046683715) (lf 9731907719) (lf 9731907719)) (lf 62126769446929) (lf 69825364418639) (lf 3260681)) (node (lf 10537312389) (lf 68723839311917) (lf 66527500738601) (lf 3424599)) (node (lf 999887088878043278) (lf 1630279) (lf 140203773452463) (lf 85771570872336)) (node (lf 3288670245) (lf 53331750395977) (lf 8523800663) (lf 983075)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 1728709) (lf 14020088513050675347516)) (node (node (lf 87420906365063) (lf 17046683734) (lf 87420906365063) (lf 87420906365063)) (lf 8855234388183685070992) (lf 1053968771944571074) (lf 3375401)) (node (lf 87970997764232) (lf 103915996946589) (lf 1958123) (lf 3359079)) (node (lf 12953329821) (lf 1679555) (lf 141303419314353) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 12885688384) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 9224371956933029675162) (lf 14093884494345342271550)) (node (node (lf 7674566190327676371080) (lf 15435915366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 61029942616103) (lf 3391803)) (node (lf 981886983952621714) (lf 106115557105825) (lf 132507057823917) (lf 3441009)) (node (lf 125905692598437) (lf 14027432077) (lf 1007699) (lf 98966650126366))) (node (node (node (lf 10134610055) (lf 15302418532) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 1826911) (lf 3187075)) (node (node (lf 1243008891726479364) (lf 139654083887216) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 4228341787) (lf 57731273498697) (lf 3162443)) (node (lf 8117414157133615939732) (lf 1630403) (lf 69826438291535) (lf 3375485)) (node (lf 127005338443943) (lf 14966989007) (lf 8389599349) (lf 12080021539))) (node (node (node (lf 11342520453) (lf 15301640264) (lf 11342520453) (lf 11342520453)) (lf 106114751783081) (lf 140202699514015) (lf 3178773)) (node (lf 47830836371475) (lf 68723570810909) (lf 62129453998121) (lf 3440987)) (node (lf 35736342749213) (lf 56629748359175) (lf 9372026984762365821102) (lf 98965710602256)) (node (lf 92919941079177) (lf 53331750363153) (lf 2023655) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 47834326425623) (lf 141304224522429)) (node (node (lf 96217938911367) (lf 1925216) (lf 96217938911367) (lf 96217938911367)) (lf 12550840499) (lf 107598678058756990325784612) (lf 3244331)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 68727060930661) (lf 3178861)) (node (lf 319523) (lf 1794255) (lf 9445818464107209818288) (lf 10469687324))) (node (node (node (lf 11074183301) (lf 15772155968) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 68725718605853) (lf 1153061709118554334)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16510238870) (lf 108203214782563847118569510) (lf 3375425)) (node (lf 51129505521685) (lf 106115489988768) (lf 139104127590605) (lf 3391859)) (node (lf 125906229502117) (lf 15906480269) (lf 111830139851395718072385586) (lf 10603790366))) (node (node (node (lf 13355901063) (lf 1597547) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 53332690001999) (lf 3293443)) (node (lf 10537312403) (lf 16845873339) (lf 62129454243881) (lf 3293515)) (node (lf 34636831121431) (lf 55530505183301) (lf 110621361574202983892762670) (lf 3506557)) (node (lf 11745419399) (lf 16040714439) (lf 8389566517) (lf 589859))) (node (node (node (lf 24740152582149) (lf 16107044936) (lf 24740152582149) (lf 24740152582149)) (lf 132504104607919) (lf 53332690051105) (lf 3277079)) (node (lf 1237139) (lf 106115557187765) (lf 132506789404841) (lf 3342685)) (node (lf 53330676293663) (lf 113263053914246) (lf 62129856913457) (lf 9664380944)) (node (lf 128104447402121) (lf 101553901283135817486237712) (lf 8389615707) (lf 11274993704))))) (node (node (node (node (node (lf 286725) (lf 15771959336) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 114912791199888) (lf 16980599003)) (node (node (lf 112710479126669) (lf 15301640278) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 12986944728738600452128) (lf 3359007)) (node (lf 10671546503) (lf 139100906021021) (lf 131957033566376) (lf 3473761)) (node (lf 10805829789) (lf 12101424440460528091144) (lf 13577312605488510992432) (lf 131951059927056))) (node (node (node (lf 2483134469) (lf 12080578612) (lf 2483134469) (lf 2483134469)) (lf 4094042157) (lf 12618104419007622332438) (lf 1139548160517701820)) (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 1062977070778040516) (lf 3211569)) (node (lf 102815008792731) (lf 69823350956079) (lf 62129722466349) (lf 3244399)) (node (lf 29139809902597) (lf 6241787981) (lf 958563) (lf 15771861020))) (node (node (node (lf 2617368583) (lf 589891) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 12839492372788972978204) (lf 141304358904001)) (node (node (lf 3422740499) (lf 1925240) (lf 3422740499) (lf 3422740499)) (lf 8120705077) (lf 9076870068535266394278) (lf 3547567)) (node (lf 85837127663780156267462668) (lf 1153027620096835744) (lf 9298226494919463764140) (lf 3424633)) (node (lf 1026915284316102788) (lf 6375989319) (lf 2056419) (lf 10604077086))) (node (node (node (lf 40134925950981) (lf 1597560) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 69825498701855) (lf 3522821)) (node (lf 12147925125) (lf 68723570860061) (lf 62129454227529) (lf 3293521)) (node (lf 87421577519247) (lf 13758931077) (lf 140203907735727) (lf 3441023)) (node (lf 1384489) (lf 1712209) (lf 8121147495) (lf 876579)))) (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 368675) (lf 1794259) (lf 2072701)) (node (node (lf 112711552966797) (lf 16107044950) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607913) (lf 6913040483) (lf 3227943)) (node (lf 1237129) (lf 106115557073053) (lf 876643) (lf 3309923)) (node (lf 12953329823) (lf 647235) (lf 141303419363561) (lf 86871887822876))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 7315234829) (lf 14967087323) (lf 14093884496544902529086)) (node (node (lf 97316511015053) (lf 15301804132) (lf 97316511015053) (lf 97316511015053)) (lf 103366241173668) (lf 1062977070777794724) (lf 3506485)) (node (lf 120409073901723) (lf 1581121) (lf 110016824881924623630434348) (lf 3342703)) (node (lf 55528894275589) (lf 7315628109) (lf 974931) (lf 139648446742556))) (node (node (node (lf 10134560903) (lf 786499) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 14832738461) (lf 141304291786944)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 1531963) (lf 1908841) (lf 3424585)) (node (lf 121508719730829) (lf 680003) (lf 62129856897071) (lf 3539321)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 1859763) (lf 138549069316126))) (node (node (node (lf 11342520455) (lf 17047249022) (lf 11342520455) (lf 11342520455)) (lf 91880723694654925561987088) (lf 52232641437727) (lf 3326221)) (node (lf 12147990677) (lf 68723839311901) (lf 57731139051561) (lf 3473751)) (node (lf 999887088878010510) (lf 47834058006599) (lf 131407143362735) (lf 86871082516496)) (node (lf 3288670217) (lf 62127843418185) (lf 7986798679) (lf 16912449571)))) (node (node (node (node (lf 1204357) (lf 12080185396) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 1810629) (lf 14020088513050675216444)) (node (node (lf 113809185431687) (lf 15301640288) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 1876069) (lf 3522857)) (node (lf 1269787) (lf 139100905971885) (lf 1925347) (lf 3424615)) (node (lf 106113677893777) (lf 1794253) (lf 9445818464107210014928) (lf 105563585773596))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 1810525) (lf 9445881521099734106334)) (node (node (lf 7674638247921714299016) (lf 15772467302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241058964) (lf 108203214782563847118798918) (lf 3178813)) (node (lf 1286173) (lf 141300197728433) (lf 139104396091597) (lf 3457393)) (node (lf 99517145063557) (lf 13758931085) (lf 1007667) (lf 105563719991326))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 53332690034775) (lf 3195139)) (node (node (lf 10537312403) (lf 16912449656) (lf 10537312403) (lf 10537312403)) (lf 94905178124558541550665754) (lf 57731273498665) (lf 3195211)) (node (lf 8117414157133615939724) (lf 1728707) (lf 69826438291503) (lf 3391869)) (node (lf 11342766215) (lf 16040730831) (lf 8121131109) (lf 12885426211))) (node (node (node (lf 11342585993) (lf 15435874376) (lf 11342585993) (lf 11342585993)) (lf 97318524493969) (lf 139652943790286) (lf 3277077)) (node (lf 47830836371463) (lf 68723570745373) (lf 66527500509225) (lf 3490139)) (node (lf 53328528793629) (lf 56630687948871) (lf 9372022478413690945710) (lf 105562780467216)) (node (lf 128104447402149) (lf 62127843385361) (lf 1693419988264583272) (lf 11274838056)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 52232641372183) (lf 139104127525053)) (node (node (lf 113811198828687) (lf 16107044960) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 107598678076773038304034852) (lf 3260715)) (node (lf 50029725442067) (lf 9298023808194401697964) (lf 62129722662989) (lf 3195245)) (node (lf 417827) (lf 1925327) (lf 9445818464106941382832) (lf 10469769244))) (node (node (node (lf 13221798021) (lf 131954281152576) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 68725987057741) (lf 1153061708850118878)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 135251876954262) (lf 131407277777063) (lf 3408193)) (node (lf 51129505521677) (lf 140750441906352) (lf 139104127590573) (lf 3309941)) (node (lf 125905692565637) (lf 1695823) (lf 2056439) (lf 10603905054))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 1071953480082833550) (lf 69825498701911) (lf 3326211)) (node (lf 12147925139) (lf 1126003273486450842) (lf 66527500755017) (lf 3342667)) (node (lf 34636696838159) (lf 42336097181701) (lf 140203907735783) (lf 3539325)) (node (lf 15503581351) (lf 13893165199) (lf 7852564533) (lf 704547))) (node (node (node (lf 9887797121270329483268) (lf 983112) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849681) (lf 53332689952801) (lf 3326231)) (node (lf 10671546503) (lf 106115557187741) (lf 132506789388457) (lf 3318163)) (node (lf 35736342732817) (lf 126457193447558) (lf 62129856716849) (lf 9664462864)) (node (lf 97318121808009) (lf 101553901350691461298487312) (lf 8389615675) (lf 11275075624))))) (node (node (node (node (node (lf 155655) (lf 131952670539816) (lf 155655) (lf 155655)) (lf 1044928033423917192) (lf 1728595) (lf 16980598971)) (node (node (lf 95118293049477) (lf 15435874390) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607917) (lf 1585320401457250336) (lf 3440927)) (node (lf 1237141) (lf 106115557138605) (lf 1925227) (lf 3490145)) (node (lf 88521357631633) (lf 12101532526851584983048) (lf 13577312605488242360368) (lf 9664659472))) (node (node (node (lf 4630618117) (lf 138550545711156) (lf 4630618117) (lf 4630618117)) (lf 7315267629) (lf 12618104422856248573974) (lf 1153060608667254972)) (node (node (lf 26940249612297) (lf 15301697636) (lf 26940249612297) (lf 26940249612297)) (lf 3557187621) (lf 1062977070778040484) (lf 3244337)) (node (lf 120407194837147) (lf 69823350956063) (lf 68726792429645) (lf 3260783)) (node (lf 55528894308389) (lf 7315529805) (lf 958547) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 1597512) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 16980353243) (lf 141304224686273)) (node (node (lf 82814444134824463330082835) (lf 16912449643) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8120606761) (lf 9076843046387410583718) (lf 3178821)) (node (lf 85837127663781805736230924) (lf 1597507) (lf 1957999) (lf 3449251)) (node (lf 1026919682362613892) (lf 7449731143) (lf 2056403) (lf 15771877406))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446953) (lf 69825364451415) (lf 3547567)) (node (lf 1220741) (lf 35738221977629) (lf 62129454227497) (lf 3359063)) (node (lf 720663361889681550) (lf 15369543813) (lf 132507191861423) (lf 3506559)) (node (lf 26940786663461) (lf 53331750412361) (lf 8121147479) (lf 1925155)))) (node (node (node (node (lf 548883) (lf 105565196386356) (lf 548883) (lf 548883)) (lf 483373) (lf 1728659) (lf 68727732019261)) (node (node (lf 918828891648401540) (lf 983126) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030800529) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 1319061) (lf 139101174472877) (lf 1007723) (lf 3391845)) (node (lf 106113677910161) (lf 12175328519692063703106) (lf 141303419363537) (lf 10469269532))) (node (node (node (lf 10000343173) (lf 12885491776) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 14832853147) (lf 14093884496544902398014)) (node (node (lf 97316510998665) (lf 138553766936676) (lf 97316510998665) (lf 97316510998665)) (lf 103366241173652) (lf 1892455) (lf 3522869)) (node (lf 981886983952629915) (lf 35738221944865) (lf 139104396091621) (lf 3375473)) (node (lf 99517413531813) (lf 7315496973) (lf 974899) (lf 10603487262))) (node (node (node (lf 11208302727) (lf 1597536) (lf 11208302727) (lf 11208302727)) (lf 7449468943) (lf 16980353181) (lf 141304157569216)) (node (node (lf 29139004465171) (lf 16107110512) (lf 29139004465171) (lf 29139004465171)) (lf 4228358203) (lf 62129454243941) (lf 3457353)) (node (lf 6936696433977169445004) (lf 811075) (lf 69826572574799) (lf 3187075)) (node (lf 11745435815) (lf 100949364644900102929432590) (lf 1728691) (lf 139648580960286))) (node (node (node (lf 9731907717) (lf 704584) (lf 9731907717) (lf 9731907717)) (lf 91882494582086001678942224) (lf 69825364418591) (lf 3522833)) (node (lf 12147925125) (lf 33538661785629) (lf 66528037642313) (lf 3490135)) (node (lf 999886538786652302) (lf 56630687899719) (lf 140203773255855) (lf 9663963152)) (node (lf 89464347790445215167578120) (lf 53331750395921) (lf 17114783975) (lf 17046683683)))) (node (node (node (node (lf 1597573) (lf 12080300084) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 120960373522580) (lf 14020088513050138345532)) (node (node (lf 96217938927759) (lf 15435874400) (lf 96217938927759) (lf 96217938927759)) (lf 3959857203) (lf 107598678076773038304280644) (lf 3162411)) (node (lf 17044376608787) (lf 139100905971869) (lf 2056427) (lf 3457383)) (node (lf 12953329809) (lf 1925325) (lf 9445818464107210014896) (lf 13087506460))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 68725987057755) (lf 1153061709118619886)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11946737814) (lf 108203214782563847118798886) (lf 3277117)) (node (lf 33537319477275) (lf 141300197728417) (lf 139104396091565) (lf 3482023)) (node (lf 125906229469349) (lf 15906611405) (lf 811091) (lf 10603749406))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 69825498701915) (lf 3227907)) (node (node (lf 12147925139) (lf 17046683768) (lf 12147925139) (lf 12147925139)) (lf 12685107379) (lf 66528037642343) (lf 3244363)) (node (lf 8117414157133615890572) (lf 1859779) (lf 110620845065368920025317422) (lf 3416479)) (node (lf 15503532199) (lf 14027448463) (lf 8121131061) (lf 548899))) (node (node (node (lf 756683911430455428) (lf 876616) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030849705) (lf 122610177917086) (lf 3162391)) (node (lf 1252017190627065862) (lf 95507501207548606221221916) (lf 132506789404901) (lf 3178845)) (node (lf 35736342749201) (lf 47834057990151) (lf 1974385) (lf 13087408144)) (node (lf 97318121824393) (lf 62128917192721) (lf 2056315) (lf 13087604776)))) (node (node (node (node (lf 106662426886276) (lf 12080472116) (lf 106662426886276) (lf 106662426886276)) (lf 128655344124076) (lf 12618104422856248672326) (lf 1153060609606910172)) (node (node (lf 927828394321764486) (lf 983136) (lf 927828394321764486) (lf 927828394321764486)) (lf 1532083) (lf 130307766132933) (lf 3309867)) (node (lf 32437673615379) (lf 9298023808194401632412) (lf 62129722662957) (lf 3260781)) (node (lf 811043) (lf 1794243) (lf 9445818463007429755056) (lf 125354795368476))) (node (node (node (lf 7231862348606289805445) (lf 12885884992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 53332555702301) (lf 1148555360443678942)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 16510140566) (lf 128108608413863) (lf 3473729)) (node (lf 51131384602653) (lf 140750441906336) (lf 130307497500845) (lf 3252619)) (node (lf 125906229436549) (lf 5436465223) (lf 2023651) (lf 10603986974))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 53332690001951) (lf 3350935)) (node (lf 10537312389) (lf 1548349) (lf 66527500754985) (lf 3359055)) (node (lf 86441664369572614550798358) (lf 55530236715013) (lf 132507192058063) (lf 3359103)) (node (lf 127005338427527) (lf 16040845519) (lf 13724936103172250566708) (lf 786467))) (node (node (node (lf 86321394720901) (lf 16912449608) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 1585320401457348688) (lf 3326235)) (node (lf 1302679) (lf 139101174472891) (lf 131957033582820) (lf 3375457)) (node (lf 53328528777233) (lf 44535120453701) (lf 62129722695729) (lf 125353990062096)) (node (lf 128104984289445) (lf 132505178595473) (lf 8523833435) (lf 125355600674856))))) (node (node (node (node (node (lf 286727) (lf 11275272232) (lf 286727) (lf 286727)) (lf 1044931881915957384) (lf 6107619411) (lf 17114816731)) (node (node (lf 112710479093893) (lf 876630) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833297) (lf 1585320401323032608) (lf 3522847)) (node (lf 10805764233) (lf 106115557138589) (lf 893035) (lf 3514795)) (node (lf 106113677910173) (lf 12101532530700077023240) (lf 13577312604388730732592) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 4094009381) (lf 8255152219) (lf 2089087)) (node (node (lf 82209907356971112272592904) (lf 15772450916) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3557072917) (lf 1044961022799544484) (lf 3375413)) (node (lf 102815008776339) (lf 69823216705567) (lf 68726792429613) (lf 3285391)) (node (lf 55528088969221) (lf 6241755205) (lf 1007735) (lf 10469965852))) (node (node (node (lf 4764917767) (lf 704579) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 14832853149) (lf 141304291885296)) (node (node (lf 10134659219) (lf 16913358972) (lf 10134659219) (lf 10134659219)) (lf 8120705065) (lf 9076870068535266164902) (lf 3227973)) (node (lf 103914386186381) (lf 565315) (lf 69826572574823) (lf 3473785)) (node (lf 1026919682631049348) (lf 5302181903) (lf 2056371) (lf 131951999451166))) (node (node (node (lf 9740061023700435124228) (lf 16913031292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695639569) (lf 52232909938719) (lf 3383707)) (node (lf 1482901) (lf 68723839311925) (lf 66527500738633) (lf 3408215)) (node (lf 999887088878043286) (lf 1026932878448541828) (lf 140203773452495) (lf 3539327)) (node (lf 2751782921) (lf 62127843434569) (lf 8523800679) (lf 16107044899)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 1810643) (lf 14020088513050675347548)) (node (node (lf 918828892453707908) (lf 16912449622) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607889) (lf 15504023779) (lf 3326247)) (node (lf 1319049) (lf 139101174472861) (lf 1941739) (lf 3424613)) (node (lf 10805813393) (lf 1695949) (lf 141303419314385) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 12885606464) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 14967070875) (lf 14093884496544365527102)) (node (node (lf 6493974569610265067656) (lf 139653278580836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 99517749035156) (lf 61029942616135) (lf 3326265)) (node (lf 981886983818403986) (lf 11806208975238779502624) (lf 132507057823949) (lf 3408241)) (node (lf 95119098552453) (lf 15906513101) (lf 1007715) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 15301640259) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 1135028616763637916) (lf 3162371)) (node (node (lf 29139004465157) (lf 138554572243056) (lf 29139004465157) (lf 29139004465157)) (lf 4094124083) (lf 66527500755045) (lf 3490121)) (node (lf 8117288054694580748428) (lf 1614019) (lf 69826572574767) (lf 3219847)) (node (lf 96218610196615) (lf 14027448519) (lf 1126035161941164210) (lf 11274616867))) (node (node (node (lf 92918464454789) (lf 786504) (lf 92918464454789) (lf 92918464454789)) (lf 91882494649641645491191824) (lf 140202699612319) (lf 3490067)) (node (lf 1237015) (lf 68723570810925) (lf 66528037642281) (lf 3359067)) (node (lf 1318945) (lf 47833655336967) (lf 8855513644349823500462) (lf 92368640737296)) (node (lf 97318121824421) (lf 62128917192777) (lf 2089207) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 12080382004) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 52232641470535) (lf 14020088509751603462204)) (node (node (lf 113810124972175) (lf 876640) (lf 113810124972175) (lf 113810124972175)) (lf 1482931) (lf 107598678076773038304280612) (lf 3195179)) (node (lf 32437673631771) (lf 139100905906333) (lf 1941613) (lf 3506535)) (node (lf 303139) (lf 1695939) (lf 8892402629997261095088) (lf 10469572636))) (node (node (node (lf 13221601413) (lf 12885778496) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 53332555816989) (lf 1153061709118619870)) (node (node (lf 7674638256168252850312) (lf 15436021862) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16510238886) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 51129237069845) (lf 141300197630113) (lf 132507057627309) (lf 3359091)) (node (lf 125905424130181) (lf 14832738445) (lf 679987) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 1925187) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 53332690034719) (lf 3252619)) (node (node (lf 1220755) (lf 139654889193596) (lf 1220755) (lf 1220755)) (lf 12685107355) (lf 62129454243913) (lf 3260747)) (node (lf 1302559) (lf 1613893) (lf 110621361578709332567638062) (lf 3441021)) (node (lf 127004935774343) (lf 14966972615) (lf 8389566565) (lf 1597475))) (node (node (node (lf 1155085) (lf 1925192) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 53332690051153) (lf 3211543)) (node (lf 10671546515) (lf 95509714830349899919622172) (lf 128108608659625) (lf 3195229)) (node (lf 53328528793617) (lf 56630687883271) (lf 62129856946257) (lf 9664266256)) (node (lf 128104984289447) (lf 101553310987325458780586000) (lf 8523849851) (lf 11274879016)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 12617996332616565440534) (lf 1153060609606910140)) (node (node (lf 927837190414786694) (lf 16912449632) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466515) (lf 128108474179749) (lf 3326251)) (node (lf 10404369013426501148690) (lf 9298010295745849426076) (lf 68727060930637) (lf 3309933)) (node (lf 1351717) (lf 1925339) (lf 974965) (lf 126454307012636))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 1812111379) (lf 16108052592) (lf 1812111379) (lf 1812111379)) (lf 135251876954262) (lf 131407143297191) (lf 3506497)) (node (lf 85837127537679366701088780) (lf 1153027620096835744) (lf 8855504637150434525356) (lf 3375481)) (node (lf 810742502202318980) (lf 6376005711) (lf 2023635) (lf 125354929586206))) (node (node (node (lf 40134925950983) (lf 16107724912) (lf 40134925950983) (lf 40134925950983)) (lf 62125695688745) (lf 69825498701903) (lf 3391749)) (node (lf 12147990677) (lf 33539064504349) (lf 57731273269289) (lf 3178833)) (node (lf 86441664369572614550798350) (lf 11953940561512599404548) (lf 132507192058031) (lf 3383707)) (node (lf 15503515783) (lf 14966972559) (lf 2023543) (lf 15301640227))) (node (node (node (lf 95117487743109) (lf 17046683720) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 12986944728738600452128) (lf 3391773)) (node (lf 1237127) (lf 103916399665309) (lf 128108541542568) (lf 3408225)) (node (lf 53330676293661) (lf 44535120453641) (lf 62129722499121) (lf 126453501706256)) (node (lf 792726454291169416) (lf 132505178579089) (lf 8523833403) (lf 126455112319016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf246cc36d0839 0xae215ac2b50b82 0x17dc31642bd852e 0x16ac2d8862c91b7) (w 0x1c363aa870c91bb 0x107e21285ab083d 0x107a212c3b30119 0xc1c15648df88ba)) (q (w 0x238e3af86e491c3 0x239e20f88e58d92 0x23a61b684df070a 0x1bfc475c7550ea5) (w 0x23be0fa833891db 0x130a478c259013d 0x18aa479c5c10b96 0xb5c09848f58a8e))) (q (q (w 0x108247bc14f02aa 0x187247cc5ad0b6e 0x1d7c3ae48fb8c02 0x1cba47fc75111fb) (w 0xa74097490191d6 0x1d5433f4903853e 0x1d7c39f467f8dfe 0x190431049058eba)) (q (w 0x14b447d49078c02 0x20fc420883b1066 0x242e3a786d29213 0x1ef238ec7270e39) (w 0x1804310490d8316 0x24461848906921f 0x1d74489c75f0df9 0x16e248bc485122b)))) (q (q (q (w 0x161239bc6670e6e 0x190441e491989aa 0x1baa48dc8d311aa 0x18d248ec7150e6a) (w 0x17bc15c491f8ab6 0x244e48986e49243 0x1c1c3824923883a 0x24962d886288e0b)) (q (w 0x62c0b24927883a 0x24ae300861e9253 0x6b40da88a70439 0x24be3af86b8925b) (w 0x1e2a498c4cf1125 0x19dc07a49338322 0x24d60c181648cef 0x87249bc0e70f21))) (q (q (w 0x19fc243493984fa 0x39c3f7413f827e 0x24ee07388128cff 0x1c44396c75f0e59) (w 0x24fe0738822927b 0x209a4a0c52d0c49 0x39c410494381ce 0x1a7437d86d8928b)) (q (w 0xab24a3c20f071a 0x249a4a4c0db0536 0xcea1e3c3c70796 0xc2431043cb8516) (w 0x252e0c58340924f 0x1a7e107865d0d3d 0xae24a6c1d30569 0xc54310494f853e))))) (q (q (q (q (w 0x254e2f488d492a3 0x24da4aac6050439 0xa5c156493781c2 0x19ee32e867a92af) (w 0x72354c7550d51 0x17c4263486390c6 0xab24adc1d512b3 0x257e075895d862a)) (q (w 0x1d724b0c1cd0569 0x1d143a1492f925e 0x25963af871092c7 0xaea4b3c5fd0c59) (w 0xaea4b4c5bf0b9a 0x1a74107496b8bde 0x1cb6396875c8d3b 0x10824b6c28b0681))) (q (q (w 0x199c372875d11ba 0x72333c4850dfa 0x8e42ca475d8f6e 0x257614b895c8f6f) (w 0x25be07f80f90039 0x25ba333c45b0ccd 0xc3c1a1496f90d6 0x1d143ab49718322)) (q (w 0x25d621f861292e7 0x18424bbc4330c25 0x93c19c48ff91fe 0x25ee217847292f3) (w 0x15541c6890b0e41 0x1ba63a286e89217 0x1b2a4bec41d0ec6 0x25fe38086cb8e8a)))) (q (q (q (w 0x260e2428981870e 0x128c25382390a81 0x261e189821c930b 0x261a4c4c4330829) (w 0x171c31e49878602 0x19843a986129317 0x1d4e47686128cc3 0xd944c2498d890e)) (q (w 0x264639e86d4931f 0xaba4c9c5af092d 0x116c20e4995852e 0xc5c10e49978bd2) (w 0x245431643038606 0xc5e1928463090a 0x32232dc65d0cb5 0xa742e7465d8536))) (q (q (w 0x1bb638386ec9333 0x121a4cdc29d0439 0x248c240499d91da 0xf3c29b83a09247) (w 0x14de1a8859b0b2a 0x12024cfc7530901 0x182410e49a19226 0x269629086109347)) (q (w 0xd02367c7070d9d 0xfd424249a7830e 0x195c32a800e9353 0x195e127833a8cab) (w 0x16542cd83af0a85 0x26ae09181668a87 0xae24d6c3a90c1d 0xaaa4d7c1db1336)))))) (q (q (q (q (q (w 0x199434949b1852e 0x26ce0e8821c8d27 0x26d61f784f1070d 0x1ab24dbc12302a5) (w 0xa2419c46658cca 0x26e61ab84a68d5b 0x83a4ddc3ef0701 0x7543fb46998d32)) (q (w 0x1b5636a838c937b 0x8724dfc2f90439 0x1e4c17fc31105fe 0x1cd439943119072) (w 0x18f24e0c7030e67 0x49421849c388a2 0xab24e2c60708de 0x8d415649c78072))) (q (q (w 0x1b3639a86cc9393 0x2e24e5c07d02a9 0x14ec25249cd8802 0x16ce2d9862c939f) (w 0x193e328864f001d 0xaf2328c0ef083d 0x14544d149d181de 0x116c4d089969347)) (q (w 0x274e30086349343 0x5424eac365094d 0x244c24249d78242 0x116c40549d9883e) (w 0xa7c2e749db8ff2 0x48406449dd881a 0xa7c4f0c0d913bf 0x7543f849e3881a)))) (q (q (q (w 0x2dc041840093cb 0x26d24f3c18f015e 0x1b405849b591ca 0x27ae077811093d3) (w 0x2dc05783b10801 0x27be03980b693db 0x267a4f8c05d070d 0x27ce2ec82f102e6)) (q (w 0x18424fac5190c1d 0x11f24fbc52105de 0x244c23e49f987d2 0x27f612a80ae93f7) (w 0xc6a4f4c07d13d1 0x95404f431b85ae 0x27fe1788792813f 0x280607e898b1241))) (q (q (w 0x27ba4dfc305137d 0x1cb42c149ef851a 0xc943164a038c52 0x9540504a0588da) (w 0x28260b780b8940f 0x108c505c5b50965 0xcf413b89be941b 0x8b41554a0f8682)) (q (w 0x2846119861f0b8e 0x26c2509c09b02d1 0x285614b89c7938e 0x18a250bc095016d) (w 0x4644a34a198a8e 0x1cb42c24117822e 0x17c415b472d8c52 0x87250ec2971437))))) (q (q (q (q (w 0x231c4df4a1f8ad2 0xc2c10e4a218612 0x70c1554a2385f6 0xada512c2130532) (w 0x16c15d4a27852e 0x67c1594a2980b2 0x15c61ec85709457 0x28b62a88553128d)) (q (w 0x130a517c5b5096d 0x1d143984a31891e 0x28d62e682b89467 0xd0413c8a230679) (w 0x28e62a284b8946f 0x1c3a51dc0e7055d 0x17dc396470f8e8a 0x1c5639a87148e5b))) (q (q (w 0x93c39ac0ff03c1 0x184251ec2b70572 0xda42644a3f8a32 0x12ec15b4a418a8a) (w 0x39c1564a438c6a 0x291e04a825a948b 0xada524c5c70559 0x25cc3a14a4b83b6)) (q (w 0x17dc4b9c5f30c26 0x238c39f4a4d8ba2 0xdb42f9841f149f 0x241648285f294a3) (w 0x294e2f98a4f0841 0x17ca16dc12305b5 0x17bc15b4a558e7e 0x178448288da94af)))) (q (q (q (w 0x296e1ab849894b3 0x107252ec12302a1 0x1d7c3728711145e 0x1b961b685f30e7e) (w 0x21ca388c2971489 0x187a52fc4f309ba 0x293c2f94a618a5a 0x29962e582aa94c7)) (q (w 0xaba533c3f30711 0xa6c1574a698b96 0x196e32d800e94d7 0xe22536c2330951) (w 0x9e44df4a6f80ca 0x13bc27488a894e3 0x29d60ef82ba94e7 0x281253bc36d0971))) (q (q (w 0x6f41574a798bd2 0x29f62a2863494f7 0x18d453fc257056d 0x18c2540c5ef0c02) (w 0x24be2a3832f125e 0x12d2541c5bb0579 0x17c45254a858916 0x2a262f882bc950f)) (q (w 0x1d0a4e4c9c9055d 0x72415a47439466 0x160e2a385829467 0xaf2515c2dd1455) (w 0x1b0c3604a8b8bde 0xad412a816a8d83 0x2a3e12782b4951b 0x12da548c3f30b0d))))))) (q (q (q (q (q (q (w 0x17ac1b68a938916 0x2a5e02b82b6952b 0x2a6614b8a81130d 0x1c4a54dc9a30c69) (w 0xbf410e47138e8a 0x174452c4745861a 0x84410b831e94b3 0x1d1412989d2953b)) (q (w 0x2a862e38634953f 0xe1a547ca8f0681 0x1b0c3434aa391ca 0x23fe47f88da8d0f) (w 0x28124a9c5e512a5 0x158c4d14a058bee 0x1b1a552c63b0c6e 0x21e24c8c38d1322))) (q (q (w 0x2482553c4f309de 0xcf2554c29701fa 0xd0a538c34114e2 0x170c2544aab850a) (w 0x2abe184833c955b 0x18e631c85bb0c75 0x109231dc3e111e1 0x14c5034425806e)) (q (w 0x27e029809e91e3 0x15ba2b9c5110ae5 0xd54248456f8a22 0xde61a883788923) (w 0xdea1b3c34f06cd 0x143c29f437b86a2 0x150628785408a7f 0x23822b8c5110ae1)))) (q (q (q (w 0x141c29548e181be 0x14a628385288a57 0xd7a0e5c1990395 0x14242ab435f868e) (w 0x156628485588aaf 0x12322aac5090aa9 0x40c4a6448d8a16 0x27a60c789e88207)) (q (w 0x2362503c4d11529 0x179c47a48d98bd6 0x2ac62f0862c952b 0x2842502c5e91409) (w 0x17845264a118626 0x26be2f889ae949b 0xcf229bc2150a6d 0x16fc51a4ab3831a))) (q (q (w 0xf1e23483c6946b 0x27ca333c5e50ccd 0x17ac52849f3887e 0x2a7e1998a9e94a3) (w 0x290a497c5e7125d 0x14245164a438bde 0x196632c800e945b 0xa2007c653001d)) (q (w 0x198c01446538cbe 0x31633780c48053 0x83a32fc695041d 0x1a6c10746638d2e) (w 0xb4e35882d2841f 0xe32337c6d10719 0x1b5c1c646958da6 0x1a6e36c838c8d2f))))) (q (q (q (q (w 0xf321c6c6db0719 0x1bbc21443cd8dba 0x1b4637984288d63 0x1232214c6f10851) (w 0x1ce42dc448d8e16 0x177639d85dc8b73 0xf32341c75f0d05 0x1d7c35843cd8ebe)) (q (w 0x194e3aa86528d63 0x16e2169c75505a5 0x1c1c06245b98eaa 0x1b4638386d0818b) (w 0x19b2340c6c30d01 0x1b0c014466d8d86 0x19d63a686748053 0x19ba32fc74d0cbd))) (q (q (w 0x1d3c37b466f8e9a 0x1b4e3a7871a8d87 0x198a007c74f001d 0x1d3c34a46638e9e) (w 0x1a2e39e868a8d2b 0x1c92363c73d0d8d 0x1c9c33446d78e4e 0x83e393820e8cd3)) (q (w 0x1b8a34bc7270d2d 0x1bec32c46d98df6 0x1a6e37d869a8cb3 0x1a3a33ec6b70cf9) (w 0x1adc335468f8d6e 0x1abe35b86ae8cd7 0x7235bc85b0039 0xd4c00e4397872e)))) (q (q (q (w 0xd3e1a7801c86a7 0x7236dc7d70039 0xd1400e46dd90b2 0xd461a8801c868b) (w 0x721aac3550039 0xe7400e43918722 0x1b8e3fa801c873b 0x72377c8510039)) (q (w 0x20ac00e46f1908a 0x1bde433801c8de7 0x7237dc86b0039 0x212400e470790be) (w 0x1c6e42a801c8e17 0x72392c84d0039 0x1dd400e47279022 0x763ca801c8e73))) (q (q (w 0xe8200dc01b0741 0x641d04015802a 0xe860ce848c8033 0xf1a246c9af0569) (w 0x5e418b43c78bd2 0x1cee26d8a50862f 0x1cf607f80f90de5 0x70a3a6c5170951)) (q (w 0x1d3e15789c9005e 0x5400c801b10c5 0x1c3424b47559186 0x3fc07c834e8ebf) (w 0x3fc07c88628eeb 0x1f5e2eb8a3e8f2b 0x7543fac5f10989 0xa64298831c9023)))))) (q (q (q (q (q (w 0x29a415982af094a 0x1882415c4fb036a 0x212629f8845847a 0x2a42426c1b514d5) (w 0x206a428c2690a32 0x165242ac81306da 0x195242cc4f90ab6 0x108420f840906de)) (q (w 0x20842a3881a90b7 0x219e0d982ae90bf 0x139c457486b852e 0x13b443849af90fe) (w 0x74c1a94a3f89c2 0x212430e496992d2 0x17442e988ac9093 0x174c2ea881894a3))) (q (q (w 0x204c273881894d7 0x2ad647982b69523 0x7542f7855b09f2 0x3fc07c86e2956f) (w 0x3fc07c87269573 0x17cc3a185869577 0x268a3a1c4ed07e6 0x18d4261853103a2)) (q (w 0x123c2f6855b10b2 0x754261485989f6 0x2a7e54f8340957b 0xcf43a282770681) (w 0x2b061ab8414957f 0x2e254fca9f0679 0xe41554ac387c6 0x183a512ca250532)))) (q (q (q (w 0x1c3447584970b5e 0xfbc1c44ac58bae 0x2b2611c853e958f 0x187c31082ab076a) (w 0x2552565c5bb0b82 0x255631286210466 0x70a566c6010c6d 0xaac15680390472)) (q (w 0x2b3e31286210b8e 0x289614c8a250559 0x2b4614182770439 0xb6a4b3c45512cd) (w 0x2b443c24ad38532 0x24542404ad59186 0x13bc27288aa95af 0x2b6e0b7833c95b3))) (q (q (w 0x2d222ac4550901 0x2440b54add812e 0x10dc22a4adf90c6 0x2b861d9808e88ab) (w 0x18841da84450ea9 0x1bca571c6011256 0x2b9600a80190036 0x2b32573c07d0171)) (q (w 0x151c2594ae98c82 0xc9c3164aeb8916 0x67424b87de95db 0x1a1c0ae4aef832e) (w 0x18444624af18ece 0x1f5a579c5070a1a 0x1acc17a4af58bee 0x1ace01b836685eb))))) (q (q (q (q (w 0x17ec30943b38766 0x19044954af785c6 0x19bc38c852a95f3 0x190c19f47198a0e) (w 0x1b7e33786de95f7 0x185a57ec50b092d 0x63457d4aff8446 0x11e02384b695f7)) (q (w 0x91612382451509 0xf0e1e183c90965 0x11a1e4c30912ad 0xf9436a4047808a) (w 0x2c0e18489b09603 0x2c1615885c70c41 0x143628685090c51 0x2c1e31f86411075))) (q (q (w 0x2c1c420864511a1 0x20fc32188d69613 0x1252584cb09119e 0x156c31c4b0b8756) (w 0x178c2458046961b 0x2a4e2f18a92961f 0x184257ec50715f9 0xe1a588c5270446)) (q (w 0xec1a74b1387ca 0x149c4c98b10962b 0x6c00c86ee9623 0x89457f4b17802a) (w 0x2c662f18a8495ff 0x2b9258dc6cf0e91 0x67c24d4ae59072 0x1c8e3918554963b)))) (q (q (q (w 0x2c7e3c4828f11a1 0x1d1a315c5ff0c55 0xff405a4b218e2a 0x243a592c0971647) (w 0x2aac552490f8c7e 0x14a2555c643030e 0x155238fc69b0e3e 0x145c2ce4b278e56)) (q (w 0x157c0ed84c29653 0x5400c870a9657 0xe22596c8890036 0x2cbe242897f92fe) (w 0x2cc6300863f0c6d 0x18ba4c0c981090d 0x188a317c6310b4e 0x190c55246318c0a))) (q (q (w 0xa1413c8a9a9667 0x3ac4ab4a9b8c86 0x11243aa4b35860e 0x113c0c280b0966f) (w 0x2ce61cc809707fa 0x236a59dc6050c3d 0x17dc4cf4ad795ae 0xd9a59fc463167b)) (q (w 0x14642c34b41802a 0x2d161ec863c9687 0x12021f6c3ed090d 0x9e410e4b47887e) (w 0x25fc23e4b49850a 0x3ac076801c92ff 0x6c00c87069697 0x17e43074b4d917e)))))))) (q (q (q (q (q (q (q (w 0x2d2e06d8b4a969f 0x18a2248c5130921 0x18a248ac481122a 0x112447d4b518bee) (w 0x25405a4b538a66 0xbfc1564b5584f6 0xf0c2424b5781d6 0xf041de84b28787)) (q (w 0x155a1e1c3c316b3 0xac05a4b5b8e42 0x11842424b5d816e 0x16ac2d8897288c3) (w 0x2d7e4b185f292e7 0x12044cf87010b4e 0x1641eb837896c3 0x2d9622e87ae96c7))) (q (q (w 0x178c2f984db0fed 0x2da622e87f896cf 0x12045b5c7050e91 0x2d9e2d28b6696db) (w 0x12125b7c67901e9 0xac0474b7187e2 0x257a5b9c0b5016e 0x19fc156495f8b82)) (q (w 0x23625bac2a30b82 0x18a43ff8b778b62 0x9ec2cb85450abe 0x128424f88050ede) (w 0x1fe40e183ef07e2 0xf8c20a803b0fee 0x16fc24084850866 0x1cfc47e88e30bbe)))) (q (q (q (w 0x261c15787490e0a 0x17044018b750626 0x257c3c7817f0cfe 0x3bc15a43138546) (w 0x280a5bac1c912bf 0x280e2f385470bee 0x17ca5bcc5ef13a5 0x14b430e4b7b89b6)) (q (w 0x2a7e2f78a9e96fb 0xcf417e8b490681 0xd042f68a9a96ff 0x156c54d4b818ab6) (w 0xdb44c14b838bda 0x2e1e2d88420970b 0x244e24089130841 0x2d825c4c3f113b1))) (q (q (w 0x2e2e2ea843f05e2 0x2e362f98b6b0909 0x2e3e3fe84e11009 0x1d1419d858915f1) (w 0x27ca2c4c9d30ac6 0x6fa5c8c4630bee 0x190454f4b93861a 0x2e5632089d2953f)) (q (w 0x2dfa5cbc4ed0be5 0xfbc5c64b7f8c8a 0xfd42c34b9989da 0xa5c53d8ab89737) (w 0x118c2a3862e973b 0x136c3ff4b9f864a 0x1c443f74ba18fee 0x267c2d889129747))))) (q (q (q (q (w 0x117455487ae974b 0x2ea61dc8540974f 0x185a5d5c6431295 0x18ec31e499d933a) (w 0x2ebe4e481c2975b 0x2e9e3fc8ba713b5 0x2ec612a85f103c1 0x188a5d9c53b0c45)) (q (w 0x2ae40884bb58466 0x8c4148807d015a 0xce407080ad82aa 0x10525dbc191061e) (w 0xdc0988bb98816 0x2ae407e815502a2 0x25e415a810501f2 0x6441878bb7042e))) (q (q (w 0x12e25dbc44d0aea 0xdb42a38585127a 0x974141848d0ffe 0x24f615a81c91006) (w 0x151c39f89650971 0x17543ff85f306da 0xc2418687ef091a 0x7242f284ed1006)) (q (w 0x17543f74bbb856a 0x5f41168b991606 0x25e449e876f0522 0x3f415a8bbb0672) (w 0x13b41f785750316 0x19fc1e4493d8bca 0x190440549798fde 0x1dbc3d78abf127a)))) (q (q (q (w 0x2e640b7817d02e6 0x2ba249ec5e51006 0x11444ed8abf8bde 0x1fe44bc85d5127a) (w 0x1fdc5db878f100e 0x17943fc493d8ff6 0x2ede38089630be6 0x1b44e64bbb8ba2)) (q (w 0xce437183930476 0xae4141829f1206 0x25c0f085f1091a 0x59c15a805304aa) (w 0x1dbc3d780fd02d6 0x11440b7817d02e6 0x13b45dd847d090e 0x200c099843f100e))) (q (q (w 0x20243fb83ef0aea 0x2eb24e6c7fb127a 0xae456886470b8e 0x288c2f88339067a) (w 0x14c12a812303c2 0xad4401816b02ce 0x2eb45b487ae975b 0x11f25b4c7fb08a2)) (q (w 0xfbc2ba8b69176e 0x27343c781910ff6 0x13b449e88090ba2 0x11f25b4c7f7100e) (w 0x179422e85f316d6 0x2da407e87f90f5e 0x20242e887fb07de 0x1fdc40384ed127a)))))) (q (q (q (q (q (w 0xdac42d86d496d3 0x3bc55c841f003e 0x179440087f30f9e 0xc2c05683389003) (w 0xdb43ff848d03b6 0xad4088805d070e 0x2002056c1911006 0x1b3c05680fd16ca)) (q (w 0x17cc39f874911c6 0x10ec07087f90bca 0x15d45b48433086a 0x27343c787fb07de) (w 0x13b449e88090ba2 0x252a056c7f7100e 0x117459987af050a 0x20063fc845113b6))) (q (q (w 0x104c1b28b930c49 0x14b424784a3094a 0x139c26d87fd0ffe 0x1c044b185f30996) (w 0x17543b783f1090a 0x25e40b781950546 0x24f6403880316fe 0x27cc40585f5123d)) (q (w 0xaf43f7491f9722 0x136c3ff891f12f3 0x1ebc38089630be6 0x6440c584850f1e) (w 0x20242e8816f0212 0x1ffa48fc807127a 0x17dc26d880b1702 0x23ac4b186130be6)))) (q (q (q (w 0x10fc23e86ff0e02 0xcf416e8a370f1e 0x20242e88803123e 0xd0248fc807127a) (w 0x1dbc4e6c195051e 0x1fe42f2891f07e2 0x1fdc0568805100e 0x8f42cb491f8ff6)) (q (w 0x3f4314848d0a8a 0x136c3d788fd0ffe 0x29340b987510996 0xce416e899f0c26) (w 0x17dc2e88803087e 0x191440486431016 0x1dbc147819507c6 0x2b9c55c4b3387e2))) (q (q (w 0xa7c3714ae78216 0x288c15a82b903b2 0x44403688030672 0x2ccc3c780e115ce) (w 0xfc43b78195051e 0xce2599c80707c6 0x18a25b2c2850616 0x238c47e885b0e46)) (q (w 0x199c37e836b0652 0x199e2f2848513b2 0x163c2c682551569 0xce457380af1446) (w 0x5dc3b7828f00fa 0x3f400f87af0cce 0x1234077810b1572 0x1fcc3e78803095a))))) (q (q (q (q (w 0x190c40585f7100e 0x6445b286451012 0x1b3c4f8458d900a 0x17cc07787490222) (w 0x1ffc26d836d0e76 0x17440c880e10b1a 0x179459986451012 0x2e8a2c6c805100e)) (q (w 0x23ac30982dd05e2 0x1e3c21f847d0dfe 0x17442fb8b330b1a 0x191432188091016) (w 0x201c3fc85e5123e 0x1fec3fb80ad100a 0x199e51788d88b1b 0xad447189650392))) (q (q (w 0x1cec2f980ef0e7e 0xdb426d85e50ba2 0x2024322893c8edf 0x16342f887ff0ede) (w 0x201440387f90bca 0x16363fd87f7015a 0x200248fc62713b5 0x247c40585ef0c86)) (q (w 0x1fec05688050b1a 0x201c1618ba2815b 0x12122c6c0ad0fe2 0xad2400c17908ba) (w 0x12dc3fe81c9173a 0x17cc38a85a30ba6 0xdb446c83130dd6 0x17bc3ff880b09b6)))) (q (q (q (w 0x20165d385e50be2 0x238c2e984e714a9 0x3bc5ce84210ffa 0x19fc5d38805057a) (w 0x201c16185e50fde 0x2b43f887f70ff6 0x10cc5b685f2900b 0xec3fe841509ce)) (q (w 0xa5c1578ab9173a 0xc4c5b387fe923f 0x2a2c15e880b0be2 0x2e9c3c7817f123e) (w 0xb0c3f7867f062a 0x16ac2d28405100e 0x1fc43fb87fb100a 0xc4e3fc858d015a))) (q (q (w 0x10822c6c48f0949 0x1cfc20285ab91c6 0x5e427385f3123e 0x2e9c3d787fd0bca) (w 0x41407e8b9d0ff2 0x201c3fb87fb01de 0x2e9c3b787fe8cff 0x19fc4bc85f10ff2)) (q (w 0x201c2e882c30fde 0x1fc418988090fee 0x442056c7fb015a 0x236a189c0dd00da) (w 0x16c42d5467f8bd2 0x17a424283170dfa 0x16ae1f18598862f 0x295a3c7c36d083d))))))) (q (q (q (q (q (q (w 0x76c2b487f19542 0xc3c22689068fef 0x1ffe119833a8ffb 0xdac1e3c3c70799) (w 0xf3647e88e30a9a 0x2862402c91d0965 0xb7419c491f8bce 0x6345688338927b)) (q (w 0x238c4b28a0c92f3 0x27c6364838693b7 0x173a506c4071225 0x158c31c4a19891e) (w 0x2ad60bb89a89543 0x244e22e81731225 0xd1c1a484ed1375 0x2b9e27484989573))) (q (q (w 0x18ca599c1b50565 0x2b9a319c5ed0ab6 0x17541a68347034a 0x2b9e1b28414868f) (w 0x18e25b3ca9310a5 0x188a5b4c56108e2 0xc3430f4b6d889a 0x62403981109727)) (q (w 0x2e8e2a284b2973b 0x81a5d3c52d0949 0x1d242f94bad80d6 0x2ede55c84ed0d9e) (w 0x2eee219816f0901 0x2cea5dec28b0b39 0x8fc2a04b3b8a5a 0x269617489a48a83)))) (q (q (q (w 0x2efe13483f30b09 0x2f061ff80830171 0x12025e1c1e309fd 0x2f1e0b98bc588ba) (w 0x1fcc5e4c1d50569 0x2f2e26d84f310a6 0x2f3640782970575 0xaea426c0d51099)) (q (w 0x2aa43da4bcf853e 0x2f4622d845d10d2 0x203a5e9c1b51475 0x7541024bd58586) (w 0x1fcc42981b717af 0x29ea5ecc4f309b6 0x203c5edc0e5052e 0x2f644214bdd8baa))) (q (q (w 0x3fc07c83450216 0x108c471873f0be6 0x3bc1a488470696 0x3fc07c834517ba) (w 0x2f6426585f297b3 0x3fc07c834517ba 0xd2c21188e30e7e 0x21840778349108e)) (q (w 0x2f642f2886097b3 0x215c2464bd9908e 0x21842f2884697bb 0x2f86545880e97bf) (w 0x17545f04be3858a 0x2174421884b176e 0x6c42534be189ea 0x2f962478bd917ba))))) (q (q (q (q (w 0x2f845f28be30fe5 0x2f864308bdf17b2 0x129c11c8bd917b9 0x2ae25eec48f0946) (w 0x212c423899711ca 0x2174421834b0692 0x21a44308bdd09ea 0x18fc30e4ab997c2)) (q (w 0x2f325eec6010a5a 0x12dc2f981c90baa 0x1bac47187150e7e 0x155a5e6c34d0692) (w 0x259425b84b30492 0x2edc2f986d70e7e 0x203c07a85d50cf2 0x108c20e8bd108ba))) (q (q (w 0xd2443485ef179a 0x34004834b0716 0x12da004c4db069a 0x265c37587151466) (w 0x136c42588470012 0x261a6834b0692 0x214c5ef8bd91086 0x72425b400d9572)) (q (w 0x3600688608717 0x1fcc0e481d516cd 0x3bc4078347056a 0x259420e842317a2) (w 0x1d0439f870d11c6 0x17942e984e10be6 0x213c1a5834910c2 0x156c5004347801a)))) (q (q (q (w 0x116c22e88690f6a 0x210a33cc5f108a2 0x238c39f85f309ce 0xd244298679083a) (w 0x174c2f2885d0696 0x108c5ba8a928daf 0xd2c1a488e312ca 0x133c52a84cf0bca)) (q (w 0x21842f285d30dae 0x211c006884f068e 0xd1e59085f2801b 0x3442546d79526) (w 0x1ed60ea82ba801b 0x211c2e885e5176d 0x280642188611096 0x107252ac5cb0575))) (q (q (w 0x1cfc33c8ab991c6 0x179400485f310a6 0xd2c1a4884b108e 0x217443085d11086) (w 0x210c4308bcb1402 0x10745e88bd48013 0x19e62f2834b0692 0x1fcc429c29717a5)) (q (w 0x174c163880f109e 0x238c39f85f30586 0x212c42385e50cf2 0x1fce07383c88cf3) (w 0xd2c1a489971095 0x17cc39f88e3108e 0x1fcc40785d50bc2 0x2443286791052)))))) (q (q (q (q (q (w 0x1ffe3ff892a90bb 0xa7412b8745043a 0x2e5432082b9056a 0x20a442e88690bde) (w 0x2443288570cf2 0x2f2c421400990c2 0x108a004c00910c2 0x17942e984e714c6)) (q (w 0x211c077834b0692 0x1dd44218365109e 0x26430800d0012 0x2652006c5ef0c79) (w 0x171c4904679836a 0x6d414c82aa9053 0x211e13889389087 0x213e0e88275040d))) (q (q (w 0x266242ec5ed0981 0x17b426348698be2 0xec0df44c78ab6 0x1e4a49cc4a3046a) (w 0x9240e54999862a 0x2042500c4b3096e 0x5e43b54a63891e 0xc0c3184b218302)) (q (w 0x36c32e4631843a 0x13b445a4b67881a 0x545a64bb789b6 0x3f404e4b4d917e) (w 0x27604f82b500a2 0x25d62fb82f112e9 0x2f2e1f881770909 0x12a25e6c0e31391)))) (q (q (q (w 0x13dc5314bd18a7a 0x9641f0856e94c7 0x1f3c33c87de97a7 0x107a5eac4dd099e) (w 0x2f661b68a07123a 0x2f7e21f82eb133d 0x285415680c70db5 0x2f860718a7a942b)) (q (w 0xa5c07f80f90db6 0x2f9606d86da97c7 0x12da5f3c4630901 0x6740cc85eb06da) (w 0x2fae2a384b497d3 0xb7420a84331499 0x219a5f6c0e7055a 0x2a5c545486781da))) (q (q (w 0x1f4a54bc5ef052e 0x38c4354bef858e 0x3fc07c86da97e3 0x25945f487d897e7) (w 0x1f845ea87db0e7e 0x17cc3f480e70be2 0x19e45ea87df0ba6 0x1f842ef87e901ce)) (q (w 0x219c5f94bf58be2 0xa5c51d4bf7852e 0x2fd45fb82bc97f3 0x293421f87dc97eb) (w 0xf2418387eb0f1a 0xab416e85ef0fda 0x17c43f08bd5052e 0x1f3c5f78bd58fd2))))) (q (q (q (q (w 0x1f625f7c7e917ea 0x76c3f0819917b2 0x1f6c5f187df056e 0x2f8e14b82bd01de) (w 0x1f6c5f1845d0fb9 0x2fbc15e80fd0f5a 0x18f42288a5297c7 0x76c5184bef8bca)) (q (w 0x38c5f982b49463 0x3b45f24bf797c6 0x7665f18bf703b2 0x26fc14b80ff1429) (w 0x1f3c3f482c70fa6 0x7660ec87e517ea 0xb1c3e980e717a9 0xaf43f48bf50f9e))) (q (q (w 0x249421041d983b2 0x2f561a38be8942b 0x274a5f1c18b0679 0xe025f2c55b0bda) (w 0x10cc23e4be98752 0x1514228863897eb 0x6740cc8bea97ef 0x17dc22d862897d7)) (q (w 0x2ff621f893697f7 0x2bba5ffc3f1090d 0xce2600c7df0a32 0xbe44214c038316) (w 0xaa4178878c980b 0x65c0cd80cb01c2 0x32e0ec87d10bb2 0x121407a817700cd)))) (q (q (q (w 0x1b3c382841f070e 0x17cc39f874911c6 0x1e00580070006 0x1c27684e70a51) (w 0x19a41f2845906d6 0x19cc33a866f0e3a 0x1f7421f80d10ce2 0xb1430886130756)) (q (w 0x2c00182a90fd2 0x1f8c3ea820b032e 0x1f6420388eb0d52 0x7643e885d90b72) (w 0xde2001c19b033a 0x2eb4003c4c307b2 0x7542f8848f0516 0x13b43f087e714c6))) (q (q (w 0x442005c4cb09b6 0x1b6a033c0ff00d6 0x44415d8071053e 0x66e2f881d500ce) (w 0x1db40bb845d1711 0x2fcc07e89e90f5a 0xf6c1e7819b01de 0x19c1b4837b06f2)) (q (w 0xa2c27c820686f7 0x139c24b85190fce 0x1f8453181d50fbe 0x1c43d6845d0e76) (w 0x65c0778bf301fa 0x7643e885d9033a 0x14a626d8bd487b7 0x66c3ee837b07b5))))))))) (q (q (q (q (q (q (q (q (w 0xb143e785290fc2 0x1c340ec87d10bb2 0x1fa40c886a90196 0xb9c17887d30f1a) (w 0x7643e887d90006 0x66e2a285808007 0x7643e885d91801 0x13e427b87e706f7)) (q (w 0x76416187d087b7 0x2e0c32188588b73 0x1f3c3f387df0fa6 0x13b427385b90fc2) (w 0x1f643f484db09e6 0x822334c5f70fda 0x1b6c10e8071035e 0xa740e981cd108e))) (q (q (w 0x1f9449082b5053e 0x14a629487d88ce7 0x81c0ea86758fc2 0x1c40ec87d10bb2) (w 0xf238ec67317e6 0xd940db84ab1752 0xa2c13e87e706f6 0x19cc5f980710e3a)) (q (w 0x1f4416287cf0196 0x17dc3f6860b03b2 0x16e43e9870d0cd2 0xdee35480030fd2) (w 0xb143e783db0ce9 0x19a40ec87d10bb2 0xdec00187e90e1a 0x1eb45c8878c8007)))) (q (q (q (w 0x1f440c581910fba 0x1c40e3437b83b2 0x1f6410382010016 0x1f94511830b039a) (w 0x1f4c16287cf0996 0x2e0ec87d10586 0x3f40658b9d0ed9 0x267c3d6866502fa)) (q (w 0x25d421f8b910eb6 0x1f7422d800b0f1a 0x17dc1bd833905ba 0xb143e7828b0bb2) (w 0x7643e882c30fa6 0x19cc08483408017 0xa2c00587ed0c86 0xb1416187cf0fa6))) (q (q (w 0x2e0ec87d10996 0x7643e885d90be5 0x2e00580030e82 0x17cc3f384ed0fb1) (w 0x7643e885d90016 0xe3f480030e82 0xcf2005c29d056d 0x1f4c18780cb8322)) (q (w 0xdee0ec87d10586 0xf6e1dc823f0a7d 0xd022dcc5c50829 0x158c3a24669832a) (w 0x49e09380c88ce7 0x110a33ac273142d 0x17c451844438746 0x1f7c2708aee8e3b))))) (q (q (q (q (w 0x1d6e0ec87d10baa 0x1f443f485d50a51 0xa74423452983b2 0xf641bc8a29175a) (w 0x123c0ea84f70986 0x1db63f285f114c6 0x1f3c3b685290fc1 0x1fa416187d3058a)) (q (w 0x2e52294c1d90fa2 0x15143f6876d8bde 0x6740cc84b517d6 0x2be43fb87448333) (w 0x1f662f887e50c82 0x172c20f8a411429 0x17c415a82b701de 0x1f643f687e388b6))) (q (q (w 0x145c0cc87e103aa 0x238c4b288fd0eb6 0x17cc3a0873f0e1a 0x175429487df09c2) (w 0x1f4c3ee82c50f9e 0x1fac0ec87d10586 0x1b6a0ccc7e90006 0x2eb40388107179e)) (q (w 0x13e42f881d5040e 0x10dc38c46db8516 0x12641e184810752 0x1c344b2870515de) (w 0x17cc3a0873f0e92 0x117436d87e1099e 0x1e3429487ad0fbe 0x2dfc1bd816f0316)))) (q (q (q (w 0x1f740cc87e70c8a 0xb1416187cf0fa6 0xc3f587e90baa 0x82c0ce81970fca) (w 0xe0ec87d10faa 0x1fa20cbc2330a7d 0xd0a001c0030bca 0xc3ed4199832a)) (q (w 0x6762fa86368007 0x15020ecc34d0741 0x18fc5f2420b8772 0xe862678a9286f7) (w 0x2c3a1dcc4cf1631 0xa3c57d43c3899e 0x150627c884e8a53 0x2142266c4cd15d5))) (q (q (w 0x17644ba46db89c6 0x1d6e58489088e33 0x25ca3c6c5ef1661 0x190c53847ad8b4a) (w 0x1f462f887f68f9f 0x2c423e9c5eb13b5 0xe3c59c47d58442 0xf3623483cc8fb3)) (q (w 0x2d823edc5e91429 0x116c18b47dd8ba2 0x16263208588862f 0x2b23efc5e50fc5) (w 0x179c26647e1858e 0x1f8e2f48bfa899b 0xf323eac5d70fa9 0x29244a843cd87ce)))))) (q (q (q (q (q (w 0x3ae22680eb062a 0x55218aca5f1741 0x17bc56643db87b6 0xfbc28c899c87cf) (w 0x1d3c03583528fcb 0x22da3f3c5cd005e 0x12ca3f4c5e50bd6 0x1fb624587eb86da)) (q (w 0x10741c084051581 0x1d24367873f11c6 0x213e4538b168fef 0x214630085ef0b9d) (w 0x1f2a42cc03f0395 0x242641288d71552 0x254603581d30409 0x121a4b9c4e91015))) (q (q (w 0x108a4bac5f316d6 0x12524cec5eb06da 0x16d42d283590a36 0x5b40c1812e8a37) (w 0x2ebc51d412f82d6 0xfc44ba416d81ce 0x285621f8a4c93b7 0x26fc423825703fd)) (q (w 0x113c20a4a178a22 0x28c61c8839d069e 0x2e62520c3670829 0x11744484a4982e6) (w 0x116c3e64a5f88c6 0x21e252fca5f0f76 0x28fe51f88a909ce 0x28c2549c43f0fb9)))) (q (q (q (w 0xc1c18480ff01f2 0xd4a575c0e717e2 0x2fc4575840d01fe 0x1e8c54988c295d7) (w 0x73c26589bf1442 0x18d40ff820914be 0x5bc0c58331066a 0x28c40358111142e)) (q (w 0xabc2e085c70b9a 0x2fc4073884d036a 0xc1c17c830905ba 0x100c2cc4aef95d6) (w 0x26fc1ca839b0a1e 0x8240eb81cf09fa 0x654198833503fe 0x28c40358111142e))) (q (q (w 0x39c15785cd0536 0xc1c17c830917e2 0x44419a863483af 0x16fc20688cb0fce) (w 0x139c21f8415149a 0x1e8c4618367089e 0xe7c4538877118e 0x39c28a8511072a)) (q (w 0x1f9e183830905ba 0xad250bc73b1171 0xc244b48a31039e 0x2fc43f389bf060e) (w 0x39c5758aef03ae 0xe4c2168a408fcf 0x1f9c2068b67025a 0x2fc407381110316))))) (q (q (q (q (w 0x2bbc575830705f2 0x1f962eb87e48fcf 0x75c3f381f10569 0x18f20ebcaeb15de) (w 0x14643a147e78ad2 0x39c0eb89568e87 0x73408482b483af 0x211c4df83411463)) (q (w 0x75c44c871105f2 0x2bae07c87249483 0x1f5a577c067056a 0x1b5c44947d79326) (w 0x213426d86d786da 0x73c0e88725112a 0x290419a8aef0392 0x17944378bf101ce))) (q (q (w 0x174444c89bf1102 0x22743888309113e 0x2a4c44741cf83ae 0x5f43c541d78f32) (w 0x5dc3b449938ed6 0x287a4c9c99302e6 0x287e2f684c90a22 0x29061fa83f110f1)) (q (w 0x6400a801b0e71 0x245c48f4a938f02 0x2be6174861295df 0x125c1d4851d128d) (w 0x18a228ec0030932 0x251a57dc5fd08ca 0x2c3e001846508d2 0x12022e4c5c90829)))) (q (q (q (w 0x45a588c4850746 0xc51641178006 0x193e001864e945b 0x196a007c003001d) (w 0xc32a465b8006 0x196600186588cab 0x1a7a34ec0030d39 0xc34c469f8006)) (q (w 0x197e001865e8d33 0x83a331c0030cc5 0xc42d420f8006 0xe001894690b7) (w 0x16b42d9494787ca 0x16ce46c888c8b5b 0x1c8413183f90aaa 0xf0434a80030dc2))) (q (q (w 0x14242428b110af6 0x81a131c2470012 0xcba2bdc06b03a6 0x238c38286bb04c6) (w 0x5e435386ab0d52 0x17fc4b3862f11ba 0x98e19284630c5a 0xa353c0730efd)) (q (w 0x6a424185870756 0x13dc43d88ab07de 0x24bc2a7854d116e 0x1af439984cb0a12) (w 0x1aa619786bf0e0a 0xfa424a83ab0905 0x154c0d4800306b2 0x22dc43d88ab0aa2))))))) (q (q (q (q (q (q (w 0x1aa446684f909f6 0x1aec35f870d0e0a 0xeae2658509065e 0x16ca241c4631795) (w 0x21ec24186fd11c6 0x9b427c8483916e 0x198c35188dd119a 0x17fc31782470a12)) (q (w 0x16ce19284630c5a 0x22dc03981d503fd 0x16cc1348b9f0f0a 0x18bc1d5825d0442) (w 0x242ff85af12ce 0x2b413182a9033e 0x18b42d082c30582 0xc940bc84630b5a))) (q (q (w 0x75424187848757 0x974104820100e6 0x120e231832511ba 0x34e06980dd10c5) (w 0x16ce2318bcb10f5 0x1c4354c7950575 0x17c40ea8bd711e6 0x1cc14682088d57)) (q (w 0x151c2d988cd0f0a 0x1afc38286ab116e 0x67c1d58483065e 0xb0405682630552) (w 0x15142d681790586 0x118c31685a10c5e 0xa9e1538263864a 0x5740af80410cb5)))) (q (q (q (w 0x110c0678137019a 0xf041c6866f0dea 0x10624084851622 0x1c1435c86830a12) (w 0x13dc10340cd8d7e 0x22dc455807303aa 0x2e7c2a6851d0f0a 0x259c28482690af2)) (q (w 0x18b42ff85af0b42 0xc94317824704ba 0x13e44ad413788c6 0x265c46c8369116e) (w 0x4dc466888d10f6 0x1c3c16180cd065e 0x151446e81790dd2 0x98c4b388db0c5e))) (q (q (w 0xc9423182a70012 0x1a143808040819b 0x14240bc8009019a 0x118c4b388db0c5e) (w 0x2b2020c263064a 0x10602080cd8582 0x72a09bc6590d39 0x11c0afc6590d1a)) (q (w 0x10c0af41cb817a 0x72c0ae8161017e 0x23cc15d40438962 0x17842f4888c82bb) (w 0x13dc26140418082 0xaa20afc48f03aa 0xfc43c34161852a 0xf8405941cb90fa))))) (q (q (q (q (w 0x14b43188597011e 0x2ca43084263871e 0x234c32485d90bee 0x98c0e342958c4e) (w 0x12641be84b684c7 0x1c342ed84d10916 0xa9e3b187130ec2 0x14b413185730b2d)) (q (w 0xa9c45581b1036e 0x73445b85e7052a 0x81c0cf81c903aa 0x1e1446680730412) (w 0xf8c43d8bcb07de 0xcac24084850866 0x23ac23186270546 0x9743b287050ec2))) (q (q (w 0xb0c46180cd065e 0xc9402087670d82 0xfbc466426382f2 0x198a14ac4fb10f6) (w 0x12cc351804302c2 0x8941ae837d04da 0xa9c12284970932 0x13e445b85e70916)) (q (w 0x118c1f783f1119a 0x1c343b386650d0e 0x23043b187130ec2 0xa5445585db0996) (w 0x474169404390f6 0x1b4c331852b0bf6 0x1a8c3528655092a 0x12dc136837106fa)))) (q (q (q (w 0x179c24581c9048a 0x13e403988b703fe 0xfc41f488cd0f0a 0x8840d5887b07de) (w 0x176c021819f054a 0x1d8438682951156 0x230412e87630e26 0x2413184850996)) (q (w 0xcbc16182c1019a 0x1d9c3b286c10e0a 0x5e423183250082 0x8e411685968083) (w 0x4761f785848087 0x6c00a80190e49 0x196c1c641619132 0xf941b583808443))) (q (q (w 0x9b60bf8b4684c7 0xa5638085a516bd 0x802152c6731729 0x1872153c207005e) (w 0x8f40aa42d38b8e 0x1bd42204371847e 0x1fc05743ab8cde 0x1602241c06d15a2)) (q (w 0x23f42a68629077e 0x12563a387330e7e 0x1b52007c00f0ced 0x259a258c45908a6) (w 0x7344cd452b8bd2 0x1ed22bcc2b51242 0x3b420a45ad8be2 0x176e0ea84c88b67)))))) (q (q (q (q (q (w 0x187645f828b1005 0x18c628785150c3d 0x19ce27984ed0c39 0xde20afc5f102bd) (w 0xb14401404f809e 0x14442f88abc8cef 0x13d426146838a26 0x3e407f86b68d0b)) (q (w 0x135426e861c8d0f 0x1a8e2fb88f48c3b 0x1e8c21f817d12e9 0x8643888b351442) (w 0x230c1f882c5103e 0x231c510861e8d4b 0xb1440f86a50ba2 0xe5410c851502c2))) (q (q (w 0x178c287839f0736 0xc2430f46ab9186 0x17442ea88c7103e 0x21da35dc50f0a2a) (w 0xa3c54988030d56 0x18741ca839f0736 0x1a9443b46ab9186 0x19140b088c70ba2)) (q (w 0xa3c54988030d56 0x178c1ca839f0736 0xfda352c8c30c3a 0x116c23483a50dbe) (w 0x160c3ed858515f6 0x178c42b85050a8e 0xb14388881e87ef 0x141640183331186)))) (q (q (q (w 0x118c19e818d0f89 0x17dc526862905ba 0x18d22c1c5e30a8e 0x144428a86ab8bde) (w 0xc24162881e8d7b 0x160a318c8030c62 0x1ccc314858508ee 0x136439f874711fa)) (q (w 0x17cc2fb85470bc6 0x232c31888c702c2 0x230c2f186bb0d7a 0xe7c1cd839504ba) (w 0x136410c82150522 0x141440186a5117e 0x1416290800289b3 0x160e15b87350571))) (q (q (w 0xa5c15e8735056d 0x1a9607081108c63 0xad415c890311de 0x18f423a80fd1252) (w 0x145428885ef013a 0x3235fc39f0736 0xcdc35f46d388a2 0x136414486bd0666)) (q (w 0x17543f9881e866f 0x246439889630be6 0x97430e816107ea 0xe7c1cd82891526) (w 0x232c2a385e7072a 0x136414588bf066e 0xe0230ec8c3118e 0x258c5cb46bf86da))))) (q (q (q (q (w 0x21dc1f989190e62 0x2a4c12e88c30ba2 0xe541cf839b0512 0x22fc30e85470bce) (w 0xcdc46584d90516 0xfce2f68634866f 0x194226cc5f70c1d 0x1c4230ec2bf06d2)) (q (w 0x175435d881f0666 0x19cc43b43338be6 0xcce46185e50666 0xe541cd839f1659) (w 0x7bc25243338666 0xcdc34188b28ca3 0x232a339c8c30cee 0x107c228846d0c7a))) (q (q (w 0x1aee16288c28cef 0x253a370c0dd0221 0xf237ac6b70d0e 0x200a398c07d06ca) (w 0x17b45ca47358d76 0x1ed607f83788ecf 0x7dc2f882b50992 0xe6c28886730e6a)) (q (w 0x19ce19b88b30a26 0x232c2368bcb02c1 0xa3c2c88a9307e6 0x144428a88770a06) (w 0x1c141cf839b072a 0x2f8444483330e92 0xaf407e87c50d0e 0xa5c50d81d50be2)))) (q (q (q (w 0xcdc4598673103e 0x13041b48676872b 0x3f444487c5072a 0x14542f882bd01de) (w 0xcdc45985130a22 0x207c199873f11c6 0x38c35b43338ce6 0x14c09740d581aa)) (q (w 0x230a19bc01700ae 0xccc1cac8390fc2 0x19ce14b816c8b23 0x207a33bc2c3103d) (w 0xccc41c82c317f2 0x164446181fd83fa 0x229c49684a48e6b 0x144c287821b0432))) (q (q (w 0x164439a868290af 0x14442f885da8e6b 0x174c42b45db8a26 0x236e16185f3103e) (w 0x1fac259841b07ed 0x151c54a862f0b5e 0x1e0414688bf09aa 0x1cd445985e304ba)) (q (w 0xfde47e896511c6 0x20e41618a45103d 0x106e16e85c10666 0x37c08881fb055d) (w 0x1f143d1881f01fa 0x5bc0ba817b0586 0x9741fb841b065e 0x1b042e083331072)))))))) (q (q (q (q (q (q (q (w 0x22243a387330e96 0xfde07e82b483f7 0x20e40fd83250f8a 0x133c42b41fb8666) (w 0x20e416188db103e 0x1cd445985e30666 0x12ce52d84148837 0x1cfc0fd85ef1195)) (q (w 0xb0c41c41fb8836 0x7ec513441b8666 0x125a0fdc41b103e 0x21da113c2270452) (w 0x7ec461441b89b6 0x54c019815083f7 0x54e0fd85908067 0xe7c1cd80fd08e9))) (q (q (w 0x16461b6866683f7 0x1bb4333c95f083d 0x1f82360c45b0e2e 0x20e4461815303fa) (w 0x7d40f041538666 0x25942c841f5809a 0x7dc46d41fd91c6 0x54c19988390fc2)) (q (w 0x1c5e39a88b30bc6 0x144c28781f70ca1 0x281c45387e102a6 0x1cfc4b281530392) (w 0x136c19988390e2e 0x222439a88b310ee 0xcce34f872a82a7 0x18420a9c1531185)))) (q (q (q (w 0x25943f546518bee 0x121457786fd0b5e 0x151c2f383ef09ae 0x1964346471788b6) (w 0x1cae21a8a2c8d1b 0x1c4c46c85b50fd5 0x116c3f187630dd2 0x10fc3d146e98bce)) (q (w 0x1e0622d847c8e6b 0x25f448f485787de 0xfac2c348a78bce 0x16d438987ea91df) (w 0x179c48f88a70ec6 0x6fa453c36d0a8e 0x2c6c1c341bf8072 0x1dbe22d876e91eb))) (q (q (w 0xb7418387351499 0x154431447359186 0x1b7c1fd492d88be 0xa7c08089e087f7) (w 0x2c2c2434101881a 0x18aa36fc3e906b2 0xb84308462b8642 0x153c34c492f8bf6)) (q (w 0x176c3da82b4929f 0x247a2edc39b03aa 0x190435e495b8bee 0xd661ac83808d7b) (w 0x147c30783a30b01 0x1d1c399874111d6 0xc8c190869c92bf 0x144428a800c92cf))))) (q (q (q (q (w 0x3545ce81e09337 0x5ac2f88337013e 0x86c10c82bd056a 0x278607e839f0736) (w 0x219e14b88670d0d 0x12d2513c74f0221 0x12d62a3891f0b5e 0x176c0e485911165)) (q (w 0x238c46185e507ee 0x116c2c8c87712ca 0xe1a52dc73f1132 0x19144634a9580ca) (w 0x296c46d4abd8b32 0xabc41c81e103e6 0xaf406a818b0be2 0x179410c829713c2))) (q (q (w 0xad419b88c31196 0xe7c1cd847301fa 0x164439f42198436 0x175416285f31006) (w 0x230c2f28219103e 0x86644c88cb08b6 0x231c073873512ad 0x32219bc8990fe6)) (q (w 0x35435b895d025a 0x16fc46381d317e2 0x219c15e8a59056a 0xcdc41c87e1064a) (w 0x230c1cf821b052e 0x1f1444c88cb08b6 0x1fac43b40d58432 0x116c48f85470b5e)))) (q (q (q (w 0x17cc39f88fd12ca 0x226446585e50baa 0xb1440185db1166 0x4b646180d5103e) (w 0x1914463876f10ed 0x232c44c81530682 0x176c45982c31072 0x35440f82c51006)) (q (w 0x86609688bf1186 0x1e8c1f187191579 0x8640b78191090a 0x143c288812d117e) (w 0xb0c41c845b02a6 0x1d24382874111d6 0x35440f85d50be6 0x230c44c88cb0bca))) (q (q (w 0x173c206896881ab 0x144c28a8bf10d0e 0xe5414b80d50bde 0x4b646188390cee) (w 0x1bd410cc0710dc1 0xc7c35d88030206 0x2aa40c5881f0672 0x266c35e847503f6)) (q (w 0x86c10a85ef025a 0x3540a9839f0736 0x4b621d83ec81ab 0x346327867101a1) (w 0x161a06ac0d51111 0xfbc23e41538452 0x85614f89de83f7 0x35446184f310ed)))))) (q (q (q (q (q (w 0x86c34188028437 0x132c461841b1166 0x149c30840d581aa 0xc7e18489988437) (w 0x22ea19bca8b0f55 0xe5654582bd0be2 0x22f21cdc29712d5 0xf24456439f8b02)) (q (w 0xbdc10786b487db 0x2aac1858aa4841f 0x106e1b5838c85ef 0x2a12174c2e90435) (w 0x2aa43de41e583ca 0x144606f895c8a1f 0x1f1a289c83f0f26 0x28cc25a45159552))) (q (q (w 0x164654588d6896b 0x2c722edc5bb0571 0x193e3128b050a2e 0x2032338c5ff15d9) (w 0xb3431645138a26 0x123c42e45ff8bfe 0x76233bc4f50ab6 0x7661b5836d0d36)) (q (w 0x1a0e130825f0d31 0x228440b8911113d 0x20945ee88208d0f 0x1e4235ac8271032) (w 0xf244134337866e 0x23440c88a368d6f 0x235a35dc0d50f56 0xf8431e46bd8d6e)))) (q (q (q (w 0x1aec42043e182d6 0x1b8632288308d77 0x20c237acabf1065 0xfca39ac8a10c82) (w 0x156c34247a38ab6 0xe12342c5ed091e 0x1c9202fc36f00be 0x3c406247c581fe)) (q (w 0x14c5d840c5822a 0x3e407f86f6822b 0xa5c53d8a8b1007 0x207e41288ad11ae) (w 0x128a41cc3e7104d 0x2aa43d948678b86 0x190441c48779082 0x128a41cc827101a))) (q (q (w 0x872444c48f09ea 0x3544c7421d81aa 0x123606a848c9133 0xc0a2a1c0d50a85) (w 0x35417f430381aa 0x22ce06a898485ff 0x288a45fc0d5137d 0x35453848c381aa)) (q (w 0x1d1606a8744918f 0x2a62465c0d5130d 0x35450748db81aa 0x5606a801492d3) (w 0x2b424aac0d512a9 0x35400c498581aa 0x6e06a801a8033 0x2d5a4c3c0d51681))))) (q (q (q (q (w 0x3542c4498f81aa 0x266606a8b488b13 0x2dfa3e7c0d50f9d 0x35454f499b81aa) (w 0x277e06a8a36937f 0x211a4bcc0d512f1 0x354241484781aa 0x26ce06a89b28907)) (q (w 0x15e2152c0d50549 0x190c41040d581aa 0x278607c87c48af3 0x283e00480bd001d) (w 0x255a511c8bf0565 0x228251bc7ab060e 0xce2287c8170a1e 0x543934a5b84ba))) (q (q (w 0xae408a816a94e3 0x45614b80fd056a 0x29ee3c58aa90f55 0x185a542c55b10b9) (w 0xbd2515cac51456 0x29fc31e42f58cbe 0x1a1e34388309533 0x28aa54fc8391049)) (q (w 0x14642f9874111d6 0x2a962fd82f49457 0x29c600d801914e1 0x13ec0d885310949) (w 0x35607e80d49557 0x3f449085c70c6d 0x211c19c4abd8bde 0xcf417e884695a3)))) (q (q (q (w 0x1ec4576c18b1296 0x211c1a04aef8c82 0x2c1619e82fd15f7 0x19041e54b0b8c82) (w 0x62c4994b178612 0x125a58ccb0b1267 0x11c5004b1b8916 0x2c7603e803c808f)) (q (w 0x1262594c5631195 0x2f4c0b54b318916 0x2d0629d861e9673 0x2a6630085ef1531) (w 0x1da23f3c5ed0fcd 0x1daa5a3c1830312 0x2d1e5a3878b031e 0x27860d989e11515))) (q (q (w 0x2bea5a4c1d312d5 0x2ba57dc33d05f6 0x7545e94b57812a 0xda4531885496bf) (w 0x253607f894c96c3 0x2dae13a82810439 0x54404081230439 0x18f25bfc30302aa)) (q (w 0x18fc15a816b16be 0x17bc1f380fd0306 0xe640974b5f8c02 0x20d2097cbd30ade) (w 0x6d44d84b8994c6 0x28062458a009363 0x2b425caca631175 0x16444124ad18246))))))) (q (q (q (q (q (q (w 0x274c1ee84748b23 0x11c45724b9f959a 0x6400e4ba188de 0x224a5d4c0150036) (w 0x125a5d6c8170cf2 0xa5c5a44baf833e 0x1df442687389693 0x2ec6035807300e2)) (q (w 0x2fc415780c70f89 0x31e14b89e11516 0x16b24f0c0ef1241 0x7bc2534bd5853e) (w 0xa5c2d641f783ee 0x16b42e5881097af 0x2fae0ea8a1a97cb 0x2325f9cad102a1))) (q (q (w 0x53419c83b70512 0x1ea2046cad117e6 0x7540fa4ad18792 0xfdc19c8111039a) (w 0x25743cf41f581fa 0x1bc24aecbd71172 0x13e45f24bfb80e2 0x13ec296886697cb)) (q (w 0x71c100486796fa 0x8e410e4c01854e 0xe8e1d18380980f 0x67c0da8afd1149) (w 0x1a36010868c95fb 0x281a604c19115f5 0xe1248ec99d123a 0x15c426149b99372)))) (q (q (q (w 0x27064e085848ae3 0x302e554845d0f91 0x2cfa606c7951515 0x8a417a4b3f82e6) (w 0x19a17ac24b0453 0x13c1034c0f8306 0x304e0d889ce9823 0x3de07b80fb10c5)) (q (w 0x2b4e10e89a315a5 0x16625ffc18117fd 0x1ac4314c158aca 0x30662378754982f) (w 0x306e29684fb0949 0x210c53289cf0439 0x814104824f1196 0x273e0c983389087))) (q (q (w 0x37e06f82ff0565 0x872421c1b51085 0xab41598299035a 0x2bc0a381688533) (w 0x14120a3c273012a 0x16bc28e45058a3e 0x1e44187880c8a3b 0x1c4035835494cb)) (q (w 0x213427d88431836 0x11c460c4c1b836a 0xf645b58c109833 0x16b45f2829d11e6) (w 0xdb42664be583aa 0x262e5e9898a9823 0x5aa60ec56706f1 0x6041fc498b9316))))) (q (q (q (q (w 0x307e2d3899e87f3 0xd425d7c70f175d 0x23941c04a299452 0x30864798a1a91cb) (w 0x27ee1f789fb11b1 0xdb446c85af1009 0xf640274805914e 0x3e407f86f0809f)) (q (w 0x3096092814e9847 0x11c613c68b0961 0x30ae0cf82a89853 0xdde1bb83730441) (w 0x182c48d845b1139 0x30be1bc84c8985b 0x2552134c2691735 0x25c64b8830f04e2))) (q (q (w 0x114422d83e711a9 0x30c655f88d49737 0x2012619c1811351 0x1882402c5e90a8e) (w 0x61c19e4c358606 0x108407784b4986f 0x17a4471896511fa 0x299e0328a66896b)) (q (w 0x1ac2537c3f114dd 0xf745664c398232 0x160a31ac6010c6a 0x1faa32bc2b70cae) (w 0x95c2b747eb8bd6 0x30ee14982b6959b 0x1d5261ec30d038d 0x3bc2104c3f8856)))) (q (q (q (w 0x153c2a6851c9883 0x1476338862f0c5a 0x18be45584e31199 0x310e3fd84e91125) (w 0x2e3a622c2c50159 0x41c5f24a7394e6 0x286a083c1d5040e 0x211c1034b8f853a)) (q (w 0x25ce4b988ae988f 0x224a3b3c5690ecd 0x130a624c89b09c2 0x13a43f74c4b8ad2) (w 0x13bc3f74c4d9032 0x26cc1004c4f9042 0x30140da8c13108e 0x7240f64847891e))) (q (q (w 0x301619c82b504ba 0x31460c580fd151d 0x1c72255c4ab1155 0x15c4262425384a6) (w 0x314e14b8bea8ae3 0x18c23b3c7670e89 0x18c614b85ef1502 0x2662600c1cd1801)) (q (w 0x26cc6254b3b9676 0x20b24d9c5ed043a 0x14d410e4c4b89e6 0x5762f8815c98ab) (w 0x554092808b0ea9 0x93c2ca408b82a2 0x315e2b18b78849f 0x134c58d4c598606)))))) (q (q (q (q (q (w 0x316e2b285929637 0x18da127c257049d 0x14cc5bc8561187e 0x18fc300892b0c42) (w 0x13d42c645338bde 0x15be2b789d28b1b 0xf9c23784711699 0x15be31a856e969b)) (q (w 0x3261fc18f0221 0x272a59cc0fd1672 0x3ec06949cb81ba 0x10bc0984c5d82a2) (w 0x317e0348862885f 0x26c04c8259185d 0x26e01b8ae08133 0x146a509c4711425))) (q (q (w 0x17845a844e389c6 0x13662e884d88a37 0x1fb2570c5f11655 0x17445cb47ed8bd6) (w 0x1a8e2f386a29657 0x1072007c009001d 0x17644fb4b978bca 0x24b62f3892c93ef)) (q (w 0x27d2062c4090189 0xbfc56949f58ba6 0x25b6321896c95a7 0x2ad2533c4f114cd) (w 0x18fc62c4c2f88c6 0xc5e0bc831698b3 0x7620fec5eb03f9 0x141c28241d9869a)))) (q (q (q (w 0xdde1a48376869b 0x262282c4f7108d 0x1794529409984aa 0x176e2e385da908f) (w 0x2012453c4d7114d 0x13e45f2480589ae 0x2360c3808c94a7 0x28aa5f2c18717e5)) (q (w 0x13443f64a2b8ba6 0x120e0ca84828fdb 0x4520ecc50b03b1 0x62c0fa41158316) (w 0xbde32182f683eb 0x882285c4e11455 0x3152110c3eb00c6 0x181631086250c0a))) (q (q (w 0x65c1a146258606 0x171c15f41978c3e 0x2a8431243438b76 0x294c1ec87b48c4b) (w 0x29823dac15f14c6 0x8841c24a2b9506 0x2de2110c4f10702 0x14ce31f85331652)) (q (w 0xaac4958a25180d 0x1562155ca8111b6 0x4940b343338666 0xaae14b82aa8ab3) (w 0x2892540cc3b1855 0x2f6c6064a258602 0xa5c07e8a269653 0xa664658298944f))))) (q (q (q (q (w 0x1ebe3d784e90f7d 0x301e40584dd1175 0x16f62de85cb0571 0x24e624789390b19) (w 0x1312498c9311129 0x10841b480ef14aa 0x116c2f888e3132e 0x303607e85bc94ab)) (q (w 0x21ca615cbf112dd 0x228a61dc4e7099e 0x30ee61d887109b6 0x286c2e5829d1365) (w 0x135440d49b383aa 0x13544394c559042 0x27042424c6190f2 0x318e3b389069383))) (q (q (w 0xcfe19f827712a9 0x2116300884511f5 0x5aa4aac1db0439 0xf4405b4c65812e) (w 0x71a633c09702d6 0x31a610082a70472 0x1f6a59bc445166d 0x256447188fd0a8a)) (q (w 0x276424283690dfa 0x11245d44c6b88b6 0x6dc4ea4c6d888a 0x23cc30e4c6f891e) (w 0x16c4314854512b2 0x238c2f8845b14aa 0xd44408461d91fa 0x17f4214481186aa)))) (q (q (q (w 0x1a7252ac465080e 0x1b5216fc2df05da 0x108442d840709c6 0x238c22d83cd05db) (w 0x13242e58a1a89c7 0x107c3ed83690a8a 0x31c62f888e311fa 0x30d206cc0d913ad)) (q (w 0x24945cb49d7889a 0x298c0af83690a8a 0x6c1a749258bd2 0x30d61b283610032) (w 0x261c00d83530829 0x18724c3c019002a 0x31ce27c85e903aa 0x1f6c42d83c50e45))) (q (q (w 0xad2391c5e9083e 0x1b141af4c7580b2 0x108412588dc98ef 0x1c8e2f487230fb6) (w 0x31e61a4834b132d 0x1c8e47188fd0e45 0x11d61c7839308e9 0xd9c01b80310161)) (q (w 0x1194203842086cf 0x34600480d098f7 0x161c2c28523129d 0x148e36a868307d6) (w 0x1a0e32a80f310b5 0x2c024a7c18516fd 0x1156588848508aa 0x101c2fe84371871)))))))))) (q (q (q (q (w 0x2f5607c8bd49603 0x30e606b80e50e49 0x17cc2658c6f1891 0x1ef42368c710e7e) (w 0x3bc07f80fd0e4a 0x31140ea8bd51792 0x254c44e88a10baa 0x2440584c7d902e)) (q (w 0x305e0388c168123 0xfda593c69f164d 0xa2c0834c7f83aa 0x41c4cd4c8189f2) (w 0x311441884f90516 0x205c63e889d0586 0x299e1ab8a66820f 0x30522c4c5ef0b11))) (q (q (w 0x320e3a2861b0662 0x2122642c5ef0c69 0x2afc23a8b9f088a 0x2b8a424c6010bde) (w 0x18d62f687670c6a 0x2114310812b0631 0x2b942df84450862 0x2a844eb8b690c6e)) (q (w 0x4ae3008b531742 0x2e7a218cc570e89 0x62c4cd47678bde 0x14b427a89389743) (w 0x16fc2e682b69273 0x16661fe859898af 0x321e3bf83f110e5 0xe1c3648a3303f9)))) (q (q (q (w 0x4243c283f100ca 0xdb426f899b032a 0x28ce22d880710f6 0x1d14518ca311609) (w 0x1232519ca330796 0x22dc186899b0212 0xcec142848c9913 0x322445b899b0212)) (q (w 0x12ca142c8d51466 0x5aa259c4050b6a 0x254633816512f6 0xc6416a885092f7) (w 0x102c5ee88450922 0xa8c62c8767088a 0x28ce41d885186f6 0x2b942b0c56116f1))) (q (q (w 0x28cc310844518cf 0x28ce41d8b530c02 0x10c448384450ecd 0x8742378aa08863) (w 0xc2418682fd14e2 0x2c5c3184aa196d2 0x2a84483844514e2 0x18c65a9837b16d2)) (q (w 0x208448884491699 0xc241e546318c62 0x284459d81c29543 0x14ce29988229423) (w 0xa5c19d89c71421 0x28461848aa11606 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,262470492037476332793191841836),(3,74357498236005667568926854),(4,67),(5,16510312614),(6,140204511707358),(7,135120634412843012),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(20,130868728892618215167950853),(25,8117414157133615939717),(32,4685909879624235917343),(33,8892402627796626940069),(35,7261830582517546880698291272876055),(39,16040648841),(47,99135754523020228232028167),(51,92919471177863),(69,4462640200925449885942090529144952),(70,477901681024119830797096222852),(72,62870046294216368882516103),(76,9076838540035581272207),(77,108313439338637),(78,13825605775),(79,113260906021007),(86,1376296),(98,129660504112334830194294803),(99,140199880630368),(101,140750441906333),(102,11274821685),(104,126112335646474244),(105,86321663099000),(106,140199276650655),(108,8117414157133750182035),(111,99517480599709),(117,140754468380829),(123,87421308928120),(128,10671595667),(129,11342700679),(131,9372085527155850346583),(138,999905232296411295),(139,2150128559605231334346751075393563),(142,111225344864159682557190192),(147,63475505413779753958277267),(149,633902378470253107730665693248),(150,12987070831176427241489),(151,4868370109736605133493845550612626),(155,262463237744553761983627837444),(159,240188175866838092727716053004),(163,4503162926242261036160503967260808),(169,111225344837124888237309997),(174,1071984270166507670),(175,130857387729065),(176,119860593524832),(182,1026920232789540996),(203,5192923331761425220952177470046368),(204,1153027620096835729),(205,13577880060690827116624),(206,1153061708849987707),(223,810742502202318997),(229,1134986279256858705),(231,12953493673),(235,5111553493986321388491186645729312),(236,30226798351064124178899015),(242,7261394825205866787613916289900581),(250,869298093518217364),(251,8449626707038779547815),(253,12987016787982040137801),(254,124825428261900238379884582),(261,138554573168781),(263,307041168638452088749129302044),(266,7748348669620493910163),(268,761196308493156485),(269,114852565098911131977089069),(270,12483674284),(272,3657476037802967013552518815928230494878187526),(275,107598678058756990325727277),(276,269902967459890680502558244892),(290,108203214755541699464142895),(295,9445818463007429484711),(297,1044962122512343215),(305,99135754568063921825587268),(308,111225344855152483302383633),(310,12987070831177568362525),(322,633902076238798204619100790871),(330,1589837196834963539),(332,1139510223205376148),(338,9408979023553701093565),(339,1044931881915957381),(341,9445881522747793121448),(346,1360022),(350,16510263446),(361,1153060608667254963),(365,9224218816401005338781),(367,14905446626656480772125),(372,114852565098911131977130029),(374,32522225018673593348898117115159058527139943071748),(378,2251617368972795316747496375877660),(379,77078097884006443927199901),(383,103915996954781),(385,139100905914525),(392,7084401004151520624668),(393,720662262109577349),(394,126455112474729),(395,38386973832971928358608918),(397,9298023808193998979227),(399,1139514621720789020),(409,311994441502579288907440308268),(411,702644013698023452),(415,77380587498735597725679761),(417,16845684886),(418,80273342496835),(419,1616858794599284840),(422,309519165997544756919495245870),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(428,99135754586074471910154310),(431,1459221259950268420),(435,68916446482411162749247630),(440,8744747577974843482260),(443,262474421489161483201370275844),(444,13826056326),(445,140204713058535),(453,108205022599511867673821254),(454,15053020595190753755202),(456,112709740839044),(458,99515869675622),(459,113809252466820),(461,140199880605846),(462,120406322233476),(463,111230030337156604477898832),(464,13208413748962578186278),(465,99135754550044025355288644),(469,262472305979671133941301526556),(473,15302434957),(476,13208413752811003355174),(481,13208413748962577801223),(483,68629144009654251201440942259461283910),(484,139101174407316),(485,1153054008711545001),(486,15237582624165011775561),(493,594282856124500891624589729940),(496,631424986976067851714540331158),(499,140754603188446),(502,8412584591855373484132),(505,1153061709118554343),(507,1360031),(508,6815166954715201037145109479039009),(509,2271892347914856037619194541916176),(525,1010191111911895880212456988738),(527,1540282755446259734),(530,108313439240333),(532,126941712488478997090025498),(535,1004404982089474194),(536,9445881522748665634974),(545,12839492372788973019164),(554,65803925514002631188525785215066701853),(560,12986944721041146249247),(570,14966956190),(577,7121280977100065587333),(582,15503556758),(584,15436906723),(586,933445177517486532621052477519),(597,8707908145667604676708),(600,119687567288493311217205314),(601,881479804352028280888970862628),(602,1022576860013929463193736503378),(611,9408924972660920205478),(614,13208440776058035019846),(620,14020097521899533074524),(625,37728980719132320828001134080784482580002718793732),(642,9335092958717990576297),(645,448179029088864419654016999516),(646,1720444884563615838),(647,69275675426846),(648,16980025501),(649,864759302471450652),(650,1148549858522431518),(653,14093884498194371297374),(654,2341919588871502902098812046483449289775921500833964130335),(657,4416048466056957611287766147088211074752135209),(660,9408924951217557463185),(661,14093884482799195054142),(665,1148557009374609460),(667,633898146676441616215547707565),(671,1080994217999302828),(672,1085494515534733448),(673,633901471333153050184327233708),(682,13503521126143398363182),(683,13503584177088541343790),(684,8191340745017036873878),(688,1153061709319905487),(695,77380661434359820815483054),(696,628947897750361596845895303334),(697,1144045712428351662),(700,9482774977906641600564),(701,127555161366663),(705,1108011964117139624),(708,140204713058497),(710,1085497268072390820),(712,1134989577926180916),(716,77380144857966262764306577),(725,9445818464107209556049),(726,127005539770518),(729,990907379897245829),(732,138003474841748),(734,1859734),(740,124809335308436),(749,2056342),(750,14905527723889661870132),(767,14093884494344268259387),(770,9445872508950931800238),(782,1022608598670405184977673920599),(786,77380661434357070828372125),(789,14093884494345342033979),(791,1080989262948409417),(792,77380661434330678320562228),(793,9445881521099398504670),(794,9445881522747994546296),(796,140754603065566),(797,131401304367238),(807,484604630923275869447128457227154668429380),(808,14020097521899197530172),(809,126033025614159698469126149),(810,1787965337157812228),(811,77380329289354562065809576),(812,1823994134176776196),(813,1842008532686258180),(814,7748447747163028619411),(815,1751958533056086060),(816,15385147574505182036028),(817,1769972931565568044),(818,3547445),(819,1540322338334761030),(820,140750441808017),(821,3350797),(822,3547409),(823,14352044320389790793794),(824,14093884494344268242975),(825,125356473647236),(826,62870599741582824055120008),(827,1148550411634647238),(828,125906229469332),(829,3350807),(830,3350811),(831,14093884498192559169598),(832,3547421),(833,65969876167093161302309371872375095300),(834,1148550411634647206),(835,8117134914161415290932),(837,3252519),(838,10883889788148015767558),(839,3350823),(841,3547433),(842,14499618272979467206722),(843,14794766178158820032578),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(849,14093884498193834369086),(850,87971467542664),(851,1035920832222511120),(852,1107983376009166968),(853,140754603163886),(854,869298093518225553),(855,3350841),(856,124826092304153396034289690),(857,125358017388685),(858,66497561474192870334038068),(859,9372085506262982180916),(861,9445876949321391800348),(862,9371815265544851914804),(863,99135754595085519656919108),(864,13245509912287100198982),(865,3219805),(867,3252549),(869,3449161),(870,3481929),(871,3514697),(872,129661795582611912733114394),(873,140204511707231),(874,14610298737421724516418),(875,37885452343621056187385058833258324006),(876,3318097),(877,111225787599526599590420497),(878,80273342496875),(879,59157785507842766644410556734360854560),(880,1157564208629153856),(881,756685010740740136),(882,2454463750953809626556515756875814),(884,314474552969101674194794111049),(886,3514711),(887,1026900988382969956),(888,80273342496840),(889,864771401797632064),(890,9408979013656820613184),(891,1134987379439861884),(893,1143994578694602878),(898,3514721),(899,1080944183911415920),(901,80273342496854),(902,3416421),(903,3449189),(904,1540277),(905,3449191),(906,3481959),(907,38387564200849228427763744),(908,14020097521897922011165),(909,1035908187637710950),(910,1071984270167023791),(911,2271899778577775274351287710793772),(913,68623971425745345577507974570825662468),(914,80273342496864),(915,810728206269186100),(917,21104030009139818081447655068085469228),(918,2576175540341064627155384631164976),(920,69217054412140212074381445),(921,3481969),(922,1157564200911634496),(923,124826092412252981700476978),(924,657604719426961424),(925,36574286151890077655572502),(926,105563250786368),(929,2535600817613557697238881398030353),(930,139101174472878),(934,1031448572636463213),(935,8412530547011919970441),(937,13023964333070359429180),(938,119860593524856),(941,66498004196050639363276864),(942,711649014467035166),(943,126034796825896133218549796),(947,1153061709319717022),(950,140204713033921),(951,38388007003775089955758153),(954,13221683332),(960,12987079838376689066064),(966,140204713058526),(967,12618036868861838041110),(970,10134519928),(977,1153061709118578919),(982,4612231011163079073852),(983,8412471989218493407262),(986,132506655170729),(987,77380144857964061660651685),(994,83022926872672),(999,1148550409084117152),(1000,140754603008175),(1001,124825649627337670324174870),(1002,114861087508177387602190381),(1003,63145550647122476797166260155119534116),(1004,623994625734856653080328503432),(1005,115465033918161135642271766),(1006,309521583664748079435978604576),(1007,945889561694751010236433965143),(1008,11275280449),(1009,14093884498193632993367),(1010,309519165702428384634585186336),(1011,1148555359436914863),(1012,15436013655),(1013,108202919607636519910301769),(1014,13208364209366677250121),(1016,1153061708850118822),(1017,16980123829),(1018,1044962122311188646),(1019,62644331797942882655582522572473442374),(1022,140204712665245),(1023,9445881522745444368557),(1024,12986944724889504325663),(1025,138548599619708),(1026,38387564200847579160395849),(1032,8560329674633686073476),(1039,9297825615172019716148),(1044,17114816662),(1045,623994626029937016361509421204),(1052,9335052399378812108852),(1057,9335097462316812542088),(1058,1153061709319733421),(1059,36574286156393677283016726),(1060,77380661434356521474990238),(1062,125906229469331),(1063,1026940575633997924),(1064,633902378470253107731269664821),(1065,15369412777),(1066,1035926876180766772),(1067,106390158108042179981795401),(1068,1324083581899038729),(1069,8052963399303364416785811996065796),(1070,9408911461862038323398),(1071,8855473082259450224692),(1073,80273342496888),(1075,77380587593330983257538729),(1076,1126026915603955899),(1077,99517144924293),(1083,864790642713690142),(1092,1085497268072390852),(1100,76171182117838041390874757),(1107,38387896287281850478157897),(1113,76171182117838041390874820),(1119,106115557138606),(1121,106115557081245),(1123,1153054008711487648),(1125,139100905971886),(1132,12618036868861838114889),(1133,1153061709319479477),(1134,1720444882952806462),(1135,12618009843414641926166),(1136,106115020243101),(1137,3383639),(1138,12654934852911363571780),(1139,1481735960290443286),(1140,255044061059611549399232200712),(1141,3416445),(1142,3121505),(1143,111225344855152481960271920),(1144,113260906135695),(1145,1071984270166614182),(1146,13909313449923613081608),(1147,544759509646406076895413289100),(1148,1540282755446104086),(1149,1153061709319864540),(1150,3383679),(1151,2576175541550174941234547688718396),(1152,3121521),(1153,119858781192347),(1154,1724945185656176744),(1155,1148557007965921468),(1156,1134976383651840030),(1157,2271904730338006202848682145497134),(1158,106113677393950),(1159,1148557009375428796),(1160,1148557007965921461),(1161,292183169117068167445876023318),(1162,314473646569911886701293961248),(1163,1724931989905735712),(1164,111225640025578959729721392),(1165,1157494381789249600),(1166,31133566489237843035340822),(1167,14093884496544566927454),(1168,17114218646),(1169,292183169190877664491053039648),(1170,7748727289405724754764638941069399),(1171,9445872513898734166197),(1172,869282149592907918),(1173,1153061709319864508),(1174,14093884496543895789647),(1175,14020088509751603191861),(1176,1035953266741813344),(1177,106113676853276),(1178,716158662750683278),(1179,9999646748),(1180,76473450461726243993059496),(1181,9999810612),(1182,106114684551229),(1183,10000203828),(1184,9445872508951536042172),(1185,139647976980532),(1186,131951395471412),(1187,17614238560735380151456110419145769004),(1188,12617949331),(1189,140750441808031),(1190,1384583),(1191,76472675441731484377055377),(1192,127554691563655),(1193,17046626391),(1194,127006076666023),(1195,12617949332),(1196,1071984270166769830),(1197,14093884498193834369118),(1198,54710129012680200272265244),(1199,933444573054567718107344601165),(1200,11745435798),(1201,3449209),(1202,3383655),(1203,14905541226988472623148),(1204,1153027619626942609),(1205,140199679279254),(1206,1148550409084018848),(1207,139648111247486),(1208,9445872497404247613597),(1209,9371972902526926135401),(1210,299617157098853710880593018912),(1211,14020520860264573075516),(1212,869298094659068049),(1213,628926739150117312492406448264),(1214,14130737436900431904838),(1215,257520848090887012944982867976),(1216,257520848017045989606123896840),(1217,257520848090832965900962103304),(1218,106115355779217),(1219,8412706209390170570900),(1220,115461875466333),(1221,5172623587974540044250990628823190),(1222,309521886338924839761984585760),(1223,99517749117085),(1224,11990861078954968186946),(1225,711654512695975969),(1226,12148048020),(1227,12618144956902162448454),(1228,132504104681649),(1229,139104395731104),(1230,12618036865013211799574),(1231,309521886338924840862301519904),(1232,38386973855493775927328800),(1233,140204578291884),(1234,114852565098911132782436397),(1235,1153027619291390109),(1236,12987016787982039646225),(1237,8191196629828961018006),(1238,114852565098911131373248581),(1239,1144039658134380649),(1240,125906699329705),(1241,1148545463831855273),(1242,103669558433004410817028104),(1243,66497856896837421320347788),(1244,6653204823395318155408606977638408),(1245,99136086640987943144570948),(1246,127004800778280),(1247,140204712665248),(1248,279807698175895012607363776544),(1249,1148555360443678815),(1250,9408830389920510238877),(1251,103366241173637),(1252,99517749108884),(1253,8117414157133615865989),(1254,140753663172753),(1255,869298093987963025),(1256,16510263319),(1257,1153061709319946478),(1258,1044961022799282309),(1259,1153060609606402205),(1260,29319919505397767626555414),(1261,2454463750953809599533817541165073),(1262,137455464104083),(1263,1153054008711315613),(1264,17114218519),(1265,87421711728787),(1266,1040437078246555688),(1267,72543150028155974629572744),(1268,936835043887792261),(1269,87970863448087),(1270,72543150028157623897014408),(1271,8892267485169968095374),(1272,15200585535083281694728),(1273,37783433305411991298629661),(1274,114852565098913881561800796),(1275,14020088513050473570349),(1276,12986944728738600427593),(1277,279805582297442758076450619465),(1278,53199193175658590463164552),(1279,7084252354570109820981),(1280,7261830582517546880699940540317702),(1281,314474553079800153585719427120),(1282,14093884498192089227295),(1283,13208332683068834390054),(1284,7674638247921580048417),(1285,108203214782563847118676038),(1286,292183169190877666690411528214),(1287,135120634614169604),(1288,1153060609002578101),(1289,9408771818932743168154),(1290,38388007003775639711350813),(1291,5111736710019457264349742709153814),(1292,9224480049372071608498),(1293,15503605926),(1294,15503630502),(1295,77077544414117043620905126),(1296,869298644079460476),(1297,869294245563105428),(1298,1139536062601142440),(1299,8412530541513825050772),(1300,1107994921686679684),(1301,77380587593330981109932182),(1302,314470321470415540720478142508),(1303,108203214755541698256355366),(1304,1153060605781205161),(1305,633902378470032412652662685749),(1306,1728662),(1307,9371815283688270184476),(1308,108207678930658481849024550),(1309,12148162724),(1310,1108011964117164200),(1311,131956697145449),(1312,131947905556497),(1313,9445881521098861633714),(1314,12617949362),(1315,8781442908838572581009),(1316,2454463750954141640928243824713757),(1317,135255433822383),(1318,4686036011203080978492),(1319,3088727),(1320,138553766912117),(1321,132506654679190),(1322,15495837029652341907482),(1323,17114218662),(1324,4686036011203080994878),(1325,106115489857585),(1326,66497856896837421320347796),(1327,139648580722783),(1328,9445872513900143747260),(1329,127008962560169),(1330,9334903780586948034588),(1331,12101951383607364100113),(1332,124806717800596),(1333,125356406153333),(1334,8449626707038779580580),(1335,99135754568056224505733137),(1336,981897982156111924),(1337,1080989266169765993),(1338,1108012513872756871),(1339,886400735498763035596462563366),(1340,14093884496542821785631),(1341,815237302916988956),(1342,1153061709118619759),(1343,135255970693295),(1344,762645419262762739217893597204),(1345,16845807766),(1346,9408924972660920434886),(1347,15503605935),(1348,15503630486),(1349,17114243222),(1350,999895335282401430),(1351,1153027619224289430),(1352,1026919679208005684),(1353,981897982155816976),(1354,99135754491495030974652433),(1355,17114243207),(1356,1148557008100016303),(1357,9408947495607329104049),(1358,1135011022027219100),(1359,8191165085937522180148),(1361,12654934852911363571720),(1362,2535605765745018684318307206922268),(1363,131949516365865),(1364,17114243231),(1365,1085493419445690537),(1366,1130533264211607716),(1367,1153060605781254304),(1368,14093884496545103724606),(1369,1153027620096696465),(1370,12987016787982039638033),(1371,140203907670185),(1372,15237542081323005001798),(1373,98966181019700),(1374,140754602934431),(1375,140204712902849),(1376,120960373129285),(1377,6493974569610130817105),(1378,126035128867289459990429732),(1379,99136086640987943144554504),(1380,1080994217999302821),(1381,77380587620358628872519861),(1382,1080995317645164711),(1383,77380587534779238151790760),(1384,7121258449756281077788),(1385,9408654724793481027741),(1386,869296994543140880),(1387,314474553264218049228617269280),(1388,125351909728297),(1389,140750441906209),(1390,62871780364728738858016908),(1391,549693740342233662880023085176),(1392,1085495069049110703),(1393,9445881522746316783736),(1394,981897982156210240),(1395,1031445275040972933),(1396,1148557009710989505),(1397,83022121566304),(1398,1153060605781155999),(1399,77078355922227602391466014),(1400,115758115495227372037423126),(1401,1711506404651393084),(1402,14020097521898996146236),(1403,14020088509750529450013),(1404,114852565098911131373150253),(1405,1153027618821636253),(1406,107601076428255733926944872),(1407,14020088509750529368109),(1408,1022576859423588610241217159197),(1410,1153060605781156000),(1411,1157565308946219072),(1412,1157494381789184064),(1413,1148557006153785504),(1414,1153061708514517214),(1415,2576128491667288936085707345477676),(1416,1585320401457225760),(1417,99135754568059523376398344),(1418,108312969494662),(1420,9408978994411809783836),(1421,107598678076772488547999780),(1422,59243416400319521383055493),(1423,9371815281487770419216),(1424,711647912471830561),(1425,72845418376549428609794188),(1426,72845418376549429549342860),(1427,277332120402588641210264829996),(1428,140203101954168),(1429,13872514559911377379401),(1430,119860593524822),(1431,257520848090832965900827885576),(1432,107598678058758090038738980),(1433,1031427680908943508),(1434,12953493661),(1435,139103053660280),(1436,77078245453459833968918687),(1437,77380587593330981445533873),(1438,314474553190431072933779046432),(1439,314474553190431071832119697437),(1440,9445872513899338105005),(1441,111225787599528250737033264),(1442,9408965512753544028359),(1443,88512699531280),(1444,1148517422124417159),(1445,99515802632220),(1447,14020088509751603462235),(1448,14093884498194169970782),(1449,1153061709319905485),(1450,72845455265533977341075596),(1451,53199193144132843315757192),(1452,108203214755541699263078479),(1453,14462814868921438027822),(1454,7674638256168252850309),(1455,9408979010354729443485),(1456,8449419526606472929332),(1457,14966907031),(1458,1085473624679514269),(1459,99516138307731),(1461,132503634845865),(1462,1139548160517439645),(1463,1801456345166266374),(1464,12986944728737324990481),(1465,515044718053547161499015979150),(1466,319511),(1467,12618126945802657652809),(1468,140754603188462),(1469,13872496543863466156105),(1470,9445872513900143747292),(1471,626464157218668824716580651153),(1472,9445881516150924779680),(1473,1148550411634352305),(1474,2109625643747786017824911181217800),(1475,12618126954048994861078),(1476,8449500604049652498496),(1477,309521583664748079433361129501),(1478,299617157098853710880727236640),(1479,15503679654),(1480,4686035998005518393373),(1481,9445872513899807908013),(1482,9371977422622113644646),(1483,12618117933655130783814),(1484,299617157098894243277373513760),(1485,9445872442422223167575),(1486,761195758267564177),(1487,9445881522749001384094),(1488,139104395731103),(1489,108207678930658481849253958),(1490,20771581045703950444968154482511970326),(1491,9335137996365948010660),(1492,981897982155915292),(1493,1148550409084076191),(1494,761189707597742132),(1495,127245530462460982172885090),(1496,815244450481340432),(1497,9335178527112722612397),(1498,9335178522162772713645),(1499,1080990362527146057),(1500,120960977502356),(1501,1585388575674605662),(1502,77380144848956864553558185),(1503,111225344864159680946511889),(1504,72845344589573134576918664),(1505,128108541542441),(1506,12986944727638752886815),(1507,12986944727638752878621),(1508,15503532182),(1509,12986944728737324982289),(1510,99517749108869),(1511,135251071516819),(1512,8449626711987856973988),(1513,131957436235919),(1514,15503532179),(1515,127005741097110),(1516,31133566520765789206003734),(1517,15369412741),(1518,1148557009375502556),(1519,309521886338924840860489351197),(1520,125906229543045),(1521,140750441906335),(1522,66498041368786705845559444),(1523,12987079838376688615455),(1524,99135939067026007887781958),(1525,15503605929),(1526,519994060543543897531100373096),(1527,42374213577183541245723543120451878934),(1528,12148088965),(1529,544751954893100694836713070740),(1530,1585388571379613776),(1531,140754602025055),(1532,1482916),(1533,761188610569453640),(1534,671105070465261620),(1535,12986944727637813633041),(1536,70126110063690805383889065),(1537,106115489988767),(1538,6004071144361475757862777172295688),(1539,9371981909726180876393),(1540,140750441750685),(1541,9408654695101633388631),(1542,1859743),(1543,761195758737326215),(1544,108203546837467422882717769),(1545,9335097462319832473769),(1546,77380144848943670346776751),(1547,92918531563640),(1548,1148540514217484408),(1549,1139543212245295273),(1550,1148549312122773638),(1551,309520979644560129890420490272),(1552,130857454854310),(1553,10134519880),(1554,66499000473372251483439244),(1555,89162190343223924555874370),(1556,267898183872861566806644866236431474238642938836221975),(1557,1144013822497054846),(1558,9482765930569507987520),(1559,12987079847173117173777),(1560,1139532764468461688),(1561,12987016787982039916561),(1562,125908712800453),(1563,1153027620096696477),(1564,10000318560),(1565,126459139006569),(1566,76472970675221550867980420),(1567,707147614802550920),(1568,12618253054838561235026),(1569,1026913082138239072),(1570,11275280437),(1571,8560158547195238596744),(1572,1080989263015518304),(1573,864757655955570729),(1574,8412526037911579992116),(1575,8855247895680609230900),(1576,140750441799839),(1577,15503630505),(1578,8855473082259047522356),(1579,1728678),(1580,1148557009375174813),(1581,77380144848956864553672879),(1582,544750442702763470776633057400),(1583,657605269384102008),(1584,1080990362527146056),(1585,1148557008704340161),(1586,8191286701821508370577),(1587,633902378470253122025927737408),(1588,71637415128336662732808358),(1589,4706091006520444807941596649881622),(1590,1139532215585308700),(1591,1044962122512277637),(1592,124830114018639879542071318),(1593,124830483246278421471043671),(1594,13356023943),(1595,1747451636101980164),(1596,1540300898059345987),(1597,12618144968447303016470),(1598,9372026980360694530135),(1599,15503532191),(1600,1085494516742693025),(1601,5192923329040641060474117584036001),(1602,140754603188431),(1603,1035907085978312785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739861,get4 s2739861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124418c82d50b9d 0x11142058bdd108a 0x275c300837b173e 0x274c22285630c42) (w 0x2f6218cc601173e 0xadc15c81c901de 0xa9c61e861e8923 0x30d22b1cc690402)) (q (w 0x180e5be88670c06 0xacc2e38ac90c3d 0x205c622889c8567 0x12a40df84148c3f) (w 0x1d144cc8c14837f 0x171c522486785fa 0x193a4e9c30914c2 0x249c2e283091582))) (q (q (w 0x28c43a286048c9f 0x96c1ea8c828c0b 0xa2c58281cd0796 0x112422281610aca) (w 0x249c3a283ca924f 0x275e1618816924f 0x31e45080c71062 0x28c6222844902c1)) (q (w 0x53a530c7ed1069 0x1a1a359c4150d66 0x22743058687988a 0x244427e8c009543) (w 0x241c3a2827118c6 0x20c445088451542 0x23642da87ea9223 0x182c51886869543)))) (q (q (q (w 0x1052343c8a1190a 0x822086c40b021a 0x43424e84a1021e 0x1d140b082711616) (w 0x28c447d89070a72 0x127634388311142 0x2282250cbf70fa5 0x2edc6304687990a)) (q (w 0x10c631884309463 0x2032318c575188a 0x1f8462286310556 0x2b060ca899a8c63) (w 0x2b264208a11104d 0x193c581cbbb155d 0x18c014464f81ce 0x1b5432a81a706ba))) (q (q (w 0x4e421b836b06de 0x11f43fb843d0276 0xa63a487050e96 0x4ee108827b16e5) (w 0x1ec45e58ac10ee1 0x30c06241a7901a 0x7c341885b017a 0x1ecc0b9867308aa)) (q (w 0x116c305864f0a26 0x20b205ecc790e0a 0x69a061c8130c9e 0x1d0438680c3017a) (w 0x14343a4870511c6 0x13a42f9873f11fa 0x174c564845b015a 0x30e2f28631188a))))) (q (q (q (q (w 0x1dca062cba11019 0x5bc0c4848507e2 0x69e073864f144e 0x193e240816f155d) (w 0x1d0438681a70189 0x13a42f987490e0a 0x174c564845b015a 0x30c2f28631188a)) (q (w 0x204c508882c8187 0x20c2061cc450186 0x30c062c8170fe6 0x10f424340c3988a) (w 0x1f84061463187d2 0x28463f988188187 0x30c50887e11065 0x15d421840c3988a))) (q (q (w 0x11c41f387aa8863 0x28462268c6d0f56 0x2f1218cc5ef0631 0x1f844184a2782f2) (w 0xa8c2188c66955f 0x2b2659d833a8863 0x10c621889d31081 0x8ee05a823b16e5)) (q (w 0x219e184886714e1 0x6fc1b287750571 0x1cf20dfc30d0612 0x6fc4068a8317b6) (w 0xb4c2dd85c30b8a 0x6fe2968b7d1282 0x204c42a80651301 0x206c0b7877109ba)))) (q (q (q (w 0xf8c49c899b1582 0x311429688670612 0x11142198ac9015a 0xb4e62281bf0892) (w 0x179424082951245 0x25c13d8b22852b 0x5f40b987730f66 0x20b41b6829502de)) (q (w 0x232c04785f1106a 0x116c51589c9057a 0xa5c5ed873d01ce 0x20342898ae50862) (w 0x111422482d31896 0x2b40df8433089a 0x1f84061860b188a 0x30c4e9861e837f))) (q (q (w 0x9ec10e40c3837e 0x6fc0618aae85a7 0x1d142b686388187 0x21246288744837f) (w 0x2102218c80d104e 0x10c621883090556 0x30bc3b889850cd1 0x1d2462887050f62)) (q (w 0x20342f982fd0e8a 0x31145398a6b1042 0x116c0d380bc89bb 0x1c34471882d0e0a) (w 0x17cc3a0873f0e92 0xc2441988370ba6 0x1794622843109ba 0xcfa05ec0c314e6)))))) (q (q (q (q (q (w 0x2b3c41341a7832a 0x65a19fc907188a 0x1f320cbc16f0c02 0xfd40b987891566) (w 0x11f40cb88d10f56 0x311454f41978902 0x1d24382819708a2 0x17943058a6b0be6)) (q (w 0xcfc224844d0866 0x39c1f6419794e6 0x1ada218c5f30ba6 0x114456580e715d2) (w 0x10c43a487051606 0x182c19f81970546 0x1eca0cbca730bca 0x5cc1f1877315ba))) (q (q (w 0x120423e816f02fa 0xcfc22883e6867f 0x8cc382879315ca 0x1d24219844d088a) (w 0x18841da853f047e 0x174c300892b0be6 0x17940cb88331082 0x69c3b8419794e6)) (q (w 0x1c1462288211352 0x29cc53585f30e92 0x2b3c56d845b0bca 0x69e06180bd032e) (w 0x1d243828adb0901 0x116c2f28a6b0be6 0x1d24382864e867f 0x69c219833f0862)))) (q (q (q (w 0x116c53985e50c16 0x69e06180bd032e 0xcfe6228acf1019 0xcfc21988571059) (w 0x174c2f987490e0a 0x65c0d388331076 0x30c53985e5017a 0xd2c20e40bd8fc2)) (q (w 0xc7c53241978692 0x4341b28aba834f 0x26fc12b8a71056a 0xc2410e8b79190a) (w 0x23ec29c884505fa 0x95e46d880c821b 0x250c35e410d821a 0x311408682fd9082))) (q (q (w 0x29c2086c0bd0c16 0x2de20dfc309037e 0xc240df8a7107ba 0x112462282fd04ae) (w 0x436305810d088a 0x111419e818b0ecd 0x6fe08686010c42 0x14e40df8c8515c9)) (q (w 0x180431084451256 0xbf2086c0bd021a 0x436086860b188a 0x1f7a0dfc2770cd1) (w 0x23f442f825783b6 0x99c37e89c111c6 0x6fc3b889a907ea 0x31144108c4f0e8a))))) (q (q (q (q (w 0xc7e18480ad08b6 0x5f43a281bf0ee1 0xc2418f8c45034e 0x12d218fc0c3021a) (w 0x201219fc91f0b62 0x20d41a4c8a70b62 0x2f6c39e8a89105a 0xc7c41d8c45101a)) (q (w 0x43422d80bd0186 0xd2e3f98820863f 0x3bc2ed8b410919 0x206c37e88e30842) (w 0x2e6438b84850b4a 0x204c22d85e507de 0x286a1dac7f30696 0x31141da43dd83be))) (q (q (w 0xc7c08680bd0186 0x203205ec31f15b6 0xc7c05e8c450e22 0x39c20a40bd8fc2) (w 0x39c1598a448187 0xace07e82bc821b 0x1fec62282c70189 0x238c12b40bd817a)) (q (w 0x10643ed40c591fa 0x238c2a384cd096a 0x1d1212bc8fd12ca 0xecc20a40c5818a) (w 0xf6c0aa8b6d0b8a 0xc3c22680e10322 0x216c0788682863f 0x1c145fa80288767)))) (q (q (q (w 0xa744bc40298e92 0x206c2f880c50572 0x1fcc062c7710f62 0xa400084e301de) (w 0x5f400487410e1a 0x179447e850d02e6 0xa639f89651822 0x1ec439380fb0189)) (q (w 0xa407380e501ae 0x29cc30582fd1822 0x5cc0be873f12ca 0x25e2014c0bd0c82) (w 0x1a408843b58426 0x18c1ae8ac687cf 0xf6e1ed8b6c8833 0x12d6419831f0f39))) (q (q (w 0x1336320831f0f55 0x1bea1edc44d07b5 0xd9c0348415081a 0x254041807d016e) (w 0x3845bf827b16aa 0x1eac3e68789089a 0xffc1fe898686cf 0x5bc0c0878906ce)) (q (w 0x3842268801090a 0x49435944dd8f56 0x1f340b783930816 0x1134400848509ba) (w 0xaca26ec7ab01c2 0x145441045398be2 0x3840c783da8a2b 0x18860e486668c3f))))))) (q (q (q (q (q (q (w 0x116c47181fd06da 0x1552333cb090c9f 0x16c446e86290496 0x1ace322882c8d07) (w 0x148a1dac3b50919 0x107a35bc6710766 0x23641b685b5008e 0x1c4646e88d88d7b)) (q (w 0x211a3b3c40515cd 0x174c2df840513a2 0x5b4419803b0b66 0x1b020b6c2971476) (w 0x12dc13d80b304aa 0x1740f387730b46 0xe1453785f307c6 0x26c364873f0702))) (q (q (w 0x10541b6866706ae 0xaf454485bf106a 0x5b44168bdb0e7a 0x1444584845b0bca) (w 0xab446586191392 0x2b42ba829701ce 0x2f4322880d0c16 0x1aca059cc450fc2)) (q (w 0x1f8405e80b309e6 0x2e6441640b3815a 0x20cc43b85d302e6 0x1904583880d0a26) (w 0x1f84622860b0c4e 0x199e3f9881a82db 0x1e445cc80290be5 0xc7c3f08a6b1032)))) (q (q (q (w 0x5b4325834b07de 0x2cc62280bd0bca 0x174c5cc46b3815a 0x10c41f68ad10052) (w 0x182c1f786b301ce 0x2b4622834b0fc2 0x17940b6864b063e 0x204a014c0b3017a)) (q (w 0x192c3f98029188a 0x2cc05e85e502da 0xbf432088768053 0x114422d845d1072) (w 0x6ec254416d8c16 0x14ec0ef872706ca 0x176c24682b513ba 0x1bf4471842101de))) (q (q (w 0x17945cc84850b4a 0xfbc05e87e102da 0x123c0598c451042 0xc341da43ed8be2) (w 0x1ec4218c0fd091a 0x1ace0be81730ee2 0x1ec403e81770ee1 0x29d2360c0fd1576)) (q (w 0x2045b680750b8e 0x444015848d0a76 0x24dc22681550d82 0x5bc35981a70f22) (w 0xd2433385f107da 0xbf4059882102da 0x1f8405e880d0c82 0xa4409860b188a))))) (q (q (q (q (w 0x2f462287e102da 0x2f6c39e8a8a85fb 0x2cc17e87f30c96 0x31143f0816d0052) (w 0xd2c41d4029817a 0x2b4059802909de 0x1f32014cc450fc2 0xce2059c7ab02e6)) (q (w 0xa2433440bd8e8a 0xbf60b78b0482db 0xa24039897b0179 0x1f1c3c180fd017b) (w 0x5bc3d2817302fa 0x13741f183668697 0x5bc420817f0302 0x1a24361844287db))) (q (q (w 0x238c46c86bd080e 0x35c37d444392ca 0x284442280d489bb 0x250c6158b9c81ab) (w 0x1cea277c789104e 0x31cc41a81fd16ea 0x1a2c49686d48ccf 0x236435e85b1080e)) (q (w 0x23f4286896511c6 0x20cc2e986668a1b 0x1ace63987c08d13 0x3f45ce8c730efd) (w 0x18fc06a46b38d66 0x209c31f831881ab 0x1e5c0708b9c8633 0xa62360c0fd0eee)))) (q (q (q (w 0x30fa361c821128a 0x20163bb879700e6 0x1ee442fc0fd1739 0xdac17648678eee) (w 0x8644f186f285db 0x1e4c0708c0f01fa 0x217c3c542198f66 0x19145de48a78ed2)) (q (w 0x19d404b857291bb 0x165c0c4807313de 0x81c0e88744812f 0x2c2c46846759806) (w 0x2c24226897091f7 0x241e30587a51076 0x1134070830f17c9 0x1ed440d491f8f8e))) (q (q (w 0x250632282fc9273 0x20ec1a5c9bf0695 0xd24062497182de 0x2bbc3d884ef01fa) (w 0x2032062c029039e 0x199c3ad44ef90a6 0x294c45d475b8aea 0x14341f487f692f7)) (q (w 0x249445a873f06da 0x241e483844d01c2 0x1eac1a489250f3d 0x1dfa4c0c793137e) (w 0x5bc0bb8a630d5a 0x298c0fa87c0930f 0x26a6070885e83eb 0x39406b81d30039)))))) (q (q (q (q (q (w 0x27463c588a707ee 0x13ec29688dd1059 0x3841878bf293a7 0x1e5a4f1c7b90f2e) (w 0x1d9c21049ef889a 0x1d9e08880ef1846 0x39406b894d0de1 0x1ddc03981950ece)) (q (w 0xf8c4e9882d1482 0x35c05e87388ecf 0x219c07e810301ca 0x5f441689bf0f72) (w 0x308a4e9c16f02e6 0x20140aa877700fa 0x5dc3cb80e1061e 0x20b44e989ef13c6))) (q (q (w 0x1914576480582de 0x274e0e787b11042 0x29ac2e981cf1065 0x1e242868c8693c7) (w 0x16245828ac11902 0xfc400481e30c8a 0x194c1bf841c93df 0x6ac06780770d06)) (q (w 0x2e458486bd06ba 0x5b434787210766 0x1b5403981950512 0x22f43c1838d0d2a) (w 0x73c4f788a91042 0x238c00481e30c16 0xf941f188fd12ca 0x2144487416d87e2)))) (q (q (q (w 0x1abc58488410592 0x20dc41d838d0cce 0x78c305843702da 0x17cc39f87410012) (w 0xf942f2802913c6 0x1e920b6c1570866 0x21020d5c9ef063e 0x20ec41a866706f6)) (q (w 0x78c30584430356 0xa44f185f30e7e 0x190405e41ab8bca 0x1f1c576819501fa) (w 0xb261f889ef0f06 0x1a3c52986bd1069 0x1ecc41d838d01fa 0x10dc0b682c9106e))) (q (q (w 0x120458883e50356 0x238c4b28705090a 0x17cc5cc873f0e92 0xa40f185e513c6) (w 0x31cc40d416d8012 0x6ae0f183190a1a 0x16bc5458a7912f5 0xd74210849901de)) (q (w 0xecc35e88a30966 0x2bf41c686d50d1e 0x67c073800903c6 0x174c46c88a28593) (w 0x1794164837f8b4a 0x2f542bd88108593 0xdfc2f9457b89f2 0x15ec164870d0e82))))) (q (q (q (q (w 0xa5c14c8a3b04ea 0x23f40d580e717e2 0xa42f288e312ca 0x5b4161832b0012) (w 0x10cc24283e51622 0x155a0d5c1570902 0x1c543b287eb14f2 0x228c46c86eb0dda)) (q (w 0x90c34a85410e42 0x39c14c88a51762 0x168c2d28a6b0ba6 0x6ac39f85f30b42) (w 0x5b400480290bca 0xfc41f283ef1622 0x257418c41ab890a 0x110c2108a7901de))) (q (q (w 0x78c30588e311fa 0x1e72164c1570656 0x17cc53585d30a22 0x109c49b82c90e7e) (w 0x17940d58407086e 0x12140b682c30052 0x31045eb41ab8902 0x13f438688e30966)) (q (w 0x81c3a0873f033e 0x9cc0e685f31476 0x1b0c2e9829700e6 0x22a44108783128a) (w 0x206a164c0290bca 0xe34529868f0d7a 0x78c3d8881d01fa 0xc664b288e30012)))) (q (q (q (w 0x1f041c6868f0d79 0x7342bd83f70f86 0x39c14c8bf104ea 0x238c00481e30632) (w 0xdec353431992ca 0x3bc359811106ce 0x108446c8937168e 0x238c18c8407086e)) (q (w 0x1df442f87be8633 0x17cc53585d301ce 0xb240d583190e7e 0xfbc1f283f10866) (w 0x12142408b1107c6 0x5b416180290bca 0x3bc5eb88a282db 0x29ac2e9842111b2))) (q (q (w 0x238c4b185f30b4a 0x17940b686fd0e02 0x28cc35d416d8052 0x250434485131612) (w 0x17cc39f860b0aea 0x55c2f2802913c6 0x14720d5c16d02e6 0x7fc0ac819f0a56)) (q (w 0xd243cf81d518e2 0xbf40398289099a 0xc7c3d087a50ed2 0x5dc0b988fd0012) (w 0x113417687f68593 0x3bc39e801f07de 0x1dcc07080730222 0xb2441b883b0f26)))))))) (q (q (q (q (q (q (q (w 0x5cc0bb81ab096a 0x1c340b6816f0012 0x17cc39f88e30e82 0x6ae2f2802913c6) (w 0x21dc1f68b090255 0x5b430587b30d12 0x17cc3a487050e7e 0x6ac2f2802913c6)) (q (w 0x5b401489410aea 0xb260b7834a8257 0x7542f88a8103fd 0x1cc14483490f82) (w 0x1dfa17ec76b0f9a 0x7240ea80bd03fa 0x2f64df80fd07ee 0x26fc05e82fd0189))) (q (q (w 0x1d2c332816f0592 0xa44f185f30e7e 0x4cc09581ab0bca 0x5b409e813902fa) (w 0x35c4a686f2818b 0x1dcc07e8b9d01ca 0x3140fd43198f66 0x4cc0be83190592)) (q (w 0x17cc3a4870502da 0x6ac2f2802913c6 0x31fc3cf40c58256 0xb243d5878b0692) (w 0x31410c8b19063e 0x5bc01481ab0256 0x217c3b840c582da 0x24dc45385110f62)))) (q (q (q (w 0x4ae0bf81810586 0xa40b680c502f2 0x306c4e9880c818b 0x1754538416d8aea) (w 0x10cc222844912ea 0x16541f183d30c06 0x13ec322828b11ba 0x10cc3ad41ab8a5a)) (q (w 0x17cc1b6873f052a 0x20343da85d5106a 0x17943058c1b0356 0x6ae06284930052) (w 0x23ec492850d1169 0x2c445e58783032a 0x1d2447188fd0e0a 0x20842ea85f30e7e))) (q (q (w 0xd2e00481e30bca 0x121437e8b611571 0x2e641f785a50baa 0xa42f281cf0696) (w 0x1754277434b818a 0x6ac1a5883b1732 0xd2e06280290bca 0xd9e47188fd0e21)) (q (w 0x16842d2897d1561 0xc941b3873f0be6 0x24e414a84330d6a 0x182c2ba8c1b16c2) (w 0xdfe16184930bca 0xfb641089450cf1 0x214c213c2c316c1 0x121437e88e3083a))))) (q (q (q (q (w 0xfb45cc83ef0b4a 0xd2c161837f0887 0xd2e06280290bca 0x62c24283f10179) (w 0x1d2441d87c70e0a 0x17942f98b990e7e 0x2e240e78b6086ff 0x238c46c841d06d2)) (q (w 0xfb41f784850dfa 0x6ac1bf85a50baa 0xd2c06280290bca 0xdfe0e483f68357) (w 0xa3404b43ed83fa 0xf8c1f88771012f 0x2f741f686fd090a 0x24e43da82950866))) (q (q (w 0x14b460d87b1084e 0xb0c22182c309f6 0xa42f2834b0356 0x1ab43b841ab818a) (w 0x24dc0d38b33101a 0xa560b7817302ee 0x19d21a5c9d31075 0xfb627b80730512)) (q (w 0x24dc0d3808d0f21 0x304c1f6877102fa 0x206c24784f718de 0x203457788270692) (w 0xa540b6834b0f62 0x1d6c2268792811b 0x5cc249860b1282 0xa542ea85f30e7e)))) (q (q (q (w 0xa406281ab02f2 0x241c4b8416d8bca 0x238c0b9800903c6 0x17542f9873f11fa) (w 0x3140d58179052a 0x5b60b685e50052 0xdb45c4830f130d 0x113407087f706d2)) (q (w 0x23f40b683ef1302 0x17542f9873f11c6 0x17940bc8173052a 0x3140d5816f0052) (w 0x8640be831882db 0x247c16441a782de 0x2f417e42199282 0x5f409e8139137e))) (q (q (w 0x2f61f7847d02de 0x1fdc1b4836d03e9 0x2f44c080e1061e 0x8641f7847d0866) (w 0x238c47e8705034e 0x1d2c39f87490cca 0xa42f285d50be6 0x5b406281ab02de)) (q (w 0x2f4429808c817b 0x4ac06281ab0052 0x23601481ab02da 0x2f640981cf1059) (w 0x1f7a062c6450c09 0x21fc12b8873137a 0x21c43bb81951616 0xfd447e88e303c6)))))) (q (q (q (q (q (w 0x23401480c510f2 0x120421984850e7e 0x17542f987490e0a 0x1d9c046882d0bca) (w 0x1c1424284810866 0x17cc39f874911c6 0x2f401440c58baa 0xa42f280c5011a)) (q (w 0x308c15a40bd811a 0x24ec14c8bf1039a 0x23405e82c31026 0x1b043dc40bd8052) (w 0x20140bc817f0302 0x236014808d017a 0x2f60e78aef104d 0x31628487ed1161))) (q (q (w 0x4ae2838509073d 0x4e63d880e70531 0x281c34a824916b5 0xd7a0b6c0c50fda) (w 0x69e1c383810042 0x1eca0d5c4510f19 0x190457641f5957e 0x15144f28a608433)) (q (w 0x7d410c800d07ee 0x95e0f186010dea 0x7240ea8a071175 0x95c52f88af07ee) (w 0x278c2f9873f12ca 0x116c22880290bca 0x216212bc08d08ba 0x152c1c386df184e)))) (q (q (q (w 0xdb43f68a070916 0x62459c429587de 0x2406282950efe 0xb0c12b40c588a2) (w 0x4e414b8a988593 0x2efc06241398f62 0x2594367873303aa 0x1d1c1fb85450e1a)) (q (w 0x343a0873f0e92 0x179453588190be6 0x117428a845103c6 0x1e3430082571552) (w 0x114422e82c90272 0x29aa062c029011a 0x1c044b185f31552 0x17941648139018a))) (q (q (w 0x23422e84510052 0x5b424586de818b 0x242ba8a5312f6 0xa5463f88ba8593) (w 0x1b3c38282c911a2 0x1cfc3a4870d12ca 0x3f42e985f30e82 0x31452f88c9115e)) (q (w 0x2401481e30bca 0x234229845908b6 0x69c36384b0818b 0xb261c083a7052b) (w 0xa40fa82c30271 0x4e6046845d08a2 0x4ba17ec8771071 0x25840ea89dd053a))))) (q (q (q (q (w 0x341fb8c0d0572 0x4e43c685ef01fa 0x23422880290c02 0x1b3c16489748273) (w 0xb262f285f30e92 0xf8c1f880970f11 0x1ed44bd836d0592 0x124c00484fb0a5a)) (q (w 0x297c22d80fd1192 0xda41b68b94812f 0xb241f788d08633 0x23242498009012e) (w 0x19e204bc45b0632 0x25c2ea88271286 0x116c01480c50272 0xd640b64097811a))) (q (q (w 0x18fc31987c106da 0x1cfc4b286010aea 0x253a062c7490d9e 0x113407083db028e) (w 0x18043cf86a70efe 0x6ac63f8b38828f 0x1174228802903ea 0x180404b816f011a)) (q (w 0x15b412c89e68357 0x1cc181800d04e6 0x314590878b0c3e 0x5fc30080090f7e) (w 0x11442568b38818b 0x7d463f814683eb 0x116c22880c501aa 0x5bc22e845308b2)))) (q (q (q (w 0x6040bf860108f6 0xd940db8b1c818b 0x1cc08880f90eba 0x3840b78b2100ce) (w 0x2d7c0bf818113a2 0x5fc0c080c513a2 0x117422880290356 0x17542f98097011a)) (q (w 0xd5c0fb40678bca 0x1d141c08c0d0672 0x95c4208319056a 0x17cc3a486cf08f6) (w 0x3f454685e50baa 0x116c0338a5f08a2 0x25c0b78029011a 0x1eac4d48788818b))) (q (q (w 0x297c062817f0302 0x23422d802900ce 0x2d7c4134067812e 0x24dc45385110f62) (w 0x2f417e817f0302 0x1144014809700ce 0x19e046845d08b6 0x116c033813910fd)) (q (w 0x18fc3124067811a 0x25e2e985f2811b 0x2f639f88fd067d 0x20b2062c4ed10fd) (w 0x234206ac83309ce 0x30ec03340c5818a 0x180c22484028273 0x2374560859507a6))))))) (q (q (q (q (q (q (w 0x51e296828b0c8a 0x6ae41a84db1059 0x132c0148139028e 0xa2c06a41f580ce) (w 0x294c07f8811054e 0x19c5ea81d50996 0x7d43da802903ea 0x136c43f41f58052)) (q (w 0x136c40941f79176 0x19c16182579036 0x734100425983ea 0x26c418088cb16d6) (w 0xa409c8259036a 0x2a4209cc0670996 0x314c0fa80670586 0x4e43da80290272))) (q (q (w 0x28c403341398052 0x2e3c62341f58272 0x4e451f80668403 0xf644a6837880cf) (w 0x7d4033815f14c6 0x11b45bb40298052 0x19e47e88e314f2 0xa43fd82c5102d)) (q (w 0x4e601488310fe6 0x102c4e2415f8fc2 0x1b84493860483eb 0x24aa12cc0291062) (w 0x158c13e83310a7e 0x24443008b0b0892 0x30440e487351142 0x17cc39f8965140e)))) (q (q (q (w 0x57c2f284fd10de 0x224c2e988311262 0x73c12c80291136 0xa9e0af80291062) (w 0x19c503837f0f79 0x17cc39f896510de 0x31c2e980290bca 0xa9c01488930656)) (q (w 0x31e014893102be 0x1272153c4510e75 0xb2601487350d0e 0x51a17ec0c70586) (w 0x2dd425c414789f6 0xcfe2a383198fa6 0xdb42f281471136 0x1cfc4b2802910de))) (q (q (w 0xa42f288310be6 0xbf42ea80c702be 0x179405e85f2828f 0x51e1618146817b) (w 0x2eb217ec4db10dd 0x51c249881701ce 0xa40af80c705fa 0x51e22888d8818f)) (q (w 0x31e06380291129 0x228439a82191091 0xa409c883104b2 0x8643138c7c8433) (w 0x20c40638259039e 0x1f8409cc1390052 0x966176841e8433 0x2fc45ea87c517ad))))) (q (q (q (q (w 0x4e410c82c3102e 0xb2209cc0c70052 0x20c428281070c4e 0x41e0148139018e) (w 0x1c9210cc02913ad 0x864426884300d6 0x57c27b8c6f020e 0xa606381390052)) (q (w 0xd22063c6451079 0x21ec45b88cd185a 0x41e063860b1236 0x4e601485890509) (w 0x17bc4248c510add 0x4e4466834911aa 0x227445b883d1736 0x4e6014810710f6))) (q (q (w 0xa409c80cd1045 0x57e22d83488273 0x86615180290a65 0xe1a164c5bf0921) (w 0x7f436583e303ce 0x159437e87010b26 0x10cc59b861b0902 0x2c5410e82c90b66)) (q (w 0x2f3451289c71476 0x19cc14b80130022 0x5fc10c88d508b6 0x13fc3d387f3107a) (w 0x3ac1b6889d1156 0xa409c880709be 0x4342248ace83cf 0xaac46a410d8612)))) (q (q (q (w 0x43441e817f0e2e 0x3ac01487a7119a 0x4e40f38029113a 0x1864164841481d7) (w 0x19cc51d82ad0076 0xa5c01488ab01ce 0x227446a845b021b 0xa407581390c7e)) (q (w 0xa4605810c83cf 0xcac09c889d0c96 0x79c01480eb020e 0xa443d8029116e) (w 0x20f431a828481d7 0xa40758823019a 0xab452588ca820f 0x41c2f8829701ce))) (q (q (w 0x2c0435b410781d6 0xf3436587330832 0x1c0438188e311fa 0x2b6c3e484850dfa) (w 0x13ac460886117c6 0x4360148b9b07de 0x3bc0df899318d5 0x1d1424681db18a2)) (q (w 0x23544a9810d061a 0x3ac18f87a70c6a 0xfbc28188071156 0x21ec44e8107119a) (w 0xc5c3e4410d8052 0xaf446a82b301de 0x3342f888230556 0xfbc075810d107a)))))) (q (q (q (q (q (w 0x21ec44e8107119a 0x2a1c10e41078052 0xa5c49f89c9021b 0x4e61518029144a) (w 0x46408d836f001d 0x17f421b86b11342 0x1f2208cc45b080e 0x5bc0c581190d6e)) (q (w 0x116c2f488c110c2 0x4661e688fd11c6 0xce4602806515a9 0x3bc24682130232) (w 0x76c20c874509c6 0x1c3430e86cb0e66 0x1bf438087030d26 0x230443087090dfe))) (q (q (w 0x1e1208cc5e909d6 0x5cc0be87c90862 0x116c1f78119090a 0x189c325831f0f4e) (w 0x208c0d288cd113a 0x246a08cc0291156 0x4e44118119019a 0x201c075860b0a06)) (q (w 0x466083802910f6 0x235419285390f91 0x19cc5e6810c8237 0x3344118a25052e) (w 0xa40838119018e 0x27f40ff40cd81d6 0x1f40d980df04e6 0x87206fc073031e)))) (q (q (q (w 0x182457084c10a6e 0x2e0c1f985c30c0e 0x4aa075c6430ab6 0x267a083c8bd07de) (w 0x13c408e410d85e2 0x4761d6807a8233 0x2d641df85b50839 0x4e60c084848257)) (q (w 0x6962dd85c105b5 0x79e24789550991 0x1fe444684e91105 0x18542d086168433) (w 0x7d622381f484e7 0x125a142c4d70d7d 0x1d8c386871303ca 0x256c2a38a030ec2))) (q (q (w 0x79628c85d70916 0x16e33b805b0d09 0x2752155c17d1715 0xc72176c1bd14d2) (w 0x5260a4831785ae 0x183a18fc4350719 0xab21a5c273154a 0xa8c16e82eb126e)) (q (w 0xb96172804086b3 0x8744d182d51485 0x1f441a0833d045e 0xb5603a8110845f) (w 0x26621bfc2e70081 0x17e41a6439f853a 0x7f437e43ad8bf6 0xfb6400845d07b3))))) (q (q (q (q (w 0x23621f9c8c30679 0x2042213c40708ca 0x754102895100e2 0xa440a443197aa) (w 0xdb41f789d88887 0xe8e1d383a288cb 0x127628c857f034d 0x12b42fb85f902d9)) (q (w 0x12d60be8b708967 0x146a0f2c4d303c9 0x66c26444cd920a 0x134e62287268337) (w 0x183a271c435169d 0x147c30744ef8e9a 0x143616188628a0b 0x10cc21f8b4b0829))) (q (q (w 0x14561168a6c8a27 0x132426081d50a05 0x147621a81608a07 0x14ae1f7845308f9) (w 0x1d24382851d02c2 0x179401486f71656 0xe741c88397165a 0x134a28ec6f110c6)) (q (w 0x1824121821d0372 0xa4c16785cf069a 0x1c6c39b84f70bda 0x69c1b6841703b2) (w 0x12c445984a90d8e 0x145c28f86fb08b2 0x183c42b847d109e 0xd542ba89f50c26)))) (q (q (q (w 0xd4c1a783450dba 0x23ac39f84ed0ba2 0x1d2438286cf0e82 0x179401486f71656) (w 0xe741c88397165a 0x1bc41f7851d10c6 0x2ea4070841483b3 0xd3c0ec8433087e)) (q (w 0x2cb401486f706a6 0x218c1ce8391072e 0xe741c8839702c2 0x311427b871a83b3) (w 0x22cc36381a706da 0x146428f884f0962 0x1b741aa857504e6 0x23ac276834f068a))) (q (q (w 0xfbc23e86cf0e82 0x1bdc59587490e0a 0x2cb443185e50052 0x1bc41ce8391072e) (w 0x161c52d8ae48527 0xa4c16e860d05ce 0x13b41f7848702de 0x1d1c39987490e0a)) (q (w 0x76437885e51656 0x2cb443180290dee 0x5841ce8391072e 0xa4e1ce8391072e) (w 0x2bfc123832d0695 0x91e30685810b0e 0x90c25481b915a5 0x145c28c83ad109e))))))))) (q (q (q (q (q (q (q (q (w 0x11743ae824704e6 0x121c23e813308b2 0x10540b0844f07de 0xd54149872701ce) (w 0xd4c1a783450dba 0x1d0447584ed0ba2 0x1d1c39987490e0a 0x1bec37885e51656)) (q (w 0xa437b81d90bee 0xe441cb8b2d10c6 0xd4c4c481d9873a 0x10fc0b04243869e) (w 0x76412180e1003a 0x2cb443180290dee 0x5861ce83970722 0x1c2a0ecc0ff1691))) (q (q (w 0x872121c0f901fe 0x1c2c5b382d712c2 0xab40d68243129a 0xa5c0738a3b17e2) (w 0x91e3f082c3102a 0x121a149c4e90be5 0x2ba167c3e90876 0x64c196c0b907aa)) (q (w 0xd2e13b88c2868b 0x27621d6c45d08c9 0x87220bc45907ca 0x52269c2b9053a) (w 0x14762258447068a 0x14ce22584470029 0x1fd229bca5f0fb9 0x7541004539891e)))) (q (q (q (w 0xce414586468403 0x10b4098453f95f6 0x25cc0dc848c8263 0x10fc4ed454b980e) (w 0x8dc04d45638ba2 0x53c18d81548137 0x10cc51387cc8637 0xd5c0e480c307ee)) (q (w 0x25943828499140e 0x1cfc3a488a10e1a 0x22ec24585f30e82 0x16b443f89af0b7e) (w 0xa5c457896f057a 0xb0c41381b50366 0x17442f2819f0fc2 0x2354448802911ae))) (q (q (w 0x5bc03980b88adf 0x2f2c24083e30f12 0x17cc3a4870508fa 0x71c4d7822d046e) (w 0x724372422d90fe 0xad445d81f7046f 0x25bc11681b1091a 0x8b643f845d0bca)) (q (w 0x2c7c1f18a090f11 0x146423e8bcb0902 0x1d043a48ac50e0a 0x6dc45789af0be6) (w 0x67c116802f006a 0x21fc22e85d10bca 0x1cec2a088ba845b 0x230c4b080ef0216))))) (q (q (q (q (w 0x30240c886470a7e 0x21fc116843f0f56 0xa446b81cf0ba2 0x1372116c8a108ba) (w 0xfdc0f881110072 0x1f34081818b01fa 0x210444888d5045a 0x5cc24040398ade)) (q (w 0x5cc29b4103887e 0x152c51b82dd087e 0x235c622882712ae 0x21043e688910052) (w 0x8b646a80390ade 0x8da26ec17d0ac5 0xe5415a887f08a2 0x311441381150a96))) (q (q (w 0x21042e885e5045a 0xa446b80390ade 0x8b644888d51142 0x202c46a82c51285) (w 0x1eb448942378072 0x1f3416e8973087e 0x3f44ab8bdb146e 0x3bc622882712de)) (q (w 0x15bc42085e5045a 0x235401488d70072 0xe645082371122 0x17e421481350c25) (w 0x12c436a8481080e 0xed440d422d887e 0xf0c40687b105ba 0x9b41d987ad01de)))) (q (q (q (w 0x10fc4078b97083e 0x20942f284dd0ee2 0x203211bc36f0886 0xdbe16e82eb0a52) (w 0x50430b822b00f5 0x19f4335811f06de 0x11ec1c687b1104e 0x8dc229845d08b6)) (q (w 0x1a0426e87710caa 0x1cfc4b288e30e96 0xfbc410843f15ee 0x1d2438283e5045a) (w 0x17cc4b1874111d6 0x207422188250bca 0x47c0a1407b901e 0xe3401380230cfa))) (q (q (w 0x8e1ae82630932 0x12cc32186331035 0x5fc2288459101a 0x15d4407848708fa) (w 0x1ea013c5f5087e 0x8e40e880f0046 0x1ee0a280bf0281 0x3040a18173141d)) (q (w 0x47403d847b10b6 0x8a000c001000a 0xe343358001178e 0x208401383e5045a) (w 0x17e429285270a32 0x2bdc30986170b5e 0x238c4b286cf0e0a 0x258c340870d11d6)))))) (q (q (q (q (q (w 0x1d2c3a0873f0e92 0x293426e88270be6 0x207440785e51522 0x621f88190bae) (w 0x11f2002c45b1679 0xe7c19d40238ea6 0x1ee0c88340804f 0x61c19e82791185)) (q (w 0x9842c340bf934e 0xd2c19e40c189e2 0x169c330411d8682 0x5060998936823f) (w 0xde20a1c4dd0ee1 0x1bfa115c67700b6 0xfbc409411f823e 0x174430985a712ea))) (q (q (w 0x8b60bf843f05d6 0x258c2f985e51029 0x8b62e8822d0eae 0x9dc0c680950475) (w 0x8ee3f08822846f 0xf9431483c50701 0x1a4048426188be 0x98e31f8b528123)) (q (w 0xd2e22f83e508f9 0x23f430782f50a35 0x1d0439f82cd11d6 0x17dc2f98a59149a) (w 0x190c2b942f58bc2 0xce21b7c5970b3a 0x50c40b43959186 0xa0a1c80d032a)))) (q (q (q (w 0xa3c05c43c388ae 0xb1c4064429832a 0x17842318a4888af 0x126627d859688bf) (w 0x1942259c4471849 0x230c4db45258ba2 0x2c32294c277130a 0xf94230453f8c86)) (q (w 0x10fc2ec810c88c3 0x171c15b410d8bee 0x4aa2a0c5ef0c7a 0x17942f9412b877a) (w 0x101c2048220877b 0x5b6256816c8a97 0x17ca2b1c17f17bd 0x175c271456f89ce))) (q (q (w 0x10742da804689c7 0x11e4b288e3083e 0x15ce1bc83d71689 0x25222bdc1db057d) (w 0x17c420685cf05b2 0xac22bfc297091e 0x6e4252823d01b6 0xa5c24781db043a)) (q (w 0x1c3fa41b98afe 0x123c2f880170372 0x6e602c82be800f 0x17c414b84bf06f2) (w 0x27541a7423d8aba 0x13cc5f642b1894e 0x2c5429686f710c6 0x1b8c378855b0072))))) (q (q (q (q (w 0xac40de835314c6 0x1c11e84c503be 0x128c2f8848f052e 0x13140ef82b1162a) (w 0x17c4003848f047a 0xd440de82b0847b 0x123c26184c103be 0x1c1a25fc5f1000e)) (q (w 0xac40de816182c2 0x77c0dc87f48563 0x1c14b848f0562 0x1e25f823d0be2) (w 0x6e600384bd1439 0xa5c2f8857b0439 0xac653f81e6847b 0x255c4e482f9117e))) (q (q (w 0x12fe0dc82970be2 0x272416c82b10439 0x36c0dc82971292 0x36e24785f113ba) (w 0xa5c5f083dd02c1 0x1e06d800709ea 0x1ef206dc1df0569 0x36a0dcc77b02ea)) (q (w 0xac60b080db81fe 0x128a16cc8eb12ed 0x14f629e84c1986a 0x157606b80e5072d) (w 0x15ee06b80e510c5 0x11ca114c2cd0451 0xf9a166c38f0726 0xdf40cd43e781f6)))) (q (q (q (w 0x16d4244842306d2 0x1d04386849b092e 0x1d1c399873f11c6 0x121421a89468337) (w 0x18f21becb110902 0x126e2fa85af1746 0xe8c26c83a517d1 0x1d24367874111d6)) (q (w 0x15fe2e885e10be6 0x162633f824b16a1 0x32120b4c12302d1 0x84c24145938c82) (w 0x16560c789ca8907 0x24ba076c0ed05d9 0x138404b42ed8bb2 0x3ae2f780ea812f))) (q (q (w 0x1cc20f3c5f103cd 0x174c149459d81d2 0x8a628382288527 0xed22d6c509164d) (w 0x13ac20c43b581fa 0x4ae2f5812a8833 0x14a220bc36b082d 0x65c42d44eb8326)) (q (w 0xece0cb83b28a53 0x1272281c5f10a05 0x65c12c449d8afa 0x9662788522832f) (w 0x2e405882510141 0x21f426d88b88163 0x148e2a68b5084a3 0x15363cb84db0f3d))))))) (q (q (q (q (q (q (w 0x15f63dc84ed0f8d 0x20222ddc01502c1 0x204a2e7c87d09e6 0x1c3f745fb800e) (w 0x16b22fdc5fb09e6 0x28b412585770782 0x15de52c851b08fa 0x146a282c3a70a09)) (q (w 0x129a1dfc3c1077e 0xf060db83650b92 0x16f44b08aab0439 0xc0e1818b6c8a37) (w 0x17f615c829d0a35 0xfd40bb845d1719 0x60c2ac46038bca 0xd8c01e446f88de))) (q (q (w 0x29440da882486c7 0x21ac40145598baa 0xc5a306c2bd0c0b 0xa6c32e89491392) (w 0x253437b429b881a 0x73c302829b10d6 0x256402a825a8537 0x22e202ac4f503ba)) (q (w 0xab417c8b85047a 0x5bc2e782971392 0x6543c380650396 0x1f2c22e887d1012) (w 0x77614d889f0316 0x8f625f82970e9d 0x8f422d8b851171 0x1e1c0e5817d0b22)))) (q (q (q (w 0x1742e7887d0546 0x4ec1db80b4862f 0xe1c1ab83e30186 0x9540fe86c9070a) (w 0x22e415a836d0392 0x2a2c11e845b0c8e 0x21f41518591037e 0x9dc206805d0b9e)) (q (w 0x1b437b89491442 0x774088831700d2 0x234c3d4829b113e 0x11520dfc1090277) (w 0x235c47187050a52 0x1cfc3a4845d02e6 0x23c42b787cb14ae 0x2e405783d5012a))) (q (q (w 0x3bc43288c5130a 0x107a0eec01f0bca 0x22e422e836d1546 0x3bc07e8a870f96) (w 0x7743c381cb00ca 0xbe401a88ad14a2 0xab41578be11442 0x6fc40487a9052e)) (q (w 0x42c43e829b0b9e 0x4ec401889f0276 0xa6c3f0413b91a6 0x18343f041bf907e) (w 0x72e469883f01ce 0x1cfc2f985590fc1 0x17c445c82510c9e 0x179443e88d70396))))) (q (q (q (q (w 0x20fc14b8a3b111e 0x285a0e5c8d3113e 0x3bc54385d308ba 0x189c490881f1212) (w 0xa8c470898f0396 0x223c43e88d3113e 0x6fa0e5c0e7052e 0x234c44781cb0276)) (q (w 0x6241f3413b81ce 0x167c22d8420837f 0xc343ff41cb8b4a 0x8f6003888483bb) (w 0xbd214dc2930fdd 0x149218bc48102e6 0x23ac3868527044e 0x293409a82f4844f))) (q (q (w 0x258c21a8a550902 0x4d622d87490e0a 0x121a17ac45b0b11 0x2ff43fb43b782ee) (w 0x11563a4870508fa 0x1a6c394876f0aad 0x115409583ef07d2 0x16d420387eb0492)) (q (w 0x203c40e88d903fa 0x1cfc4b288e306da 0x11562e885eb16f6 0x2dba25fc8290019) (w 0x15fc2a88a790d2e 0x101c2d8836d09b6 0xda428145578812 0x2c6c1c384891036)))) (q (q (q (w 0x15140f481eb092e 0x1b3c39985810b0e 0x1d043a487470e1a 0xfbc40a85e50536) (w 0x13942ba84931026 0x208c0f188170ba6 0x110c41241e98a32 0x7a641181e90537)) (q (w 0x160a244c36b1625 0xa1c16944e594fe 0x15662d8866085a7 0x16461f2836b1305) (w 0x174426c82290c25 0x77c39342298bee 0x14c442b88208b9f 0x204c20a84a90866))) (q (q (w 0x1c9c07283650376 0xae415a85cd03be 0x20542f885db13ba 0x18162478827102e) (w 0x1812306c5fb1045 0x18342f987490e0a 0x174441381e30bc2 0x18164118443104a)) (q (w 0xd2c52685ff0b59 0xd5c130460d8bc2 0x10cc21d84151216 0x1c9c07288130c1a) (w 0xbd42e6829f03be 0x1c1415c82b50fc6 0x1cfc3a488fd0d9e 0x31340f48293026a)))))) (q (q (q (q (q (w 0x123410f86051032 0x17c4256880f103a 0x205422d81e30bc2 0x20942fb85d1102e) (w 0xcac41388230886 0x1f8c1ba85ac84c3 0x23f434c8655083e 0xc9c194840911c6)) (q (w 0xa4c52c88470e7e 0x207440c8c4d03d2 0x116c0f185e1101e 0xc5a1bac8230ba2) (w 0x101438284150866 0x20742f988470e92 0x208c2e8845b0bc2 0x209440a83650bf6))) (q (q (w 0xc5e07288230886 0x6843a085b50ebd 0xdd414988470a4e 0x1ec418b8819189a) (w 0x3bc55d80fd003e 0x1784256832b04c2 0x205c40a845b03c6 0x110c41285d1104e)) (q (w 0x68641184571046 0x238c47e87df1029 0x17842e885f30e7e 0x209c0d087ef03aa) (w 0x205c411829b1046 0x2aec0db8a9084c3 0x98426584311046 0x1fbc5e481a10fde)))) (q (q (q (w 0x6c421841a18342 0x98627b89b309ee 0x110c2f287431049 0x97413f8771102a) (w 0x75455b81ff1042 0x6841308a6b1032 0xa7c52b43179046 0xc5c02580710e4e)) (q (w 0x6845e4881303aa 0x66c28c8824862f 0x208c40a84430bca 0x2adc4108815077a) (w 0x7542f88317033e 0x204c535881901de 0x6845e482611522 0x2d8c31e419b9046))) (q (q (w 0xa7410e8a1f0ad2 0x66c5f585c70b96 0x2f240ea81a10be2 0x96e2b4825a8337) (w 0x211dc19b0475 0x110c412881505d6 0x50c3c840019046 0x17940d0822f00f6)) (q (w 0x208c2218825102a 0x3ac54d8813101a 0x156c11d880d0c86 0x17c427481e91042) (w 0x208c0cd87ef0342 0x30d45e88a708287 0x8744d18868845f 0x14c402184a48477))))) (q (q (q (q (w 0x76c2b983cf1346 0x16c27a86770456 0x10e24785f10d0a 0x10740318467001d) (w 0x152c1c282210846 0x1c9c1ab80bb00be 0xe3c1dd88991166 0x130c1b481df06f2)) (q (w 0x17c4407881d10ba 0x17ec24787ef0342 0x1b3c39f88e30336 0x20944108b2b0e92) (w 0x205440985e50886 0xf5c2a0400f9046 0x2064021800f097a 0xac2007c1a10286))) (q (q (w 0x3c1bc80170022 0x50c40c81a10086 0x5e14f8920801f 0x68402dcabb0e4e) (w 0x17c400784c903be 0x17e0a18819091e 0x268c05dc1bb045d 0x27845f742218c0e)) (q (w 0x79c11d829d080a 0x110c41285d10176 0x76c02f8221102a 0x17ec2f8800f0992) (w 0x2064247819b1046 0x105205dc1a10286 0x18f405d840b0856 0x17c07283650442)))) (q (q (q (w 0x3c26481db0342 0x50c40c848f0be2 0x5cc4f4879080bf 0x205c5e58b990ee2) (w 0x11c41e883df0f62 0x13ba05dc82308a2 0x268c20a81bb0866 0x2ec31e85c50bea)) (q (w 0x1d0447585d106ca 0x208c59587490e0a 0x77c02f855d00b6 0x208400784c903b6) (w 0x17940d085f10086 0x204c2478443104a 0x50c40c8823102a 0x181c29e8a70801f))) (q (q (w 0x77c25d872713ba 0x6842b3848f0be2 0x2064247823b056a 0x68400785690286) (w 0x173c15f40439576 0x2aec02185cd081a 0xfbc40b40438be2 0x128c02dc5170b02)) (q (w 0x12ec50d405f86ca 0x151424785cd00be 0x208459587470e66 0x179422188250ab6) (w 0x20642fd88151026 0x10c0cd88230286 0x12a202fc1a1001e 0x17c11d81bb00b6)))))))) (q (q (q (q (q (w 0x1d1c399804306ca 0x15a42ad88211656 0x204c2fd800f0a8a 0x20940a18819091e) (w 0x208c40a84430bca 0x1932007c19b0342 0xf9424240438c02 0x17e1f88a9480b7)) (q (w 0x1f8205dc5310931 0x1142ab41438bfa 0x1cfc47181fd132e 0x95c42a8b7b0e76) (w 0x3c40d85e31026 0x205422d881d101e 0x208c22188250ba2 0x178c12b85f28337))) (q (q (w 0x110c41285d11036 0x66c5a841a19046 0x116c0d0873f11fa 0x2054007881b0bc6) (w 0x66e4118443104a 0x1cec40941e7902e 0x3bc07e87b108ba 0x174440a800f1036)) (q (w 0x8864118443104a 0x208c4108c550459 0x204c0a18000845b 0x20942f7800f045a) (w 0x611088230886 0x19ec022840901e9 0x11ec1c681fd11b2 0x1f82022c8e307d2)))) (q (q (q (w 0x204c5ff8771173a 0x6843a487051046 0x209c3d88001126e 0x3d6007822103ce) (w 0x10cc40a847708a9 0x50e4118443104a 0x11541ab84770701 0x1b3c07a8433082a)) (q (w 0x204c12b88550e92 0x206c00089370342 0x20540f38827001e 0x64118443104a) (w 0x1c1451381431001 0x178c26d8b7b0e92 0x208c22188250ba2 0x206c0008813102a))) (q (q (w 0x2672000c817001e 0x3d62f18b7b149e 0x25ac00681c91471 0x66c46c882708a2) (w 0x1cfc07788e312ca 0x136c5bd836d01ea 0x1714007881b0bc6 0x174440a84050b9a)) (q (w 0x205c0008443104a 0x183a000c8131046 0x50e21d847d074a 0x10cc409825708a9) (w 0x110c412800f1036 0x15e4413419b9046 0x3c40d876f07de 0x110c4128001101a))))) (q (q (q (q (w 0x1e4408e88131046 0x5bc0bb81730ee2 0x20340cd847d0902 0x204a0d0c45d0002) (w 0x1c044b181e796f6 0x110c41285d10342 0x208c007881b0bc6 0x92442c41a1902a)) (q (w 0x20840f487ed140e 0x1b1c2f782f7034e 0x12c41c388270d16 0x2074228847708b6) (w 0x2594000880d101e 0x1b3c42a83a30e7e 0x3c40d84db0e92 0x1ec440a819b1046))) (q (q (w 0xa6a0cdc7910342 0x66e411819b087e 0x209c0f4c6431579 0x1144000880d08b6) (w 0xfbc40a80019042 0x1ec40cd8481090e 0x66e3a487050342 0x1cec09584070089)) (q (w 0x203c40e847d11b2 0x1cfc4b288e30342 0x206c26d87490e0a 0x174440a819b001e) (w 0x1164118443104a 0x126c4fa85050529 0x41c088270bde 0x114228847b08b6)))) (q (w 0x110c42a88250ba2 0x178c407881d102a 0x1d0447581a10f62 0x1d24367873f12ca) (w 0x3c40d882309b6 0x18336 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13909655732842417168436),(1,262470492037476332793191841836),(2,314474553190431071833931874336),(3,15504023733),(4,67),(5,16510312614),(6,140204511707358),(7,15503622196),(10,119860593524869),(11,17113989267),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(17,309521886338924840862301683772),(19,1153054008711545011),(20,16979533911),(25,8117414157133615939717),(28,17047003262),(32,4685909879624235917343),(33,1157565308813050048),(35,8377363110718388754013192211447848),(39,16040648841),(42,72846562322417913339175047),(45,12986944728737727979552),(47,99135754568056224639950865),(51,124826276812123779788972063),(61,140750441808029),(69,4462640200925449885942090529144952),(70,9408979020803647176861),(72,7674566198024459092103),(75,1693419988264558693),(76,9076838540035581272207),(77,108312969576589),(78,13825605775),(79,113260906021007),(86,1376296),(88,515045321926098099812703469702),(89,9371657643955940237345),(93,72846562313399169212326057),(94,314473344264683521396938883159),(95,1153054008711307421),(96,111225344855139287552073769),(97,120960373522613),(98,1144046255204147305),(99,1157564208629350464),(101,140750441906333),(102,139103523110999),(104,126112335646474244),(105,86321663099000),(106,1026926276277772352),(108,8117414157133750182035),(109,1892487),(111,815244451823886469),(117,1148550411701772481),(118,127558718234757),(122,36574286151886229029330966),(123,87421308928120),(128,10671595667),(129,12987070831177568083997),(131,13577884560991651110985),(134,38388006895683748143300637),(138,999905232296411295),(139,2150128559605231334346751075393563),(140,111225344864155832655675433),(141,9371986420472230715455),(142,1153027618217631889),(143,13023964331421091987516),(147,63475505413779753958277267),(150,12987070831176427241489),(151,4868370109736605133493845550612626),(152,995397782834733202),(154,4203863354137060191854404140725752395200987188),(155,262463237744553761983627837444),(156,12986944728737795022865),(157,16912916604),(159,240188175866838092727716053004),(160,10537312308),(161,940940819941250617650820399181),(163,12618577305764924899401),(164,9298154414233064145051),(169,111225344837124888237309997),(174,1071984270166507670),(175,4685981958111478079561),(176,131951194325124),(180,8191196629828961017998),(182,487305287043602413890328299680920874065986),(203,484618917385840316845448570179328858570756),(204,1153027620096835729),(205,13909655732841141927968),(206,1153061708849987707),(210,1112492474604183709),(211,812186592599971416576866459718),(213,1035933475532513344),(220,711647912404721697),(223,87421107708039),(229,12618144967897949855766),(231,12953493673),(235,5111553493986321388491186645729312),(236,140199880630407),(238,1153061709319512237),(242,314474553264290111771061764137),(243,113645668416642111744303156),(244,1148550411030372511),(250,140202430685341),(251,1144040757646008425),(253,12987016787982040137801),(254,124825428261900238379884582),(256,1044962120096358536),(261,138554573168781),(263,307041168638452088749129302044),(266,7748348669620493910163),(268,125355600715862),(269,114852565098911131977089069),(270,12483674284),(275,8458079279276121550873565743300653),(276,63140905975324750946952262498361131036),(277,1148550411634647246),(283,515044718680813029445344657553),(285,9408879933364702134444),(286,125906228920406),(289,10134519894),(290,108203214755541699464142895),(291,8120877121),(295,9445818463007429484711),(296,1135033558257049705),(297,1044962122512343215),(300,539068416266718458408634578121970246172713),(301,9408879905874562564238),(305,140204713058509),(308,111225344855152483302383633),(310,12987070831177568362525),(313,1711436585126035516),(322,99136086636478846428848196),(329,1693419988264460329),(332,1139510223205376148),(338,9408979023553701093565),(339,67402079078055601664237590),(341,309521583664748079433361104913),(345,16510263455),(346,1360022),(350,16510263446),(356,63777404489488222831435849),(358,17047478477),(359,12987070831176427577376),(361,132503634845841),(362,50780788057539330024980612),(364,15385579921719079895100),(365,9224218816401005338781),(367,14905446626656480772125),(370,4685909879623765975069),(372,114852565098911131977130029),(374,1711436585125765173),(378,115457101809206639528173615),(382,66527500755040),(383,103915996954781),(385,1139548160517324957),(392,7084401004151520624668),(393,720662262109577349),(394,126455112474729),(396,1022646675664506670913795317830),(397,5111711971772587458231506138464396),(399,1010196854899879905402200621122),(406,7637744768020833730696),(409,311994441502579288907440308268),(411,702644013698023452),(415,8377521569764016930696853715607622),(417,16845684886),(418,62569032400989367489888392),(419,1616858794599284840),(420,4685981958111276752969),(421,12987079838376689000521),(422,309519165997544756919495245870),(423,108311694327940),(424,109411205955716),(425,116008275722372),(426,124804368744580),(428,815249397478072381),(431,1459221259950268420),(433,7563903741933061734533),(435,124826276812127629019258942),(439,4888645092304779248445423617441966),(440,8744747577974843482260),(443,262474421489161483201370275844),(444,13826056326),(445,140204713058535),(446,479138343962291102634094280808997119688736),(447,4686035998006323879967),(453,108205022599511867673821254),(454,15053020595190753755202),(456,112709740839044),(458,869291496784003229),(459,113809252466820),(461,140199880605846),(462,120406322233476),(463,132504104624305),(464,13208413748962578186278),(469,262472305979671133941301526556),(470,279805582297411222430007156758),(473,983027758704023976658424029188),(474,1040437629412434065),(475,12986944727638283116561),(476,13208413752811003355174),(478,1693419988130267223),(479,14093884498194371059791),(480,8560320695473521459333),(481,17614238573113873849913672600012554271),(483,68629144009654251201440942259461283910),(484,139101174407316),(485,1153054008711545001),(486,15237582624165011775561),(492,106691540967680800759291942),(493,626473226597592412882832957588),(494,15503605895),(496,631424986976067851714540331158),(499,720663361486987399),(502,2109625643747527731878833028382751),(505,1153027619157180573),(507,1360031),(508,6815166954715201037145109479039009),(509,2271892347914856037619194541916176),(523,3579060206902842753046),(524,99136086627477144262221829),(525,1010191111911895880212456988738),(527,1540282755446259734),(530,108313439240333),(531,12618144960200965808201),(532,8892267498363100954760),(535,1004404982089474194),(545,139100301500468),(559,314473344264683517546634403869),(560,12986944720490987782175),(562,279805582297442755326731616278),(567,1148538312174313622),(570,14966956190),(577,869289845570257029),(580,99135754568063921825587208),(582,15503556758),(584,74355505411116228110114889),(586,933445177517486532621052477519),(590,6653432572926306143524798847303729),(592,8377269068681112386913898867507222),(597,8707908145667604676708),(601,8080394567646874599564),(602,12986944728737324965905),(607,140203706269846),(608,8707908163813708087502),(611,9408924972660920205478),(614,314474553374993101358885568606),(617,135251608567958),(620,14020097521899533074524),(622,309521584181288440345229762577),(625,14020088505353087230043),(626,1108016915409158312),(629,66498041319241612252029068),(641,8855509139100794634438),(645,448179029088864419654016999516),(646,657599221734055989),(647,69275675426846),(648,16980025501),(649,63475837468670134038831197),(650,1031448572636569773),(653,1085493416761303190),(654,547227834528895546174341185669),(657,115457101809206640601972815),(658,14020097521899533074492),(660,983027758704023976658423955460),(661,106389641527147773230243913),(665,121509860581509),(667,5152123266163334911300163105947680),(668,1044962122512515238),(671,1148550411634589889),(672,140203706269862),(673,633901471333153050184327233708),(678,1035913684323213340),(682,13503521126143398363182),(684,15385147571205036466236),(688,1153061709319905487),(689,37783433390982036237852701),(695,13872496543863466139721),(696,628947897750361596845895303334),(697,1148555360443359366),(699,2341916595716227707822813106356631589625984291713453604908),(701,10000318584),(702,1080950780108546078),(703,38388007003775638369280070),(705,1108011964117139624),(708,115457101809206639326847023),(710,1085497268072390820),(712,257520848090864494397089906696),(713,140204712779969),(714,990895282651799685),(716,77380144857966262764306577),(718,8449347462419258081413),(725,9445818464107209556049),(726,33854018585804027250196524),(729,990907379897245829),(732,138003474841748),(733,8855419053362740609158),(734,1859734),(740,124809335308436),(749,2056342),(750,14905527723889661870132),(766,1108018014853603478),(767,14093884494344268259387),(769,299616552525263439123412410385),(784,1540282755446259751),(789,14093884494345342033979),(791,1080989262948409417),(792,12986944719391476154397),(794,9445881522747994546296),(796,140754603065566),(797,131401304367238),(807,124826276816636177120157769),(810,1787965337157812228),(811,77380329289354562065809576),(812,1823994134176776196),(813,1842008532686258180),(814,7748447747163028619411),(815,1751958533056086060),(817,1769972931565568044),(818,3547445),(820,140750441808017),(822,3547409),(823,14352044320389790793794),(824,14093884494344268242975),(825,125356473647236),(827,1148550411634647238),(831,14093884498192559169598),(832,3547421),(838,10883889788148015767558),(839,3350823),(841,3547433),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(849,14093884498193834369086),(850,87971467542664),(852,1107983376009166968),(853,140754603163886),(867,3252549),(869,3449161),(870,3481929),(871,3514697),(872,129661795582611912733114394),(873,140204511707231),(874,14610298737421724516418),(875,37885452343621056187385058833258324006),(876,3318097),(877,111225787599526599590420497),(884,314474552969101674194794111049),(886,3514711),(887,1026900988382969956),(888,80273342496840),(889,864771401797632064),(891,1134987379439861884),(893,1143994578694602878),(898,3514721),(901,80273342496854),(902,3416421),(903,3449189),(906,3481959),(908,14020097521897922011165),(909,1035908187637710950),(910,1071984270167023791),(911,2271899778577775274351287710793772),(913,68623971425745345577507974570825662468),(914,80273342496864),(917,21104030009139818081447655068085469228),(918,2576175540341064627155384631164976),(921,3481969),(924,657604719426961424),(925,36574286151890077655572502),(926,105563250786368),(930,139101174472878),(938,119860593524856),(942,711649014467035166),(950,140204713033921),(951,38388007003775089955758153),(954,13221683332),(960,12987079838376689066064),(967,12618036868861838041110),(970,10134519928),(977,1153061709118578919),(982,4612231011163079073852),(983,8412471989218493407262),(986,132506655170729),(987,77380144857964061660651685),(999,1148550409084117152),(1001,124825649627337670324174870),(1002,114861087508177387602190381),(1003,63145550647122476797166260155119534116),(1004,623994625734856653080328503432),(1005,115465033918161135642271766),(1008,11275280449),(1009,14093884498193632993367),(1010,309519165702428384634585186336),(1011,1148555359436914863),(1012,15436013655),(1014,13208364209366677250121),(1016,1153061708850118822),(1017,16980123829),(1019,62644331797942882655582522572473442374),(1022,140204712665245),(1024,12986944724889504325663),(1045,623994626029937016361509421204),(1058,1153061709319733421),(1059,36574286156393677283016726),(1062,125906229469331),(1066,1035926876180766772),(1067,106390158108042179981795401),(1073,80273342496888),(1075,761189705718153232),(1083,864790642713690142),(1092,1085497268072390852),(1107,6235702139821572194320),(1119,106115557138606),(1121,106115557081245),(1123,1153054008711487648),(1125,139100905971886),(1132,12618036868861838114889),(1133,1153061709319479477),(1135,12618009843414641926166),(1137,3383639),(1138,12654934852911363571780),(1139,1481735960290443286),(1140,255044061059611549399232200712),(1141,3416445),(1142,3121505),(1143,111225344855152481960271920),(1145,1071984270166614182),(1146,13909313449923613081608),(1147,544759509646406076895413289100),(1148,1540282755446104086),(1150,3383679),(1151,2576175541550174941234547688718396),(1152,3121521),(1153,119858781192347),(1157,2271904730338006202848682145497134),(1158,106113677393950),(1159,1148557009375428796),(1161,292183169117068167445876023318),(1162,314473646569911886701293961248),(1163,1724931989905735712),(1164,111225640025578959729721392),(1165,1157494381789249600),(1166,31133566489237843035340822),(1168,17114218646),(1169,292183169190877664491053039648),(1172,869282149592907918),(1174,14093884496543895789647),(1176,1035953266741813344),(1177,106113676853276),(1178,716158662750683278),(1181,9999810612),(1182,106114684551229),(1183,10000203828),(1188,12617949331),(1189,140750441808031),(1190,1384583),(1193,17046626391),(1195,12617949332),(1197,14093884498193834369118),(1199,933444573054567718107344601165),(1200,11745435798),(1202,3383655),(1203,14905541226988472623148),(1204,1153027619626942609),(1206,1148550409084018848),(1212,869298094659068049),(1215,257520848090887012944982867976),(1217,257520848090832965900962103304),(1218,106115355779217),(1220,115461875466333),(1221,5172623587974540044250990628823190),(1222,309521886338924839761984585760),(1223,99517749117085),(1224,11990861078954968186946),(1226,12148048020),(1227,12618144956902162448454),(1228,132504104681649),(1229,139104395731104),(1230,12618036865013211799574),(1233,140204578291884),(1234,114852565098911132782436397),(1235,1153027619291390109),(1237,8191196629828961018006),(1238,114852565098911131373248581),(1242,103669558433004410817028104),(1244,6653204823395318155408606977638408),(1245,99136086640987943144570948),(1246,127004800778280),(1247,140204712665248),(1248,279807698175895012607363776544),(1249,1148555360443678815),(1251,103366241173637),(1252,99517749108884),(1253,8117414157133615865989),(1254,140753663172753),(1255,869298093987963025),(1258,1044961022799282309),(1260,29319919505397767626555414),(1263,1153054008711315613),(1266,1040437078246555688),(1268,936835043887792261),(1269,87970863448087),(1270,72543150028157623897014408),(1272,15200585535083281694728),(1273,37783433305411991298629661),(1275,14020088513050473570349),(1276,12986944728738600427593),(1277,279805582297442758076450619465),(1278,53199193175658590463164552),(1279,7084252354570109820981),(1280,7261830582517546880699940540317702),(1282,14093884498192089227295),(1283,13208332683068834390054),(1285,108203214782563847118676038),(1286,292183169190877666690411528214),(1289,9408771818932743168154),(1290,38388007003775639711350813),(1292,9224480049372071608498),(1295,77077544414117043620905126),(1297,869294245563105428),(1299,12986944727638753157151),(1300,1107994921686679684),(1302,314470321470415540720478142508),(1303,108203214755541698256355366),(1304,131956831363177),(1306,1728662),(1310,1108011964117164200),(1311,131956697145449),(1314,12617949362),(1315,8781442908838572581009),(1318,4686036011203080978492),(1323,17114218662),(1324,4686036011203080994878),(1326,66497856896837421320347796),(1327,139648580722783),(1331,12101951383607364100113),(1339,886400735498763035596462563366),(1340,14093884496542821785631),(1341,815237302916988956),(1342,1153061709118619759),(1343,135255970693295),(1346,9408924972660920434886),(1347,15503605935),(1348,15503630486),(1349,17114243222),(1351,1153027619224289430),(1353,981897982155816976),(1355,17114243207),(1358,1135011022027219100),(1360,886468435344661454830715985993),(1363,131949516365865),(1364,17114243231),(1366,1130533264211607716),(1370,12987016787982039638033),(1374,140754602934431),(1375,140204712902849),(1376,139104395731089),(1377,6493974569610130817105),(1379,99136086640987943144554504),(1382,1080995317645164711),(1386,869296994543140880),(1387,314474553264218049228617269280),(1388,125351909728297),(1391,549693740342233662880023085176),(1393,9445881522746316783736),(1397,83022121566304),(1400,115758115495227372037423126),(1401,1711506404651393084),(1402,14020097521898996146236),(1404,114852565098911131373150253),(1415,2576128491667288936085707345477676),(1418,108312969494662),(1422,59243416400319521383055493),(1424,711647912471830561),(1426,72845418376549429549342860),(1428,140203101954168),(1429,13872514559911377379401),(1431,257520848090832965900827885576),(1432,107598678058758090038738980),(1434,12953493661),(1435,139103053660280),(1436,77078245453459833968918687),(1439,314474553190431071832119697437),(1441,111225787599528250737033264),(1443,88512699531280),(1448,14093884498194169970782),(1451,53199193144132843315757192),(1454,7674638256168252850309),(1457,14966907031),(1458,1085473624679514269),(1459,99516138307731),(1472,9445881516150924779680),(1473,1148550411634352305),(1475,12618126954048994861078),(1477,309521583664748079433361129501),(1480,4686035998005518393373),(1481,9445872513899807908013),(1484,299617157098894243277373513760),(1486,761195758267564177),(1488,139104395731103),(1490,20771581045703950444968154482511970326),(1491,9335137996365948010660),(1493,1148550409084076191),(1495,127245530462460982172885090),(1497,9335178527112722612397),(1498,9335178522162772713645),(1500,120960977502356),(1503,111225344864159680946511889),(1504,72845344589573134576918664),(1505,128108541542441),(1509,12986944728737324982289),(1511,135251071516819),(1513,131957436235919),(1514,15503532179),(1517,15369412741),(1518,1148557009375502556),(1520,125906229543045),(1521,140750441906335),(1523,12987079838376688615455),(1526,519994060543543897531100373096),(1527,42374213577183541245723543120451878934),(1528,12148088965),(1532,1482916),(1533,761188610569453640),(1535,12986944727637813633041),(1547,92918531563640),(1548,1148540514217484408),(1550,1148549312122773638),(1551,309520979644560129890420490272),(1552,130857454854310),(1553,10134519880),(1556,267898183872861566806644866236431474238642938836221975),(1559,12987079847173117173777),(1560,1139532764468461688),(1561,12987016787982039916561),(1563,1153027620096696477),(1564,10000318560),(1565,126459139006569),(1567,707147614802550920),(1569,1026913082138239072),(1570,11275280437),(1572,1080989263015518304),(1576,140750441799839),(1579,1728678),(1580,1148557009375174813),(1581,77380144848956864553672879),(1582,544750442702763470776633057400),(1583,657605269384102008),(1586,8191286701821508370577),(1592,124830114018639879542071318),(1594,13356023943),(1595,1747451636101980164),(1597,12618144968447303016470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c42a862103f9 0x206c41184db0e7e 0x66c0008479001e 0x208a000c813102a) (w 0x17440f340458886 0x178c0008045104a 0x205c411800f1036 0x3e29080c08003)) (q (w 0x1160a6812312f1 0x30644685e30479 0x28f2095c7cf0001 0x20cdc341073e) (w 0xc2400041a1917e 0x8861d389ac83cf 0x2d5a116c5bf0579 0x2612117c8c309d6))) (q (q (w 0xa4436423d82d2 0x17dc47f424990f6 0x9865f8800084af 0xa5615c829f02c1) (w 0xa6e0b383df02c9 0x2212013c0270cad 0xad2158c5e50bc6 0x2fea026c04d0096)) (q (w 0x2f5427c8201129a 0xafe62280008403 0xbde43c82011889 0x1ee416e843f167d) (w 0x2cd41598a450f2e 0x21bc17b8001052e 0x266c43e85d10be2 0x21e4321887f10f2)))) (q (q (q (w 0xbdc46382be85ef 0x21f2100c8790402 0x62c3dc82491722 0xaaa15fc1910f2e) (w 0x3ac43e84510996 0xafc43f837b0a7e 0x6543bb81910f2e 0x291454388be8557)) (q (w 0xaac00042f7852e 0x21bc43c820105ee 0x244c07785fc8403 0x2e2c2d883151876) (w 0x178c436845d13e6 0x92443e843f10e6 0x21bc15f887f0bde 0x1e5c0c587b902de))) (q (q (w 0x13fc2a142498322 0xae42728c2317b6 0x17bc29b42ab852e 0xcd4198843f0556) (w 0xc544e4887d05ba 0xa5c0e787f3148a 0x1e5c12480011276 0x21bc0b7818b0322)) (q (w 0x1e5c16e8a148493 0x2cd4522831510fe 0x414b81cf0f9e 0xaae4cd887d10de) (w 0x107c210840906ed 0x3f400f886d14be 0xafe43a80ef1846 0x8041248c450555))))) (q (q (q (q (w 0x190c1a042ab90f2 0xafc4b088c285ef 0x10fc21a88e30f2e 0x17cc526873f0876) (w 0xb7443f85d10bc6 0xf04611851a857f 0x10fc3cb80e105f6 0x39404743098866)) (q (w 0x27443380730852 0x1e5c14d816502fa 0x146c3dc88c305ae 0x3bc0ac852f12c2) (w 0xf8c20f85970176 0x19fc3c08545095e 0x238c47e87050fc6 0x184c00287510eb2))) (q (q (w 0xafc2658c3b0612 0xce416e886d08b6 0x17dc14585d110e6 0x266c43e896d10fe) (w 0x21e410082490556 0x2cd400040bb90de 0x26644618a5c8403 0xa124c18704f2)) (q (w 0x50c2bb42ab8652 0x23ac47e870509b2 0x1d0439f8749026a 0x29342f982f305c6) (w 0x10fc2fb85d10bc2 0xafe49e8a4c826b 0x2202171c0291109 0x9e419d42f38052)))) (q (q (q (w 0xc5e21d872a8613 0x582198c3d30801 0xcc219ac775002e 0x5f408643318762) (w 0x1c3447587d686eb 0x5321bbc5190bae 0x1edc2a141318262 0xe3e12585ac829b)) (q (w 0xe7e21a85f90045 0x2048c1890121 0xab400043a396ce 0x39e0738000855b) (w 0x16ea1d2c01506a5 0x12221d3c01b0032 0xec622c836b11ce 0x28321d2c0190749))) (q (q (w 0x31da1e0c453086e 0x3f418943d38cde 0xb4c5ae43d7830a 0xc1e183800087bf) (w 0x108e28c851f034d 0x21dbc3f1076d 0x271c00044318a26 0xf8623883e08887)) (q (w 0x16a22ac47118c9 0xfac1c4405b88b2 0x6b400042218442 0xabe1578000835b) (w 0x215ec2bd0001 0xc1400042f985f2 0x38e0718000860b 0x20d9c1b30001)))))) (q (q (q (q (q (w 0xc040004297852e 0x6d60da80008603 0x7120dec1bd0001 0xa8c0e341c58546) (w 0x70615181c0838f 0x2188c3110001 0x265400042ff85fe 0xfae54580008713)) (q (w 0x222bcaa90001 0x232c00044679392 0x11e646d800088ef 0x2a7223dc9690001) (w 0x20ac00044898546 0xf261e480008933 0x224dc9570001 0x1fcc00044af931e))) (q (q (w 0x12ee5f680008963 0x225ec65d0001 0x73c00044e5909a 0x13ae2d98000839f) (w 0x2277c6730001 0x144400044ff97b6 0xe6e1cd80008a0b 0x2285c50b0001)) (q (w 0x2a24000451190ee 0x45608a80008a27 0x228dca230001 0x2ca4000452194f6) (w 0xa6614c80008a5f 0x206fc0df0001 0xd64000411b8236 0x3b6076800086b3)))) (q (q (q (w 0x2151c2a30635 0x76400040c38186 0xc6e4a4800083b3 0x2298ca970001) (w 0xacc0004007800e 0x14f65f080008567 0x209dc13b0001 0x304000454397f2)) (q (w 0x611680008183 0x220a116ca8f07e5 0x139c44287f90f6a 0xe9a1f9c4db09e6) (w 0x18e22a5c4470896 0x1332021c63d0086 0x19b405444cd8bc2 0x8de11b81a08153))) (q (q (w 0x9e40c58b2505a9 0x874047831d0eaa 0x12f416b81210252 0x1044047c86301ee) (w 0x222402a81bd06c2 0x145c45b85450b1a 0x23f413988d90c52 0x1bfc37e88eb11c6)) (q (w 0x9e446a845b0f02 0x62c18281a10256 0x16942d0859f039e 0x22342eb88ab0c16) (w 0xb742ec893f10f6 0x3bc1cd88d480ab 0x12dc4ce89970392 0x1c45b836d09be))))) (q (q (q (q (w 0x16942d1859f100e 0x12642eb88ab0bb2 0x121c37e88e312ca 0x10fc02a883d02fe) (w 0x175c455860b0f4e 0x176449f887b111a 0x9d452387c880ab 0x7242a28a790532)) (q (w 0x281c3f6816d019a 0x177446687850926 0x10dc34d83ef07e2 0x248c02d84850c62) (w 0x23040bf826d0276 0x16942d0859f10c2 0x1bf4375871506da 0x6f6376876511c6))) (q (q (w 0xad445584ff0f29 0x7241e488d30bae 0x73c40384df096e 0x168c2cf81bd107a) (w 0x1bac38a836d113a 0x16942d88562837b 0x9e62e9856e84db 0xaba14cc1950255)) (q (w 0xfcc44542d58b82 0x5cc5f3431d89da 0xfce06981108793 0x84c185813102a9) (w 0x77632081dc8263 0x3b4208c24307d5 0x15a44e1847c8933 0x222c28083ef0bda)))) (q (q (q (w 0x1de430982990bea 0x1d2426e88eb0e0a 0x17442f9886d0e82 0xb7406081cf087e) (w 0x79c44783070f32 0x13cc24c81a11102 0x73c3fc888d10da 0x9dc0ca83388183)) (q (w 0xa66321830884ef 0x30607380c10935 0x64444084dd0f31 0x39c24d4309905e) (w 0x140621f88808933 0x22443fc84f31499 0x73c280888d10da 0xc1c3cc82dd0182))) (q (q (w 0x20bc24c81e7111e 0x121c1f887788183 0x2c2279c16f032a 0x23dc1cc83930802) (w 0x4406e83d700fa 0x302058c18f0026 0x75a060c88d048e 0x5bc0c8833b05ba)) (q (w 0x2e0c1bd84510996 0x190c29f80eb1702 0x21b206ec881111a 0x17bc152888f0612) (w 0x223444580dd0562 0x3ae41781950ef2 0x21b2013c3cb004d 0x9c44680eb063a))))))) (q (q (q (q (q (q (w 0x222c32185ef01ba 0x25b40cd40eb905e 0x190c2f780dd01d6 0xf206ec88b105e) (w 0x3ae0dd84a9047e 0x1e1c44f86030f95 0x20ba0cdc88f119e 0x102c1d241bb8586)) (q (w 0x174430741d7881a 0xc2616e849a847f 0xc7630c8c5b08ed 0x1e141c9c28f0671) (w 0x238c47e87da8733 0x2594505841c874b 0x11642a4837311c6 0x238c22d87da8797))) (q (q (w 0x116c09a43d791fa 0x4e61f88138826b 0x223224dc4630ce1 0x27a2280c87b0f1e) (w 0x484239886307a2 0x4960b2816b024a 0x2c3a066c0730199 0x256c4af862b0646)) (q (w 0x1cfc47e85470d46 0x17dc3a088eb134a 0x11ce36381a68647 0xefc2a88469078d) (w 0xf0a1e3c8fd11c6 0x1a721bec37d08c2 0x307426243c385da 0x5f424344618986)))) (q (q (q (w 0x27c49a43f587ea 0x1de2243c1830536 0x2bc4316453f82ee 0x224408483ea8aaf) (w 0x10fc10087988abb 0x1d5c5d7851a8adf 0x16a4158823f150e 0x142c14b85d30b4e)) (q (w 0x223c07185190ade 0x138444089bf0822 0x304441888d01ba 0x73c10c423f905e) (w 0x157411f42198182 0xc24526423f9122 0xcac11f80e70432 0x223a10cc56f111a))) (q (q (w 0x86644082190962 0x2b211fc2090159 0x13743d54309836a 0x822208c87f0f12) (w 0x13940da84fb182e 0xb3407b816a836b 0xbe4183823707be 0x11ec32381a1012a)) (q (w 0x23a104c1e70316 0xffc2c781d701da 0x24fc1f3820907fa 0x2b5423d8647036a) (w 0x79c17c818b0f0a 0xfc402a8004811f 0x5f421f82dd10f6 0x234c18382190f4e))))) (q (q (q (q (w 0x191c628405583ce 0x79c46a81a100aa 0xf8c2eb802280ab 0x1e1404782091156) (w 0x1e9c2fb843f00aa 0x79c183830511a6 0x235410c845b05ba 0x23e22d8a5880ab)) (q (w 0x3b622c846b0f79 0x1fda02ac0551139 0x1cfc47e8469077e 0x3bc53f8bee836b) (w 0xe42fa83eb0bde 0xa5c52687ad0c26 0x17442f9874111d6 0x11cc36a42098bca))) (q (q (w 0xddc1e583ef06da 0x10d43cf87a50f2e 0x2bcc104843f0876 0x1cfc3a488eb0d9e) (w 0xb7400485f30e82 0x17942a1819f060e 0x79c09d85d10432 0x68454381cf062a)) (q (w 0x3b211bc2970932 0x1b14228866f022a 0x179400481a70fee 0x2a1c0e783150432) (w 0x1b3c14b84990342 0x2bac1f540ed8e92 0xcfc45041158a62 0x13fc437836d022a)))) (q (q (q (w 0x1cfc1bb89651126 0x67c16e85f30e82 0x174410c85e50a86 0x2a1c44a81cf062a) (w 0x8dc44d82970342 0x69e24c81e70276 0x295c62b84bb1141 0x73c18a81e70276)) (q (w 0xa5c24c81a1150e 0x259439f83bc846f 0xec11b81c90742 0x17442a184ef1126) (w 0x73c18a81e70276 0x684543889506da 0x15d405d82970932 0x8da166c219034e))) (q (q (w 0x8941ab81ed0392 0x1494032871f070a 0x1a4c47586cf07f6 0x1d043a481b501da) (w 0xef421984390e96 0x4544508a4d0afe 0xdb4166849309fe 0x2444b879b112a)) (q (w 0x67c056830705ba 0x4ec2e885e50a86 0x2a1c0e7831503ce 0x2ec14b84990342) (w 0x3b610c81a70aea 0xe419b81090255 0x10fc39f879f0c9e 0x2ec0768209077a)))))) (q (q (q (q (q (w 0x174418a81a70aea 0x4ec18382dd0432 0x2a1c2a181cf03ce 0x2ee14b84990342) (w 0x115c07788df0f91 0x1e9a076c21907d6 0x24744554115887e 0x295c29780ef0392)) (q (w 0x16c42fb88d507d6 0x12640f3813b0432 0xf243e4412b852e 0x1c14076803900aa) (w 0x184c3a8875911c6 0x150c16e87a70256 0x79c09d80bb022a 0x8641b68499060e))) (q (q (w 0x45605d887a81db 0x15452f81bd132d 0x175c455852f0072 0x150c0f3813b0b4a) (w 0x22dc1b683070f4e 0xa5c24c81a1150e 0x3b410c81150176 0x12640d08a87116e)) (q (w 0x227408a80bb052e 0x1ac05640558176 0x2ee14b83dc80d7 0x28202ac0e700a9) (w 0xa0c24180b907aa 0x28603681950422 0x9ca076c45b1119 0x1da208ac2f1087e)))) (q (q (q (w 0x814056412b9796 0x2b44b6889a8343 0x227402a82c51656 0x2e0c1e7859a834f) (w 0x190c33b855b0456 0x14d45c941bd89ea 0x135c27688b6839f 0xadc0e682fe83cf)) (q (w 0x1b40574205852e 0x3e412a875d00fa 0x81451e82b701fe 0x50415682bd05fe) (w 0xa5c22b85210ed6 0x5e40c085ef0c4e 0x1d72102c16f02fe 0x1c9206fc78b01be))) (q (q (w 0x8141f580f904c2 0x5c43de41d983b2 0x1ef2104c457040a 0x27f42c1421988ae) (w 0x1f40368a3d056e 0x3e43cd877b0e4a 0x5d42f7829701fe 0x8140ec82090432)) (q (w 0x5d62f782bd02de 0x5d414b8a87095d 0x5fc0bc878a82eb 0x143c0b8879a83b3) (w 0x5d4313845703b2 0x1f240bc889c82eb 0x5e43ae420581fa 0x2c840dc42098e4a))))) (q (q (q (q (w 0x310c52c813a8373 0x984179846d064a 0x5d40bc88a11102 0x3e4104820509fe) (w 0x12ea10cc0fd01fe 0x211c2028543162a 0x174c06f813b0f5e 0x1efc0bf8a5f0052)) (q (w 0x8643e687bd0f76 0x82427f81b9040a 0x3bc07e80ff01f2 0xaf206fc175052e) (w 0x38c088802f05aa 0x1c92017c0df02de 0x444000804d042a 0x1f8444e42058282))) (q (q (w 0x5ec3bd8b9d0413 0x37c01782050f36 0xbe3de80e702de 0x5fc45387e10f4d) (w 0x5ee01780e70302 0x1de2102c0730fc1 0x8143bf87770ede 0x141409d81110302)) (q (w 0x144c2a1803902de 0x39c0ba80df02f6 0x2540924205805e 0x8143e48785009a) (w 0x4440c08297095e 0x37c01780e702de 0x822017c17b02ea 0x1e6c0a0811100e6)))) (q (q (q (w 0x55c0b881790372 0xbe0b780df005e 0x1e6206fc297095d 0xa438541258052) (w 0xc4a0a0c6f710c6 0x179413c4157831e 0x5d62f381e482e3 0x162208ec1930239)) (q (w 0x175c174417b8bd2 0x7962f482f48373 0x1332102c5090665 0x4405042098ba2) (w 0x85617383588143 0x242a10cc5d3044d 0x141c38f42278a12 0x8de03e851c8457))) (q (q (w 0x164211ec1870479 0x17ac1e5426188b2 0xb362f68460855b 0xc720c6c18d045d) (w 0xdcc1e3422f8c36 0x2f626a80bc85ab 0x11a174c51f0939 0x61402240478bd6)) (q (w 0x61613e80ac808b 0x2b213ec27f0159 0x6bc056427f8502 0x6b60d680ac835f) (w 0x2b2138c2710159 0xa2c05642818512 0xa2e27d80ac8513 0x2b217ac4f70159)))))))) (q (q (q (q (q (q (q (w 0xa3405642f989f2 0x7be0f780ac851b 0x2b213ac2750159 0x1c4056407380e6) (w 0x1be03780ac80e3 0x2b20d9c1b30159 0x73405641f983f2 0x7460e880ac839b)) (q (w 0x2b20eac1d50159 0x6dc05641b18362 0x7c60f880ac836f 0x2b20f9c1f30159) (w 0x7fc05641d383a6 0x81e10380ac83ff 0x782056c2030159 0x78c0e141e183c6))) (q (q (w 0x7160f181c48387 0xa420e0c1e30381 0x78c03a420383c6 0x78e2f3832280eb) (w 0x129a0dac5e50369 0xa2410342918612 0xc1e0ea84c4860b 0xb1416380550de5)) (q (w 0xc5607e81108627 0x17bc01c431d8eba 0xcce14584a68647 0x37a19bc1910729) (w 0x6b206fc1cd038e 0x6b206fc0df0a1a 0x190c01c41ad8586 0x100c392876f0332)))) (q (q (q (w 0x5840a0870b0de2 0x1bcc1b783970722 0x84411c8235035a 0x7bc0f9839702c2) (w 0x37c2274199895a 0x71c02a80c30de6 0x504305834f0332 0x37e1ce839106a6)) (q (w 0x6c406f81d50e35 0x6b64d186aa8333 0x12e401c85450c86 0x1cfc47589650a4a) (w 0xbc41de85e30e82 0xb0c3798337003a 0x1304148836d0a2e 0x1c6c06f84db0e16))) (q (q (w 0x17440cc81d5039a 0xe741aa81610282 0x1bc40f781c9072e 0x37e431834f03e6) (w 0x1c1451384570eb9 0x174426d85f30e92 0x1bba0ccc5e50282 0x190c3f841ef8522)) (q (w 0xb0c37941f38bde 0x281c2a281c903e6 0x25940b0870b0fda 0x174426d85f30e7e) (w 0x7ce37881410bc6 0x15437981990e15 0xd4c1a781f30862 0x66639281410de2))))) (q (q (q (q (w 0x17441f888f50be5 0x81c08582b483e7 0x37c16186f30512 0xd3c0b0828b0666) (w 0x2a1438d40df86aa 0xd441aa81610332 0x1c2c21987808473 0xa461a9834f082a)) (q (w 0x1d2400e870501c2 0x1bec2f0827909ba 0x1bbc27381410472 0xcce39c83f101be) (w 0x66437d876f0e15 0x37c37781410e36 0x2040e3823e8333 0x63c14883e30172))) (q (q (w 0x1c1438c801d01c2 0x9e43a0874911d6 0x1bec14680730bc2 0x66417c82390666) (w 0x50406f86ef02c2 0x7616286f10e4a 0x17cc0b884cb03dd 0x5042e88355069e)) (q (w 0x1cc18e40df8bca 0x2ffc5138a93168e 0xc4c06f87490e0a 0x113c37887250266) (w 0xe741cb80c30866 0x1bcc38583530722 0xd3c00e805501ce 0xc1a00ec1410c16)))) (q (q (q (w 0x7443140df8be2 0x5060ea82b4803b 0x11a0ccc1cd1185 0xb0c41f404786da) (w 0x7be0e9801c838f 0x8e613f82750439 0x1ac0fc8bcf0039 0x75452b427580e2)) (q (w 0xde402c848c8523 0x12405a405981be 0x147c47740498172 0x1be4350844104d6) (w 0x3d205ac69f0cbe 0x31c206fc36d145e 0x81a07ac2b501de 0x14e4129871d009e))) (q (q (w 0x76c2658aa7147e 0x3d60ea80f4809f 0x88417880610169 0xc292860f0286) (w 0xb1416185d5069a 0x1862fb89f709da 0x2d61de80f50e7d 0x11b416285d509da)) (q (w 0x13c24785708443 0x2d42f884cb147e 0x17542368221137a 0x13e16285750c4e) (w 0x15f405a8a5f0f79 0x189c2ea82c5009e 0x2e6444a404f8aea 0xecc0308c7b02b2)))))) (q (q (q (q (q (w 0xca419389f70d32 0xf3436787050e66 0x17dc52c88eb11c6 0x1d0439f87490e8e) (w 0x22c41de88b908da 0x28c417187c110e6 0x15d42f085d5009e 0xa443e404f8012)) (q (w 0x13542a382090692 0x1cfc4b2831880c3 0x11b43dc836d077a 0x151c2f085d500c2) (w 0x7fa027c04f09aa 0x3e400e4061835e 0xb1444e415981fe 0x171c53e83b88443))) (q (q (w 0x17bc15a89210392 0x9ae163889c84a7 0x150a183c0f91451 0xc6616183138366) (w 0xc7607f81d30569 0xbd424781b713a9 0x5160128144864f 0x312449881d50609)) (q (w 0xca644984cb09d2 0xa7415a81cd0439 0x74c43143339242 0xcde49082b5053e) (w 0xb0c19fc3090a85 0x8e42d543499126 0x28b401f82cb070e 0x1fb40dc8a010a8a)))) (q (q (q (w 0xfe1b685f7140e 0xbac29285170692 0x1b3c4b2874111d6 0x189c19586490e92) (w 0x238c213838d0d1e 0x21bc1b6857f05aa 0x212c0f1889b04d6 0x17942f9873f112e)) (q (w 0x2274179889f0ba2 0x145c01f822a8597 0xb2c1d584d915f2 0x109c2bf838d0d1e) (w 0x23ac2fb886f06da 0xb544b288e30e82 0x192439f87490d9e 0x78c44d86270656))) (q (q (w 0x225c2f285f31096 0x2274179889f0ba2 0x7c44dc403f84d6 0x224c088805d03f2) (w 0x7240e983a11872 0x243407e85bd056a 0x1a3c023846d0f7a 0xdb4213857f071a)) (q (w 0x259447188971096 0x1d24367873f05aa 0x227c2e885e50be6 0xfc418889d05e6) (w 0x20c402a82c510de 0x227417e889d007e 0x78e1848388807f 0x6820f8c1b70039))))) (q (q (q (q (w 0x2d42658329036e 0x3f439287bd08da 0x227c2e880ff01f2 0x22540ea889d05e6) (w 0xc4c39240b5807e 0xa5c05d82bb01f2 0xfc44a81d50be2 0x75405a82b48177)) (q (w 0x2ec1618831112a 0x2f3a05ac89d007e 0x1ac038801d01f2 0x17c40ea80b50177) (w 0x1a05ac03f112a 0x7e61498893058a 0x20c450282b30f79 0x1cfc47e85f100aa))) (q (q (w 0xfc44a80b503f2 0x22742f282f3113e 0xfe44e80b5058a 0x81a05ac0730221) (w 0x21ba0fcc1d505f2 0x9ae44e85e514ee 0x21bc26d834714ed 0xbcc44f85d10bca)) (q (w 0x282165c895113a 0x88402a40a180fe 0x61403880608443 0x173414f823b003a) (w 0xa4418e81d50b96 0x172c2b98a1e80c3 0x75410882170b8e 0x17b40308291063a)))) (q (q (q (w 0x228444e82c500c3 0x1502148c055007e 0x4240d342a7854e 0xa9c2a287d30e7e) (w 0xad4077886f06da 0xbcc44f85d10bca 0xa4444a803f1142 0x227417e81c9113a)) (q (w 0x6b20d3c291112a 0x73416582350a8a 0x81c11f85ef004e 0x8843218291034e) (w 0x1b5a0d6c03f1142 0x69c2e885e50516 0xa4444a886f09b6 0x2274179889f0442))) (q (q (w 0x5e07c80168597 0xb560358071003a 0xfc45082cb035a 0x3bc25f41ad8442) (w 0x16d446c899d08a2 0x259413584b70a8a 0x1794595873f11c6 0xfc45082f3113e)) (q (w 0xdb444e84db034e 0x69e148889510de 0x69c44d82890359 0xb0c44e41a78442) (w 0xa5c0d6c1a71062 0x6b40f188928443 0x74c44a8c39140e 0x17bc11082bb03aa))))))) (q (q (q (q (q (q (w 0x17942f9873f12ca 0x2274179889f0ba2 0x572110c03f1142 0x57617c855b03aa) (w 0xfc45082c30735 0x3bc44e81a71062 0x9ac0e4822084d7 0x37c44a422181de)) (q (w 0x1cfc4b281c903aa 0x227c2e885e50be6 0xa9a06fc89d05e6 0x1cfc1b687d30a8a) (w 0x9ae2e885e50be6 0x131c4798071060d 0xbe42ad81f902ba 0x88406f826b112a))) (q (q (w 0x17bc44e82f3113e 0x37e437803f1142 0x5760ea82fd1129 0x132c0ae80bb040d) (w 0x228444e85ef01be 0xc6400e40bb807e 0x227419981d301f2 0x69c418803f1142)) (q (w 0x2e2f7800a81bf 0x8e406f803f1142 0x20c416380bb04fe 0xcfa01fc89d034e) (w 0x20c41638893035a 0xdda05dc1a7113a 0xa5c2a18215033e 0x13842f987410586)))) (q (q (q (w 0x20c401f889b0176 0x179444f85d1034e 0x125a01fc89d05e6 0x2ee2ec85270352) (w 0x7206fc4890531 0x5600d8019002a 0x97405b8331015d 0x662a28bd31232)) (q (w 0x6e29d81b10949 0x1ae03580710039 0x21d2057c0f90579 0xfc4404107820e) (w 0x54e111815282bb 0x2dc0418093074d 0x3ec31d40498092 0x2de03e8ac28127))) (q (q (w 0x62423784550029 0x69e14089ce81f7 0x10020d4c5190229 0x2e41968241075e) (w 0x75461041ad8102 0x2ad2103c55b05f2 0x3844f5422188ba 0x14e463a82cc8447)) (q (w 0x8e60ea848f05ea 0x9063b68acd0569 0xd0c029825503c1 0x14e07e816b1672) (w 0x1e7c321819113bd 0x1544194255906a 0x3ee07e80fa84d7 0x27b2148c4450029))))) (q (q (q (q (w 0x1672025c0510096 0x6dc11f4299836e 0x83411582ec854f 0x8ae072801c841b) (w 0x1eca15dc2e713fd 0x7660ec879302e6 0x7e2165c1cd0e89 0x48c24342cd851a)) (q (w 0xbce0c8833885d7 0xbf619c85c71769 0x4662a7825f0231 0x118c24d85230005) (w 0xc1e2e3862284bf 0x1e7a184c1e710f5 0x6dc056431981c2 0x6c0e684d2815b))) (q (q (w 0x24b2194c5bd056a 0x632196c3e5122e 0x61c4e5807d00de 0x7342c78304831b) (w 0x1f403788c30172 0xa240c9811d1396 0xbec217814e80df 0x4c0c989cb00fa)) (q (w 0x16e431e40b981d2 0xcea074c54506ae 0x31c14482b50596 0xb2e063833a8327) (w 0x5622584470029 0x1ea17dcb250ea9 0x55c43143318c86 0x15ac02c4157837e)))) (q (q (q (w 0x7542b884c30422 0x16624782f50be2 0x1d5c471870f032d 0x61c1ca42f58ea2) (w 0xcee2e58098830f 0x157c0ed88f3150d 0xbbc10d43439186 0x17dc3f1849b145a)) (q (w 0x2d8c50f421b8bb2 0x98c60c808c868f 0x98e62c890e811b 0xcf21a4c1010039) (w 0x252c0c582710e8a 0x3d437e434d8c82 0x57c22d88b7090a 0x223446683ef11aa))) (q (q (w 0x18445b434f90f6 0xd3c1a687c9075a 0x233443d888d11a6 0x11440768c30869b) (w 0x140c533851481db 0x12342de83390f0a 0x233407e818b076a 0x1e5414a434f90f6)) (q (w 0x19c412c8529003e 0x77c3a2834f0f92 0x31c463d854503b6 0x218446a8953074a) (w 0x21ec46688d31182 0x96647e88e30be2 0x1ccc12c86410c69 0x1bf438087030d96)))))) (q (q (q (q (q (w 0x276424288b706d2 0x105c1a680ed08ca 0xfbc44688d3107a 0x44214ac8cd10f6) (w 0x1cc2ca834d8f2a 0xc0c0be87a6869f 0x171c19c823315aa 0x76c15c8213061a)) (q (w 0x57c45b85f1091a 0x26fc07e88d5056a 0x2334469883d111a 0x8ce14a816f10f6) (w 0x20445b87950919 0x165446a815502be 0x3843fe830f089a 0x5cc0bb87a70f0a))) (q (q (w 0xa540b782330f92 0x234c446883d10f6 0x19a43c24233919a 0x266c0848192852b) (w 0xfa40b64351907a 0xf0437589d90e2a 0x21ec280841706da 0xaa21aac88d10c2)) (q (w 0x72c47c81a3019e 0xdb433288e30e46 0x2f2c4ec87090dfa 0x6443c287a707e2) (w 0x266c56087c902de 0x15d4430887b1742 0x9a0e5c88d08b6 0x23541bd85ef054a)))) (q (q (q (w 0x8cc06383510396 0x2bd20e5c83d11a6 0x7c19388ab05ea 0x7ea119c5e91182) (w 0xa9621f871911da 0x269c61b82711185 0x6443ca822c85eb 0x22dc11982a50f4e)) (q (w 0x189c22d815f0c8e 0x233443d888d0c16 0x9c40e8825a8467 0x61c0c2821c83a3) (w 0x58e0b1812303a2 0x17b43f385c30131 0xae42e38b388133 0x62c2f7806101fa))) (q (q (w 0x2234228845d0f92 0x20f40e5823311aa 0x108c2a4899083a3 0x3da12dc5870b0a) (w 0x15b4025418d831a 0x16fc20683530c7a 0x122025c5b9082a 0x10341a981d707a2)) (q (w 0x12c23a84150816 0x4440c682f31186 0x2943c280b101c2 0x10fc3d3825b04ba) (w 0xd5c02e84330876 0x1bf4142838708fa 0x1bac47186cd0e66 0x11941b6850102de))))) (q (q (q (q (w 0x230443088b70612 0xfbc1cf823311aa 0x176444688cd10f6 0x238c5c386128093) (w 0x7ec37f86fd11d6 0x21c50987548097 0x3dc019814f1186 0x322019c18b02c6)) (q (w 0x48446189290676 0x444035840d01b2 0x17b40c581f50066 0x184024403381c2) (w 0x20f40e8823311aa 0x27e411340498396 0x107c63d817b078a 0x23f41eb87050a02))) (q (q (w 0x1c643a8875911c6 0x254c43d8861087e 0x21e44688d508b6 0x1e9c052c0e10629) (w 0xa245d580c9810e 0x109207bc18b0aea 0x36420a814f0616 0x8a06cc121081a)) (q (w 0x1e141f880d90866 0x38407b806b00e6 0x116c0c5887b0bb2 0x1e9c46a85f7111a) (w 0x15d41448bab010e 0x6f40a6823e8047 0x190c14482f90ab6 0x11fc1f8829481ef)))) (q (q (q (w 0x22dc28088e30dfa 0x190c43d828901ee 0x10fc0b9808705aa 0x1f2422e85750c16) (w 0x1e5207bc88d0046 0x1bf45e5878500de 0x7e445b412191c6 0x21ec14481210a02)) (q (w 0x38408887c908ba 0xd12090c88d0322 0x5dc3c282f30296 0x4842198015000a) (w 0x4863e4888d0512 0x89a0a5c2890661 0xdb447e83d702f6 0x105c4ec86fd0876))) (q (q (w 0x5dc5e5839f131a 0x5362fb845d07e2 0x5343c280730241 0x3dc3d3814b11aa) (w 0x218443d80230f92 0x8e2ba85d9111a 0x12207bcc1f1749 0x8e0e5883d0046)) (q (w 0x3e4fb8901001d 0x1265f18c511185 0x153c37e88fd04bd 0x9743c2872d185e) (w 0x1241a0811d0f92 0x3c3d3843b0322 0x17dc152804b073e 0x23544a9864708b6))))))))) (q (q (q (q (q (q (q (q (w 0x176430588c110c2 0x21ec27883ef111a 0x41456f400f919a 0x272024c0d701ca) (w 0x5ac2e3804907c2 0x17b407e89210222 0x3c0c5845100a6 0x12641e81cb0046)) (q (w 0x1734481842d0829 0x24840b3802d0062 0x5c07e804d02c2 0x3c0c584510092) (w 0xb6011883d0396 0x552024c18b0149 0x230c0c3821d0462 0x42c0b589ab0132))) (q (q (w 0x248204cc0e10316 0x159c31e85c70216 0x2662f680990a96 0x1144029802d0092) (w 0x72c011800f0316 0x47c23e402d907a 0x14a025c3ef0096 0x14e007818b0132)) (q (w 0x21ec1b689b50a01 0xc2c0454099911a 0x26445b80fd091a 0x12402e805308e2) (w 0x10cc21f87a701c2 0x17640c5802d0096 0x3c466887b111a 0xb641e81cb0046)))) (q (q (q (w 0x5dc3c280b10f29 0x1174466887b08ca 0x3a44e04049911a 0x1941338177165e) (w 0xfbc3ca80b10f0a 0x12445b85ed09e2 0x1e9c0c880e10222 0x11740258433087e)) (q (w 0x22342ec88cd10f6 0xd7a024c00f0f92 0x1b5439986c71686 0x2ad41d88b2f0e06) (w 0x1e14032826702ee 0x1243ca801f0172 0x13c446088610222 0x10ec21983ef073e))) (q (q (w 0x10fc3d3819101c2 0x21ec3e4845d0096 0x12644685d9119a 0xac098810b0919) (w 0x22dc00b804d02c2 0x644024805d0132 0x12c21f87a701c2 0x3c01687c908ba)) (q (w 0x72c2ec883d10f6 0x3e44688cd0046 0x114422d81e911a9 0x5f407b402b911a) (w 0xa3c3d38785087e 0x3243218bab017e 0xac0c585750bb2 0xd5c472402d911a))))) (q (q (q (q (w 0x10541b684df0a02 0x163c2058343116e 0x10a447b815507c6 0x1e5407c807d046e) (w 0x3844ef828f0222 0x5343d387850322 0x176443088d5010e 0x1f2422e887b0aea)) (q (w 0x1e12024c88d005a 0x238c37e8bcb139a 0x223422e887b0a02 0x5cc07b404b8c86) (w 0x2e0c03d87a7087e 0x124321804b116e 0xb43e4845d0bb2 0x17c3c2402d911a))) (q (q (w 0x140437586cd139a 0x223443d836d09be 0x137c0fe89f08093 0x76c45b805386da) (w 0x48c1f88999030e 0x55c0e484870f0a 0x38407e8101056a 0x1742ba80870f4e)) (q (w 0x21ec446802b005a 0x1245c188b680bf 0xac02f86431756 0xd5c16c84148057) (w 0x22dc28088e90dce 0xae2024c87b111a 0x103414f80490be2 0x1a4036879510c6)))) (q (q (q (w 0x5343d3878501c2 0x218446a80870bee 0x117402e887b0bb2 0x43c5c04049911a) (w 0x124321804b116e 0xb42ba802b0f92 0x20f40e58023001e 0x3bc0ee8332801f)) (q (w 0x15ec088402391a6 0xb603581108057 0x57c024c141116d 0x235443d80ef119a) (w 0x234c0c9888d0046 0x8e00780ef107a 0x116c15282f50f4d 0x233430588d50c8e))) (q (q (w 0x1ac352404b911a 0x27ec2ac86fe80bf 0x362034c3ef08fa 0x384088806b00e6) (w 0x62c219843f0f4e 0x2484228898a80f7 0x233402580690bde 0x1ec0c585d9111a)) (q (w 0xaa025c141116e 0x116c1ba878500e6 0x2eac0c388d50f4e 0x74c0e6804b0512) (w 0x3bc41e818b056a 0x8c446887b001e 0x5c0c8805e8057 0x57c21f88d50f4e)))))) (q (q (q (q (q (w 0x12444685d900d2 0x29a024c87b119a 0x5ec0ad800300f2 0x23f41b3820d0766) (w 0x134433688eb11c6 0x1bfc37e843b0daa 0x1419689830e12 0xfc40bb8bcb073e)) (q (w 0x44402e80730f0a 0x2e443d3819101c2 0x3bc46088610bee 0xdb43f4845d0bb2) (w 0xf62025c88d116e 0xfc411f847f0996 0x7243c28235087e 0x9c3d3816f00d6))) (q (q (w 0x5c15a83330cd2 0x190c0a582f70bde 0x3bc45b804b11aa 0xa242ba888d08ba) (w 0x17c45e7806a8097 0xa2402581f903aa 0xac3e4845d0092 0x20f4446887b0046)) (q (w 0xfca011c00f01de 0x106c20e402b8322 0x1262d8851f0cb6 0x12e18685db1765) (w 0x17c40c582fd0571 0x6b202fc48d061a 0x28406687a7038a 0x1e1456a816f02e6)))) (q (q (q (w 0xfbc4468bcb090a 0xc34109887b119a 0x46409b40798f92 0x1b2c39986710832) (w 0x1bf4380870311fa 0x1f2407880f300f2 0x218402588ab00be 0x87c4a980ed1182)) (q (w 0x23540af88b7091a 0x3bc43d88cd111a 0xae4481829a8097 0x5144bf405f8316) (w 0x1a7432c8063019e 0x3c407981730ce2 0x1ccc08c805f0f92 0x1bf4381868111fa))) (q (q (w 0x11340fd87a70e12 0x12c2198b37088a 0x22dc2f8848d043e 0x218446a895302be) (w 0xfbc44680ef1182 0x3b443d88cd09e2 0x164c246824080f3 0x20f4469807903ba)) (q (w 0x1e6011800f01de 0xa943d381910459 0x223446a864708b6 0x21e305887b119a) (w 0x105402680310669 0x1e9c0c880e10222 0x24842e68433087e 0x2ce422880688117))))) (q (q (q (q (w 0x266466887b116e 0x5ac21585331205 0xc404f84151252 0x584072811100da) (w 0x62c1f0809903be 0x171c2f782b5002e 0xc604589210b9a 0x9cc00f85a70091)) (q (w 0x23ac47181610c26 0x22dc37f86fd03be 0x3cc1cf806903f6 0x2304430845d01e2) (w 0x12643d88cd07de 0x22c02480310f91 0x17640438017056a 0x3bc41e888d00f2))) (q (q (w 0x137c4c14031801e 0x73c246404986da 0xfc42ed8049116e 0x2b040b7878500ca) (w 0x20f446980c71336 0x14a034c8d508b6 0x1e1445b805387e2 0x61c0ab81c903b6)) (q (w 0x1740808249056a 0x1e60c880e10222 0x18440f6822504dd 0x7f405187510d22) (w 0xad402681c900ea 0x7c0d184df00ba 0x1b5433786550d42 0x137c37485510aa6)))) (q (q (q (w 0x1362fb85d908b6 0x13445b8b650919 0x1e43e480f101e6 0x1e9c0c880e10222) (w 0x10cc21a843b087e 0x116c2ba88c110c2 0xc441e806911aa 0x3c077802310f6)) (q (w 0x137c0fe404d911a 0x87c1688662810f 0x123420386d10e42 0x21c45b82270aaa) (w 0xd2c1f482b50392 0x19fc5a8817b0f02 0x1d443ac88fd0e0a 0x17642fb804d0c26))) (q (q (w 0x23544a9845b00d2 0x21ec07788c110c2 0x8c0188575111a 0x194029404d801e) (w 0x1e8c3c28451116e 0x27342e381c90c6e 0x190c49082b50bde 0x223443d8031009a)) (q (w 0x8c00780ef107a 0x1a6c1e686fc801f 0xb7c21e8437090a 0x8e1f7845b027a) (w 0xc9c01b85b907b5 0x171c354403182aa 0x75407083db0062 0x191c19e40318be2))))))) (q (q (q (q (q (q (w 0x4f43d38031009b 0x215c242843302de 0x22dc02c80f50dfa 0xb7446683ef02be) (w 0x223446a845b10f6 0xa2416588d28063 0xbcc3d34053907a 0xc4144805305e2)) (q (w 0xc600782dd107a 0x1bf4011854f07ad 0x5bc0c884850f4e 0x3c41e88c110c2) (w 0x21ec1f7888d08b6 0x153c1d286fc80a7 0x116c09e8023090a 0xc1c1ee402387de))) (q (q (w 0xdc4042808100ea 0x1d60aa848d0222 0xce42e68a870405 0x16540428037082a) (w 0x3840aa80750f2a 0x12c02980230f4e 0x20f446088610866 0x22dc018800f05ba)) (q (w 0x21ec46a88cd02be 0x962011c88d11a6 0xde471841f06d2 0xd6c0128117027d) (w 0xecc03180cf12fe 0x111402f87c902e6 0xdc077804b166e 0x54c34c820f0266)))) (q (q (q (w 0x1b2c39985ff0232 0x1c0c47188fd079a 0x8c42b86fd0e02 0x20f4460886111a6) (w 0xfbc22d8953001e 0x22dc2f8803109e2 0x235444688cd02be 0x32c3d3402390f6)) (q (w 0x8c30582f10c8e 0x8e00782dd107a 0x12d402487230df9 0x7c3d3806507e2) (w 0x1e540b781910f0a 0x1a44cd8ac101de 0x21ec41e886111a6 0x962ba88d508b6))) (q (q (w 0xde43d80fd00f1 0x116c20b82ab0aad 0x29c0ad867e8097 0x1bf4025866d11fa) (w 0xfc40bb8bcb0e12 0x1f241c9878500ca 0x5540898077006e 0x10d421d80e102a2)) (q (w 0x21ec46088610866 0x12e0c885f708b6 0x155a01bc0371119 0x14e22d8417071e) (w 0x2b5c336815b014d 0x12448a870900a6 0x1941f881771796 0x44c03b83930f0a))))) (q (q (q (q (w 0x1f24070815102aa 0x15d422d887b006e 0x1e9c02581910bee 0x9417082ef05e2) (w 0x23544a980310046 0x223441e800f05ba 0xa3c1758998806f 0x64407e82b50672)) (q (w 0x24541c78ad680a7 0x1941f881770092 0xeec1cc85f708b6 0xdc02987c9002a) (w 0xbbc3d381910096 0x15d401282f105c2 0x23544a980310046 0x21ec00782dd107a))) (q (q (w 0x164c5714023911a 0xb7441e88d31236 0x960118627001e 0xb742198c5d00f5) (w 0x3c17887a70322 0x24c0b44031907a 0xca01bc9ab0c7a 0x88c28088b7002a)) (q (w 0x11c40fd86fd11c6 0x1ac018803708a2 0x48c16d81a50542 0x9c40c289a3043a) (w 0x21ec16e8339034e 0xbc43d381910046 0xc641e800f004a 0x1e14077817708c9)))) (q (q (q (w 0x1ac0d3802b116e 0x117400b831d00c2 0xb7441e80310f92 0xbc43d3802310f6) (w 0x2234466800f004a 0x2ac06980448057 0x25e411e89ab00a2 0xf82018c1910672)) (q (w 0x24840b5809f0b8e 0xc42f780fd056a 0x2234228845d0f92 0x1e9c0c8802305ba) (w 0x20f4007802505e2 0x3842a584148063 0x171c2e6835707c2 0x3f4045892112fe))) (q (q (w 0x21ec46683ef0322 0x93405440338bde 0x1244e08709040a 0x1f240bb822104c2) (w 0x223431380650066 0x233443d84f107de 0x28640e08b1c8067 0x1654036840f0826)) (q (w 0x15c3ca80d303c2 0x1824005829d09a6 0x1e1456a82770506 0x17bc19c825d0066) (w 0x8c16e802b0062 0x1e9c0c882ef05c2 0x20f4007802505e2 0x2c32189de8017)))))) (q (q (q (q (q (w 0x9417887a70322 0x2e007883d0046 0x121437e82c101e9 0x3e1f7845b02fe) (w 0x2d1c3e480730149 0x1bf461988010f0a 0x22dc1f7845b01ea 0x1e9c43d888d02be)) (q (w 0x22dc00782c10047 0x235400588cd02be 0x8aa007c88d10f6 0x35c093402581ae) (w 0x128c2e0821d162a 0x14b4194801b174e 0x281c26584051156 0x238c4b281fd11b2))) (q (q (w 0x7340e981c90b7a 0x44200dc0fd056a 0x1e140c48073004a 0x74c00d86fd0272) (w 0x3f40a088b7056a 0xb9408687c911a6 0x235422d800b02fe 0x6e007888d10f6)) (q (w 0x3f40c181010059 0x63c1a7402b81c2 0x1bf422681390f0a 0x10403388d305ba) (w 0x38401587c906fe 0x21ec46a845b0016 0x6e00d87a7111a 0x4e403882cd0f09)))) (q (q (q (w 0x3d40a086fd0f2a 0x116c005801b116e 0x3c446887b11aa 0x1941f88048801f) (w 0x2c160800e8037 0xb60368c5e801f 0xbea00ac7d90029 0x12cc15182871782)) (q (w 0x2c195801501c2 0xc60c0801a802b 0x8fa019c28b0159 0x34097827f0b16) (w 0xa742e38333157a 0x7542f782b9053e 0x3607e82b5039a 0x306404480e506c5))) (q (q (w 0xccc03881af001a 0xb04006c0fd066e 0x18ba01bc00b001e 0x233443d81e70472) (w 0x2efc2a280428083 0x6bc11d40438656 0x315c0ff85cb0f2a 0x7542b482b7056a)) (q (w 0x2a844e088b704ba 0x17bc300863d0a8a 0x158a022c87b07de 0x234c32685d9033a) (w 0x238c22e832b008a 0x1e1403986fd12ca 0x1c0c39980410086 0x17bc46683ef1002))))) (q (q (q (q (w 0x21ec0bf80370f92 0x116005800f111a 0xf40ea836509f9 0x6bc03f81ff047e) (w 0x12e13e807301ca 0x260c20480f30d19 0x23642808285008e 0x223422e886106da)) (q (w 0x146471887b07de 0x7fc2a2825d1381 0x287c03581af0992 0xa7414f879516c6) (w 0x117415b82b50b96 0x14445b81d50bde 0x1c04365800f0082 0x21ec1f788010dfa))) (q (q (w 0xdc3e4817f119a 0x116022888d0016 0x5fc21f826d1245 0xccc077835480a7) (w 0x189c5ee88451156 0x2cda02bc63f0aea 0x234c31f80570ac2 0x22dc3f4836d00a6)) (q (w 0x21ec0078045040e 0xdc3e4845d02fe 0x2c160888d0016 0x2334021800a806f) (w 0x2c41a64043801e 0xd1a022c18f00e6 0xad410882170b96 0x10c28b8303056e)))) (q (q (q (w 0x754022878504d2 0x1b2c3998051116e 0x200437e87010e06 0x38401587c902f2) (w 0x2234005844d0c02 0x23341f780370f4e 0x3c02085ef10f6 0x10cc07080448087)) (q (w 0x22ac36d87e50f0a 0x1ccc02888b70472 0x1bf438087030d96 0x343e481791002) (w 0x10402188d305ce 0x1e9c446800b001e 0x21ec46683ef006e 0x232006c00b0582))) (q (q (w 0x1f400a4041889a 0x6043c2816f00da 0x2c0bc87c90082 0x3c01b87a7001a) (w 0x1062268262802b 0x7fc26581c907d9 0xd745984043847e 0xaa445580d109a2)) (q (w 0x12aa022c19f0362 0xe0c4c1835709a2 0x114021805d04ea 0x16dc2d886110a2e) (w 0x1b2c199841d04fe 0x199438688eb11c6 0x1c0407780f101e6 0x276438486ff0dfa)))))))) (q (q (q (q (q (w 0x17642f783f11796 0x2c02088d305ce 0x81c45b836d0fd2 0x117443d800f001a) (w 0xdc3d3802b0f92 0x2dc4ec4041911a 0xa3408880ef0f2a 0x1043c2818f00e6)) (q (w 0x22dc3e4836d08ba 0x21ec00782070056 0x1e9c070800d111a 0x10600582c1006e) (w 0x20c04880150691 0x1f2400780fb07fe 0x3401b87a702f2 0x2c02081810f0a))) (q (q (w 0x3610584a88017 0x2272007c0f900d5 0x11640b6400b8016 0xfe423e401588a6) (w 0x10617188b8806f 0x1cea021c1250f51 0xdb400585d50942 0x146161800a808b)) (q (w 0xf0a02bc4350a55 0x1b1c12282e90faa 0x1b5434d825b07a6 0x2242010c3870042) (w 0x1f8c44b405f81ba 0xea413940638a12 0x1961f4843b0702 0x18e2034c4490521)))) (q (q (q (w 0x12dc2a285b5028e 0xc7a036c36d14ee 0x1ac0d040758876 0x81c0a0803901f2) (w 0x8fa03bc2f903aa 0x4aa03cc0730502 0x24cc0c8819508ba 0x444058873c80f7)) (q (w 0x1cc23e80e10866 0x1dcc382816f03b2 0x117430187491732 0x28fc3d983ef1656) (w 0x81c11c83f71076 0x1754420882d13ca 0x2c2f2815d00a2 0x1dc030804c80fb))) (q (q (w 0x1f400580290322 0x20603087aa80ff 0x9c403086470681 0x64403b807f1186) (w 0x1fe03e800b0052 0xfdc06280b30a6d 0xbc403b806103aa 0x1f403f8081087e)) (q (w 0x20fa03bc00b02ba 0xa403b88d700c2 0x224203bc0510016 0x14403b882f00c2) (w 0xc9c39e814080c3 0x17cc028800b01aa 0x17842ea80f50e7e 0x574030845b0016))))) (q (q (q (q (w 0x50400781f880ef 0x1de03b800f8512 0x16439f8a3f0be5 0x189c2ea807701ea) (w 0x18422d800b0bc2 0x26241fa405982ba 0x2b1c206877906ae 0x13b402e806b00e6)) (q (w 0x47429f40778016 0x3c44586471732 0x1eec52f8b910f32 0x175443681d507ee) (w 0x1842f0862702ba 0x14402c882f0016 0x1c4121400f8c16 0x20bc17c8141060a))) (q (q (w 0x1c60ea805100b2 0x5dc18781a70ef1 0x222c22f8b990086 0xfdc3dd8a5f00e2) (w 0x1754436888f03aa 0x1842f0862702ba 0x14402c882f0016 0x7cc3b9400f801e)) (q (w 0x10e005805d00e6 0x2f2c0778c3f0ee5 0xac3d9845d0e76 0x3c41a85d501c2) (w 0x16bc61440598016 0x1eb430988d9133a 0x1e4c15d843f00ca 0x20dc004804300b2)))) (q (q (q (w 0x23ac007883506da 0x1cfc4b288e30e82 0xef43a487050d9e 0x20b40ae800b0baa) (w 0x2c00782b10356 0xa40e3804380a2 0x13743bf40598016 0x21c2030c8730f3e)) (q (w 0x8d4036823f0516 0xad426982530392 0x17cc39f896511c6 0x1ac144800b0baa) (w 0x190c0078027002e 0x11745c540278bde 0x3bc02287970f72 0x19a40b78061004e))) (q (w 0x190c06f8bab05ee 0x17cc39f800f0296 0x116144800b0baa 0x2f2c07780b50f11) (w 0xac3e68a5f0e76 0x57400585d501c2 0x36c00f1176 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14161199156),(1,262470492037476332793191841836),(2,314474553190431071833931874336),(3,15504023604),(4,67),(5,983093),(6,76171182104325591227728013),(7,15502581800),(10,487305287043602413890586590131697629077570),(11,2089107),(12,500935525795560361747477995523837990330448),(13,255044968012293730546609291281),(14,9798992004),(16,85949601808047169233300702279354772905531832078968616592669491153260018942005),(17,38387822500302255158525980),(18,1220742),(19,347128061167666155300829166506560354426920),(20,16979533911),(21,10671595560),(22,80274080735352),(23,4362502177),(24,255044968012293730548219977745),(25,72846230033291969760895016),(27,479173402472374387412853171591789362552865),(28,17047003262),(31,786519),(32,126452159684710),(33,864759853770776616),(34,347129889829763054701141061446451591553064),(35,1022627332334852472087108984872),(36,2089328377956710272180613495914504),(37,1080959028056596520),(38,9372081028504898470048),(39,5829743150972931858485),(40,532533),(41,309520676712115436783514689565),(42,1581108),(43,106390084321065885076480073),(44,105558955171880),(45,12986944724889437282336),(47,69276749447232),(48,4665340489658082973299147077894241),(49,1720444885033377879),(50,7708127775836175193176282562609212),(51,124826276812123779788972063),(52,16980353230),(53,9799016488),(54,7140037102388170592134779699109928),(55,72845898068454889455919144),(57,9731907624),(58,123315045764145496264917058),(59,479172073974644389174165380106194210062365),(60,1044941227429077032),(61,106392593294432691420733468),(71,38388007003775639711572030),(75,1693419988264558693),(77,108312969576589),(87,16509984820),(88,8855428033620000964741),(90,720658413684662312),(93,107599010100150317097590829),(94,38387859407310000103342167),(96,15368634420),(97,120960373522484),(109,1892487),(113,10000310324),(115,1220660),(117,69219341984059481622904965),(122,15238051006223309529128),(123,2535588431865492539136796390588438),(129,12987070831177568083997),(131,1657456611449176161),(138,14020088505352818434077),(141,9371986386933435064372),(150,12987070831176427241489),(154,172884214037704915515739414656665107464221),(157,16912449588),(161,940940819941250617650820399181),(164,9298154414233064145051),(169,13577312602188096708653),(172,1237124),(174,96),(175,4685981958111478079561),(184,1693419987123494985),(186,38388006967746293205286953),(194,106114751766568),(203,484618917385840316845448570179328858570756),(204,869298643139797032),(205,623994321178828250116042686568),(212,114852565058370488725053469),(215,95118829854760),(217,90718635196456),(218,513182366088770383983095915480476465832006),(219,125905155432488),(220,14020088513049668362285),(221,105561237143605),(223,87421107708039),(225,1026915284114505769),(230,11745419304),(233,11208286248),(241,125904013918248),(242,14093884498192760496175),(247,91819019894824),(248,1031415034176127016),(251,1144040757646008425),(253,12987016787982040137801),(256,12953296948),(260,4686036011203483730014),(266,97864924012605),(268,1032480380771010924905849700397),(269,285881048315881406196614146665901262418068792918056991),(270,12483674284),(272,12987016787981569875985),(275,277332120254960645426268094510),(276,63140905975324750946952262498361131036),(279,626470506219318860588716105780),(283,66800272769640569601327237),(287,1044931881580167208),(289,10134519894),(290,108203214755541699464142895),(291,8120877121),(295,9445818463007429484711),(296,1135033558257049705),(298,9408924971552750436380),(299,314474553264303625318252920892),(309,125351036977204),(316,1693419988264460361),(320,106114751537192),(324,132504104607784),(325,132506789388328),(329,1693419988264460329),(331,1466420),(332,8449315930624192716840),(339,8560320671282050932776),(342,124825760307802113252712527),(343,97867541938228),(344,15436030071),(345,16510083124),(346,1360022),(350,16510009396),(351,477898053803749959262079352924),(356,63777404489488222831435849),(359,12987070831176427577376),(361,132503634845841),(374,1711436585125765173),(377,106115489988765),(383,103915527053364),(384,139100906020916),(392,7084401000295847854108),(393,8925904936),(395,2576175538225075449395465035399212),(396,126453837250588),(397,12617670708),(398,1105960),(401,16577241214),(409,140199276494888),(415,15368355880),(442,38388006895683748143276049),(443,126035128889807458127020068),(446,3925101313739088668212658934113614508121653279),(453,108205022599511867673821254),(465,84672462872628),(470,279805582297411222430007156758),(475,12986944727637813354513),(507,1360031),(520,5152118320145759974978077244325985),(531,12618144960200965808201),(536,63475837256996001871011892),(545,103366039478324),(555,17114062900),(559,314473344264683517546634403869),(563,97868145918004),(571,139100905914420),(572,1153061709319479348),(584,74355505411116228110114889),(586,933445177517486532621052477519),(588,1540148),(599,97868213100596),(606,7748326147773932134452),(622,309521584181288440345229762577),(625,14020088505353087230043),(629,990907379896852532),(633,106392593294432691756384329),(639,15369019444),(642,16979828788),(648,864760401983078430),(649,15503376436),(658,14020097521899533074492),(663,140203101454388),(670,125906027847732),(672,140203706269862),(673,1343540),(678,1035913684323213340),(689,37783433390982036237852701),(716,77380144857966262764306577),(734,1859734),(740,124809335308436),(767,14093884494344268259387),(807,124826276816636177120157769),(839,3350823),(871,3514697),(873,140204511707231),(876,3318097),(884,314474552969101674194794111049),(898,3514721),(901,80273342496854),(902,3416421),(908,14020097521897922011165),(921,3481969),(925,36574286151890077655572502),(926,105563250786368),(938,119860593524856),(951,38388007003775089955758153),(970,10134519928),(982,4612231011163079073852),(1001,124825649627337670324174870),(1009,14093884498193632993367),(1014,13208364209366677250121),(1073,80273342496888),(1121,106115557081245),(1132,12618036868861838114889),(1137,3383639),(1141,3416445),(1147,544759509646406076895413289100),(1150,3383679),(1168,17114218646),(1183,10000203828),(1197,14093884498193834369118),(1202,3383655),(1203,14905541226988472623148),(1230,12618036865013211799574),(1245,99136086640987943144570948),(1247,140204712665248),(1273,37783433305411991298629661),(1302,314470321470415540720478142508),(1304,131956831363177),(1306,1728662),(1324,4686036011203080994878),(1327,139648580722783),(1347,15503605935),(1366,1130533264211607716),(1375,140204712902849),(1376,139104395731089),(1388,125351909728297),(1402,14020097521898996146236),(1426,72845418376549429549342860),(1441,111225787599528250737033264),(1480,4686035998005518393373),(1484,299617157098894243277373513760),(1488,139104395731103),(1500,120960977502356),(1505,128108541542441),(1509,12986944728737324982289),(1553,10134519880),(1565,126459139006569),(1579,1728678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa2c46c8015115d 0xbc403c80650f5a 0x243d58411087e 0x2594471874111d6) (w 0x17cc3a486cf0e7e 0xdb42ba800b0baa 0x5600788bb10fe 0x21fc00a819100d9)) (q (w 0x57401480450072 0x17542f987490e0a 0x2c02c800f0562 0x228c14c879e802b) (w 0x2e640cb877f02e6 0x3f43e0845d0442 0x3c00585d501de 0x644030401f803e))) (q (q (w 0x7c19981110096 0x1c340078873116a 0x1c1439f88e30e82 0x1d1c39981070e92) (w 0x9400585d50be6 0xc7400b801d00d6 0x15141c58540803f 0x26743e984510b6a)) (q (w 0x2594471836d0e76 0x2c2ea85f30e7e 0x12e11b80b0808b 0xa0402589f30f2d) (w 0x88421087770b62 0x1143dc887908ba 0x1cfc47180ef01fa 0x17542f987490e0a)))) (q (q (q (w 0x5c00e806b0016 0x3aa00fc01f063a 0x6bc11f84fd06ca 0x7c19985bd030a) (w 0x5c012806b003a 0x13200fc00f063a 0xb3c032816f05ba 0xfbc15689bb0042)) (q (w 0x21fc468836d00ae 0x54083801f1176 0x259436787050e66 0x1d243a3870d11d6) (w 0x17542f987410e7e 0xa400782b10012 0x56005805902ba 0x5c03582a70039))) (q (q (w 0x28c40fb8289063a 0x2c00a84cb1876 0x66a00ac059001e 0x7340c58195004e) (w 0x1ac07782b50222 0xc7400b8045004a 0x94402088d710fa 0x3c15885d5002a)) (q (w 0x5602c800b0052 0x63c08880b10485 0x2a00fc0e1089a 0x12a010c0150376) (w 0x172400640278502 0x360db8365007a 0x91417680bb06f9 0x220c2458b430a32))))) (q (q (q (q (w 0xedc0968433001a 0x1eec013877902ee 0x9444380090056 0x5c035831d0e16) (w 0x21b41f785751122 0x25943a088eb0e1a 0x1ccc3a487050e7e 0x175444085f30e8e)) (q (w 0xcac02f84d50562 0x3c00a88850042 0x1b4a006c60b0016 0x640db8365155a) (w 0x220c28b84f303f6 0x6a408a843f0ef2 0x1c2c006879909ba 0x224400b806b063a))) (q (q (w 0x23ac43683ef0aea 0x1ccc3a487050e82 0x175444085f30e8e 0xcac02f84d50562) (w 0x3c00a88850042 0x11445cc400d8016 0x223c4df8abf02de 0xac42ea886d001a)) (q (w 0x2204448800b001e 0x54010832b00be 0x89c1b581b4801b 0xa2415f8433086a) (w 0x1e7c015804f116a 0x1c640a1807b0632 0x1d2412588eb0e0a 0x23c2f982090e82)))) (q (q (q (w 0x2c2fb80090baa 0x56007887308b6 0xdd401280b50efd 0xfdc0c5879f03a6) (w 0x5e00780fd0056 0x6617981990569 0x3fc0f840218216 0x84088823f01f2)) (q (w 0x2e442a683190322 0x28c414480170f82 0x3c00a84cb1876 0x308a00ac45b0016) (w 0xad4438810b0066 0x230c21a81cd0436 0xac17982bf0f72 0x1c640a187970322))) (q (q (w 0x1d2447588fd0e0a 0x242f987410e7e 0x2f443c82890bee 0x543b7845b0baa) (w 0x2d43bb40178016 0x1e5c0e98375004a 0x3f401583f70316 0x21e41448020804f)) (q (w 0x2e443cb85d5017a 0x1dbc22d80270f72 0x308a010c00b002a 0x84088823f036e) (w 0x2e443cb80e10322 0x132c61d80270f72 0x2f443c8289002e 0x3c2ea80150ede)))))) (q (q (q (q (q (w 0x10c0ae845b0016 0x34005800f0562 0x1cfc327887c802b 0x104128815d0be6) (w 0xac42ea8029002a 0x56006800b001e 0xafc121843300dd 0x1de444582810032)) (q (w 0x1eec52f8bcb12b6 0x1c643cc81910056 0x1d2447588fd0e0a 0x136c2f987410e7e) (w 0x2c15885d510da 0x3c442800d0c4e 0x54028882f1102 0x9403b8110802f))) (q (q (w 0x62c3cc81d31116 0x3f401583f71742 0x1b3c440882f111e 0x1442f987490e0a) (w 0x136c15885d5002e 0x3c00a888510da 0x117c3cc40198016 0x2b04039801f1116)) (q (w 0x1eec52f8bcb0ef2 0x17cc3a487050032 0x136c028882f1102 0x189c15885d510da) (w 0x223c0078885001a 0xb140058017002a 0x109c516400b8016 0xa4060400d8fda)))) (q (q (q (w 0xcfa007c00b0276 0x7ac1c240158016 0x19c35c86c9065e 0x5e26f836d064a) (w 0x218c0b281290ea9 0x6fc04a8189164a 0xd8404d80170f92 0x21ec00a841506ae)) (q (w 0x1c45b802f0a0a 0x42a1847705ba 0xb4c07384ff0f2a 0x5e00584990602) (w 0x1a430c85650b31 0xc43c282d3002e 0x126445b84770602 0x54296887b000e))) (q (q (w 0x22da00bc00b08b6 0x21ec466815f000e 0x235200bc00b002e 0x2c44680170a5e) (w 0x4ec007883d02ba 0x302007c00b00aa 0x5e41d640178016 0x89c26d80468033)) (q (w 0x18c03a84350d1e 0x50c240805b03ca 0x23ac2e8845b0fc6 0x1c1439f88fd0e82) (w 0xe200fc5f70e92 0x1cf441a89210ede 0x3c02a8543105a 0x2c14b853d000e))))) (q (q (q (q (w 0x5400b82c702ba 0x166c24f80c2802b 0x12425e83e30292 0x44413d805d005a) (w 0x1e143d3818f095e 0xc402988cd0a8a 0x192422d815f0dd2 0x177c446836d007e)) (q (w 0xaf426f88d5005e 0x14bc233883d0002 0x13fc24c879503c6 0x182c07380550a86) (w 0x22dc14b887b001e 0x60058015000e 0x1e0058055105d 0x38a007c00b055d))) (q (q (w 0x2c14b40158016 0x86005893e802f 0xc42012c00b0579 0x2c17f40278016) (w 0xb600584568057 0x11da018c00b08cd 0x2c23c40338016 0xfe00584ae807b)) (q (w 0xe8a020c00b0885 0x2c27540438016 0x11e0058510808b 0x46a024c00b0a25) (w 0x2c061404b8016 0x13e0058430809b 0xaca028c00b0635 0x2c11440538016)))) (q (q (q (w 0x166005854280af 0x4d202dc00b0275 0x2c100405d8016 0x18e00580e680c3) (w 0x152032c00b045d 0x2c0d940558016 0xbe005802e80cf 0x2ba035c00b0931)) (q (w 0x2c189406d8016 0x2e005826a80df 0x72032c3fd00c9 0x3a020c0510082) (w 0x102007c01500ce 0xad40e681d30066 0x91c4464015802e 0x1a028c82f0083))) (q (q (w 0x16a028c0510656 0x1e5400a40678052 0x14402d806700de 0x43b78870802b) (w 0x1b6401b848080cf 0x50c4b38317001a 0x86447189650e0a 0xc84284855111d6)) (q (w 0x8243a0873f0e92 0x133c24585f314b2 0x17442fb845b0bd2 0x72006c00900ce) (w 0x36c2f8806f00da 0x9e200ec0011146 0x21ca00fc5e9003e 0x1bc00f8c230092))))))) (q (q (q (q (q (w 0x24006801d005e 0x7e3b7882c801b 0x3d439f81711059 0x34419801f106a) (w 0xad2006c00108b6 0x10c0f7401f839a 0x7c10e82d7056a 0x1bc03580310f2a)) (q (w 0x54006801700c6 0xb24026400d80a2 0x1940344015802e 0x6c5e18785002a) (w 0x21ec03588ab095a 0x22da00ac0010052 0xec00a801b950e 0x16401880330386))) (q (q (w 0x8400b802f00d6 0x16c01488cd107a 0x4028800d08b6 0x14c08488f6802b) (w 0x13c5dc85bf146a 0x4401d80350866 0x8540e180050026 0x5c01780590062)) (q (w 0x175c01085630f4e 0x14422d82c71156 0x315a002c0010bee 0x1145e18517049e) (w 0x70c54385250076 0x164018803f05ba 0x15c219801700d6 0x1d04125879311d6)))) (q (q (q (w 0x18c52c805d0412 0x20f441d84e90526 0x240028833106e 0x144006845b0bd2) (w 0x189c00a860b0c92 0x21ea002c0550002 0xa4019801b02be 0x1400b805b00d6)) (q (w 0x174405e400d80a2 0x422d88ab003a 0x54c1f7882c8023 0x17fc0a180030372) (w 0x92c2848af509c6 0x23ac47e87050e66 0x1d1c24a8a590412 0x13843a0873f0e92))) (q (q (w 0x17dc22d85e9012e 0xe28c85d70012 0xc41e85630045 0x14422d80110bae) (w 0x2600685f7000a 0x445582c71065 0x12c10a82568023 0x189c41e88b7002e)) (q (w 0x175c0ba85190006 0x2422d85e90022 0x154006800500a2 0x1543c9400382ba) (w 0x2602a883c800b 0x1640ac83230049 0x360018017001e 0x3e001803900b1))))) (q (q (q (q (w 0x20b4008c2c70019 0xf2009c87b00aa 0xac3d340158c7e 0x3dc45b843f150e) (w 0x175c446845d0922 0x57445580ef00b6 0x943e482dd002a 0x17bc00b802d00d6)) (q (w 0x4c0088001005e 0x124412a4015801e 0x1840358027150e 0x2c2f780170266) (w 0x40c002401b8002 0x11a002c45d0036 0x1d24382800500aa 0x17c014817100b6))) (q (q (w 0x54005800f02ba 0x2400080030026 0xb1c4664003802a 0xc00680551076) (w 0x456c800c8007 0x4e008887a800b 0x3bc5438019116d 0x1ac01287c90066)) (q (w 0x5740208029005a 0xc02d800f0bde 0x1cba007c0170026 0x2d0c0cf821506ee) (w 0x5c00888ab00b2 0x994002815d07de 0x4001800f0026 0x67c02c400d801a)))) (q (w 0x1403582dd06ee 0x4006800b0006 0x174c00285f30e82 0x1c014805b0bca) (w 0x3400580030012 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h76 h81 h91 h95 h106 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u106 (R u76 Z2253 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2262 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2264 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2265 76) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739861 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4028,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1037 u92 92),(R (R Z2058 u100 100) u112 112),(R u121 Z3132 121)⟩,⟨⟨Z287,(R (R Z4124 u107 107) u112 112),Z287,Z287⟩,Z1221,(R (R Z2458 u44 44) u64 64),Z3458⟩,⟨(R u91 Z550 91),Z1533,(R (R Z2698 u100 100) u124 124),Z3760⟩,⟨Z797,(R Z1839 u44 44),(R Z2880 u64 64),Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R Z2193 u44 44),(R Z3207 u122 122)⟩,⟨⟨(R Z352 u69 69),(R Z4140 u112 112),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1280 121),Z2586,Z3545⟩,⟨Z645,Z1557,Z2768,Z3820⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),(R u57 Z2915 57),Z3955⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4078,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1128,(R Z2351 u42 42),Z3294⟩,⟨⟨(R u1 Z417 1),(R Z4156 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u28 Z1405 28),Z2641,Z3619⟩,⟨Z695,(R (R Z1657 u92 92) u95 95),Z2803,Z3859⟩,⟨(R Z931 u81 81),(R u37 Z1961 37),(R u121 Z2938 121),Z3974⟩⟩,⟨⟨⟨Z154,(R Z4097 u124 124),Z154,Z154⟩,Z1195,Z2391,Z3331⟩,⟨(R u106 (R u76 Z498 76) 106),Z1507,Z2658,Z3690⟩,⟨Z749,(R u106 Z1755 106),Z2840,Z3882⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),(R u57 Z3000 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4032,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1041 u92 92),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨⟨Z292,(R Z4128 u107 107),Z292,Z292⟩,Z1225,Z2488,Z3500⟩,⟨(R u108 (R u76 Z598 76) 108),Z1539,(R u37 (R u21 Z2716 21) 37),Z3764⟩,⟨(R u76 Z808 76),(R Z1844 u44 44),Z2889,Z3917⟩⟩,⟨⟨⟨Z61,Z4065,Z61,Z61⟩,(R u21 Z1085 21),Z2299,(R Z3232 u64 64)⟩,⟨⟨Z378,Z4144,Z378,Z378⟩,Z1313,(R Z2592 u122 122),Z3564⟩,⟨Z657,Z1573,Z2776,Z3824⟩,⟨Z901,(R u37 Z1911 37),(R u57 Z2920 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4084 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),(R u106 Z2372 106),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u28 (R (R Z1415 u12 12) u27 27) 28),Z2646,Z3652⟩,⟨Z707,(R u37 (R u1 Z1672 1) 37),Z2812,Z3863⟩,⟨Z936,(R u37 Z1972 37),(R u121 Z2942 121),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4101,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1202,Z2399,Z3355⟩,⟨(R u106 Z503 106),Z1515,Z2662,Z3719⟩,⟨(R Z774 u95 95),Z1765,Z2850,Z3896⟩,⟨(R u28 Z1000 28),Z2022,(R u57 Z3011 57),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u108 (R u106 Z2145 106) 108),(R Z3180 u64 64)⟩,⟨⟨Z331,(R Z4132 u107 107),Z331,Z331⟩,Z1231,(R Z2537 u81 81),Z3508⟩,⟨(R (R u76 Z612 76) u92 92),Z1543,(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨(R u76 Z815 76),(R u101 Z1890 101),Z2903,Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4070 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),Z2325,(R Z3236 u64 64)⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,(R Z1339 u122 122),Z2601,Z3591⟩,⟨(R Z670 u69 69),Z1646,Z2792,Z3828⟩,⟨Z922,(R u101 Z1935 101),(R u57 Z2924 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),Z2382,Z3318⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4164,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u21 Z1461 21),Z2650,Z3661⟩,⟨Z720,(R u101 (R u65 Z1698 65) 101),Z2823,Z3873⟩,⟨Z969,(R u101 Z1986 101),(R u57 Z2947 57),Z3983⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4106 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1213,Z2428,Z3412⟩,⟨Z525,Z1519,Z2666,Z3737⟩,⟨Z780,Z1775,Z2856,Z3901⟩,⟨Z1018,Z2029,(R u121 (R u91 Z3040 91) 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),Z2185,Z3200⟩,⟨⟨Z343,(R Z4136 u112 112),Z343,Z343⟩,(R u121 Z1268 121),Z2565,Z3521⟩,⟨Z622,Z1547,Z2764,Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2909,(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2339,(R Z3261 u95 95)⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R (R (R u91 Z1390 91) u92 92) u95 95),Z2619,Z3614⟩,⟨Z684,(R (R Z1653 u92 92) u95 95),Z2796,Z3835⟩,⟨Z927,(R u101 Z1941 101),(R u57 Z2929 57),(R Z3969 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2387,Z3325⟩,⟨(R u106 Z492 106),(R u85 Z1482 85),Z2654,Z3668⟩,⟨Z730,Z1724,Z2832,Z3878⟩,⟨(R u91 Z979 91),(R u101 Z1996 101),(R u57 Z2953 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨Z259,(R Z4110 u100 100),Z259,Z259⟩,Z1217,Z2439,Z3427⟩,⟨(R u91 (R u76 Z541 76) 91),Z1527,Z2680,Z3749⟩,⟨Z787,(R (R Z1813 u100 100) u107 107),Z2866,(R Z3908 u107 107)⟩,⟨Z1025,Z2034,(R u57 Z3111 57),(R Z4024 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4029,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1038,(R (R Z2059 u100 100) u112 112),(R u121 Z3137 121)⟩,⟨⟨Z288,(R Z4125 u107 107),Z288,Z288⟩,Z1222,(R Z2459 u64 64),Z3460⟩,⟨(R u91 Z555 91),Z1536,(R (R Z2699 u100 100) u124 124),Z3761⟩,⟨(R u76 Z804 76),(R Z1840 u44 44),(R Z2881 u64 64),Z3914⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4047 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1078 21),(R Z2194 u44 44),(R Z3209 u122 122)⟩,⟨⟨Z353,Z4141,Z353,Z353⟩,Z1288,(R Z2588 u122 122),Z3546⟩,⟨Z647,Z1562,Z2769,Z3821⟩,⟨Z897,(R u37 Z1907 37),(R u57 Z2916 57),Z3956⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4079 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,(R Z2354 u42 42),Z3299⟩,⟨⟨(R u1 Z420 1),(R Z4157 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u28 Z1407 28),Z2642,Z3620⟩,⟨Z696,(R Z1658 u92 92),Z2804,Z3860⟩,⟨(R Z932 u81 81),(R u37 Z1969 37),(R u121 Z2939 121),Z3975⟩⟩,⟨⟨⟨Z157,(R Z4098 u124 124),Z157,Z157⟩,Z1196,Z2392,Z3338⟩,⟨(R u76 Z499 76),Z1510,Z2659,Z3694⟩,⟨Z761,(R u106 Z1756 106),Z2841,Z3883⟩,⟨Z989,Z2011,(R u57 Z3001 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1045 21),(R u121 (R u106 Z2096 106) 121),Z3158⟩,⟨⟨Z293,(R Z4129 u107 107),Z293,Z293⟩,Z1226,(R u57 Z2490 57),Z3501⟩,⟨(R u108 (R u76 Z600 76) 108),Z1540,(R u37 (R u21 Z2719 21) 37),Z3773⟩,⟨(R u76 Z809 76),(R u37 Z1878 37),Z2890,Z3940⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1086 21),(R u101 Z2304 101),(R Z3233 u64 64)⟩,⟨⟨Z382,(R Z4145 u124 124),Z382,Z382⟩,(R (R Z1336 u92 92) u122 122),(R Z2593 u122 122),Z3569⟩,⟨Z660,Z1606,Z2777,Z3825⟩,⟨Z903,(R u37 Z1913 37),(R u57 Z2921 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4085 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u106 Z2373 106),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,Z1447,Z2647,Z3654⟩,⟨Z717,(R u37 (R u1 Z1677 1) 37),Z2813,Z3864⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),(R u121 Z2943 121),Z3979⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4102,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1203,Z2400,Z3380⟩,⟨(R u106 Z504 106),Z1516,Z2663,Z3721⟩,⟨(R Z775 u95 95),Z1770,Z2851,Z3897⟩,⟨(R u28 Z1006 28),Z2023,(R u57 Z3013 57),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4038 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u108 (R u106 Z2154 106) 108),(R Z3181 u64 64)⟩,⟨⟨Z333,(R Z4133 u112 112),Z333,Z333⟩,Z1235,Z2541,Z3515⟩,⟨Z618,Z1544,(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨Z817,(R u101 Z1891 101),Z2906,Z3946⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z2329,Z3258⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,(R (R Z1340 u92 92) u122 122),Z2615,Z3598⟩,⟨Z671,Z1647,Z2793,Z3829⟩,⟨Z923,(R u101 Z1938 101),(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z2383,Z3319⟩,⟨⟨(R u76 Z486 76),(R Z4165 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1470,Z2651,Z3663⟩,⟨Z721,(R u101 (R u65 Z1703 65) 101),Z2824,Z3874⟩,⟨(R u91 Z970 91),(R u101 Z1987 101),(R u57 Z2948 57),Z3987⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4107 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1214,(R (R Z2429 u107 107) u112 112),Z3417⟩,⟨Z530,Z1520,Z2667,Z3739⟩,⟨Z781,Z1782,Z2858,Z3903⟩,⟨Z1019,Z2030,(R (R Z3073 u44 44) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),Z2188,Z3204⟩,⟨⟨Z346,(R Z4137 u112 112),Z346,Z346⟩,(R u121 Z1271 121),Z2567,Z3522⟩,⟨Z625,Z1548,Z2765,Z3811⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2910,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4075,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),Z2343,(R Z3262 u95 95)⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R (R u91 Z1391 91) u92 92),Z2627,Z3615⟩,⟨Z686,(R (R Z1654 u92 92) u95 95),Z2797,Z3848⟩,⟨Z928,Z1958,(R u121 Z2935 121),(R Z3971 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1180 u95 95),Z2388,Z3327⟩,⟨(R u106 Z495 106),(R Z1496 u95 95),Z2655,Z3670⟩,⟨Z741,Z1725,Z2837,Z3879⟩,⟨(R u91 Z980 91),(R u101 Z1997 101),(R u57 Z2955 57),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4111 u100 100) u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,Z2444,Z3430⟩,⟨(R u76 Z543 76),Z1529,Z2686,Z3756⟩,⟨Z791,(R (R Z1815 u100 100) u107 107),Z2869,(R Z3909 u112 112)⟩,⟨Z1027,Z2035,(R u57 Z3112 57),(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4030,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1039 u92 92),Z2064,(R u121 Z3138 121)⟩,⟨⟨Z290,(R Z4126 u107 107),Z290,Z290⟩,Z1223,(R (R Z2460 u44 44) u64 64),Z3463⟩,⟨(R u108 (R u76 Z595 76) 108),Z1537,Z2700,Z3762⟩,⟨Z805,(R Z1842 u44 44),(R Z2884 u64 64),(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1080 21),(R Z2195 u44 44),(R Z3210 u122 122)⟩,⟨⟨Z370,Z4142,Z370,Z370⟩,(R u28 Z1290 28),(R Z2589 u122 122),Z3547⟩,⟨Z648,Z1563,Z2770,Z3822⟩,⟨Z898,(R u37 Z1908 37),(R u57 Z2917 57),Z3957⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4080 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u106 Z2361 106),Z3305⟩,⟨⟨Z429,Z4158,Z429,Z429⟩,(R u28 Z1409 28),Z2644,Z3632⟩,⟨Z697,Z1659,Z2806,Z3861⟩,⟨(R Z933 u81 81),(R u37 Z1970 37),(R u121 Z2940 121),Z3976⟩⟩,⟨⟨⟨Z160,Z4099,Z160,Z160⟩,Z1200,Z2394,Z3339⟩,⟨(R u106 (R u76 Z500 76) 106),Z1512,Z2660,Z3716⟩,⟨(R Z771 u95 95),(R u106 Z1758 106),Z2842,Z3885⟩,⟨Z990,Z2016,(R u57 Z3002 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4035,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1046 21),(R u121 (R u106 Z2100 106) 121),Z3167⟩,⟨⟨(R Z296 u69 69),(R (R Z4130 u107 107) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1227,Z2511,Z3505⟩,⟨(R u108 (R u76 Z604 76) 108),Z1541,(R u37 (R u21 Z2720 21) 37),Z3776⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),Z2893,Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4067 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u101 Z2311 101),(R Z3234 u64 64)⟩,⟨⟨Z391,Z4146,Z391,Z391⟩,(R (R Z1337 u92 92) u122 122),Z2594,Z3570⟩,⟨(R Z668 u69 69),Z1620,Z2790,Z3826⟩,⟨Z920,(R u37 Z1915 37),(R u57 Z2922 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4086 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1145 21),(R u106 Z2374 106),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z465,(R Z4162 u124 124),Z465,Z465⟩,(R u21 Z1449 21),Z2648,Z3656⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),Z2814,Z3866⟩,⟨(R u91 Z967 91),Z1983,(R u121 Z2944 121),Z3980⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4104 u100 100) u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1205,Z2401,Z3399⟩,⟨(R u106 Z505 106),Z1517,Z2664,Z3722⟩,⟨(R Z776 u95 95),Z1773,Z2852,Z3898⟩,⟨Z1012,Z2026,(R u121 Z3036 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R (R u106 Z2168 106) u122 122),(R Z3182 u64 64)⟩,⟨⟨Z334,(R Z4134 u112 112),Z334,Z334⟩,(R u57 Z1242 57),Z2562,Z3517⟩,⟨Z619,Z1545,(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨(R u76 Z820 76),(R u101 Z1892 101),Z2907,Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),Z2332,(R Z3259 u95 95)⟩,⟨⟨Z403,Z4150,Z403,Z403⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2616,Z3602⟩,⟨Z674,Z1648,Z2794,Z3830⟩,⟨Z924,(R u101 Z1939 101),(R u57 Z2926 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),Z2385,Z3321⟩,⟨⟨(R u76 Z488 76),(R Z4166 u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1478 85),Z2652,Z3665⟩,⟨Z723,(R u101 (R u65 Z1704 65) 101),Z2829,Z3875⟩,⟨(R u91 Z971 91),(R u101 Z1988 101),(R u57 Z2950 57),Z3989⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4108 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1215,(R (R Z2430 u107 107) u112 112),Z3422⟩,⟨(R (R Z533 u12 12) u27 27),Z1521,Z2674,Z3742⟩,⟨Z785,Z1783,Z2859,Z3905⟩,⟨Z1021,Z2031,Z3105,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4044,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2191 u44 44),(R Z3205 u122 122)⟩,⟨⟨(R Z348 u69 69),(R (R Z4138 u112 112) u124 124),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 (R u91 Z1274 91) 121),Z2579,Z3524⟩,⟨Z630,Z1550,Z2766,Z3814⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2911,Z3953⟩⟩,⟨⟨⟨Z87,(R Z4076 u124 124),Z87,Z87⟩,(R u85 Z1111 85),Z2344,(R Z3263 u95 95)⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u91 Z1392 91) u92 92) u95 95),Z2630,Z3617⟩,⟨Z687,(R (R Z1655 u92 92) u95 95),Z2798,Z3854⟩,⟨Z929,(R u37 Z1959 37),(R u121 Z2936 121),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,Z1182,Z2389,Z3328⟩,⟨(R u76 Z496 76),Z1500,Z2656,Z3680⟩,⟨Z747,Z1728,Z2838,Z3880⟩,⟨Z981,(R u101 Z1998 101),(R Z2972 u42 42),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z284,(R Z4112 u100 100),Z284,Z284⟩,Z1219,(R (R Z2456 u44 44) u64 64),Z3449⟩,⟨(R u91 (R u76 Z544 76) 91),Z1530,(R (R Z2694 u100 100) u124 124),Z3758⟩,⟨Z792,Z1819,Z2872,Z3910⟩,⟨Z1028,Z2047,(R u57 Z3117 57),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4031 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1040 u92 92),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨⟨Z291,(R Z4127 u107 107),Z291,Z291⟩,Z1224,(R (R Z2461 u44 44) u64 64),Z3467⟩,⟨(R u76 Z596 76),Z1538,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨Z806,(R Z1843 u44 44),(R Z2885 u64 64),Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1081 21),(R u37 Z2284 37),Z3211⟩,⟨⟨Z375,Z4143,Z375,Z375⟩,(R u28 Z1302 28),(R Z2591 u122 122),Z3563⟩,⟨Z656,Z1569,Z2771,Z3823⟩,⟨Z899,(R u37 Z1910 37),(R u57 Z2919 57),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4083 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u106 Z2362 106),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 Z1412 28),Z2645,Z3635⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2811,Z3862⟩,⟨(R Z934 u81 81),(R u37 Z1971 37),(R u121 Z2941 121),Z3977⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4100,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1201,Z2395,Z3341⟩,⟨(R u106 (R u76 Z501 76) 106),Z1513,Z2661,Z3718⟩,⟨(R Z773 u95 95),(R Z1761 u100 100),Z2849,Z3886⟩,⟨(R u28 Z997 28),Z2017,(R u57 Z3010 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u108 (R u106 Z2144 106) 108),(R Z3179 u64 64)⟩,⟨⟨(R Z298 u69 69),(R Z4131 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1228,(R u121 Z2516 121),Z3506⟩,⟨(R u108 (R u76 Z609 76) 108),Z1542,(R u101 (R u85 Z2736 85) 101),Z3778⟩,⟨(R u76 Z814 76),(R u101 Z1889 101),Z2902,Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4069 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u101 Z2317 101),(R Z3235 u64 64)⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,(R (R Z1338 u92 92) u122 122),Z2600,Z3587⟩,⟨(R Z669 u69 69),(R Z1630 u64 64),Z2791,Z3827⟩,⟨Z921,(R u101 Z1934 101),(R u57 Z2923 57),Z3963⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R Z2379 u112 112),Z3317⟩,⟨⟨Z476,Z4163,Z476,Z476⟩,(R u21 Z1452 21),Z2649,Z3658⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),Z2815,Z3868⟩,⟨Z968,(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122),Z3981⟩⟩,⟨⟨⟨Z179,(R (R Z4105 u100 100) u112 112),Z179,Z179⟩,Z1206,Z2424,Z3408⟩,⟨Z512,Z1518,Z2665,Z3733⟩,⟨Z777,Z1774,Z2855,Z3900⟩,⟨Z1016,Z2028,(R u121 (R u91 Z3038 91) 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4041 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),Z2181,(R Z3184 u64 64)⟩,⟨⟨Z335,(R Z4135 u112 112),Z335,Z335⟩,(R u121 (R u91 Z1265 91) 121),Z2563,Z3519⟩,⟨Z621,Z1546,Z2753,Z3791⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z2908,(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4073,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),Z2333,(R Z3260 u95 95)⟩,⟨⟨Z404,(R Z4151 u124 124),Z404,Z404⟩,(R (R (R u91 Z1389 91) u92 92) u95 95),Z2618,Z3613⟩,⟨Z678,Z1652,Z2795,Z3833⟩,⟨Z925,(R u101 Z1940 101),(R u57 Z2928 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),Z2386,Z3322⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4167,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u85 Z1481 85),Z2653,Z3666⟩,⟨Z724,Z1712,Z2830,Z3876⟩,⟨Z972,(R u101 Z1995 101),(R u57 Z2951 57),Z3990⟩⟩,⟨⟨⟨Z247,(R Z4109 u100 100),Z247,Z247⟩,Z1216,Z2437,Z3424⟩,⟨(R u76 Z539 76),Z1524,Z2677,Z3743⟩,⟨Z786,Z1785,Z2862,(R Z3906 u100 100)⟩,⟨Z1022,Z2033,(R u57 Z3106 57),(R Z4022 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z1076,(R Z2192 u44 44),(R Z3206 u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4139 u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 (R u91 Z1277 91) 121),Z2583,Z3525⟩,⟨(R Z644 u5 5),Z1551,Z2767,Z3816⟩,⟨Z883,(R u101 Z1901 101),(R u57 Z2914 57),Z3954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),Z2345,Z3292⟩,⟨⟨(R u1 Z411 1),Z4155,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u91 Z1393 91) u95 95),Z2639,Z3618⟩,⟨Z693,(R Z1656 u95 95),Z2802,Z3858⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),(R u121 Z2937 121),Z3973⟩⟩,⟨⟨⟨Z151,Z4096,Z151,Z151⟩,Z1189,Z2390,Z3330⟩,⟨(R u76 Z497 76),Z1506,Z2657,Z3689⟩,⟨Z748,(R Z1737 u42 42),Z2839,Z3881⟩,⟨(R u91 Z982 91),(R u101 Z1999 101),Z2999,Z4001⟩⟩,⟨⟨⟨Z285,(R Z4113 u100 100),Z285,Z285⟩,Z1220,(R Z2457 u44 44),Z3452⟩,⟨(R u91 (R u76 Z546 76) 91),Z1532,(R (R Z2697 u100 100) u124 124),Z3759⟩,⟨Z793,Z1825,Z2875,Z3911⟩,⟨(R Z1036 u92 92),Z2053,(R u57 Z3118 57),Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
