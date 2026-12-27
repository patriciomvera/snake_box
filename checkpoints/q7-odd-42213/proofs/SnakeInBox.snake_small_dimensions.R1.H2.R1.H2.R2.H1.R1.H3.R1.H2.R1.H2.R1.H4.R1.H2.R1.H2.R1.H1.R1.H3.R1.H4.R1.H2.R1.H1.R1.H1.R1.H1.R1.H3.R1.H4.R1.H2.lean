import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2687980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 57349) (lf 57349)) (lf 88858040197222780681601030) (lf 6778626117) (lf 1958123)) (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (lf 3154436111) (lf 15906480325) (lf 958563)) (node (node (lf 100615985488007) (lf 16912449571) (lf 100615985488007) (lf 100615985488007)) (lf 9002857884217955877012) (lf 1108007568553951382) (lf 14020088513050675347516)) (node (node (lf 122608365592719) (lf 15435874371) (lf 122608365592719) (lf 122608365592719)) (lf 139101174472885) (lf 8634112179769926238370) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 127008023060679) (lf 132507057823917)) (node (node (lf 113811198828687) (lf 131951865233436) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622097) (lf 16040730831) (lf 2023635)) (node (node (lf 17044376608787) (lf 138549740404776) (lf 17044376608787) (lf 17044376608787)) (lf 16711606441) (lf 9224371956933029675162) (lf 210014909087806)) (node (node (lf 4362346513) (lf 1925320) (lf 4362346513) (lf 4362346513)) (lf 35738356211743) (lf 9003074083391570215076) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 1044949476249747652) (lf 7449927759)) (node (node (lf 10403094675) (lf 131951999451166) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 132505178595473) (lf 16980582645)) (node (node (lf 981886983952621714) (lf 12214362166) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 139103053652125) (lf 3162371)) (node (node (lf 1368227) (lf 16107962480) (lf 1368227) (lf 1368227)) (lf 864796144299327662) (lf 1908841) (lf 3391803))) (node (node (node (lf 1140924423) (lf 86871082516496) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 1794243) (lf 13577312605488510795824)) (node (node (lf 3556941829) (lf 1638563) (lf 3556941829) (lf 3556941829)) (lf 12550840499) (lf 14698602707) (lf 17249018089)) (node (node (lf 8117414157133615939732) (lf 15033958464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221912093) (lf 123710025212065) (lf 3358995)) (node (node (lf 125906229469349) (lf 2031723) (lf 125906229469349) (lf 125906229469349)) (lf 12953559201) (lf 132506789388457) (lf 3293511)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 112713432342661) (lf 68727060930661)) (node (node (lf 112709673787525) (lf 98966515908636) (lf 112709673787525) (lf 112709673787525)) (lf 11879702671) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 819742003734659206) (lf 105564391079976) (lf 819742003734659206) (lf 819742003734659206)) (lf 1396146124410372118) (lf 6376104027) (lf 14020088509751603462204)) (node (node (lf 8191210140627843072142) (lf 1597547) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103915996946589) (lf 59930162274341) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 118211393151111) (lf 139104127590605)) (node (node (lf 82209907429036952849055752) (lf 92369580261406) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 16040845519) (lf 2056371)) (node (node (lf 10404369013426501148690) (lf 13087703092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711688361) (lf 68725718605853) (lf 141304224751857)) (node (node (lf 123705863954577) (lf 1835222) (lf 123705863954577) (lf 123705863954577)) (lf 4362592287) (lf 13208364209916567371846) (lf 3375413))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 1044949476249747592) (lf 132507191861423)) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 132506252353741) (lf 16980549813)) (node (node (lf 85837127663781805736280084) (lf 15033876534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824091) (lf 6375989279) (lf 3252619)) (node (node (lf 29140078370853) (lf 15301697636) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260913) (lf 62129454227497) (lf 3375425))) (node (node (node (lf 2751602697) (lf 100065222246416) (lf 2751602697) (lf 2751602697)) (lf 12685025453) (lf 5436448837) (lf 132507192107217)) (node (node (lf 98966516703378) (lf 1835171) (lf 98966516703378) (lf 98966516703378)) (lf 12550824083) (lf 761939) (lf 8389615707)) (node (node (lf 1302559) (lf 15772155968) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 141302345474257) (lf 3408153)) (node (node (lf 125906229436549) (lf 16644964464) (lf 125906229436549) (lf 125906229436549)) (lf 17248559265) (lf 136905372803273) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 918844288368394372) (lf 68727060930605)) (node (node (lf 918828892453732493) (lf 13087506460) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 7449747535) (lf 13651140117477859147826)) (node (node (lf 188437) (lf 14362673192) (lf 188437) (lf 188437)) (lf 12819292327) (lf 14832853203) (lf 139104127525053)) (node (node (lf 18144022470673) (lf 2031811) (lf 18144022470673) (lf 18144022470673)) (lf 7084401006900703232156) (lf 107598678076773038304034852) (lf 3375401))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (lf 11879653543) (lf 8486430125394151096454) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 10603749406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 62127843434513) (lf 9224480056518695862450)) (node (node (lf 120407060603027) (lf 125356405981236) (lf 120407060603027) (lf 120407060603027)) (lf 136352328237224) (lf 68725718491165) (lf 141304224686273)) (node (node (lf 123708011454609) (lf 1925334) (lf 123708011454609) (lf 123708011454609)) (lf 4228309023) (lf 13208364209366475784230) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 12175328519692063703106) (lf 1080995317913600174)) (node (node (lf 29139004465171) (lf 12215148598) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320616) (lf 123709085524113) (lf 16712130743)) (node (node (lf 103914654638235) (lf 15772074038) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 123710025162959) (lf 3416479)) (node (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 1441187619047702576) (lf 128108608659625) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 13422952464) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 7315497029) (lf 141303419314353)) (node (node (lf 2080563219) (lf 15436374118) (lf 2080563219) (lf 2080563219)) (lf 11363716799950764785700) (lf 761877) (lf 8255135803)) (node (node (lf 86441664369572614550798358) (lf 1638467) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95509714830349899919622172) (lf 1013431976714698912) (lf 3522841)) (node (lf 1368103) (lf 581699) (lf 9150666052579048063144) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 1468216364241534982) (lf 110016824881924623630434348)) (node (node (lf 9961593105863934074886) (lf 125354795368476) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 7449862223) (lf 2007251)) (node (node (lf 270357) (lf 11275165736) (lf 270357) (lf 270357)) (lf 12282405033) (lf 16846151899) (lf 9445872513899808129212)) (node (node (lf 35736342749201) (lf 1835208) (lf 35736342749201) (lf 35736342749201)) (lf 35738356244535) (lf 9003074085041039229124) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (lf 11342749833) (lf 110514274869385) (lf 62129856897103)) (node (node (lf 1543675923) (lf 15033679902) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 132505178595529) (lf 8389566517)) (node (node (lf 837756402579759250) (lf 131953475846196) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341787) (lf 139103053766813) (lf 141303956119745)) (node (node (lf 319523) (lf 15302656100) (lf 319523) (lf 319523)) (lf 106115691372719) (lf 8781695141208057757862) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 1925325) (lf 62129856946225)) (node (node (lf 3556941829) (lf 1597475) (lf 3556941829) (lf 3556941829)) (lf 3557187603) (lf 8855446076609906966672) (lf 17249018103)) (node (node (lf 103914654638229) (lf 12885450816) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860085) (lf 122609976598687) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 16644882534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691421857) (lf 136904835915945) (lf 3342661))) (node (node (node (lf 900812293645844612) (lf 126453501706256) (lf 900812293645844612) (lf 900812293645844612)) (lf 3288719399) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 3691175943) (lf 16107044899) (lf 3691175943) (lf 3691175943)) (lf 12148170917) (lf 122609976631495) (lf 1135045110511911098)) (node (node (lf 88521357582479) (lf 1835075) (lf 88521357582479) (lf 88521357582479)) (lf 103916399665309) (lf 1153045214430625952) (lf 3391773)) (node (lf 56628540153895) (lf 1630403) (lf 909419) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 6778560517) (lf 1925347)) (node (node (lf 42333143965709) (lf 86871887822876) (lf 42333143965709) (lf 42333143965709)) (lf 7449468967) (lf 13758931085) (lf 958515)) (node (node (lf 118208171532423) (lf 16912769148) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 1108003719927611542) (lf 14020088513050675216444)) (node (node (lf 8191075032088930599054) (lf 15436636262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 1876069) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (lf 57727649128487) (lf 118210990497927) (lf 139104396091597)) (node (node (lf 927828394321764486) (lf 16644276252) (lf 927828394321764486) (lf 927828394321764486)) (lf 62126769446959) (lf 14966972615) (lf 2023603)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 12953493673) (lf 1810525) (lf 210014908956734)) (node (node (lf 88521357631633) (lf 16107765872) (lf 88521357631633) (lf 88521357631633)) (lf 4362592311) (lf 9003074085041038983332) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 7449927727)) (node (node (lf 10403111059) (lf 16644292638) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 123709085556937) (lf 16712114405)) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 1135028616763637916) (lf 3187075)) (node (node (lf 1466531) (lf 2031840) (lf 1466531) (lf 1466531)) (lf 864796144299327646) (lf 62129454243941) (lf 3178813))) (node (node (node (lf 2751537159) (lf 10939924496) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 1925339) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 1753123) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 14430134419) (lf 1153058410315284712)) (node (node (lf 8117414157133615939724) (lf 125357211287616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311917) (lf 141302345490641) (lf 3391763)) (node (node (lf 125905424130181) (lf 2031851) (lf 125905424130181) (lf 125905424130181)) (lf 106115557105825) (lf 136904835899593) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 125907571875973) (lf 62129722662989)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 1695823) (lf 811091)) (node (node (lf 963857191810515078) (lf 11274838056) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396149973036613654) (lf 8255135771) (lf 139105067180221)) (node (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971885) (lf 107598678076773038304280644) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929608) (lf 127007486173319) (lf 139104127590573)) (node (node (lf 97317584773257) (lf 98966650126366) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446957) (lf 16040714383) (lf 1859795)) (node (node (lf 87421711769747) (lf 13423247412) (lf 87421711769747) (lf 87421711769747)) (lf 105565331554472) (lf 8389369933) (lf 141304224751841)) (node (node (lf 123708011454623) (lf 15302574180) (lf 123708011454623) (lf 123708011454623)) (lf 4228341815) (lf 13208364209916567371814) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 1044949476249731208) (lf 131407143362735)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 123709085556881) (lf 16443547829)) (node (node (lf 85837127663781805736230924) (lf 125356540198966) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845856923) (lf 1576312102422429726) (lf 3293443)) (node (node (lf 55528357437477) (lf 15772450916) (lf 55528357437477) (lf 55528357437477)) (lf 35738356260897) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 6241787981) (lf 141303419363537)) (node (node (lf 98966046916740) (lf 15301640227) (lf 98966046916740) (lf 98966046916740)) (lf 1482805) (lf 6241804357) (lf 8389615675)) (node (node (lf 34636696870935) (lf 131954281152576) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 123709890896033) (lf 3424537)) (node (node (lf 6641602578041397330052) (lf 138554572243056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 136905372803241) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 1026930679425286276) (lf 68726792429645)) (node (node (lf 17043571204103) (lf 13423050780) (lf 17043571204103) (lf 17043571204103)) (lf 12819226767) (lf 6375989319) (lf 2023669)) (node (node (lf 2214780937) (lf 15033761832) (lf 2214780937) (lf 2214780937)) (lf 12282290327) (lf 16846135515) (lf 9445872513900345131228)) (node (node (lf 35736342749213) (lf 16912449603) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401697964) (lf 130307497681093) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 8486466157489704943750) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850316) (lf 13087522846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 62127843418129) (lf 2007157)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 136352328220840) (lf 12839492372788972978204) (lf 141304224555201)) (node (node (lf 864779649745649808) (lf 16107880560) (lf 864779649745649808) (lf 864779649745649808)) (lf 4228243487) (lf 131407143297191) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 1695949) (lf 1076488969238724782)) (node (node (lf 3556941843) (lf 12885426211) (lf 3556941843) (lf 3556941843)) (lf 1466419) (lf 132505178546321) (lf 16577781975)) (node (node (lf 121506840682651) (lf 131953610063926) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026781) (lf 123710025162911) (lf 3449251)) (node (node (lf 55528894341157) (lf 15435915366) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047702560) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 110512261111941) (lf 14362476560) (lf 110512261111941) (lf 110512261111941)) (lf 15906349229) (lf 5167947789) (lf 9445818464107210014928)) (node (node (lf 3691175955) (lf 1925155) (lf 3691175955) (lf 3691175955)) (lf 11363716799950764785684) (lf 565269) (lf 16980599003)) (node (node (lf 86441664369572614550798350) (lf 1638595) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 95509714816837451367415836) (lf 1153045214564941984) (lf 3244315)) (node (lf 30239724216359) (lf 680003) (lf 8855486620552901755048) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 118211393167559) (lf 110016824868412175078228012)) (node (node (lf 87420906365063) (lf 126454307012636) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 6375989263) (lf 2007219)) (node (node (lf 270345) (lf 15771959336) (lf 270345) (lf 270345)) (lf 16711606453) (lf 14967070875) (lf 9335178535360133824700)) (node (node (lf 2214830097) (lf 15302459492) (lf 2214830097) (lf 2214830097)) (lf 35738356244511) (lf 9003074085041039229092) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 11879653513) (lf 128107132035271) (lf 62129856897071)) (node (node (lf 1812127763) (lf 125354929586206) (lf 1812127763) (lf 1812127763)) (lf 106114751783057) (lf 114912858284177) (lf 958565)) (node (node (lf 981871590655615122) (lf 16644472884) (lf 981871590655615122) (lf 981871590655615122)) (lf 8254873627) (lf 139103322218701) (lf 141303419248833)) (node (node (lf 417827) (lf 15436873830) (lf 417827) (lf 417827)) (lf 106115691372703) (lf 9076843046387410583718) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 1695939) (lf 62129722499121)) (node (node (lf 172037) (lf 1335363) (lf 172037) (lf 172037)) (lf 3959873587) (lf 1728595) (lf 16712130793)) (node (node (lf 103914654638221) (lf 13087801408) (lf 103914654638221) (lf 103914654638221)) (lf 35738221977645) (lf 1008928926708908190) (lf 3293453)) (node (node (lf 88255274414894044026257412) (lf 138553901154406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575601) (lf 128108608430249) (lf 3162439))) (node (node (node (lf 900812294115631238) (lf 15771762704) (lf 900812294115631238) (lf 900812294115631238)) (lf 4228259887) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 100615985488019) (lf 16107462768) (lf 100615985488019) (lf 100615985488019)) (lf 12685058213) (lf 122609976533143) (lf 2072701)) (node (node (lf 87421577519247) (lf 1835203) (lf 87421577519247) (lf 87421577519247)) (lf 139100906021045) (lf 1859683) (lf 3440925)) (node (lf 56627600613383) (lf 1728707) (lf 876643) (lf 3539285))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (lf 88859811120685952352403462) (lf 11953940561512599404548) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 10940022812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449600047) (lf 15906611405) (lf 1007715)) (node (node (lf 118209782210711) (lf 98967321215016) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711974) (lf 1108007568553853078) (lf 14020088513050138345532)) (node (node (lf 8191210140627843104918) (lf 876611) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 59930430971941) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 127007083520135) (lf 139104396091565)) (node (node (lf 927837190414786694) (lf 138548935098396) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 16040714439) (lf 2056419)) (node (node (lf 50029859676187) (lf 105565196386356) (lf 50029859676187) (lf 50029859676187)) (lf 16711688373) (lf 8389369947) (lf 210014103650366)) (node (node (lf 106113677910173) (lf 2031816) (lf 106113677910173) (lf 106113677910173)) (lf 35738356146207) (lf 1892455) (lf 3326251))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 8560226109437932765320) (lf 132507192058063)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 132505178579145) (lf 16712114357)) (node (node (lf 51131384569883) (lf 13423263798) (lf 51131384569883) (lf 51131384569883)) (lf 12819325083) (lf 1826911) (lf 3195139)) (node (node (lf 1859747) (lf 16913268860) (lf 1859747) (lf 1859747)) (lf 864796144030826654) (lf 57731273498665) (lf 3277117))) (node (node (node (lf 1140924421) (lf 92368640737296) (lf 1140924421) (lf 1140924421)) (lf 7315234829) (lf 1053962173398220994) (lf 13577312604388730732592)) (node (node (lf 99516339626117) (lf 1753251) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 14698569875) (lf 2056315)) (node (node (lf 8117414155484147122316) (lf 126456722931776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311901) (lf 123710025113761) (lf 3490067)) (node (node (lf 125906229502117) (lf 16912449643) (lf 125906229502117) (lf 125906229502117)) (lf 12953460897) (lf 136904835899561) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 125907840311429) (lf 62129722662957)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 5436465223) (lf 811059)) (node (node (lf 963870385950048390) (lf 13087604776) (lf 963870385950048390) (lf 963870385950048390)) (lf 12282388647) (lf 104576584825608357357961242) (lf 141304224653501)) (node (node (lf 1318945) (lf 16107724912) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 107598678076773038304280612) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331913224) (lf 127008023044231) (lf 139104127393965)) (node (node (lf 6493974569610265067656) (lf 100066161770526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 102815008792731) (lf 14362771508) (lf 102815008792731) (lf 102815008792731)) (lf 136352328237236) (lf 6241755165) (lf 141304224751809)) (node (node (lf 123705863938193) (lf 15436791910) (lf 123705863938193) (lf 123705863938193)) (lf 4228341791) (lf 13208337187768711561254) (lf 3424565))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (lf 1433763) (lf 647235) (lf 1080995317913796814)) (node (node (lf 3556941843) (lf 12080930868) (lf 3556941843) (lf 3556941843)) (lf 132504104607889) (lf 132505178579089) (lf 16712130791)) (node (node (lf 88521223397525) (lf 126456051843126) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 123710025195735) (lf 3326211)) (node (node (lf 29139809902597) (lf 131956697071716) (lf 29139809902597) (lf 29139809902597)) (lf 35738221944865) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 110512261111943) (lf 9664225296) (lf 110512261111943) (lf 110512261111943)) (lf 12684992677) (lf 7315529805) (lf 132507057856721)) (node (node (lf 98966516703364) (lf 15302156388) (lf 98966516703364) (lf 98966516703364)) (lf 33538661834789) (lf 6241804309) (lf 1007707)) (node (node (lf 52228882915351) (lf 16644571200) (lf 52228882915351) (lf 52228882915351)) (lf 68723570745373) (lf 141302345474209) (lf 3473689)) (node (node (lf 8412490009117514285188) (lf 16913465468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 132506789159081) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 1026932878448541828) (lf 68726792429613)) (node (node (lf 25840603766799) (lf 14362574876) (lf 25840603766799) (lf 25840603766799)) (lf 16040583343) (lf 7449731143) (lf 2056437)) (node (node (lf 270359) (lf 125355600674856) (lf 270359) (lf 270359)) (lf 9076653868811560468630) (lf 14832853147) (lf 9445872513900345131196)) (node (node (lf 2214846481) (lf 16913031292) (lf 2214846481) (lf 2214846481)) (lf 9298023808194401632412) (lf 130307766132933) (lf 3424553))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (lf 11342766217) (lf 114912455614661) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 13423067166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494649641645491191824) (lf 1513254010252525584) (lf 8389566565)) (node (node (lf 120407194820755) (lf 12080472116) (lf 120407194820755) (lf 120407194820755)) (lf 4228358203) (lf 139103322218715) (lf 141303956250849)) (node (node (lf 1335331) (lf 2031830) (lf 1335331) (lf 1335331)) (lf 96111964126363120197550110) (lf 9076870068535266394310) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 1679555) (lf 1974385)) (node (node (lf 3557007381) (lf 12886237248) (lf 3557007381) (lf 3557007381)) (lf 3691421747) (lf 132506252353681) (lf 16577781943)) (node (node (lf 121506572230805) (lf 16644489270) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311931) (lf 123710025097375) (lf 3514795)) (node (node (lf 55528894275589) (lf 15772467302) (lf 55528894275589) (lf 55528894275589)) (lf 1441187619047604256) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 15033565200) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 2080563207) (lf 1335403) (lf 2080563207) (lf 2080563207)) (lf 11363716796102272647188) (lf 6241689621) (lf 16980598971)) (node (node (lf 86441664369572614550765582) (lf 1753155) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557187741) (lf 9445746397716005126304) (lf 3277083)) (node (lf 56628003282983) (lf 811075) (lf 1925227) (lf 3391829)))) (node (node (node (node (lf 873787397950718084) (lf 3539303) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 127007486189767) (lf 139104396091621)) (node (node (lf 96217938927759) (lf 10469859356) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622121) (lf 14027448519) (lf 2056439)) (node (node (lf 1261025489326342152) (lf 131952670539816) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 12953510057) (lf 14698569883) (lf 9445872510601273245884)) (node (node (lf 4362346525) (lf 15436677222) (lf 4362346525) (lf 4362346525)) (lf 4362592315) (lf 8707908163813707907236) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 15637815465) (lf 114912455614601) (lf 7584211023)) (node (node (lf 82814444134824463330082835) (lf 126454441230366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607919) (lf 132506252353743) (lf 7852564533)) (node (node (lf 981886983952629915) (lf 138550545711156) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 1157563659344281792)) (node (node (lf 811043) (lf 1835115) (lf 811043) (lf 811043)) (lf 105015911309471) (lf 9076870068535266164902) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 1794255) (lf 13577312605488510992464)) (node (node (lf 434197) (lf 1597603) (lf 434197) (lf 434197)) (lf 3691405331) (lf 745555) (lf 17249018101)) (node (node (lf 6936696433977169445004) (lf 13423345728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 1004422578034032798) (lf 3211535)) (node (node (lf 125905692598437) (lf 16107044971) (lf 125905692598437) (lf 125905692598437)) (lf 12953575585) (lf 136905372803301) (lf 3211591))) (node (node (node (lf 900812294115631236) (lf 131951059927056) (lf 900812294115631236) (lf 900812294115631236)) (lf 7449485359) (lf 14027432077) (lf 9445818463007429755056)) (node (node (lf 118208171532435) (lf 2031651) (lf 118208171532435) (lf 118208171532435)) (lf 12685058197) (lf 1108007568553951430) (lf 68726792364093)) (node (node (lf 122606218076311) (lf 15301640259) (lf 122606218076311) (lf 122606218076311)) (lf 139100906021021) (lf 6913040483) (lf 3490077)) (node (lf 56628540203047) (lf 1859779) (lf 1007723) (lf 3391835))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 125907840344261) (lf 1941613)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 15906480269) (lf 1007699)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036711958) (lf 1794139) (lf 114852565098911132447113276)) (node (node (lf 8191210140627843104910) (lf 1925187) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472861) (lf 57731139018789) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929636) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 82209907429036952849072136) (lf 10940039198) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695672361) (lf 13893165199) (lf 2056403)) (node (node (lf 10404369013426366930962) (lf 12080144436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711590057) (lf 6241869853) (lf 1720442135247568958)) (node (node (lf 123705863954589) (lf 16913072252) (lf 123705863954589) (lf 123705863954589)) (lf 4362592303) (lf 61029942616103) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 1044945627757707400) (lf 132507192058031)) (node (node (lf 14161240211) (lf 11274616867) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 114912724066449) (lf 16980549861)) (node (node (lf 51131384602653) (lf 14362787894) (lf 51131384602653) (lf 51131384602653)) (lf 16845889723) (lf 6376087583) (lf 3227907)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 62129454243881) (lf 3211583))) (node (node (node (lf 2751537157) (lf 98965710602256) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 1679437) (lf 141303419363565)) (node (node (lf 85771907383428) (lf 1835043) (lf 85771907383428) (lf 85771907383428)) (lf 12282388627) (lf 981902380672499858) (lf 1024123)) (node (node (lf 8117414157133615890572) (lf 12885778496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 33538661785629) (lf 141302345490593) (lf 3375385)) (node (node (lf 125905692565637) (lf 16913358972) (lf 125905692565637) (lf 125905692565637)) (lf 17248559281) (lf 128108474212521) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 1026932878649893058) (lf 68727060930637)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 6376005711) (lf 679987)) (node (node (lf 1543675913) (lf 13423149096) (lf 1543675913) (lf 1543675913)) (lf 12282388631) (lf 14967087323) (lf 141304224522429)) (node (node (lf 2214846493) (lf 2031683) (lf 2214846493) (lf 2214846493)) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 11342766245) (lf 7896134315035445444742) (lf 8855504637150434525356)) (node (node (lf 7674566190327676371080) (lf 105563719991326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 1712209) (lf 1728691)) (node (node (lf 120407194837147) (lf 15033860148) (lf 120407194837147) (lf 120407194837147)) (lf 136351657132200) (lf 8389369885) (lf 141304224686305)) (node (node (lf 123708011454621) (lf 1753195) (lf 123708011454621) (lf 123708011454621)) (lf 4228309039) (lf 13208364209916567142438) (lf 3473717))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 745539) (lf 1080995317913796782)) (node (node (lf 172051) (lf 12214255651) (lf 172051) (lf 172051)) (lf 7084346957107568115856) (lf 132506252353737) (lf 16712130775)) (node (node (lf 88521223397517) (lf 12214689846) (lf 88521223397517) (lf 88521223397517)) (lf 1548349) (lf 123710025195679) (lf 3350935)) (node (node (lf 55528894308389) (lf 16644866148) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779502624) (lf 128108608659657) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 5436448781) (lf 141303419347153)) (node (node (lf 1237015) (lf 15435874339) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 761925) (lf 1007675)) (node (node (lf 86440483642843358226989070) (lf 138551351017536) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 95507501207548606221221916) (lf 1153045214564942032) (lf 3490073)) (node (lf 8412526040113556504708) (lf 565315) (lf 136904835670185) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 1630279) (lf 110016382146554406048989228)) (node (node (lf 43432789811215) (lf 15033663516) (lf 43432789811215) (lf 43432789811215)) (lf 16040452239) (lf 5302181903) (lf 2007267)) (node (node (lf 188425) (lf 126455112319016) (lf 188425) (lf 188425)) (lf 12953510069) (lf 14967070931) (lf 9445872513900345000124)) (node (node (lf 4362346527) (lf 1753288) (lf 4362346527) (lf 4362346527)) (lf 1564735) (lf 130307497435301) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 11879653541) (lf 128106595147973) (lf 7584211047)) (node (node (lf 7674638256168252833928) (lf 14362591262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 123709085573321) (lf 1024117)) (node (node (lf 120409073901723) (lf 15772057652) (lf 120409073901723) (lf 120409073901723)) (lf 4094124083) (lf 123709890977949) (lf 141303956250817)) (node (node (lf 303139) (lf 16913186940) (lf 303139) (lf 303139)) (lf 106115691405495) (lf 9076870068535266394278) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 1794253) (lf 62129856946281)) (node (node (lf 237589) (lf 548899) (lf 237589) (lf 237589)) (lf 3959857203) (lf 8855378520966094717072) (lf 16577650871)) (node (node (lf 103914386186381) (lf 138550679928886) (lf 103914386186381) (lf 103914386186381)) (lf 33539064504349) (lf 122610245099679) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 131956831289446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441187618913386528) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 756683911430455428) (lf 125353990062096) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 3691241495) (lf 1925283) (lf 3691241495) (lf 3691241495)) (lf 11363716799950764670996) (lf 12544308438262308438036) (lf 16846119099)) (node (node (lf 88521357615255) (lf 1753283) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472891) (lf 1153045214564843680) (lf 3293467)) (node (lf 30239321546759) (lf 1614019) (lf 893035) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 113812943986823) (lf 132507057823949)) (node (node (lf 113810124972175) (lf 15771861020) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688745) (lf 14966989007) (lf 2023651)) (node (node (lf 1269787) (lf 16644374568) (lf 1269787) (lf 1269787)) (lf 16711688375) (lf 16846119067) (lf 210014909087838)) (node (node (lf 35736342732817) (lf 1638507) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211759) (lf 9003056068993060733092) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 15637749897) (lf 128106595147913) (lf 7584210991)) (node (node (lf 10134659219) (lf 10604077086) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 123709085573265) (lf 958517)) (node (node (lf 981886983818403986) (lf 105565330604086) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 139103322218653) (lf 1157563658807279808)) (node (node (lf 1351843) (lf 1925344) (lf 1351843) (lf 1351843)) (lf 105015642808479) (lf 9076870067985174806694) (lf 3522871))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 1925327) (lf 13577312605488510992432)) (node (node (lf 3557007381) (lf 1638435) (lf 3557007381) (lf 3557007381)) (lf 12282405043) (lf 679955) (lf 16712114409)) (node (node (lf 8117288054694580748428) (lf 14362869824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311925) (lf 141302345490653) (lf 3457297)) (node (node (lf 99517145063557) (lf 16108052592) (lf 99517145063557) (lf 99517145063557)) (lf 12953559217) (lf 132506789388489) (lf 3227975))) (node (node (node (lf 15944059559941) (lf 16644177936) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 14832738501) (lf 1007733)) (node (node (lf 118209782145171) (lf 2031779) (lf 118209782145171) (lf 118209782145171)) (lf 12148056213) (lf 999917328870719638) (lf 14020088513050675347548)) (node (node (lf 105014032031887) (lf 15302418532) (lf 105014032031887) (lf 105014032031887)) (lf 106115557138589) (lf 15504023779) (lf 3359007)) (node (lf 56628540137479) (lf 1613893) (lf 1941739) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27be0c983a107a5 0xec44f8c6e70e45 0x202e424880a93e7 0x1a5438c49f59052) (w 0x37417947198e3a 0x27de16a86bf0e3b 0x211a4fcc8550f69 0x11fc0b249fb9092)) (q (w 0x1a5c2d149fd8906 0x7cc182459d8b3a 0x1e7c0ec8243075e 0x1d1c3a187490f0e) (w 0x1c822d1c0090e82 0x30409c49ff8c6e 0xd040a040c1829a 0xc1a500c15f02ce))) (q (q (w 0x28163918a038d12 0x281e2aa854f08c9 0x214a504c2d5060d 0x28364228a0b90aa) (w 0x1412507c7030e46 0x106c27fc4ff0d42 0x35c08e45058aa2 0x27ec4144a11833a)) (q (w 0x285632e86ff1427 0x27b250bc0d505e5 0x258250cc6c50d92 0x25ba50dc72d0e56) (w 0x287650d89c50e72 0x16a250fc69d0e25 0x21243bc4a218afa 0x230c0d5896c8ef3)))) (q (q (q (w 0x20fc3bd4a239386 0x21243e54a258f5a 0x1f9e42187e6944f 0x1a42514c4cf0add) (w 0x1b8a419c7591066 0x214c3914a2b8d82 0x28be3e48a2d8eb2 0x1ea2518c83f0f59)) (q (w 0x21243fa4a3393f2 0x28d621085ba8feb 0xf3c51bca270f55 0x4a251dc2ef1473) (w 0x140a094c50b0676 0x1b9c38f433b8842 0x28f601082f48a17 0x14023fbc83f0fed))) (q (q (w 0x1b9c3904a3f8aa6 0x290e21184fe9483 0x1b9c522c3a30e45 0x292642a87c8948f) (w 0x1d64525c7c907a9 0x293e3908a4d90a6 0x1f22528c8551089 0x28c417b4a5393f2)) (q (w 0x28ec1e786830f9a 0x29561d183d49477 0xbd252bc7b50609 0x1a0c1774a5985aa) (w 0x215441342ef85ee 0x24f252dc81505ef 0x1c6252ec6c50d82 0x1d543be4a5f8c3a))))) (q (q (q (q (w 0x1e8c40287ec8eab 0x24ea3bec24308a2 0x72530c6c90d82 0xe0438b4a638846) (w 0x1e92533c6c914cb 0x140a3d2c2430e9e 0x1b2438b4a698d32 0x18dc3924a6b871a)) (q (w 0x111c23b844894db 0x29c642487aa94df 0x264647f89910039 0x1504539c6230e31) (w 0x1fe440387b094eb 0x29e6211850294ef 0x1c92524ca4910a5 0x28dc1eb4a7b949a))) (q (q (w 0x1fe640387f894fb 0x140a531c3f914c5 0x181c38c4a7f8d5e 0x2a0e42a88149503) (w 0x18743394a859012 0x2a263448722950f 0x15ba545c6f30a41 0x1e8c1214a8d8a76)) (q (w 0xbde17b88528f47 0x14fc5354a8f8e42 0x2a46252865294d7 0x1192549c4810ce5) (w 0x15e4251850f08fe 0x1a6c3894a958aee 0x13940988520952f 0x1d6440a85a88263)))) (q (q (q (w 0x293652689fe9533 0x22ce45388b30039 0x2a6e213841d132d 0x212a54eca5307a5) (w 0x2a863818a9f9462 0x29f41774aa385de 0xf4a53ec1cf055e 0x1d443e58aa58746)) (q (w 0x2a9e16a82f30f56 0x1c0a554c5130d61 0x1eb43a986e71096 0x1eb637387028ea7) (w 0x2aae14d818d07ad 0x1c02556c05f0895 0x146437c4aaf8dce 0x2112558c251049e))) (q (q (w 0xe8c381830513f2 0xe8c1824ab38dce 0x2ade3ac87b5156b 0xc1255cc7c907a5) (w 0x211a54ec3a3153a 0x2aee1e98a27944e 0x2af63d588490f25 0x2afe3ca883f0f99)) (q (w 0x2b0652a8ab70f91 0x1ee2561c6f70d61 0x2b1642c87b9907e 0x1d1a563c723060a) (w 0x243cf8ac9907a 0x167c13886309597 0xe2c12b4acd8b32 0x1e5641f8794959f)))))) (q (q (q (q (q (w 0xdec5674ad19056 0x2456487e8959f 0xb541784ac988a2 0x2b5641e87e895a7) (w 0x295a56bc6850b19 0x14e42904a578eb2 0x18a42cc4ad9825e 0x2b76346830495b7)) (q (w 0x95a56fc2d50609 0x163a1c7c37d071e 0xd141e04ae1839e 0x1d321a2c1890306) (w 0xb8c06443c18e9e 0x1d3e17286b08e9b 0x89a571c0710895 0x2b9e2e48ae5839e))) (q (q (w 0x2b7a574c6e70dfd 0x1bcc3584aeb8746 0x2bbe422870295db 0x254a578c6c30dc5) (w 0x1c0a579c94b0c12 0x28dc1e94af59576 0x9ac3394af785e6 0x2be633986330cf6)) (q (w 0x2bee14382310429 0xf5c57eca270e01 0x1c0257fc35f0d72 0x19643804b018c22) (w 0x2c1606581649607 0x22223b8c7570ee1 0x1d1c0044b0781ae 0x1b0c2cc47478e92)))) (q (q (q (w 0x2c2609681848e93 0x2c2e4cd86091345 0x2b0a586c0ef0615 0x181c33b4b0f89c2) (w 0x1e663ab87989623 0xc143dfc7570f7d 0x2c5610382569627 0x1eca52cc0dd14b1)) (q (w 0x2b2c12147578eae 0x1e7e3cf82429597 0x114258bc6850b15 0xde412b47e98fd2) (w 0x289c3844b198712 0x20b6417882c8e13 0x224a573c2af15cd 0x202c3c94b1b81ae))) (q (q (w 0x1afc06e82f4963b 0x2c1e06e8b06963f 0x2ad4590c6891489 0x1d663ac87b510a6) (w 0xc2a591c62b0b35 0x1d040044b2581ee 0xec459247418e86 0x29740e789d08e87)) (q (w 0x20bc3cb4b278d86 0x6dc0dd8b1e8f2f 0x1d4442387ac9653 0x2a965528b2b8f96) (w 0x71c0e7859f12c5 0x2cbe0978464965b 0xd323b5c83f0ed5 0xe841854b3185ca))))) (q (q (q (q (w 0x2bee0e08afa9667 0x2cd64af831f128d 0x2bd259bc2d50611 0x1b9c54e83a30d06) (w 0x1d4442386fe95eb 0x2cee361859a9673 0x1c0a59ec12b02c1 0x211c59fc2f30d12)) (q (w 0x2ca3a8c7510f56 0x1b9c38247ab858e 0x213c3d88b3e8e0b 0x21543c848478d72) (w 0x19ea5a1c7b51683 0x182437f4b458e52 0xd2c1a486b0968f 0x18441b487008693))) (q (q (w 0x11443f388029693 0x200e14780a48fcf 0x22325a5c2ad07ad 0xbdc32f4b4d86d6) (w 0xc2a5a8c71f169f 0x2cba5a9c3d514a6 0x281c0c48185094e 0x154c2b84a0787f2)) (q (w 0x2d56240859a965f 0xc42254b578b3e 0xd940ce83d696b3 0x2d7642a880896b7) (w 0x6341e947b58f6a 0x2d86346858c96bf 0x1ecc4068b6385ea 0x214442587d3107e)))) (q (q (q (w 0x1a3427a82f48f67 0x202437f858d0b22 0x73c35c88450f52 0x19d22c8c6090b92) (w 0x197a5b2c67b08f6 0x35c4454a8f951e 0x2da604e80b496cf 0x1df25b5c6370e3d)) (q (w 0x214a5b6c123024a 0xbdc331485396ba 0x20fc42c4b5d8e3e 0x17342bf85ba96df) (w 0x154427e4b718d9a 0x13842a684fc96e7 0x2dde271850296eb 0x26425bcc6d701fe))) (q (q (w 0x1a44384b7b81fe 0xdd41c1825696fb 0xe0e2ee893886eb 0x16ac3808a511029) (w 0x294635a857d0c12 0x1df25bfc4a50ca1 0x16a25c0c6410c86 0x16da5c1c65f14b6)) (q (w 0x20fc4154b858afe 0x2e1e2d588190cbe 0x2e262be86370c12 0x16a24fac9f50cbd) (w 0x18dc32f4b8b8c6e 0x2e3e34285a8971b 0x2e4629d84c30af1 0x277a406c83f1019))))))) (q (q (q (q (q (q (w 0x5225c9c9a10bd2 0x2dbc40c4b95824a 0x2d763738b5c96df 0x16b440dc82f1035) (w 0x2e662a98576972f 0x2e6e25e85510aed 0x15ca5cec53d0af1 0x20525cfc54d0a6e)) (q (w 0x2545b648159682 0x24c04a8aca9683 0x5c40ba81230242 0x182438040938322) (w 0x29de53b84f69743 0x16b2407c82f101d 0x4b41a64ba3882e 0x2e9e1ff858e974b))) (q (q (w 0x1dc2244ba98afa 0x2eb630e87149757 0x16ea5d7c6370b55 0xcc2cf4bb180a6) (w 0x2ed623d85789767 0x2ede2ef84cf0cf5 0x2db21e0c3c10011 0x6440a4814b0102)) (q (w 0x2545b6836d0103 0x1e040ba8171012e 0x62204ac1910ef6 0x14bc3814781813a) (w 0x2eee2be85aa9773 0x21f25dec4250891 0x1ac25dfc2af055a 0x1f4c3e84bc18686)))) (q (q (q (w 0x2f0e01b81668fa3 0x21c25e2c09f0959 0x1c925e3c9a30562 0x20fc40c4bc996de) (w 0x187c20385989033 0xe141bb82569797 0x2f362bf85b486ef 0x2f3e43582b112d5)) (q (w 0x222a3c2c7d30f09 0x1f5a3e9c95706ca 0x183c202845115aa 0x1f441ea47d78c12) (w 0x2f4635285a095ab 0x9bc0f64bd38e26 0x1544014bd5806e 0x200e0df8bd480ab))) (q (q (w 0x1be210cc1c10431 0x180432946f98c0a 0x1936300864c8ca7 0x193a219c3f90865) (w 0xfe4218464f8c02 0x16061fe85808863 0x103a217c3f9085d 0xfec273440f87ee)) (q (w 0x10561fb841489cf 0x104a208c3f70821 0x70410a441387ee 0x86e0e0821a842b) (w 0x194210bc1c1042d 0x17fc31746518c02 0x18c62ff86308c5f 0x7b2319c5ff0c65))))) (q (q (q (q (w 0x6fc0f541ed837e 0x7be0df81ee83d7 0x2c9a548c6011521 0x18045bf4b278d82) (w 0x186e2fb861a96ff 0x185a30cc5f70c31 0x6e410046178bee 0x8160dc82048403)) (q (w 0x1012101c1b90405 0xfc420c440587de 0x75e0db81d68833 0x76a0ecc1b703b1) (w 0x1afc52c41db836e 0x2c8e3638b2294b3 0x2a525e9c6c717a5 0x1af43d94a9587ee))) (q (q (w 0x281e0d38a068f67 0x1f5a5c4c5c31711 0x17e45c047d78bee 0x29462e18a509703) (w 0x222d1c1b70b45 0x1d14004474b8e96 0x1d163b080bc8013 0x2f23b0c7630179)) (q (w 0x1e6c12140bd8eca 0x1d963ce82428ec7 0xcf2121c7a10485 0x1f94228433d8f82) (w 0x1e763f584508f37 0x11423d0c7ed08a1 0x1ff428644518fde 0x1f0641a86908a1b)))) (q (q (q (w 0x1a423f2c8370d21 0x20e434847eb9076 0x1dfe42a877e8d23 0x1d823a2c8550e89) (w 0x212419e47619092 0x1436424850c867b 0x1d7a3e0c8490f81 0x20fc3f2475f905e)) (q (w 0x1dbe403876e8fcb 0x2f23c1c8070f05 0x21043ed40bd900e 0x1d8e42087628fb7) (w 0x223cdc8410f35 0x210c3b240099086 0x1e2641e87888ecb 0x1f7a3c7c83d0f1d))) (q (q (w 0x209412147df907a 0x1e76412879c8487 0x1dda3adc8050eb5 0x20143f04777900a) (w 0x1fb640288008fc3 0x1e823a5c8050e95 0x116c00e47a1900a 0xfee1fd801c88b7)) (q (w 0x721fbc3f70039 0x262400e47ef91b2 0xfb61f6801c8ffb 0x721fcc3f90039) (w 0x115400e43fd87fa 0x1186230801c88ab 0x72400c90d0039 0x25cc00e480592fe)))))) (q (q (q (q (q (w 0x20964ad801c900f 0x72417c9950039 0x25dc00e4835931a 0x20e64a1801c906f) (w 0x7241dc9830039 0x24a400e483d92f6 0x2106437801c907f 0x119200ec8910039)) (q (w 0x2374232401b8036 0x4600884649087 0x210a00bc01708c9 0x7142c0446591ee) (w 0x6d60da87ee8b03 0xfb23f7c8f50ff9 0x7141fe43ed91b6 0x1ff6464880087fb))) (q (q (w 0x201a400c8ed1009 0x2354412480591c2 0x2096481882e900f 0x20da417c8fb1069) (w 0x234441c483591ca 0x20e6478883a906f 0x20fa41dc8e91079 0x218c420483d919a)) (q (w 0x76442801c907f 0x2d8a3ebc3ef0fad 0xd7c4524841839e 0xb5c565484386ba) (w 0xbcc0e6884985b2 0x6c4c8485585de 0x218e4f18011002e 0x112a437c80b0b19)))) (q (q (q (w 0x177c26788918816 0xf5c3a887ca91ab 0x37c35f835d0a5e 0x20345b082f091b3) (w 0x1c04428884b0eae 0x1ae40e785c90c12 0x23c635a8ba091bb 0x1c5a47ac6d50b75)) (q (w 0x112247bc62f04e6 0x1df2486c4cf0bda 0x163c2fb825d08e2 0x18dc49949298b1a) (w 0xd9444449439272 0x23dc389495b86be 0x25ce25e856e91ef 0x1d1616c81210e89))) (q (q (w 0x25c0b88b4102e9 0x8242db497782ea 0x25fe568866492f7 0x1a143d7880f0b19) (w 0x172446e82f11307 0x1a2430481cf0d7a 0x137456448dd91ba 0x7ec565498989be)) (q (w 0xaec12b498d83ea 0x3cc3a342c38586 0x18dc0fc85aa932b 0x1a9c2814ac98afa) (w 0x2d060fc8bba95a3 0x28161d880f71409 0x197a5b1c2af07ad 0x89a5d0c5f70bf2))))) (q (q (q (q (w 0x2b625eac1b9036e 0x2b66379855709c2 0xb8c27180fd0191 0xc1a5ebc0e30256) (w 0x25525ecc0f305ba 0x17244e74bdb862e 0x2f7e37a871697bb 0xdce1b982430f89)) (q (w 0x15f45f0c1f90b59 0x15642ab886297c7 0x2e2a5f3c50117cb 0x10844ec8b8b8afa) (w 0x6c4034be9882e 0xc125f5c011002e 0x1c405b4bed8d12 0xeb43914bef810e))) (q (q (w 0x13ae27587c0875b 0x6dc0de858d11d5 0x265607c899497e3 0x290a5f9c0f7060d) (w 0x1e140b84a438206 0x18242c54bf590ba 0xfbc1fa897d1326 0x17f438089e497ef)) (q (w 0x1b9c4784bf98bee 0xdbe3e1836e97f7 0x29e23e1c1130615 0x1bac3814a798206) (w 0x1ad43048ae897fb 0x2ffe505850a95d3 0x300607e81031321 0x1c825bdc10716f5)))) (q (q (q (w 0x140a601c27b04fa 0x207c30c4c05820a 0x1e9a3cdc5f70f36 0x13f215ac2b50ec6) (w 0x18623d3c6d30842 0x17ec2c6461984ba 0x9ec13c830a980f 0x2ff61aa8bfc9813)) (q (w 0x2eea024c0490b59 0x12213cc27d04f2 0x15f42c54047808e 0xc0435487168093) (w 0x19da13ec6c90702 0x10842da4c0b89a6 0x301e2fb8c06981b 0x303e30a825b0e01))) (q (q (w 0xfda608cb170e01 0xe6c1e94c13807e 0xa4114439b86aa 0x744033822c982b) (w 0x30663cb822a982f 0x6fc6094c1b8eda 0x307608283149827 0x2faa60fc54509fd)) (q (w 0x105c60f4beb92d2 0xf52611c0ef1843 0x1bbc39043a5874a 0x309e07b8308984b) (w 0x130604f84c10165 0x185a614c01b07f1 0x1e8a410c7a11042 0x16da615c29d054a)))))))) (q (q (q (q (q (q (q (w 0x20d2616c647041e 0x26c400d8011002e 0xf5455f822a985f 0x1b5c5bd8500957f) (w 0x108c08385029863 0x1f441e94c338dae 0x30de51783d2986b 0x27e45058b21060d)) (q (w 0x30e61ea87c91643 0x1c1a61dc8150455 0x16b261ec58d0d0a 0x15f42e28b41092a) (w 0x5e40584c3f83f2 0x108422440b1816e 0x310620b84fe82f3 0x13144314c4381de))) (q (q (w 0x2a0c5d14c458972 0x2aee55d87ac9747 0x304a623c6f50e29 0x1efc40e4c49802e) (w 0xf4a626c3051897 0x2b145ec4afd95fa 0x295e52b8790989f 0x1c92628ca0b0e41)) (q (w 0xe3453a4c5390ba 0x30ec2d64c558e52 0x30ee2e2857d03f2 0x1ef462bc76f0239) (w 0xb1415e825698b3 0x106c2118c28858b 0xc04401815c9853 0x316e15f80b29007)))) (q (q (q (w 0x277c00d8017105d 0x1f244fc830698bb 0x3186204844a98bf 0x1c241eb4c63898e) (w 0xf5a384c3630c22 0x1ac2244c65944e 0x111a634c42318cf 0x2c82635ca6f082a)) (q (w 0xa4410a4b218746 0x318a636c5bb0b6a 0x134c2244c6380e2 0x127c2244c6f80d6) (w 0x31ce301858098e3 0x31d622480330881 0x30e263bc4150881 0x7e45a94c398746))) (q (q (w 0x30e61578c3898f3 0x314263dc1f9157d 0x131c2214c518d12 0x2e2263ec0710812) (w 0x1b9c5264c7f83f2 0x3206625830a949b 0x197a289c5130df1 0x20b42c68bbb043e)) (q (w 0x108c08384fe9907 0x321e27183fa990b 0x322615f809d0165 0x1f32645c3a914f5) (w 0xabc63f4c8d9032 0x323e20b844898ff 0x1942648c0f7116d 0xa841d24c938942))))) (q (q (q (q (w 0x1e7c3c78202874b 0x3dc1d08306992b 0x32660258418992f 0x326e07b83a102e9) (w 0x32761cf81fd0609 0x1d2c4ca81ff0611 0x16a264fc7a30f3e 0x2ca650c491091a)) (q (w 0xf5a016c0b5005a 0x9840eb42a98552 0x2cce07b8b3283af 0x10ba651c35f0e01) (w 0x329602d84a309f6 0x1554653c4b70aed 0x60c14980a49953 0x1f0442b4183830a))) (q (q (w 0x18dc3738b508527 0x215c4fd88f096a3 0xf0c12783c49957 0xf1625184328787) (w 0x2a3e30486e7151d 0x1c4a656c72f0e25 0xfc0f64caf8c3a 0x20443fc84f683db)) (q (w 0x32c602984309023 0x2e2a5d8c0511761 0x16cc10b4cb39036 0x10c22d9c05d0522) (w 0x138c28185010946 0x1f542024cb58d9e 0x15fc3a44cb78e82 0x38c3fe4cb98b9a)))) (q (q (q (w 0x32f61098b709977 0x110265fcb6f0b55 0xbdc32e4cc18842 0x330e31b8b6b05ef) (w 0x19f2662c11f0291 0x5140b84cc7899e 0x14bc1b58a0e828b 0x1c82507c6bf0dce)) (q (w 0x170c2c64cc996de 0x39465d4ccb8afa 0x333626785769977 0x333e3d18777024d) (w 0x3346361857f0d61 0x27e4669c3a3060d 0x250416a89f70f52 0x147428d850101de))) (q (q (w 0x4bc447835d0d9e 0x147428d85010212 0xd7c46e4cd58d9e 0x14040618cd499af) (w 0x3356367851b0a3a 0x146c28e80c30a01 0x1ce42b94cd98d9e 0x5dc4ac897919b7)) (q (w 0x335466c85010212 0x1b3c28a851b0a3a 0x102c2bf843099ab 0x31cc210840e99bb) (w 0x337622b845d19ba 0x167438682730729 0x7a42f183010dc6 0x1b1436784210b02)))))) (q (q (q (q (q (w 0x16b452d8664872b 0x181c4c585c7055e 0x1b8c2ce84af0cde 0xbc0fc85e30896) (w 0xe544c0858105fe 0x1ac466e89710842 0x1b3c1fa898707e2 0x242c19289590d8a)) (q (w 0x167c4be4395864e 0x206c2d685c10b8a 0xfc40fc83090f76 0x15c44bc458187ea) (w 0x10844c08581086a 0xb4c35682f912e2 0x5dc0978137072a 0x140427e80ef0212))) (q (q (w 0x146c28e851f1282 0xfb436286cf0a2a 0x249c193890b19b2 0xe841ea42f999aa) (w 0xf445818720872b 0x20cc3e58857108a 0xfcc16a835f0f82 0x14561d186e707ea)) (q (w 0xbe64c782f912e9 0x2ae22c0c35d111d 0x63437383a31066 0xb541fa83f30ae2) (w 0x14bc55d470d86be 0x10742da4a5b86ca 0x28605081889573 0xb541af883315dd)))) (q (q (q (w 0x15c2577c3f507e6 0x3032581c551096e 0x441f64cd58da6 0x337625e8cd98036) (w 0x20ca66fc4bf0aed 0xec44584ce18dce 0xcee369833a99c7 0x33961fa83f117c1)) (q (w 0x28266ec4c919b9 0x108422340a18aaa 0x31de63a8c7699cf 0x33a666384cf0c46) (w 0x2b82675c5d71301 0x42570c3f507de 0x33b62bc855508f6 0x14fc4ba85530ae5))) (q (q (w 0xd040a0813f034e 0x33b42b94cef8e56 0x1c5c37a8141034e 0x1b044c3853f0e32) (w 0x25c20a0ccef0e56 0x14144b84ced9952 0x44676817712ea 0x4ec1a587170a76)) (q (w 0x1cac6778141027e 0x1b0417c898712f2 0x29aa0a0c3ed131e 0x1d5c409434b8e56) (w 0x140a677c2f519db 0x6c678c5010946 0x1b3c06180c7130e 0x33d6395897899e7))))) (q (q (q (q (w 0x25e267bc6c10e2e 0x33ce6798cf70a76 0x52267bc55519bd 0x25d2512c2f3144a) (w 0x1ea41794cf399e6 0x214c2c54cf99066 0x18a44be87230d76 0x6c29d87190c0e)) (q (w 0x1b8c2a285510b82 0x261c39589750a02 0x31c36083f507de 0x214e4bc83a30186) (w 0x1a7467dca3f12f1 0x30c063813d12ea 0xb545f94cfd8dea 0x1edc35f87c099ff))) (q (q (w 0xb541fa83f319fe 0x33f409588b10762 0x214c4ac8325124e 0x214e679869d0dca) (w 0x175c679c6cd0dc5 0x340629184f699fb 0x1afc06f8a7705e5 0x8b253bc3ef07e6)) (q (w 0x33ec09e4d038f26 0x1e0c3d84d058d9e 0x3dc0cb89f702e2 0xe3445889270742) (w 0x14042a28d050256 0xd3c06180c7023e 0x34164ba86cf0682 0x4f44ba86cf19f5)))) (q (q (q (w 0xd046828959070e 0x50406380c310a6 0x5064c782f91282 0x1ae41b580d51449) (w 0xb54419485385aa 0x317e62f83d2944b 0x29ba67dc2ad07a9 0x3372682c4210bae)) (q (w 0x148c3868cdd930e 0x1ae428a8aef1316 0xa4c523470d8dce 0xfd41f985450dce) (w 0x16a2577c6b905aa 0x18dc4ff8d0796de 0x2022684c3f507e2 0x1b0c5fb8927144a))) (q (q (w 0xfd41f986b30d8a 0x18dc6838b6a944b 0x342e37383f507e2 0x249c16a86b90f81) (w 0x216c5238959064a 0xfd41f988171036 0x2bbc4ac4d0d8dce 0x242c1938329124e)) (q (w 0x34362a28d0d19ca 0x20241948ae11215 0xb54577883312b2 0x1b14361892712fa) (w 0x1b342e986e30d66 0xfd41f98d0d1302 0x1b8a686c7350dce 0x2604687c6cd0ba6))))))) (q (q (q (q (q (q (w 0x25641b28af503f2 0x1b1419383251216 0x148c4478853124e 0x15dc2b7818d02a6) (w 0x34340a9c735023e 0x1734679485399ba 0x33945fb89811a23 0x1f0441988171012)) (q (w 0x242c49382d50d72 0xfcc1948739064a 0x264c3738a2507ea 0x34562eb89709a27) (w 0x15c268bc6cd0dc6 0x1bfc0c684af0a46 0x20a442683d50cca 0x204c405880f0fa2))) (q (q (w 0x25f435a860917ee 0x102c4b84d199326 0x4ac1f681e90b3e 0xd940cb888f1162) (w 0xe8c3e883d107aa 0x346e210897487db 0x34642bf8c6d12e2 0x242c1578d170dc2)) (q (w 0x249c4c083270d9a 0x25641d1870d1a12 0x214c4c58a251a26 0x264c37382f912f2) (w 0x28964a0898f0282 0x65c458855312e9 0x1f4448582af07aa 0x291c493885d064e)))) (q (q (q (w 0x344c4ac83a315de 0x289468ec5451326 0x263c17c88531316 0x5044c9894112f2) (w 0x25f42bf83ec90a7 0xabc2e385c91302 0x217436283271216 0x17045778a47124e)) (q (w 0x1b3457843ed8a8a 0x171c2e4898112fa 0xca439c890b144b 0xfb62e083ed12b2) (w 0x22c4578c3b119fd 0x1fac3df89750aa6 0xfd41f982d50d72 0x1b3c4ba4d1f8dce))) (q (q (w 0x1b14691c6e31a43 0x262c39a8d1f124e 0x54a1f6c5c107da 0x346c6364cdd99ba) (w 0x25f44b886cd0afe 0x262c2e385c91302 0x17041938cdd1216 0x5044c9885307da)) (q (w 0x263c4a0897905f2 0x242c512898a9a37 0x256439c832919ba 0xfb468d89270e1a) (w 0xbe44a088530b82 0x25e40a08993131e 0x2fdc5428ce48283 0x2b840e78cee85f3))))) (q (q (q (q (w 0x13f402d850087db 0x132425e80168e1b 0x26020a9c98702a6 0x22c41d88d091a2e) (w 0x214e4c986e70b82 0xe8c684842d1301 0x344c081895909fe 0x13840a9898b10a6)) (q (w 0x1704367870d0d32 0x262a429c9930dce 0x17044298d0d1a3a 0x25040a086e11326) (w 0x1b8438a485392f2 0x1c6a512c6c10682 0x4fc1c6830102aa 0x1a9c35784e1144a))) (q (q (w 0x1c3449381c70c0e 0x1aec570858f0b16 0x4c1fa83ef12fa 0x242c36085c10d9e) (w 0x40c21484fe827f 0x4fc2f1897082ab 0x154c3a188b0827f 0x202c09f897903f2)) (q (w 0x339440e88170f7e 0x25c209fc5c11216 0x34544c0813f0bde 0x4fe0a0894110a6) (w 0x1b04429c6cf0dc5 0xd7c4fb4a2599ea 0x33be28a895899bb 0x25e439a87391316)))) (q (q (q (w 0x171c6844cf58d6e 0x262c0a989789a1b 0x138437383a31a1a 0x242c4ac86cf0e1a) (w 0x33d44938327064a 0x1b3c38686990dc6 0x1ef20a9ca251326 0xe840b88cf58f06)) (q (w 0x344e07b8b33032e 0x344c458855312f1 0x249a689c1f90a8a 0x242c5778d17864e) (w 0x2bbe0a9811f1a26 0x25f406e85c507d9 0x171c68543ed8d86 0xfb437187371316))) (q (q (w 0x242c49382d50d72 0x25643678329064a 0x54e0a9854515de 0x25040a98a251325) (w 0x19420a9c13f0282 0x16ec2da82110952 0x29bc24f801687db 0x242c4b8806d0892)) (q (w 0xfb42bf897d0b92 0x10b436789870a36 0x1aac3864a259316 0x16427f4aef8d9e) (w 0x1b3c5128aef0b76 0x138400b4a25885a 0x29bc28184ff093e 0x14402c86cf0892)))))) (q (q (q (q (q (w 0x261c685c97115df 0x1cd43714d13885a 0x1a5c4bc8d1b8d9e 0x1b3c5128d130b76) (w 0x12a42ad4a25885a 0x40c02c851b0b7a 0x10b436785030e1a 0x1cac68e4d138d56)) (q (w 0x346c371870d1316 0x1b3c34b86ab1a26 0x1a6468d83ec9a27 0x16ec02c850309fe) (w 0x166a1f6c6cf085a 0x10442cf4d258c3a 0x344c68585ba9a4f 0x54c4c0842d144a))) (q (q (w 0x5044a08987027e 0x1ae428a413f8d9e 0x172468e8d188283 0xe8c4c986e712fa) (w 0x324c2244153855e 0x2ec42da8211144b 0x242c0a9857f16e2 0x1b342eb8425064e)) (q (w 0x2ec463542119316 0x109437186970d86 0x342e366800b0bae 0x2fda689c1a70ae5) (w 0xbec2cd4d1d901e 0x34ae2a2856e9a53 0x34b668683271215 0x34be40e87bf1569)))) (q (q (q (w 0x18dc68685b10d12 0xe8c0fc83f507e2 0x4fe09f89749a1b 0x262c48586b505f1) (w 0x178c2f485ef12fa 0xbca17cc9930b82 0x15ca698c2d50d72 0x1b1c6574d338356)) (q (w 0x1a74353870c995f 0x4fe09f898e9a6b 0x33d60b88cf5060d 0x1f025dacbb50e31) (w 0x154c52147c185aa 0x34e626185709a6f 0xe8469dc19707a5 0x336600b8cd89a7b))) (q (q (w 0x3362623c61d188d 0x9d43184cd9930e 0x35061a781609a7f 0x15c26a1c57f0b3d) (w 0x15345454d458aaa 0x29963998a649517 0x33625d6c6c71759 0xbca6a3c54d0aa2)) (q (w 0xdac53b4d4994e2 0x14f44c98a77911e 0x16f26a5c5230a76 0x25626a6c6d30842) (w 0x1ce44c9898b0282 0x1eea6a7c72b0e6a 0x26044be898b1966 0x17642f285eb19fe))))) (q (q (q (q (w 0x154c37188b10b82 0xe8c6a783f10d9e 0xbac1e389750656 0x3162659c941131e) (w 0xca44858cff00d2 0x223c06a83b101ee 0x6ac0d7886d1162 0x63465989590362)) (q (w 0x1b0429d856f0af2 0x35464a0898f1a9e 0x15bc4c98d1f1281 0xb546a78d511a96) (w 0x262a68fc941131e 0x33944c085d31872 0x325c48587bb1036 0x22c419385c101ee))) (q (q (w 0x25d436785530dc6 0x30e64ac85450d8a 0x30e26a5c18d064a 0x154c4588325031e) (w 0x15e429e888f12ea 0x34244c54c399a96 0x17042eb85e91302 0x1b8c45883a112e2)) (q (w 0x25644ba86cf0aa6 0x1b1461c8689064a 0xd8c1408cce9873 0x2ccc64d817106ca) (w 0x3dc0cb8d3d0736 0x1e144ba85531162 0x291c42e87d10f7e 0x1ce44c989590746)))) (q (q (q (w 0x235c2a28c390e56 0xa062278007130a 0x14f40d6808d02c5 0xd94159888f10da) (w 0x4fc69e83d5069e 0x1cd44c5872b1326 0x25640cb89410746 0x32521cdc98f0e72)) (q (w 0x261446b82ab055e 0x296c0934c39800a 0x1d743ba809902de 0x235c22687650486) (w 0x113c0038005130a 0xd8c5804007832e 0x195c0ed822c8133 0x47427886ff0c12))) (q (q (w 0x1e243c7820300d2 0x30e404c879f000e 0x1c8434182db0506 0x1dac64b8b3313fe) (w 0x27e450589fb0f2a 0x1f243e587cd0efe 0x235c07b81970736 0x262c0028003130a)) (q (w 0x264c37383a30e6a 0x263c39c89590e56 0x69c2b840039282 0x14bc57a40058a7a) (w 0x15fc2e685b703e2 0x260431a897d0d9a 0x27ec4ff872111e2 0xf4c3e487cb1416))))))))) (q (q (q (q (q (q (q (q (w 0x144478365033a 0xe8c37380031162 0x1ce44c9898b12b2 0x249c140872b0e6a) (w 0xe4a0898f1a3e 0x262a003c5e912e1 0x25641b2800716c6 0x1b8c19383251216)) (q (w 0x1fec3e889750d9e 0x223c35b80d709ee 0x14ec29e818d1326 0xc2b785770a46) (w 0x347c49386c50502 0x263c4a083ef07e6 0x5be68a89808007 0x80e54185c119ca))) (q (q (w 0x2502140c1af0655 0x25f2101c98f0406 0x17642f289811716 0x263c1f882031216) (w 0x334a101c5c11506 0x170c5c5439b85aa 0x148c29b8a76889b 0x264c16a8ce0889f)) (q (w 0x1acc36286c1124e 0xfcc1018d210dc6 0x80e4c7894107ea 0x1724485832919dd) (w 0x249c4c98bf712fa 0x1acc36286c10d86 0x263c4a086cd0dc6 0x2fdc2e1897c8ebb)))) (q (q (q (w 0x1dd635986c10d86 0x20243ae89811a46 0x25623aec98f0406 0xc9c192890b1a1a) (w 0x14fc2c048d7924e 0x3742b78bf705e6 0x25644be8cb30d7a 0x1dd43d483290bca)) (q (w 0x17044c782031012 0x80e4a082d50eba 0x22c40d58b9912e9 0x7e44ac8adf0762) (w 0x1efc101890b1a1a 0x170431b85a9103a 0xfd44a083f10eba 0x5bc4a0898f11ae))) (q (q (w 0x1c9a0b7c98f0eba 0x15bc2a2854f19c6 0x1b9c3f28859089e 0xb5431a864519b2) (w 0x1b0c493899315f2 0x1b8c35986c50d82 0xfcc4c386cd0ba6 0x351c4ba420387ea)) (q (w 0x1c68d897487e3 0x3dc62c45818d8a 0x3540348c270ebb 0x6ac447886d1162) (w 0xcac14081f90362 0x249c16a818d1216 0xd7c4c942819282 0x1d5c68d82f30d82))))) (q (q (q (q (w 0x37427b87fb12ea 0xa0419489590d7e 0x148c4c783ef07e6 0x1c4a0892705aa) (w 0xfc42b785770b02 0x5bc4c582031302 0x1e4a0898f0006 0x262a0b7c2730c61)) (q (w 0x80e4c986e71a5a 0x176448582af1a31 0x25c2140c5c10b9a 0x15fc1f68c6d0842) (w 0xa04193890b02a6 0x2604366898b0dce 0x353c49383a30406 0x25641f889750e6a))) (q (q (w 0x1c39589930e72 0xe4a08003131e 0x31b2003c2f919d5 0x26045668211086a) (w 0x25641958d0d02a6 0x262c00386e30e72 0x25044c38971099e 0x1bec10e8003131e)) (q (w 0x336425b897082a7 0x1b8c00389708407 0x1a9435585210ad2 0x80c37d813f02a6) (w 0x1e4a0898f0006 0x113a0a9cd21131d 0x1484493821185aa 0x1c34a86990d8a)))) (q (q (q (w 0x4fc4a0820302a6 0x80a003c003131e 0x13844ba41538a6a 0x54c10186f30a42) (w 0x1c4c98003027e 0x8444c9400787e2 0x1a6436089270a42 0x17ac37183270d2a)) (q (w 0x263c09f89410e6a 0x1484227899282a7 0x84634a86990d82 0x14544c9853511ed) (w 0xa064be86bd1316 0x1b943798d1d0d21 0x17944be86bd0502 0xb5410886e30b82))) (q (q (w 0xc9c194892712b2 0x262c09f83f507e6 0x25044c783f102a6 0x345a09fc0071216) (w 0x263c4a0813f1a9e 0xc10180071216 0x25c2003c98f1a42 0xe00180070986)) (q (w 0x25e2003c6bd15c1 0xabc33140038006 0x54e1af82f0827f 0x16ea101c7bf18a5) (w 0x10843678c6d15de 0xa062bf82118bae 0x133417cc08d016d 0xfce21884fc87e3)))))) (q (q (q (q (q (w 0x14021fac3970629 0xa2c329444f89c2 0x1456267844a899b 0x156a2c0c6d70629) (w 0xe34180469188ae 0x31d424084148eeb 0x10b464347e58882 0x21b636984ff0a02)) (q (w 0x10ca447c28b0ca1 0x110422584a500a6 0x250601e841491af 0x16dc2dc86d3085d) (w 0x11d42848450930b 0x1d3e36a874e94b7 0x29de1d583af0ef9 0x9b4570c03f03d5))) (q (q (w 0x1c4c352859b0e92 0x2bbe394861d14be 0xc1a580c4bb1789 0x3841e04b8b8d06) (w 0x138454540d381a6 0x130c00b4a8b8a6a 0xcfc12b4bc5896e 0x2fde38b871304e6)) (q (w 0x30e64ef801118b9 0x1c0a424c84905e5 0x93c1c94c5386d2 0x2d0c5ea4c5d848a) (w 0xabc2e48b43956a 0x6ec0dc873511f2 0x233c19288d311ce 0x321e19388c70636)))) (q (q (q (w 0x17a447c82af1685 0x2d0e0dd81b90b82 0x1ae40db81bb02a5 0x325640a85aa82a7) (w 0x18245ea8b1d17e1 0x231c47582af0d6a 0x2c762e085d90b9a 0x2e12659c31b11f9)) (q (w 0x206c2d54b85841e 0x237c2f488f8999f 0x338639588fc99b3 0x1b2437186cf11c5) (w 0x234a670c8fd19c2 0x338447e83251686 0x2d0e46f8cb3119e 0x23f45a18327118d))) (q (q (w 0x33860f28b229687 0x30325a1cb4311cd 0x18dc65f4c0d8afe 0x32fe0de81b913fe) (w 0x23e25e4cbc90b55 0x237a58ec5d3163a 0x1b8c64388eb0502 0x240465988f3163a)) (q (w 0xc9c36786c51686 0x32fa58ec32511a6 0x23e437383a30b8e 0x240465988cf0e6a) (w 0x234c19388c71686 0x6e455b4b43864a 0xabc66c41bb8376 0x17040dd879117aa))))) (q (q (q (q (w 0x2c744778b430dc6 0x1b3c3628cb3119e 0xc944698327118e 0x2b1439041bb91ce) (w 0x104258ec3a3156f 0x15145b54b438902 0x6ee0dd88e2990f 0x23f2437c86f0f25)) (q (w 0x18245f841bb8376 0x12744c24cb391d6 0x1ae46594cbf8b72 0x112a659c1bb1196) (w 0x11ec2cc4cd988f6 0x2a061a78a8099c7 0xffc20b84af0881 0x6ec59488ca99cb))) (q (q (w 0x33ae29f87169653 0x2da2677c7571039 0x127c2bc4b69856e 0x34361d483d29a13) (w 0x237a5c2c6d51709 0x2aac2bc4d158bd2 0x237c2678aab998e 0x1c04291860711ce)) (q (w 0x1d5c3e588510f5a 0xd7c359815314e2 0x1b9c68a81bb1196 0x239a0a9c6c11202) (w 0x54e0a98d178e6a 0x238c3678d150dc5 0x234a0a9cd1702a6 0x34660a98d178652)))) (q (q (q (w 0xffc02f8417088d 0x17142c782290b5a 0x23ac46f821111de 0x203c37186970d86) (w 0x1ea43d78a830f2e 0x6e418f88cf14b2 0x1b3c0de81b711e6 0x54c469873711c6)) (q (w 0x232c35f8d19118e 0x6d20a9cd150376 0x32f45bc84470816 0x237c47784210502) (w 0x23ac2e085c700be 0xabc5738bd5044a 0x6dc47981b9043a 0x23e447181bb1196))) (q (q (w 0x6d63d7879702a6 0x6e41908aeb119d 0x1ea44fc81bb1196 0x345c0dac1b5118e) (w 0x234c39c88e6919f 0x172465941b5836a 0x1b0c36088eb1202 0x1ebc407815311f2)) (q (w 0x1b8a469c8cf118e 0x234c47186cf036a 0x23bc32c85aa836b 0x237c2f185d717e2) (w 0x6f40db81b9044e 0x232c35f815311f2 0x1e5c3d48a830376 0x233c46387af101e))))))) (q (q (q (q (q (q (w 0x54e59481b50b82 0x6d63dd8417172d 0x19d433e84a10ca5 0x6e626a8b98836f) (w 0x6ee31184c90cf9 0x2ed20a9c15311f9 0xd3c17841bd8a76 0x31042d648c78eae)) (q (w 0x6b42688bee9197 0x234e2438d3e919f 0x28fa46fc47f1281 0x1b1c62348e38d9e) (w 0x23ae3668cd091cf 0x296a477c6c914c9 0x3443a248f38bee 0x1d162e38ac881a3))) (q (q (w 0x326a47cc6b5181d 0x4c65a48fd832e 0xe960cc83a49203 0x21024a0c6c315dd) (w 0x1ad460848418d7a 0x1c261558708947f 0x1f252dc72f19d1 0x3b203dc07b0016)) (q (w 0x16f203ec0e9001a 0x2d02074c5b90d3e 0x17744a040ed8b8a 0x111c01e8c6a8b73) (w 0x247c03a887e8b7b 0x247c03689909283 0x2b2605f8b7694cb 0x15f40e786bd0b1d)))) (q (q (q (w 0x2ca600d8c4895df 0xcd405c80471595 0x89c17a82f104f6 0x1e643ab8adf0612) (w 0x54c0fc82d50f7e 0x89c12d82f084f7 0xb543cc875704f6 0x295c113427b83f2)) (q (w 0x7e42e28279050a 0x2e43a5427981da 0x163c184802b008e 0x29c440589f905ea) (w 0xb5435e87930f22 0x73c2be83030006 0xae0a981f90b8a 0xb543ab8a3d04f5))) (q (q (w 0x1faa13dc3030006 0x18643a586e909be 0x24a401284710cb2 0x9ec409858f0b1a) (w 0xac1148227008a 0x1af43d18763103e 0x16b461f83030006 0x9e42be81f90b8a)) (q (w 0x3b42fc81cf05aa 0x26243f5428582a6 0x54c238879b0dd6 0x1bc426e87ea8c33) (w 0x196412e82850c32 0x9ec409858f0b1a 0x30fc18180030d7a 0x11411380ed0bf2))))) (q (q (q (q (w 0x7e42e285ad0452 0x54c65b427b8afa 0x1894163867c8c33 0x1e6e3948a2a8de3) (w 0x1c623f5c5e912b9 0x214c4af49298902 0x1ca43f586c11313 0xbd4676858e8fd7)) (q (w 0xcdc1824a2b8d7a 0x2b742d54a3d866a 0x18941c5871894af 0x80602182008717) (w 0x76a565c60b0b15 0x2b5c47841db84b2 0x2b76684857295af 0x2d06264853d0ae9))) (q (q (w 0x1c0a5bbc80b1081 0x6841544b9786c6 0x16402e84fe8553 0x13c02984fe976b) (w 0x154c07e886c97ab 0x1df25f8c019001a 0x163c2c684710c1a 0x10845ba447182a6)) (q (w 0x1f441e84c0f8da6 0xb5c38e4c1190a2 0x132c25f80108e3b 0x23dc31587129883) (w 0x3126367879a988f 0x2db2049c1530125 0x54c04a4b6d82a6 0x2060a98080812b)))) (q (q (q (w 0x21525c0c1531701 0x54c4c6485582a6 0x1d060a98740931b 0xf02004c1530011) (w 0x54c3a343c182a6 0x1d2e0a9874a8e8f 0x25da3d1c1530f45 0x54c3d2497782a6)) (q (w 0x1e7e0a9879e8f4b 0x1d923b1c1530ec5 0x54c121476582a6 0x1df60a9877c8487) (w 0xad2615c1531855 0x54c1b942b582a6 0x26560a9899486e7 0x29da64dc153193d))) (q (q (w 0x54c4244a7782a6 0x34e0a980d29093 0x238a0a9c3a91a75 0x173c6064c9f820a) (w 0x32ce06e8af6981b 0x32d64d581cf1221 0x2f2261acc3510b9 0x32de2be86370b86)) (q (w 0x1e2e0ec874b0f15 0x6c00880171075 0x1a342d54cbd937e 0x33a6541830919a3) (w 0x2adc56f4d098f7e 0x2ade0fe8643075e 0x138c36b80ff0a01 0x24a623f89289a2b)))))) (q (q (q (q (q (w 0x1df268bc1cf05e9 0x1aa454b4d198c26 0x2c560e08b14952f 0xbc417980290f15) (w 0x1e2e247865c8053 0x3476122824f0721 0x1b4c105842d0b75 0x14bc06f8b3e9a3f)) (q (w 0x15c259fc9fb14e2 0x242690c48508f6 0x294c4f7409184ea 0x348e1d0830713df) (w 0x34b635f835d142d 0x1c84113879510b1 0x1b9c31b85c703f2 0x181436387149a77))) (q (q (w 0x1b544bd4d3f8bfe 0x16dc02e85b492f7 0x1c526a3c6030c02 0x7e456f4d4b8d82) (w 0x2c960fc8b249a9f 0x282c6a8c6e713fd 0x355631b8a8e9aa7 0x352e2ff86051a95)) (q (w 0x1c844f885471701 0x26842f1859a9aaf 0x180c2ff8227038e 0xc945704d598d86) (w 0x1b0c2ee87490b36 0x278c30185ff0496 0x3576308877c9ab7 0xc242d78c230e3d)))) (q (q (q (w 0x1e444fc8a831416 0x24dc0fc82d51ab2 0x171c18f832512a2 0xa6c37389b10c6e) (w 0x356c4ef89e31236 0xf7c69f4c239396 0x272c1f38c2313ce 0x34fe0e782ee9847)) (q (w 0x9e413183590f45 0x2a0c178858d0056 0x1e4c3c88a711016 0x279c35e81cf044e) (w 0x352c49b81f905aa 0xc7c1ef832512a2 0x15f42fa829b07ce 0xae48d8c230b8a))) (q (q (w 0xbc41d582630509 0x27e453882d51a9e 0x202c2c687911506 0x17142be81cf0f26) (w 0xae01589e284f3 0x278a1f3c279044d 0x32f2015c02b0652 0x118c22f84590e72)) (q (w 0xc7c57d445993c6 0x180468585d70b6e 0xac4ea86cd0c06 0xae22c89e31342) (w 0x8aa22cc1b10af1 0x2b842cc445f80d2 0x17fc12584638b36 0x16410a45f58c06))))) (q (q (q (q (w 0x176411885b695c3 0x278c36686030c02 0x1cd426a86728463 0xb3c16885d3137e) (w 0x180412589e30462 0x8c601585ff04a2 0xd1602d80570689 0x28b63e4867f1459)) (q (w 0x25ea611c35f13cd 0xf524bdc6030c02 0x16326acc3a9032e 0x5826adc25f04c6) (w 0xf426afc163006a 0x170c6aa4d61946e 0x190406988f29aab 0xbcc38087ad03fe))) (q (q (w 0x27ec56f8721148a 0x1f2c4fc8a0b14e2 0xe8c16a83d10f92 0x34e1af86e70d7e) (w 0x26fa522c32713c5 0x26c436786e30e56 0x35544f38d638d82 0x278c11889d50536)) (q (w 0x312461182f28463 0xb5418389b10222 0x26fa611c02b12d2 0xc844a84d658e6a) (w 0x27e45388c231acf 0x6841ea87c90f96 0x8c44ef82cb10f6 0xac4f189690536)))) (q (q (q (w 0x8c652289370d7a 0x166a43dc3a31acd 0x272c3618237846e 0x17fc4f1887b0462) (w 0x8c601589690c06 0x7e40e786bd07cd 0xb644c643e78b8a 0x3594168487b85ae)) (q (w 0x2916128802b0496 0x291433984d5137d 0xb4416785ff0c02 0x944015824b0462) (w 0xfce38683f28463 0x1bfa118c23113c5 0x2e4a522c6e90a4a 0x94412582d10caa))) (q (q (w 0x8c411e82310056 0x8cc10b402b93c6 0x174218423180a2 0x8f631d877c8467) (w 0x2cee30185ff1675 0x205657288151775 0x1b8c3608cd713cd 0x1804015867513be)) (q (w 0x24dc18f89690bfe 0x1b44190891b0636 0x308e36185f495cb 0xc6c1908ae51396) (w 0x16dc6a3821495cb 0x214c4d84d478d9a 0x35964f386c11363 0x73c6658a850509)))))))) (q (q (q (q (q (q (q (w 0x9443008d46850b 0xd6414242518c06 0x1ae430488dd06d2 0x275461189cb050b) (w 0xca449b891b04a2 0x2aba542c951064a 0x18244fb875710a2 0x1b0c49b89cb06be)) (q (w 0x25a44d886b30d8a 0x2b944a88d65150a 0x1804015867513be 0xc7c542402b8bfe) (w 0x1cb44f3873713be 0x2e401446758056 0xb546a782f3060e 0x2bac04c88f103fe))) (q (q (w 0x1efc37386b906be 0x215c4fd885d0eae 0x2baa014c3a31aa2 0x25ec2db895103e2) (w 0x355205cc6030c02 0x246c1d189d5055e 0xc6c193895104a2 0x358c4f3867512d2)) (q (w 0xac4df873513be 0x26c601489d492f7 0xc843df89510172 0x2374478891b10a2) (w 0x261c4bd893706be 0x1b9c36c867512d2 0x1cd44ef8d6313ce 0x34ea05cc02b137e)))) (q (q (q (w 0x246c1d189d5055e 0xc6c193895104a2 0x358c4f3867512d2 0xac4df873513be) (w 0x2e44e58b3b038e 0x25442db89b084a3 0x24dc2fa8321045e 0x2e44e58b3b04a2)) (q (w 0x1b744df873513be 0x25a46b189e70db2 0x180c300802b0cea 0x71c177402b930e) (w 0x2a0c4068c828173 0x15f4422884b109a 0x197c1e489fe845f 0x27ec413885b11e2))) (q (q (w 0x182440b8a831036 0x1df2128c6e70c6e 0x1c4a1e4c60d0c16 0x17d62ff86050a7e) (w 0x27542ffc5d71341 0x180e2f189a08c03 0xbc2302c31b12a1 0x31ea305c1cf0d7a)) (q (w 0x2e4c01546758746 0x20744638d4a92f7 0x1b84142874513ce 0xc7c4a882d50056) (w 0x1af4194891b039e 0xac3008325126e 0x2b146a8460192f6 0x180e30189ca918f))))) (q (q (q (q (w 0x26fa300c02b0c02 0x92c19383910bea 0x352c36f860104aa 0x27524d8c02b0dc2) (w 0x1f242eb8a830e8a 0xc6c1eb89511342 0x17d444f8391033a 0x1b7c12a824b137e)) (q (w 0xac3708d4b069e 0x25a44d8891b055e 0xac301897b0c02 0x254401489368497) (w 0x1764190832713aa 0x25a44bd802b130e 0x95612589e70c02 0xaa2facc1111e1))) (q (q (w 0x181449b45ff8bfe 0x17041288cd70e8a 0x18044b4897b0056 0x95448d824b13ce) (w 0xf42125c5ff13aa 0x10c212acd511492 0x92c301405780ae 0x26543cf402b8056)) (q (w 0x163c0eb858a8497 0x162e16d830483af 0x16b22ffc763103d 0x100c2c74601931a) (w 0xac4f1458f83a2 0x180e1ce8c248057 0x1816247863d0cc5 0x1d1a36fc4d10ae1)))) (q (q (q (w 0xf4240fc79f03ee 0x142437f489f855e 0xd64380491b8dd2 0x18fc3cf49378dd6) (w 0x1b9c5b54951932a 0x25ee15583d092d3 0x11ac332498786c6 0xe9c1ce87a29343)) (q (w 0x26fe5c789fe9363 0x16ba4e5c6990a01 0x7c418549d583e2 0x278e26a867893bf) (w 0x2dac4f3c6850b55 0x1b1c2cd4a858c6e 0x1e743ff8532955f 0x1ffe29e81668f3b))) (q (q (w 0x8b2572c6150e01 0x1bac3804b3b80d2 0x2e4e157822a8dd7 0x8aa611c3a30e41) (w 0xbba0edc22903b6 0x1f1263dc1cf06ba 0xbba121c3710486 0x2b921b8c35b03a6)) (q (w 0x87c5dd47c586c6 0x1754267844095cb 0x34ee2618c389907 0x351e30e85df0cf9) (w 0x16ea6a5c3550dd5 0x8460a4d638426 0x123424a865c982b 0x7241ad82ee892b)))))) (q (q (q (q (q (w 0xeb637783ac9acb 0x73c16a81c90b45 0x14ac29287e88b47 0x26e429f88989acf) (w 0x266429f88929ad3 0x18742ef859c9ad7 0xd3c05c8bd29adb 0x268205cc61d14be)) (q (w 0x1814284879d08ea 0x35be4c685aa9343 0x35c634682d905ae 0xbba6b9c05f0455) (w 0x16ba1b3c1c906ce 0x1a942cc4d7583f2 0x15fc2e585989aef 0x95e01582569af3))) (q (q (w 0xe3a54ac02b1529 0xac58c438f8056 0x2b360158acc9633 0x281a1bac02b06e9) (w 0xac57c4a078056 0xdde015837695f3 0x42567c02b159d 0xac16140118056)) (q (w 0x5e01580168587 0xb1200dc02b0035 0xac61442c58056 0x2fde0158bf69853) (w 0xa02108c02b0421 0xac5e242818056 0x31060158c40978b 0x2c52594c02b1651)))) (q (q (q (w 0x4441e402b8056 0xe7e1cf87a2962b 0x20da1b7c76306dd 0x20926bdc0110036) (w 0x2f140088d7d8036 0x20e26bfc4c3096e 0x3606008801b002e 0x2c526c1c5db0881)) (q (w 0x361600d8b15802e 0x17840ee86210b35 0x4400d87fc9b0f 0x362e2be858c9b13) (w 0x248a6c6c47b0e25 0x17446a14d8f81ba 0x4400b8d7c9a87 0xd441ad87a29afb))) (q (q (w 0x364e1b288869b23 0x24e242fc1a110bd 0x17b46634d9581ba 0xe3c15b80ac9b2f) (w 0x21c0af816702f6 0xae41608256815b 0x36662f6824102f7 0x366e0d381af115d)) (q (w 0xef61df83bd04ad 0x1432222c47b0889 0x17b433d4d9d8dd2 0x5c6c44d9f899e) (w 0x35ee00b8d7a9b13 0xee61dc83b704ad 0x36126d0c63f0e41 0x95a6d1c54f0aaa))))) (q (q (q (q (w 0xf42584c3bd1612 0x18fc32f4c039806 0x369e12f81d89b4b 0x36a608080fb1321) (w 0x228a6d5cb7f0b6d 0x234c0204dad81ae 0x33ae3958cea9b5f 0x23c2591c1dd1645)) (q (w 0x191c2db4a139426 0x36ce29b88629b63 0x36d625f84cb10c5 0x218a6dbc4d50af1) (w 0x192433c4db98aaa 0x2e3e31b8b8e9b77 0x36f630e85e10b35 0x10426dfc62b04ad))) (q (q (w 0x10942de4dc188fe 0x2c5c5a345bd8bb6 0x370e2bd85ac962f 0x114c24e84150895) (w 0x1f444184dc598d6 0x166c01e8b429b8f 0xa4c6124b438b3e 0x16aa149c6ef05b6)) (q (w 0x35726e4c63b03fa 0x14f400d4d5d8c1e 0xa0c3904dcb8a6e 0x1994248865e9b9b) (w 0x373e2088acc8923 0x331a689c53f1a25 0x14f46d9417b82f6 0x187c203859c9b67)))) (q (q (q (w 0x14dc6e58b149ba3 0x95c0158db0962b 0x14d429d8d848057 0x300e1d38c029ba7) (w 0x16726d2c2a31b49 0x37562f381e30816 0x218a6ebc12b1321 0x28c44154dd98986)) (q (w 0x102c6d78dd49057 0x1a7c2cf4a3183c6 0x33245dd4daf8d26 0x12bc14d86629bab) (w 0x14ac292877c9bb7 0x17fe2ff86169bbb 0x331a30bc4c50cf9 0x27c05a4ddf8fca))) (q (q (w 0x37862c4865e816b 0x218a6f1c2a114f5 0xe7a6f2c5350a76 0xea4536439f8732) (w 0x5160a381449bcf 0x18a42038d770e25 0x97c12141478d8e 0x35de34489fe8487)) (q (w 0x8ec6de81bb0829 0x243463a84410472 0x2a0c13d4dbd899e 0x28ac3d484031bd3) (w 0x73c2be827905ea 0x168a6f5c2d50d7e 0x178c4a545a3839a 0x1e646f44ded928a))))))) (q (q (q (q (q (q (w 0x73c2c688131012 0x36226f4c2d50afa 0x374c66d4def8a6a 0x1cb45c88da31952) (w 0x248a6d1c8ab0356 0x37ce1928df1863e 0x21061778a811081 0x1f02540c5e30dc5)) (q (w 0x191407447c18d7e 0x37de13681ea9beb 0x37e620581e90b3d 0x19f26fdc0590b75) (w 0xb142038b290972 0x2ca62cd85990de6 0x2ca2692c6c71a49 0x1b1c5d688e70d4a))) (q (q (w 0x78c6a14b298c3a 0x163c13d4d438816 0x1eec40587971036 0x73c2be86bb0f6e) (w 0x21745424dfd85aa 0x2a0c5058a849bff 0x52c0418080950b 0x38061458b848103)) (q (w 0x2ca2701cdab0b75 0x133c6a34b298bbe 0x4400b88049a8f 0x369c4fb4e058036) (w 0x10746fa4da794b2 0x2b6e2038ada9beb 0x26922dec06d0b79 0x2ae2703c5d30baa)))) (q (q (q (w 0x37f46a74ab98c8a 0x362a6fec3a30b8a 0x38264078d8b8b8a 0x2a22705c6490ce5) (w 0x2a741e98a499492 0x67444b4a9d8746 0x118c133859a9c1b 0x37be5c88dee9c1f)) (q (w 0x180616c82d70c01 0x1a9437a8c2d04ad 0x37ae2e28dea9c23 0x2152709c8290cbd) (w 0x27d466548558eae 0x36fe37a8dbe93eb 0x22b270ac6070cc1 0x11ec47b4e178752))) (q (q (w 0x1c5c6df87189c33 0x1e646b94dbf871e 0x386670c87129ae7 0x36fa70dc2d51a59) (w 0x18e411e4e1d8a7e 0x18e60468488847b 0x18a42038541098e 0x38860e482f09c3f)) (q (w 0xbba711c19d14f9 0x292457b4e259ac2 0x31c28e84e69493 0x29c454482f2818f) (w 0xf443e487cb1416 0x1d3c063834c8a3b 0x358417940c785ca 0x8c23a7c2d50746))))) (q (q (q (q (w 0x121c0484231850e 0xa1e3698c0c8123 0x37d2606c5df1ba1 0x1b0c6884dd18baa) (w 0x2bbe2e28aee9a23 0x33aa0ddc72f0375 0x1b0c5404ceb8d82 0x37d639a8ccc9503)) (q (w 0x351a6fcc6cb1bf1 0x1b546164d478e5e 0x2ae62ea8ab8985b 0x1862629c6b918a5) (w 0x1afc38e43ef87de 0x9462e182508c33 0x2d222c7c6bb0b1d 0x1ae4651471d8d72))) (q (q (w 0x2d1e35a8b469693 0x36fa518c0731461 0x1b1c70e4ca38d8e 0x2cfe35c8b3e9b7f) (w 0xf226aec5f71ab9 0x17e411e43c98bee 0x296e6a38a5a847b 0x32ca40ac5c51029)) (q (w 0x17146f44cb38d7e 0xa4e1d582929bd3 0x9ea4fac5c313e9 0x171c117427b839e) (w 0x6460c88976845f 0x2b24bbcba11341 0x301c23840ad801e 0x26863978dbc88e3)))) (q (q (q (w 0x9e259fc36b167d 0x1af46f442798d7a 0x2b60d180ac9743 0x33f24d0c5ed1341) (w 0x2c4a6dec6c10e56 0x29b45e4885d0d1a 0x38243d74b138c6e 0x34061ff8d009793)) (q (w 0x37a6541879704f5 0x36e2704c47f0e25 0x17c6474db98a9e 0x98e131865e9c3b) (w 0x1e061de87811611 0x2c2626184b70021 0x95a524ca4907a5 0x32043a246498c92))) (q (q (w 0x178c2234c8183f2 0x35c4424e278816 0x38ae06b88869c53 0x15d2716c1a70ae9) (w 0x279c4ff4e2f897e 0x190c1018c9c9c63 0x1ca468742038746 0xaac15187a4993b)) (q (w 0x10d423b84109c67 0x38de2a785729c6b 0x12dc6a24e398a6a 0x2b3c5ef82569a8b) (w 0x1a5c38b4bdf8d92 0x3bc1cd4e3b8d4a 0x29c440588409c7b 0x7544244841839e)))))) (q (q (q (q (q (w 0x212635e837105de 0x384c5bbca7116ed 0x10c1024e138b92 0xd6c13f87650f1a) (w 0x1bcc47b404386a2 0x9fe3ad87a2840b 0x1d6e2aa809f0311 0x2122037c06f0159)) (q (w 0xf2c42440ad9b22 0xd843d143cb874e 0xea4524436186a6 0x23de16b82f28f1b) (w 0x2dc271fc4d10895 0x1af468b4dab9b56 0x173c5bb89ce9a2f 0x192c2df4e418b82))) (q (q (w 0x39166cd888c9c87 0x119400b801b07ed 0x268c2e4899a9c8f 0x392e16a8c969c93) (w 0x393601c8033015d 0x393e1d781f315bd 0x394615782b310c9 0xbba729c09b015d)) (q (w 0x182a72ac22d157a 0x9a433c460b9ac2 0xd744454d618c4a 0x305468b4e57927e) (w 0x362c40987990eae 0x1af42e281cf1742 0x2eb25d0c1f905aa 0x33b41774c158d4a)))) (q (q (q (w 0x396625c844899db 0x34a272dc4b70add 0x32bc52f85b90d4a 0x15e252fc5dd0c3a) (w 0x34a638b8e1907c2 0x39765df8b7d0459 0x397e4d185c71339 0x1a460c4e61921e)) (q (w 0xec46404c198f76 0xac40348d029cc7 0x21a4732c841039e 0xe2e1c58bde9ccf) (w 0xf0214ec29d07a9 0xe9c14e4e6980ca 0x39ae15f8256853b 0x2a12134c26905a1))) (q (q (w 0xaac1cf42d183f2 0x1e846c883d707a6 0x2d625d80b49cdb 0x12ee23d84770b31) (w 0x7aa737c01107f5 0x14c2204e71806e 0x13140084e738896 0x6b436f44b98972)) (q (w 0x2cee1588b3a8dbf 0xdca1dbc3b71661 0x120438d4b319ab6 0x94c127838a9ceb) (w 0x39e61d189069cef 0x39ee21085db0b75 0x2d2273ec35f15f9 0x73c603880f109a))))) (q (q (q (q (w 0x301e35a85fd0bee 0x5c008801b0fdd 0x31d42f489e09cff 0x321420d8d150fde) (w 0x253c4d7899f097a 0xabc06e8e129d03 0x24644e48967126a 0xc84540831f0636)) (q (w 0x17e42fb89e10e56 0x3a044ee899f0dae 0x1fba740c94f135e 0x321420d8d1518ea) (w 0x2f363228bcc9d07 0x24d439c8c0712cd 0x1bfc291831b0ade 0x277448c86b5045e))) (q (q (w 0x17a42f789d31392 0x3a0c2eb85e30b82 0x17e42fe85f7096e 0x301e4f289e1133e) (w 0x301a741c69909f9 0x301e4a789af1d02 0x24644e985c50b51 0x17e44cf83210842)) (q (w 0x211454184170bf6 0x17f42fb86ff0bf7 0x6bc66d4e818d6e 0xc6c1af893499b7) (w 0x3a142fd8bf89d0b 0x14bc44e8cdb12ce 0x279435b8e810a46 0xea40cb8afc8bf7)))) (q (q (q (w 0x27942fe85f71d0a 0x3a0618f896697f3 0x41445f8bf997f2 0x279435b85fb09fe) (w 0x3a165068b488bf7 0x24d44b383970e42 0x1abc18d831f0b02 0x1fbc0838bb50e1a)) (q (w 0x1b5c2fc85fd0bee 0x1b842b74bb59a2a 0x16842cf848508f6 0x24d406e82ef038e) (w 0x21443ab86c30636 0x24d44b38b4906be 0x39fc206831b063e 0x414471844f0d56))) (q (q (w 0x27245da8bf9117e 0x17f42fb86b70bf6 0x26bc4f089e50dae 0x39fa2fdcc07129e) (w 0x39fa5dac5350a76 0x2fe635384e11b1a 0x2fe427e843b133d 0x1cac360856f0dc6)) (q (w 0x301c2fd8bb513c2 0x17ee4d7894f0dae 0x277442085b91391 0x37439282af10ae) (w 0x24d40cb83a914f6 0xc6c4b385c11232 0x1b0418f86e30642 0x278439586d70bf2)))))))))) (q (q (q (q (q (w 0xea473e45f9976a 0x24d47408bb5832e 0x17f42fb86b70636 0x22fc4f085f913ca) (w 0x17ec2a285530aa2 0x2e0a2fcc94f135e 0x26f22fdc2af0b8e 0x175c2da45fd8bf2)) (q (w 0x207e0f9881e97f3 0x27aa603c6071691 0x2d226c6c9c50e6a 0x282c42887210cb2) (w 0xbcc3a787a90eae 0x1d3e37386b905aa 0x16ac0e3857b0b35 0x39f63cb881b044e))) (q (q (w 0x39fe30485c90cbd 0x37561d781fd1ba9 0x16dc2da805d0429 0x1a743518ba49d03) (w 0xbcc54f8706974b 0xdac35c80df0a5e 0xd040a881389d0f 0x102744c1770186)) (q (w 0x92413a82710182 0x18bc21a843d07f2 0x1a4c36384fd0e1a 0x5dc74487170e32) (w 0x37e44c840c18186 0x133c69b843b1c32 0x1a7c38b8c470722 0x4dc22784ff0d26)))) (q (q (q (w 0x138454580c1026a 0x6ac0d386f308ae 0x15bc26788ff0ae6 0x4d64da89a50a6a) (w 0x135c3368c49132d 0x1b04389845708ba 0x198209bc6f30a6a 0xacc1d183d51b8e)) (q (w 0x21cc4d689470c6e 0x1b3c368895f1366 0x33f42678e191502 0x1b043898607095e) (w 0x1bcc29a813702ef 0x6ac2b7818d026a 0x4d629a85730352 0x10c209bc6930a01))) (q (q (w 0x3a2409c84ff0026 0x1c3421843918682 0x1c5c34983f2988f 0x70412b43918722) (w 0x4242188cbf185a 0x19a422784fd0e1a 0x1c6434986250cda 0x4cc0a88e3b0e2e)) (q (w 0x15cc22e84e11516 0x1bcc09881350ade 0xc4c2db41318a6a 0x1c64336866907e7) (w 0x30c74481091c76 0xe44369844f0e1a 0x1bcc22e84e11516 0x15cc0d781350ade))))) (q (q (q (w 0x18bc26a81b30a6a 0x1c5c38c82490d8e 0x113c0618e890272 0x115c22e83910da6) (w 0x14d42b785730de6 0x4e654584e1026a 0x4e40d6813109ad 0x15bc2b9845708ba)) (q (w 0x1f440a941318a6a 0x4c609889968273 0x5dc1c8c3e10e2d 0x5de268818d0d82) (w 0x24ec5788a3313ed 0xd3c0a881b314ce 0x1a4c36b871712aa 0x138454580c10a02))) (w 0x5dc47f88c3136a 0x115c09884cf09a2 0x14d42b785730de6 0xc1826a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,8302034746649542385821),(3,13134550210372281212969),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,37783101291024869933637685),(21,4990069519723467428909853051265186),(22,7674638256168252850309),(33,2150187977402460415754767190777865),(35,13208337187768711176199),(36,107598678076773038438522948),(42,113260906021007),(43,1035941177416278159),(55,5131994374424140835061297017135237),(61,109962438246537),(62,12080873621),(64,3166850113202627106908418604445470220431294481),(72,130302598054029),(73,389300641935207681905832873525591345864708),(74,38365811920806453636391324482660539411576364630033),(76,114852565098911132782436397),(80,68009715161149554038136982),(86,67132261031769992436841700808414363654),(88,62870636590030026458628232),(90,62569327548896197049720968),(92,6247616059698279057990599152410644),(94,129660319644891343849947155),(96,1153060607929073883),(99,5071206585475893846501901630660791),(104,124824616379946375282081811),(105,37782732189509659102978096),(116,1071984270166769830),(118,13208364209366676987945),(148,1270082716897075218),(155,1103503968926580886),(156,238048629981215),(159,111225344864159681416273961),(160,4612194962023282827317),(162,708130115659372115451963482134),(163,77380587552798586611278025),(169,175926223011871),(170,999917328669073543),(183,1135039063399170237),(188,8560329699926614810760),(189,5192893616968946841756749807296674),(193,549707643026093256057979797638),(200,389300641935232441916208542080267184160785),(218,11474771087354705494054),(219,77380144848956866029813934),(220,77380144799407919582142609),(221,9335137996365679403184),(222,9445872500153832145056),(235,59156568563266547544185103954687098884),(236,10773348923201055662084),(237,6004316231099598000573751083728900),(245,810742502202318980),(246,1026929028479910053),(247,1026919682631049348),(256,10846928735012546469897),(257,3800452653286959759407),(258,633901773675297423283573186764),(264,75264155684704446714396840),(266,819750800968704134),(267,1035923583082487942),(268,1035927981128999046),(269,1035927981531652230),(279,943345372953688209717109497897),(280,126455716831369),(281,1035941177416278183),(283,73753182904656193364828329),(286,279808000370424893023302664236),(289,307041168638452088749129244700),(293,262463237744594295481530769412),(296,13245325257006199382081),(298,37783101291024319976538160),(299,102266259734690),(305,111225344864159680141066285),(308,8855301950424768430248),(316,10957829906074121445417),(317,7261835529744121302002566739337220),(318,77380587498735597255950484),(319,1211526577771626540),(320,75264155698215245596508328),(322,37783101291044110716018729),(323,1071983720276877513),(329,4280140074941199900727),(334,1441187618040913952),(340,1441187618913361937),(346,277330607695589446404865884176),(353,869296994543485073),(354,1085473625552068770),(360,124825760307802113051123753),(375,1387141674136010772),(379,14130714927699797540944),(380,62871706577752443885592712),(413,1040449725517078678),(414,126035017979635242799349786),(418,549705528586604144961552375943),(420,9076897086833086128283),(421,9335178538108174377117),(432,14905446628856040898589),(435,11363433064927097757716),(439,262462633392378466706752110620),(440,11363649248705133256724),(441,307041168527758110209454997532),(442,869298643609600157),(443,1139516821281816738),(449,9187528013326695923764),(453,77380587593326032837787810),(455,1139514621251829917),(456,77380587633871626241056929),(458,11806208971389683367967),(461,1396151622304178198),(463,14905446628856175190060),(466,1441187618040832017),(470,210013029621791),(475,9224241334949502181530),(476,869299743725289634),(478,860288145685758111),(480,1842008532686258180),(481,105565935550622),(482,1035950524204638342),(484,279807395833728110513388732462),(485,51177428023221085793892452638474272774),(499,3800484172986658979881),(502,75264192600716641195188359),(503,3689691126247949647876),(504,72845344589573134576918664),(505,74357719601440902302064791),(506,9076622340864584368191),(507,887298196832829572),(508,896305396087570564),(509,950348591616016516),(510,124804368744580),(514,1459221259950268420),(519,125358017413317),(520,112163609419908),(521,125357748953220),(522,125358017388676),(524,179225630400518),(535,963883583378350214),(536,1035941177416278150),(537,1035945575865442438),(546,71637415024765417651994760),(550,1612350795918647366),(551,1108007568822427798),(552,15053020595190753755202),(554,923326993851793540),(556,9445746396615688069265),(557,932334193106534532),(559,10920940892388331929617),(560,986377388634980484),(561,604186074354943536044875022504),(562,119860593524899),(568,3969690555134157295794631275832246199942234148),(584,13577312604388730724400),(586,13577312604388730724423),(604,1085487370991116421),(605,9003056068993060839629),(608,72845418376549429549342860),(614,131407076245681),(627,119861130453138),(629,126035018222850515680141362),(639,122060220711062),(642,1013428127551529110),(645,210015110414430),(646,126035018123768025208995866),(649,138555311235258),(650,8892375602350102446216),(654,287230501269325153310247092244),(704,7932955736241568268438),(709,1396149973305188390),(711,13134550210374361489413),(712,124523971655826516107239465),(718,1062977070777794724),(721,51509734935509093791522631834990166022),(729,131404995559591),(732,76473745654667421699965096),(734,8523422693281114529927),(762,309521886228262374873621823536),(764,15100370998),(765,279807698323495988993156718633),(766,876598),(767,277331515939669825596911108140),(768,3991977687542609296293890848427492571015880708),(769,210014103412795),(770,13577312602189103489072),(773,250083535267882063511752671273),(779,77380144848956864352297136),(780,169328817692725),(781,13429788191944442740780),(792,1135039063399170220),(793,1135037413527748780),(796,71334740861516989099909265),(804,8892407117650882560162),(806,131957436235982),(807,131957436235950),(808,131957436039342),(809,131407076245678),(826,257522660409538627833044402184),(840,1008928925903593630),(879,8302034753246343700625),(885,14020088509751603200059),(888,77380587593332631719485585),(892,138555311210682),(898,1711436585126035516),(900,37783212016539602115731488),(902,1108007568553951367),(908,1153060608667254972),(910,14020088513050473570349),(928,1751936540138848260),(929,170427993604127),(930,13208377720165559099433),(931,1787965337157812228),(932,9187541525778134745284),(933,1823994134176776196),(934,7748447747163028619411),(935,309519164374105167747145441300),(936,126035128903311657187844116),(937,1391681012119601212),(938,3514653),(939,3547445),(940,1860038327513047078),(941,68009715161141307633746065),(942,11474122529421113065480),(943,3481873),(944,126033542186047456325828627),(945,1751958533056086060),(946,1769972931565568044),(949,3449113),(951,3514649),(952,3547417),(954,76473560916982665657426068),(955,3318043),(956,3416349),(958,262470492037476332793191841836),(959,3383583),(960,4503148070054836992469201363058833),(961,3514655),(962,3547423),(964,3252517),(965,111225344864161882050388047),(966,287230501269316142261292228628),(967,3252519),(970,3449129),(971,3481897),(972,3547433),(973,1139547611433148648),(974,307041169708493860410606764060),(975,1783483730447679532),(976,14942340130748496445506),(977,1819512527466643500),(978,1842030525603495980),(979,1040453574143393993),(981,72845455256526777146785932),(982,1711436585662906428),(985,115154169283443240294711316),(986,2924855),(988,3449143),(991,3547447),(992,15385134050509878386741),(993,11437260579115939143689),(994,114852565098911131977130029),(1000,3547457),(1001,9297978754048064987190),(1003,37783101318059662709923844),(1005,3187015),(1007,3252551),(1008,3318087),(1010,8744801651410163278022),(1011,12950091770787864870978),(1012,14610298737421724516418),(1013,1139547611097202752),(1014,3318109),(1015,80273342496875),(1018,3416405),(1019,3449173),(1020,3514709),(1022,756685010740740136),(1023,68009641365157813406564492),(1024,1026900988382969956),(1025,40546078726349731936860903593536077972),(1026,109960961769604),(1027,864771401797632064),(1029,3416421),(1030,3449189),(1031,3481957),(1032,13171497736768433192980),(1034,33249260523574189116170278),(1036,3449191),(1037,3481959),(1039,2150098843603716459575852614696964),(1040,2271899778577775274351287710793772),(1042,1134987379439861884),(1045,3023157),(1046,3481969),(1047,1080944183911415920),(1049,15237560107816880586802),(1050,117657543164036),(1051,819735405523927094),(1052,1035908187637710950),(1053,123155101302916),(1054,810728206269186100),(1055,657604719426961424),(1056,8458398706495535807934369781587988),(1057,1134992872366907445),(1059,15790975927630359339028),(1060,51177428023221085793878941840464576518),(1065,1153058410180968663),(1066,589388335463103144206827516689917627498502),(1071,702640711069343772),(1073,136354073264332),(1078,8523395679379461947524),(1079,89767022237457257977364516),(1085,2150190453584401461496005454520324),(1095,131957436039345),(1096,8560320688878599078021),(1103,11806425149670295044137),(1113,711649014467035166),(1123,1400688211173105726),(1125,886432171444096437567699566630),(1127,8301940153461960220805),(1129,138554573168781),(1130,8892362091551219843205),(1131,72241878047169870420320452),(1132,4611978781543446609949),(1134,4612194980714644938793),(1135,125359158239381),(1137,9187491976835109216406),(1139,9445872508951535780027),(1141,9224493560170953719986),(1143,9335178524913699397813),(1144,14020088513050473963580),(1145,15053034108739421585474),(1146,8560329705973257527462),(1147,11363716799951167463444),(1148,14020088513049668231213),(1150,10551960984264655495182),(1152,9187514494832574906515),(1158,8892344063958369771656),(1165,14020088509751603486811),(1172,1153060606586691772),(1179,14020088509751603191861),(1184,1117003217700716560),(1185,1080990366486618164),(1192,2292187139940329563571487701655556),(1197,810733703222796349),(1204,1720443784716410974),(1209,9445818456959444811983),(1211,7464233777429549245094465548714012),(1213,11806425149670295044141),(1215,10957874945921974403120),(1217,93394057986749173678776356),(1218,589329584920792348176835461254),(1219,11806479219254303899693),(1220,9445854496202495098944),(1222,2150190453584585897409895756611588),(1224,136349240836228),(1226,1787965339640979460),(1232,626471413245747492230952173737),(1240,1819512527936544812),(1247,945894393044345653132953960510),(1253,1108020213407473814),(1258,13208620918393929523270),(1263,1396207697866973206),(1265,77380144857966263972266129),(1267,13208422760010325221414),(1271,11474167580812160262173),(1272,210015110283326),(1273,1720443783440949279),(1274,287236245327382478658266857508),(1275,169328817659957),(1276,3383607),(1277,3416445),(1278,7564052382712138514580),(1279,1720442135448969278),(1280,544759509646406076895413289100),(1281,1396183508611162134),(1282,1720545488266518559),(1283,68009604521225754697244822),(1284,1396149973036736534),(1285,3383679),(1286,3137917),(1287,563001634629001245),(1288,1261043631737978888),(1289,13614260143428863828028),(1290,2535603292889062664220725840937040),(1291,11363716799950764785693),(1292,16443154556),(1293,141304224751680),(1294,141303955292224),(1295,9445872512251077689564),(1296,13208364209916567396422),(1297,136350246895646),(1298,72544367765490611405570184),(1299,3121473),(1300,9445818456959444811977),(1301,257522057164172478927826354196),(1302,176479468765246),(1303,176479804309566),(1304,76171182104311845520310405),(1305,2548021),(1306,74357498236005668642955430),(1307,2629941),(1308,11400380605617169367072),(1309,160950945671151468505186172948),(1310,1396149423549374502),(1311,940942028867007175288410374204),(1312,210015110414398),(1313,999917328266420359),(1314,1711436585663037531),(1315,1720443783441031223),(1316,287230501269325153310246961172),(1317,1855518784765689888),(1318,37783101291024319976439840),(1319,4501500985682430394400),(1320,309521886228302928163606331430),(1321,2629943),(1322,1441187618577842208),(1323,886458763938104537795170590758),(1324,169328482099236),(1325,76473450466227645402628272),(1326,136905640345652),(1327,633901773859782885566607753384),(1328,16980549684),(1329,7933005284632488460420),(1330,9150490364358582894632),(1332,1108020212937572502),(1333,9445872513899069612189),(1334,1720437186975481918),(1335,1044947826982305928),(1336,3416373),(1337,9445872508950931939516),(1338,9445872508949925167261),(1339,262470492037476332793527459884),(1340,9076766473647195152519),(1341,4058707070319363227680),(1342,279804976653788186213557207060),(1343,1108003719122149526),(1344,1153058410315161801),(1345,3383655),(1346,15237519568823500128294),(1347,77380587593335931865440464),(1348,210013029646387),(1350,9445872500154973159629),(1351,37783101322570960462135344),(1352,131407076188334),(1353,77380144857964063808397509),(1354,9445746390018014355616),(1355,1153060608667254963),(1356,15237506058024618049606),(1357,15503843527),(1358,3468280652822214918176),(1359,3121461),(1360,11400650854583918886972),(1361,309521886338902304169849552916),(1362,37783211921949166198513696),(1363,35061247115800046077214740),(1364,74357940935342691024781490),(1365,435603969843311442845647254387574379651132),(1366,1044949476249731081),(1367,9335115478367811158180),(1368,138555311251631),(1369,309520072064607569498224345126),(1370,1396151622304153638),(1371,549495783079452719),(1372,9076883578784056991945),(1373,37783211921949166332772384),(1374,2531625),(1375,257511175503540295367743766536),(1376,2398324455052759318560),(1377,74357940935341590908985522),(1378,3137847),(1379,4501428926438655279142),(1380,1108003719121903763),(1381,881448370989392170525762625604),(1382,623995533130310267332200071364),(1383,1139514621721690274),(1384,1130538760830238870),(1385,11363716799950899028004),(1386,1950094376940470304),(1387,63145550647122476797166260155119534116),(1388,1139531116677685405),(1389,76473561146694288360972489),(1390,1153045214430617760),(1391,1396149973036736550),(1392,819750800968704151),(1393,8560226109437798129797),(1394,886398317425758372751909134373),(1395,89464680070542517336350758),(1396,1711436585461653596),(1397,1396151622304178214),(1398,76473634987712128990462130),(1399,13134545706772720951337),(1400,170427993727007),(1401,8855464076159572877366),(1402,37782326356633689086279712),(1403,287221736446443471758726266900),(1404,633901471333153050184327495884),(1405,100067437764742),(1406,309521886338974364513270726688),(1407,37783433354935644281241632),(1408,71939277553794800009076881),(1409,8302025743298712903840),(1410,8117414155484147056661),(1411,12080873493),(1412,1013429776953188485),(1413,1080989268317282413),(1414,1396198901773951014),(1415,74357940935341591244529842),(1416,8892402627796626964589),(1417,34155991790803048599052326),(1418,68010231742057156204273716),(1419,63145550647122476797166260155119796292),(1420,851279847053607069),(1421,13423050773),(1422,1400686561704026167),(1423,169328347856932),(1424,1860038327513047062),(1425,9335097462319832473769),(1426,11437445230550092947487),(1427,1121531005711491109),(1428,633901773564567404400195633314),(1429,1445724207648047164),(1430,4949482415780776796520441406890021),(1431,8302025743298779676831),(1432,3969701444668399836492560084647791767146840092),(1433,1396151622304055327),(1434,136903559479350),(1435,1396146124611698710),(1436,15385147574505182167132),(1437,10920981455571303825425),(1438,66497856775239681491239059),(1439,229256563433501),(1440,77380144799411770892746909),(1441,73753035317191153793925269),(1442,76473745654672370307825840),(1443,14020088513050473963612),(1444,14020088513050138124341),(1445,11806208974137992675345),(1446,7084252354570109820981),(1447,14130714927699797540912),(1448,37783101313563761341874224),(1449,19647332212727234408218646),(1450,73753035317191154129739940),(1451,9003056068993060806820),(1452,8560226109437798293637),(1453,1441220604597764125),(1454,37783101322570959992520752),(1455,1441240395807178812),(1456,107598678076773038303895588),(1457,11806425149670160670752),(1458,9445818464106941358256),(1459,100066027552789),(1460,62870599741582824055120008),(1461,1720442135448969310),(1462,2150128559605231334346751075393563),(1463,3137895),(1464,1121523316177813670),(1465,9076811512392852299974),(1466,1108009218089869510),(1467,126034501659974902867107860),(1468,118210789040275),(1469,1117010917370028164),(1470,109960826789897),(1471,131957435981998),(1472,33551491928950896100589612),(1473,279807698323500495343442247728),(1474,8781695141208258961583),(1475,279807698323500495343442067494),(1476,4612194981816907989030),(1477,1396180210076278806),(1478,13577312604388730921008),(1479,13208422761659592663110),(1480,9445872500153832251552),(1481,89464680084053315413131272),(1482,703177750965524787600768081940),(1483,114852565098911131373150253),(1484,9445746393866908729503),(1485,9445818456958974943392),(1486,9445746390018416705693),(1487,9445746396066401747101),(1488,3984960646211910934569),(1489,15237906878391454023718),(1490,9113547359708362563741),(1491,107601666485341776270606372),(1492,107601666485341776404848676),(1493,574467049787519330996378976388),(1494,9445872513900143747260),(1495,13208377720715449483302),(1496,9076843046387410083975),(1497,73753035317191151377784965),(1498,37783433390988081605550111),(1499,77380144857962415681773744),(1500,14020088513050674954269),(1501,13208364209916567396390),(1502,8560329696077853819015),(1503,1080943079768596521),(1504,74357940935336641697374386),(1505,66497856797758229383905413),(1506,1013429776953188487),(1507,1080973871395774505),(1508,93393799696300595745202212),(1509,73753367372096930460573897),(1510,74357830281905344760897734),(1511,8855301925678172479529),(1512,9261364533069014925476),(1513,77380587570812985120686244),(1514,122060220211335),(1515,968373436358566035),(1516,170428463505427),(1517,136352395337782),(1518,1117018059497611305),(1519,77380587498728999716487330),(1520,108202698242201285109932073),(1521,108202698242202934377373737),(1522,1117015317564457119),(1523,74962477582580656228262038),(1524,886440029462153668465804509285),(1525,981897982156210240),(1526,1396183508611162150),(1527,62871559003799854209179781),(1528,1040455223410417811),(1529,1396149973036711967),(1530,115758115495227372037423126),(1531,633901773896676362166604251298),(1532,75264709141078651300290758),(1533,1711436585461653564),(1534,14020088509750529499195),(1535,227057540644958),(1536,1117010915759415428),(1537,14094753691269427855407),(1538,9076766473646994022559),(1539,14020592917858610585653),(1540,1396146124343336982),(1541,72846562344937562421198993),(1542,1085493418036633764),(1543,1040455223679312073),(1544,1715907196317302832),(1545,108312969494662),(1546,9445872508951536099516),(1547,10920940921525859852293),(1548,11474343214599618478097),(1549,10367538570177045381128),(1550,74356870862035935812698271),(1551,118210788769887),(1552,118207567093831),(1553,1720442135247331383),(1554,210014103388219),(1555,1396146124410372127),(1556,65894390187793823386845316),(1557,14905446628855839596585),(1558,8892375605650314944687),(1559,119861130412236),(1560,9150584977888808198276),(1561,968389382095954055),(1562,1724914395572043808),(1563,4501428928088392564768),(1564,1080983771162443888),(1565,31133566412661804285370376),(1566,63145550647122476612680803369643114532),(1567,13208332683068297371689),(1568,1013429776952729733),(1569,122060219670551),(1570,1117025213370474697),(1571,609136020754357694537387278535),(1572,1139547611097530583),(1573,2941239),(1574,1616826354777866278),(1575,210560637919251),(1576,227056533618739),(1577,14020088513049064284205),(1578,9335174030109158318237),(1579,1932061833804546056),(1580,1400637077774827528),(1581,72845455265533976401526924),(1582,1135012671898681519),(1583,19647332235249081641074710),(1584,8560226111637156855941),(1585,1044947826981871749),(1586,1715907196182986784),(1587,8560226109437932347527),(1588,8560257638483815964807),(1589,8560316181430479683716),(1590,609136625549358428175966994566),(1591,8892375589155761168519),(1592,8560293666731079549064),(1593,15436906723),(1594,1044949476249747589),(1595,8560316185279173566662),(1596,255035295425001063863829135382),(1597,93091014645392451370721300),(1598,923348437818286213),(1599,37783101291044111387123753),(1600,34155954888290109269286934),(1601,8892371098750475092164),(1602,999917328266616967),(1603,1720497661390233703),(1604,72845455265533977341075596),(1605,4058707070318423572511),(1606,2941249),(1607,1044949476249239623),(1608,117658347823127),(1609,131957436063918),(1610,10957861432924002074662),(1611,1396151622304153631),(1612,179225630400551),(1613,421967749342159459622661963987299036446724),(1614,1139547611298930919),(1615,9187491976835109413023),(1616,13208337187768711651407),(1617,77380587539282836839481501),(1618,122608969900183),(1619,9445746397715132653728),(1620,9445746389468392456351),(1621,14130768977492731273276),(1622,76473782561672966145056988),(1623,9445872513900143747292),(1624,1035941177416278153),(1625,2398355985748044693536),(1626,1026938374059368485),(1627,4169428086951623770150),(1628,1121526065091354820),(1629,6678478045741919027240),(1630,123159933731020),(1632,8560329699926614810820),(1633,36876406948852789460844624),(1634,85839452097665674579779604),(1635,77380144848956865694474416),(1636,197370525368382),(1637,107598678099293235598630948),(1638,9445818456959444656288),(1639,15680227915793647288358),(1640,13208364209916566986790),(1641,1396151622304153622),(1642,8781695141208057897161),(1643,4612194980714980483113),(1644,8744801638765309755528),(1645,9187491980684071280797),(1646,1387177409069375541),(1647,9445746397715132317841),(1648,9335097462319832539309),(1649,73753035317191154398240964),(1650,1044945619904946245),(1651,8560329699926145007752),(1652,1022632168259496368033604354070),(1653,9335178538108174434461),(1654,1607818055877165076),(1655,2941237),(1656,1108003719927685270),(1657,1153058410180968679),(1658,232751467765222564116929134614),(1659,9445746389465640984721),(1660,302092432050332777926875299860),(1661,11806208975237504303121),(1662,1153058410180960457),(1663,1396149973036736543),(1664,12544781373949824614420),(1665,15348159470078624301064),(1666,9187518998432538239112),(1667,14130701413602044952646),(1668,1072180899670766655730818007062),(1669,1153058409308299399),(1670,1441187618913255455),(1671,1153058410181042407),(1672,140754200355045),(1673,9445872500154972758173),(1674,122060220588179),(1675,11363649242107862130708),(1676,20771398479259925572409333558976823340),(1677,9187577559523157352663),(1678,864795044384989340),(1679,8560329705974398263431),(1680,1067476821644779680),(1681,19647258425752038611853334),(1682,9335137996365948010660),(1683,604184865318429934081275101316),(1684,5192923331761572848961158962184385),(1685,1153045214430625887),(1686,1387144422915194909),(1687,1616828004045307942),(1688,11363757332347545362452),(1689,9445746397716005003423),(1690,138003609215111),(1691,1013428127148531847),(1692,8302034753246612496544),(1693,72543851193610551338541168),(1694,1441187618913443871),(1695,11363649245956354154516),(1696,8117288054694580748349),(1697,9003051565391755419781),(1698,8302025738900263403679),(1699,9335137994716411928752),(1700,15385107008019447037972),(1701,14020088509751603241019),(1702,8781695141207319584934),(1703,11437445230550093045801),(1704,1720443784716410942),(1705,1860055373164896318),(1706,4612194981816908103728),(1707,63473172402018691619650015179443634207),(1708,175926222913567),(1709,107598678058756990325727277),(1710,309519165997544756919495245870),(1711,8117414157133615939717),(1712,77380587593335930254500013),(1713,74357498236005667501957255),(1714,11363487112520941248532),(1715,14610384314611744227394),(1716,1139536064882180124),(1717,139103053611036),(1718,9335137994714801275044),(1719,3991983132392807325053001755931206494487461892),(1720,487302628465918862920328353238210247467012),(1721,15975497418159247663142),(1722,108202919607636518030991401),(1723,1720437186975219763),(1724,9003096605238333579460),(1725,981897982156128310),(1726,1135026966690889852),(1727,9298172442926567202940),(1728,1035947774888738918),(1729,8523332621290513662121),(1730,981897982156111924),(1731,9003096601389706879145),(1732,981897982156013608),(1733,107598678076772488547999780),(1734,1157563659410440304),(1735,100067638165525),(1736,14905446628856040955950),(1737,6198808639032118452264),(1738,131953475846165),(1739,77380144848953015792959657),(1740,596747854320938922644857962632),(1741,1013398437381013534),(1742,126035128804232467466305562),(1743,77380144857960215047700649),(1744,1720442135448633391),(1745,626472923812613592574434115614),(1746,13577312604388730609711),(1747,93098061459255695694430212),(1748,1116993323573371012),(1749,5050929130352703849243490825650342),(1750,16644276245),(1751,1112516666678870180),(1752,74357830281905344559308966),(1753,1117016417478754461),(1754,1117016417277452433),(1755,9445818456959310102673),(1756,1117016417612955807),(1757,77380144848943670346776751),(1758,1139547610426384585),(1759,77380587539285585618550941),(1760,121509458256004),(1761,13208891131072969490470),(1762,8560316184729215893636),(1763,3023169),(1764,108203030288100962167349295),(1765,1013431426018943123),(1766,1720442132025958439),(1767,5111771407403501709985382984646788),(1768,1085494517682479270),(1769,9335065932723052249140),(1770,36876296250373398803701807),(1771,9150301219222755262596),(1772,9150598490336890831049),(1773,13577744987886713684072),(1774,309517049787010571166598676524),(1775,5192893615759873448193380253745328),(1776,911158025127196121707256872997),(1777,33248928320056223494045713),(1778,1139547060267884750),(1779,14093821435703147896863),(1780,8621046651157975999391358970568708),(1781,3800484172986658922516),(1782,1121524412534521910),(1783,5192923324204937773005101417627688),(1784,1121502422167371828),(1785,136902150111284),(1786,9187564039927510933664),(1787,851279296895164548),(1788,8560320698774204096645),(1789,74357498236005667501695111),(1790,3800484178484351377449),(1791,130577196896100666317717542),(1792,8560329707621518287023),(1793,74357793388417197140197542),(1794,119860593524936),(1795,16175145191),(1796,77380587633871627314897093),(1797,77380144848956864553672879),(1798,123155771826209),(1799,604186074354943536044875063464),(1800,5132071149981424160061995609325730),(1801,279807698323486957053413761044),(1802,13577871053491706396720),(1803,819741997962616886),(1804,633901773896676373164203933905),(1805,1387144423049437213),(1806,1044949476248707081),(1807,9335083938325132976273),(1808,93091568025196665124528169),(1809,279804976653788186213557182484),(1810,19647332235247981995261972),(1811,9187509983536231809157),(1812,10940022805),(1813,92369446043669),(1814,77379554490089513994674333),(1815,77379554490089513927573649),(1816,945894393044345653132953894950),(1817,15089945617330784911409),(1818,114912321380484),(1819,9445746396616425996447),(1820,9445872500154771439775),(1822,1396198901975277621),(1823,8560302670631463428232),(1824,8458378893410684408999459277840404),(1825,74357461319989076585472166),(1826,8301899612812734611484),(1827,981897982156251268),(1828,1080989268317118505),(1829,1396151622304178207),(1830,7674732831760427630725),(1831,1396146124611772457),(1832,756683909819277361),(1833,62870046294216368882516103),(1834,257509664014224383754369138696),(1835,7084369465202650300469),(1836,8892375592454497812616),(1837,9445746397716005118153),(1838,732933046185468205499892965412),(1839,1080990367828746281),(1840,1080990367829262441),(1841,34155954888286260038983702),(1842,42540427859474805082888178847107416081),(1843,2854839787724705391035535288844856809094455316),(1844,15089733899766565249030),(1845,8892168410377017901201),(1846,3568273057008844520987282489614878585668354080),(1847,65894242622850079749456006),(1848,810742502202318989),(1849,1044949476249731207),(1850,76473782561661419192361148),(1851,9445872508950931792053),(1852,819747495520755752),(1853,74357461319993474833260710),(1854,578520570006689967676944960313174677332006),(1855,111225787599531549271654441),(1856,609138438975003871658447847592),(1857,1108020213407473862),(1858,14130768977492395434037),(1859,4612235516959112183837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687980,get4 s2687980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114407880f50781 0x21613f80848263 0x4d60d0819710c1 0x4d4457819510d5) (w 0x5de02e831482a3 0x30213fc3850e31 0x189639984d78a9a 0x1894317c31f1369)) (q (w 0x19b620d84fc8c4b 0x39c2533c3e10e31 0x122438c8bd3070a 0x1ccc26184070c52) (w 0x2a2e2a88e5a870b 0x118a65fc6290e31 0x24ea137c59b04de 0x18ac4e7831716ee))) (q (q (w 0x1544336462b8c0e 0xac44c6822a8cdb 0x35b404089e906ae 0x95c4e789d904ee) (w 0x181c3158b771c82 0x23fc4c78715069a 0x38ee53883670ef2 0xd3c1bb82770101)) (q (w 0x38ec31583b88103 0x110c01880810e2a 0x3443cb84f707fe 0x1d9c3b687790fea) (w 0x1afc034811d0ed2 0x7c63a893b10fe 0x4ec0c681b11446 0x1abc26d83fb062e)))) (q (q (q (w 0x3bc08286a70d32 0x19b46428d150aee 0x154425b85050836 0x37944518dad0916) (w 0x1ccc1e385230a7e 0x1b5c18185f90c4a 0x247c4d288ff131e 0x346317831f063a)) (q (w 0x1c6454b83d90629 0x7c44f480ef0c46 0x1e4c1148b3b023a 0x273c0e788410ed2) (w 0x1b5c17580dd070a 0x6c443f8069031a 0x34454588631722 0x247c4d287330c4a))) (q (q (w 0x346317831f063a 0xc7c06883171275 0x296c1f1871881a3 0x311421085790fca) (w 0x17144f489d9134a 0x170439989cf17ba 0x51c54588628277 0x247c399813b134a)) (q (w 0x31d41fd413b8b82 0x106c3368c851a2a 0x51e2a886d7096e 0x170409d8de5134a) (w 0xc7431288ff01a2 0xe12068c62f063e 0x1544653413b8a76 0xfdc6148c8286ef))))) (q (q (q (q (w 0x6c0088c391b02 0x1aac2df4385802e 0x13f21dcc6d309fa 0x167c6d783d98d56) (w 0x5c21843e38d8e 0x154466f45f9893a 0x18ae3498a1e8c4b 0xee2317c6931d05)) (q (w 0x154c0844a1f8c6a 0x1b4c19d84fd188b 0x13f46228502994f 0x34422d88630d9e) (w 0x311639984d71852 0x20457887b90ef5 0x36b4451887f1276 0xc4aa89e11186))) (q (q (w 0x14fc29180d10702 0x10542ca80818e2a 0x2f5436784430892 0x6340d8862f1a6a) (w 0x2a2c1bb85510cda 0x34dc5e280170916 0x1ccc26b8c29188a 0x14140d581088703)) (q (w 0x1dee00a846506ee 0x10542ca85e30101 0x6c45ea84430892 0x2a2c1bb8551031a) (w 0x34dc5e280170916 0xe04353869907f6 0x135c068877b1852 0x21043db40818e66)))) (q (q (q (w 0x247c49d89cf15e2 0x24a21c0c9551186 0x130c027844307c2 0x1dee21187331722) (w 0x17a428186a71a51 0x4ec1c086c10d9e 0x2e440d5853b01a2 0x29c44fb413b8e66)) (q (w 0x2bc449487b7069e 0x2554461893b0886 0x2c1c09d85ef00da 0x6bc0d584c301a2) (w 0x4ee21187331722 0x4ea1c0c69d15a1 0x14ec211838111de 0x18ac53487128277))) (q (q (w 0x170409d462b8702 0x14ec31586290fca 0x1dec21184c30e66 0x27dc12f81908277) (w 0x1ef45388783163e 0x20f416a8af10f6e 0x6fc07b83b104fa 0x1fbc459883f003a)) (q (w 0x39c09d8455106e 0x6ac0d881af0a8a 0x14ec5c884c30ade 0xc399808108ce) (w 0x6c008808181a2 0x42209dc73309ae 0x1dee040827d8016 0x1ee608380ff07ed)))))) (q (q (q (q (q (w 0x2aec1e98a531715 0x17342da47ef8746 0x1632494c6cd0afe 0x2164405881915ca) (w 0x25a431b8b5110ae 0x29a630486b50afa 0x1df2568c3691c41 0x1994113846b04be)) (q (w 0x14c4157836e84bf 0x97e12f82a70efa 0x13f2572c0450b59 0x13f25c5c6a30d5e) (w 0x6e2622c3f907f6 0x1b9c2fa41b98352 0x208c30d45f58746 0x28b41e9461b8f4a))) (q (q (w 0x28b61b588dc9047 0xf4266fc5cd0b3d 0xabc12a4d2986be 0x2d2e0d08b4a9c43) (w 0x71c3448c070b39 0x301e1af82ef05e6 0x38ee0e081c50b75 0x390647286d30842)) (q (w 0x119272dc7351a1d 0x17346d54e718a6e 0x39c629e8e709b57 0x19042a5c7e70a95) (w 0x34e629e8d388fcf 0x29a224ec49d0861 0x6fc5ab4e838b8a 0x166c3188b57838a)))) (q (q (q (w 0x354e6a987c89d13 0xea441b8c1d114d 0x3c0e180190746 0x3a2e1cb81c1002a) (w 0x7140df82471d11 0x3a261d58c24848f 0x37471487751199 0x1dd60df81c30196)) (q (w 0x32662d58c990b51 0x3743ba86c91199 0x178c36182468d93 0x1dd64298834848f) (w 0xb543d48de90f5d 0x37a62eb8e4090a7 0x38a60e7885314b1 0x5400780190ee9))) (q (q (w 0x23b43bac5e30d82 0x20e419487fd1c52 0xc94396883d1bd2 0x37a600a800f0032) (w 0x1dd2714c73f19e5 0x2322746c2470e5a 0x8a2747c5c90652 0x240c6f4806704f2)) (q (w 0x37a641c828503f2 0xc7c41b8e8f1c82 0x1ff4192883d039e 0x6400a800f0652) (w 0x3a442eb8de89d23 0xc7c41e8837039e 0x3c3fe8e8f064a 0x20141948019002a))))) (q (q (q (q (w 0x5400780191002 0xe461c885729bd3 0x2012747c1ab1731 0x3c32a8de91d1a) (w 0x36aa6f4c019002a 0x19547014dab8d9a 0x1b3412681c50382 0x3a4623c85729d1b)) (q (w 0x6474685d71009 0xf42746c015001e 0x31fc41b4e939d16 0x201c193831b0ffa) (w 0x6474688391bd2 0x197a63fc015001e 0x170c31b86e71426 0x31fc4814a138c12))) (q (q (w 0xa4190883698ff 0x2324746883911b6 0x646f4880719ae 0x31fc41e8015001e) (w 0x5400780191206 0x1954123880491b7 0x3c00c88db11da 0x73443d4247802a)) (q (w 0x29c43e58e9291b7 0x1b3c364834f05de 0x201c1578247106a 0x5441e81cf1bd2) (w 0x2212476c019001e 0x181c1ae87190a7e 0x18dc7458e131c4a 0x201c15781cf11da)))) (q (q (q (w 0x23a43958e8d1072 0x20d43678de90d92 0x64400883d048e 0x2012364c015001e) (w 0x1b8c36488c90bde 0x23a439588350d9e 0x3c00a82470d82 0x1dd440246c98032)) (q (w 0x5400c800f0d92 0x1b2612388e90e56 0x27fc3038637169d 0xe3429f86e50e32) (w 0x1b8c2e0883914d6 0xc6c41b83a30d9e 0x3a3436088350e56 0x1b2419387fd055e))) (q (q (w 0x37a440388e9048e 0x1dd600a800f0032 0x3bc34685531195 0x2ccc1858305114e) (w 0xf3c3e489f91506 0x39c0ce8301069e 0x7e41578775003a 0xc9c41b87fd0746)) (q (w 0x1b8c2e086c90636 0x1b0439588350d9e 0x201c7468839048e 0x3c0e180191bd2) (w 0x7647481bf002a 0x2642073c421194d 0x6400a800f003a 0xacc0d083d6803b))))))) (q (q (q (q (q (q (w 0x91e1d88bf28387 0xc52182c6d31cf5 0x1b2636b81050776 0x13f23bac4d1165d) (w 0x16fc41c48858d9e 0x2642453c1f11073 0x741fd83f9110a 0x154c0cb88b29197)) (q (w 0x116c2308cbd1196 0x422465c01d08aa 0x111a476c5030642 0xd7c62f4a6b80ea) (w 0x183c37f4b4f85aa 0x18d431b883898ff 0xc4c3fe82af14f6 0xea446583fd11da))) (q (q (w 0x151436785031166 0x741fc83fb110a 0x741fd83f9180a 0x18d445348398d9e) (w 0xff453d875914da 0x1f24505801d07f2 0x3112453c3a307aa 0xabc45388b38a8a)) (q (w 0x20dc36788cb003a 0x7445948ed9072 0x17bc53548b38d9e 0x229c159883f1c0a) (w 0x20dc47687fd1166 0xfdc23086cf1072 0x7422a845b07f2 0x1d2a41cc9911196)))) (q (q (q (w 0x2642067c0cf01b6 0x357437f483f8d9e 0x16d41488650914f 0x1f7c64c48b38b76) (w 0x140c18f81089197 0xfec1fc88850aa6 0x32f441f883917d6 0x74230845508b6)) (q (w 0x171c168483f9322 0x1efc40d8dfe85a3 0x18c1f748ed8f76 0x29ae2eb8c6c87df) (w 0x115422d883f185d 0x29aa230c01d08c2 0x1544386483f8d9a 0x30162a6870c94d7))) (q (q (w 0x1104653cce31599 0x1cec26a845899c7 0x1a9423f8e7488b3 0x1ac7294de98d2e) (w 0x32366468b629bff 0x6743828a2716c5 0x107463b4e7586ca 0x109c5e64e7b8bae)) (q (w 0x99c13881b6979b 0x7e459b41b7848a 0x2cde2ab844e84cf 0x23c2694c2af1a51) (w 0x21341788e8b8d12 0x332c409880f0eae 0x13fa178c6b90c12 0x31b2746c4a50952))))) (q (q (q (q (w 0x109c5b94dfb9bf6 0x15f45154b738da6 0x2fc061815c9d27 0x3541b582ee82bb) (w 0xdb430887049d2b 0xd940cf83d686db 0x3a4e0e78e92833f 0x15ba74bc54d089d)) (q (w 0x337a74cc4bd0e6a 0x320a66fc6c30afe 0x19bc2254c838842 0x3a762f48c489d37) (w 0xb540ce80d515ed 0xd9435c83a31d3f 0x33ee0cc8cfa9d43 0x30a6614841b0021))) (q (q (w 0x22cc22984a11cf5 0x1cac4974e7b97f2 0x24ec53086cf0dc6 0x3612530c5c1125a) (w 0x3a8e287849f08f2 0x3612752c3a304a9 0x2ad2753c4cb097e 0x18dc0fc85c719a2)) (q (w 0x291c284825e99a3 0x1e5c416885d168e 0x1edc3dd87bf13f6 0xd5430486e70616) (w 0x2a3c31e863f0bea 0x97e2e483a3055e 0x2aea664ccc901d9 0x28345a34ea98752)))) (q (q (q (w 0x3aa2755c6e713e6 0x3abe2978ead86ca 0x1b9c523895b1955 0xd541b18ddc9957) (w 0xabc54785f50c7a 0x3772758c5c90746 0x27e45864eb38c7a 0x8ac20b879109fe)) (q (w 0x9442264b0d9876 0x32de1d18cb69877 0x3dc4988e631265 0x37cc2f185d7120a) (w 0x297439686e30652 0x24f474e89390d9e 0x3ad6181832a9cc7 0x7c420b8a7f0629))) (q (q (w 0x1e7a53fc5ab0b52 0x2fb466448cb9196 0x3b440e87bf03f2 0x24f47318da297db) (w 0x197c0fa83c89993 0x282c4168bbb184a 0x1f3c2a385491506 0xea41ea8a7b0f92)) (q (w 0x15ba1e4c2af032e 0x141427f8dd30876 0xf244558553020a 0x241466489250656) (w 0x24c449989430bde 0x1cac5408cfd0dc6 0x3a7449c8a61125e 0x24f4493892d0d9e)))))) (q (q (q (q (q (w 0x2c4a530c92b14ba 0x2eee2e383a303f2 0x3112664cb210f91 0x368e436810301fa) (w 0x295e3df881914ad 0x36126e9c1050655 0x2e62731c4bd0992 0x6b42bc4eb78352)) (q (w 0x15e42a68ea69d73 0x14f46c24ea78ae6 0x3a9c29b86251d77 0x14bc73a4ea7835a) (w 0x2d0458a85729d7b 0x15347314b159736 0x24c2731c5730af2 0x1acc35a86e30bba))) (q (q (w 0x153475d4ebf94c2 0x6bc5cd8b151cc6 0x11841a7815c962b 0x1b43e481530906) (w 0x32ac4558d8318ea 0x158c2b38a6f1642 0x361407785450aa6 0x19b419d84fd1246)) (q (w 0x1a5c35586e30642 0x298432a85831cf6 0x303c21085d70d9e 0x5764958329124a) (w 0xa1c10382351449 0x19540ae893116e2 0x57649584210bae 0xa042bf81471165)))) (q (q (q (w 0x289621085d70d9e 0x3fc2b18c751079 0x13f439c832b020e 0x1a5c35586e30676) (w 0x10840ae8a251cf6 0x24ac32a88cd0bae 0xea456a415d8d9e 0x25a4455885d032e)) (q (w 0x289653085450aa6 0x31140f386e10b35 0x36143558429077a 0x79e28084ff140e) (w 0x41400285771d2e 0x22246ac88ab034e 0x345436187d116b6 0x24c4303885d095e))) (q (q (w 0x2d444b48b5d1246 0x29844668bbb14d2 0x171c32a89430d9e 0x10a648282af1266) (w 0x15dc361850703cd 0x152c68a8105000a 0x181c30784af1262 0x198c73f86051246)) (q (w 0x20644168cd10cbe 0x249c466885910b6 0x250c3678a61126a 0xabc49985c70caa) (w 0x22ac0d38429120a 0xc5469c823283cf 0x6243578a07094e 0x248c082850109fe))))) (q (q (q (q (w 0x8ce0d383970746 0x354442e87bf03cd 0x24cc3678a610466 0x14a43d641e79156) (w 0x1814340860f0a96 0x20b40828a7f0cbe 0x248c1cb8a8313f6 0x9543e487cb0f9e)) (q (w 0x22244ad8b5b1d4a 0x24d449388ab03ce 0x19544a186cf14c2 0x241415789330b8e) (w 0xea452641e78852 0xabc0f381970467 0x79e482893314c2 0x2412214cb251be1))) (q (q (w 0x21743df84290652 0x10a64998a611aa2 0x57421483b11be5 0x148c69988aa8853) (w 0x8bc2a28b470852 0x1ce435a860914d2 0x10a653086e70b8e 0x10a44988a811255)) (q (w 0x195436787391286 0xe0c214c9051266 0x1ce436183290dc6 0x17a449543838d9e) (w 0x141e19484291272 0x1dbc2d68e1d0239 0x3dc3dd87bd1036 0x3a3c455818f0e86)))) (q (q (q (w 0x2224583892b099e 0x7e42e28939162a 0xca46f989050852 0xe0c498857d0a0e) (w 0xe0e49687391266 0xaf633982bd0ca5 0x24ca024c5c30091 0x10a620b8421089a)) (q (w 0x141e4288d091089 0x305a444c2db103d 0x117a0e8c1d110de 0xebc1b7445f8562) (w 0x1774371486f8756 0xaf433e49278e6e 0x217452b8858857b 0x4bc0c34a578e42))) (q (q (w 0x1a5c108892a94d3 0x1ce4194831f1a1e 0x2b5649d892f0706 0xe0c56a815d1271) (w 0x3a021c1c93b125e 0xe0c4964ad596fe 0x2c563698bcc8707 0x6125e6c61f1af1)) (q (w 0x21ba622c105034a 0x12dc495486f8746 0x24e421489309957 0x21146fa8a811506) (w 0x256c35b87031256 0x3614288853709fa 0x3a8c29186cf1956 0x1b9c2b5856908f2)))))))) (q (q (q (q (q (q (q (w 0x24ec5308383124a 0x26fa2b5c92f125a 0x26fe31b8a831416 0x1c6e38d86670e2d) (w 0x13fa655c0fd1079 0x105c2d44cd19852 0x342626d868b09fa 0x15fc2e782910b75)) (q (w 0x193432886d30842 0x280e5018c229a67 0x13e422184811c11 0x114c3484d798d32) (w 0x102404784888d23 0x172e2e58b14811f 0x15ae2bb856b0ae5 0x278e166873b13c5))) (q (q (w 0x2c5612885c31441 0x3612655c1031955 0x15c26f8c54d0aa2 0x1a145c34df3835a) (w 0x2e1e1d1863714ae 0x28fe40589fb147d 0x1042704c2950ca1 0x57a01cc0390906)) (q (w 0x138c56485030186 0x379c5b7844c9593 0x10643ed87f09c3b 0x12c24682b3096a) (w 0x16ac58a8cc316a2 0x15f431b85c304a2 0x337a025c6090dce 0x8d411c85bb0872)))) (q (q (q (w 0x8e6366857f0bc6 0x90417f803b01d5 0x12d627181088077 0x33c4281843f1961) (w 0x1f6e2638dfe887f 0x24b43f8c0d51129 0x105c4ea8c1c962b 0x41428084ff0d5e)) (q (w 0x3c407a874693ab 0x1b542128d629963 0x2aa62728aa89bff 0x2b0a73fc31b13d9) (w 0x38242db4ac389ca 0x3a8e36a80c70622 0xc523a6c3130e99 0x1b541078b85052a))) (q (q (w 0x10bc5e58ea29d77 0xc54252833f0036 0xb7c2bf86d511ea 0x138c35380130d96) (w 0x6a19fc4e5018a 0x1044751c6311572 0xbec2cf859b0902 0x15fc36a80c706f6)) (q (w 0x1a9c124800d0d96 0x16da063c4e509c6 0x1b540638311067e 0x2f2c21740c78afe) (w 0x12945bf80ff0036 0x4c47a85b7062a 0x31c35883470dee 0x1b2c36a857f05be))))) (q (q (q (q (w 0x12047514311849e 0xbfc5a1859f0b36 0x1bd437b83110e9a 0x92406386b10692) (w 0x1b2c16f857f0daa 0x247c75e89e8818f 0x38c73f88a312da 0x188418083170636)) (q (w 0x33842cd860704e6 0x824107825703ca 0x6436582df0afe 0x18847044311818e) (w 0xc5412b82ff0b36 0x1b2c16f80bf1d76 0x23d425280c70032 0x1b542bf83110b6e))) (q (q (w 0x166c1398300867f 0x6a139c6cb03ca 0x270a1a4cadb0de6 0x14645668e350ade) (w 0x1cf437c851308ae 0x31421786b10692 0x3aec18b831b01fe 0xcfc13982571b62)) (q (w 0xc4447a85b7094a 0x340098019018e 0x1b2c16f857f0daa 0x95c2738bc0818b) (w 0x2d0c310845d0602 0x7a46fc859b085e 0x1662063c6cb0016 0x1874708871b1b82)))) (q (q (q (w 0x10ac75d8651159e 0x84c47a85b700b6 0x1b2c16f86d51bfe 0x31441a857f19c2) (w 0x192c21788f48623 0xc04567820f170a 0x2c0f48df91686 0x1b2c16f857f0622)) (q (w 0x18c41bd82568623 0x2d0c20682730602 0x37e4063859f0b36 0x70410983f903d2) (w 0x1b542db85b5170a 0x31436582df0afe 0x2d0c6ff83f6818f 0x794139859f007a))) (q (q (w 0x31436582df0afe 0x199c334856e8383 0x144422b84110b32 0xd1c35884e70a2e) (w 0x2dfc18d83151386 0x37fc10988f500b6 0x1b2c16f857f0daa 0x31441a80c7018a)) (q (w 0x15ba0f2c1c104ae 0x1ac400885170a22 0xd0c32286670cd2 0x103418089c30c62) (w 0x167c2cd8b430636 0x95c0f281e91bf2 0x1b2c16f857f0daa 0x7960e08311018e)))))) (q (q (q (q (q (w 0x16c1fc8df9085d 0x83c3258ebb11ea 0x31416f857f03ca 0x20ba063c8e5018e) (w 0x10b46b141e588c2 0x191431842738daa 0xc042cd801106f6 0xfdc01e8c13081a)) (q (w 0x2642188c6cb0afe 0xc442cf81e90636 0x83c0e08257161e 0x1b542dd85b51c76) (w 0x9cc06286cb05be 0x18c2188c57f018e 0x1ac41078db10e16 0x4458784e104ae))) (q (q (w 0x166c5a1840d0602 0x7041fc81e90b3e 0x31436582df0daa 0x109c210857f04e6) (w 0x349a062c0c70622 0x31400781bf16ae 0x15fc06383110842 0x7447d40c58d96)) (q (w 0x7062708aec818f 0x3142e685cf1349 0x7a420685a0818b 0x1174328420f8d96) (w 0x2e4c4d943118df2 0x65c441433f9222 0x16fc70483148687 0xd261a78b62868f)))) (q (q (q (w 0xdee07180e503c9 0x8ac215cbbf179d 0x14946ce442d96fa 0xab40cf451189ba) (w 0x1316262844a833f 0x9fa289c1b10c49 0x177c557427f8c5a 0x23ec0e281bf0c3a)) (q (w 0x974380401d803a 0xf420dfc36307a2 0x7161d183651656 0x26d2096c12d030d) (w 0x1b0464e45178d82 0x18b63638ada8b7f 0x24da325c1a90eb5 0x1b345fc46678d72))) (q (q (w 0x1b562708c048cd3 0x249a385c1a90ee9 0x1b5c60e471b8d86 0x1d6e35b8a448e9b) (w 0x2ca2014c1410051 0x1b0c52f41418e62 0x186e2fb861a8eeb 0x368a417c6b915a1)) (q (w 0xeec62248fb8da6 0x9ee16a827a924f 0x36aa3c0c1a30f01 0x11941c249378afe) (w 0x29162e28e92870b 0x2ed21c8c7330721 0x1a9c6bc4a5f8d72 0x2b463668e7a955f))))) (q (q (q (q (w 0x112a53fc6d714fd 0x36843d14adb880e 0x37449e4aed8f42 0xdd409983b69653) (w 0x101c5e641338dee 0x14dc2a78e2c86eb 0xaa61b182a8876f 0x79237bca9315f1)) (q (w 0x4bc0958a938022 0x303c20383849657 0x19542d28c830b96 0x318c3708b989687) (w 0x1c0a5abc4c30352 0x36da5c2c6e90a12 0xdac50b4b938e6a 0x102c2cf4bb58d72))) (q (q (w 0xcdc19a83069783 0x15fc2e78a34866b 0x2f445d643378da6 0x1cc636387310c3a) (w 0x38123edc08d0fb5 0x28aa51ac4bf0996 0x8a442980250042 0xb540fc827915a6)) (q (w 0x308a010c1cf0afa 0x960ce83a3186a 0x2e62429c5dd1a35 0x2ba2569c5531d22) (w 0x135462d4bcb9d62 0x2f3e2658d80979b 0x2e7c5e8c72b13b1 0x2f3a5fcc1ad135a)))) (q (q (q (w 0x2f442bc44bf897e 0x6b429f8bf9097e 0x15145178d58897f 0x11ec4eb856f0566) (w 0x2f3e1d4872b0c46 0x2a2c2b785f91109 0x2f3c5e8cd810aa2 0x33ac38c86a70dca)) (q (w 0x69c0ac8965117a 0x12fc43c853f035e 0x56639589ad09ae 0xacc1d486bf0a39) (w 0xe344eb89651266 0x132445e834f070e 0x36042a28553037a 0x5642bc8add0ae6))) (q (q (w 0x12fc43c853f0196 0x32e4d6872b09ae 0x28040af80c31201 0x22120acc5530aca) (w 0x1a9c0ac8d350862 0x11ec23e84c30e26 0x1cac26b86c10a7e 0x1e3445e415988a6)) (q (w 0x6340d3854501ba 0x1cac29f85790ade 0x1afc1c38965069e 0x26720afc38d1266) (w 0x57c0ac8d811516 0x26b439584d70a7e 0x2f3c45e40cb8196 0x6f40d781a712ca))))))) (q (q (q (q (q (q (w 0x1c6435386e517a2 0x1cac26b80cb19d6 0x26b425f88790a7e 0x13f426184308197) (w 0x1a74229856f1a6a 0x28bc68641598d4e 0x32c4ec415f8752 0x26dc2a988c48197)) (q (w 0xd340bd447d95e2 0x145434a869b0902 0x36342f4832b0dc6 0x34144ed8de713d6) (w 0xd3c08e805f134e 0x217408f89f701ba 0x3dc67a8a710ede 0x1edc3de87bf032e))) (q (q (w 0x11f446283c31afa 0x15142a9854d0aa2 0xe8c18183c71206 0x5ee16a82eb0d9e) (w 0x69c2b78dcb0211 0x27ac6c68df5099e 0x105c21089db089a 0x1404386866d13a2)) (q (w 0x1b3c34c86c30c5e 0x11f62f48d1a8787 0x15c422485371851 0x13440d6807508ce) (w 0x15242a388811cda 0x356439282b30546 0x27e43df87c910ba 0x264c4f28197192e)))) (q (q (q (w 0x12fe1d182d51206 0x5840b180351071 0x35f459b853701fa 0x69c5218d391656) (w 0x1aac442403593d6 0x18dc4ed8cd50842 0xf1c19584bf0c6a 0x11f44f582eb0606)) (q (w 0x17bc49044bf82f6 0x1f246ac84bf055e 0xd44628c9713f2 0xd3c16a86cf02f6) (w 0xd623e89eb1086 0x276c13c81f915cd 0x17bc2eb89d11242 0x12dc63b45658bc6))) (q (q (w 0x2202480c4530836 0x3bc3858c5f0342 0x34e46be8b370a6e 0x229425f88c5034e) (w 0x1af448080351d3e 0xe8c16a86cf13a2 0x11f44f5856502f6 0x229429b870a9203)) (q (w 0x6840ce88c51102 0x113c0778c5f032e 0x22040d08cb29403 0x2b76203844b00ea) (w 0x1124271806d08b5 0x35f4614866d18ea 0x240c5008d7f15ba 0xbac1e3832b05aa))))) (q (q (q (q (w 0x290c22d4a018606 0x12dc4628c7509c6 0xd425f841b0cda 0x15944808a011086) (w 0x1b3c481847d13d6 0x210a01ac17b0746 0x29c440d89f70786 0x3bc1cd87b70f76)) (q (w 0x5ec01a86990a02 0x1ec201ac6cf0606 0x3a5c2a143c398ae 0x11e42bb445b8d9e) (w 0x10844ed44bf8ae6 0x2406623862e8acb 0x25bc190803512ad 0x3562500c9210652))) (q (q (w 0x280452e4add8f92 0x4325e7c9a7136e 0xbc22383210842 0x2fc2de80eb007a) (w 0x3ae47188c4817f 0x206c3df885b1405 0x1f222dec3a3103a 0x1ee42814a03937e)) (q (w 0x24f450089a697a3 0x346a500c921064e 0xacc52a4bf98bd6 0x28044db4c058342) (w 0x16dc31a8c229403 0x2e1c3038e7c983b 0x171c31b81f9055e 0x3bc07b80ea970f)))) (q (q (q (w 0x2fb631b8bec81d7 0x154c5908add1189 0x1aac44280eb0a8a 0x280410e82110842) (w 0x2e1c3dd40eb8606 0x274434485e3156a 0x18dc2e38bed14ae 0x31da56ec3a303f2)) (q (w 0x26da61ac44108fe 0xabc56e89db01d6 0xd44db40eb9402 0x11f44db403594ba) (w 0xd601a80eb13d6 0x3ae0fc863714ad 0x9ea01ac035134d 0x8a43dd80671036))) (q (q (w 0x17140e782790612 0x24f44e882d514bb 0x25bc36783251502 0x28040fc8035143a) (w 0x36413d4add934e 0x1e5c3db8a711a2e 0x298206cc7bb1036 0x2b744db427b864a)) (q (w 0x3a5c6bf8e8e95bb 0x3dc4db88c50d9e 0x25bc4d38add01de 0x26da56ec035143a) (w 0x87467e86970422 0xd450e83031402 0xd64d38add13b6 0x393256ec31f12dd)))))) (q (q (q (q (q (w 0xc6c5944c45813e 0x316e21788b2988f 0xd44ab8105136d 0x338654a8514993b) (w 0x133c63a81a900e2 0x327447189b699eb 0x27ac2f486e30d32 0x269c01a89570da2)) (q (w 0x3fc1fa4c9d9b1a 0xa6c41289b71476 0x19cc66380530b66 0x121463185151086) (w 0x128c6be8a950a7a 0x2e4c6fa850f186a 0x24f454084cf043a 0x2c9c34d831b1652))) (q (q (w 0x28046c686d10dc6 0x25bc64e88c5032e 0x17a401a8957063e 0x15925c9c9a713d6) (w 0x331c30387e51b16 0x26dc1d483cf0536 0x1ebc538880f0f96 0x133c452884318f6)) (q (w 0x1aec18d8b29127a 0x1b8c5938a8113a2 0x65c5008d8d0da2 0xc7c4b78c9d118a) (w 0x27ac2f4803512ae 0x6b45c943cf934e 0x163c30043cf879e 0x29c44058a831a2e)))) (q (q (q (w 0x171411687930f22 0x105c21089db0afa 0x20922b2c99313ca 0xd6c2b28b7918ea) (w 0x133c61983a91476 0x274418d8b29127a 0x1b8c59386991502 0x23140cb8d8d0da2)) (q (w 0x22041568069193a 0xc7c4b78a01079e 0x27ac2f4803512ae 0x2e321e7c9b7134e) (w 0xc6c4ab46018b8e 0x181c2fd4843806a 0x16742fdc4170af6 0x35f420384410b3e))) (q (q (w 0x178c1e78a011afe 0x280c6ac48a5934e 0x105c46289e58752 0x15342278b75020a) (w 0x276c2e38637114a 0x178c0a38d33050e 0x71c59381cf13a2 0xd44ab86d11206)) (q (w 0x210c49e8655134e 0x280e50083cf055e 0x2294412840716b1 0x3a5c68a8d7f1afa) (w 0x279446281050aa6 0xabc36884170846 0xf3c31b8a010b8e 0x240c2f181470d86))))) (q (q (q (q (w 0x22964d3803512ae 0x35fc6be84070881 0x178c0a388a516ea 0xd44ab86d11206) (w 0x1a444048a5934e 0x35f4412856516ae 0x3a5c2828d1509fe 0x231469b81050aa6)) (q (w 0x1af44fa83c90c1a 0x171c31b88a513a2 0xd44ab86d11326 0xabc421893d134e) (w 0x26dc5018a01079e 0x31d45e884408acb 0x51c4598d7f0d56 0x240c2eb8421181e))) (q (q (w 0x269c01a89570da2 0x2b721e7c3cf0caa 0x276c01a89570aca 0x255c62389b7079e) (w 0x34e46144035806a 0x4bc29b8520879f 0x114c0058dce8acb 0x210e2bf88b318da)) (q (w 0x111620384450b31 0x23ea440c2ad16a5 0x107c22448a58aa6 0x9d42438632883f) (w 0xe7460886ea84eb 0x1094633490386aa 0x264e2eb8cc0927b 0x1df21d6c5450759)))) (q (q (q (w 0x16aa234c4690eb6 0x317a31dc63b03ea 0x229a4f2c35505b6 0x8ec6cb48a79bba) (w 0x280e1638e6a9403 0x2be256ec1a71739 0x18bc3618b27894a 0x2ca639a8bf90bd6)) (q (w 0x24ac2f481470655 0x2ca44968383119a 0x298437d85371b0a 0x24b439a8df10ade) (w 0x374c75488aa919b 0x3afc1c1892514c2 0x37c42b5818d0d9e 0x248a594c735125a))) (q (q (w 0x3bc59483210fde 0x148c466895b08b6 0x37c42b5856f031a 0xe0c4928a610df6) (w 0x14523f7c735125a 0x11fe23f84851402 0x181c3bb875b024d 0x30241b28cc70f46)) (q (w 0x2f640b887c50536 0x1e144fd83d507a6 0x217442b87d10f7e 0xea452380f713ca) (w 0x15142a988ab0dce 0x11fc731856f031a 0xe0c4928a61126a 0x1fbc39a86cf1d7e))))))))) (q (q (q (q (q (q (q (q (w 0x2fe436189310bd6 0x24ac49683211246 0x214e3618852919b 0x256a480c6991201) (w 0x33ec1e988671d4e 0x24940cb892d14c2 0x22ac1d48a2f0706 0x1b9c49685450aa6)) (q (w 0x24d61c1892514c2 0x374c41e8c630365 0x15bc2808d150a7a 0x1a6461989350ad6) (w 0x24ac2f4847d0656 0xe0c3f788cd120a 0x15ae39a892d0d9e 0x15ae2b584cf1255))) (q (q (w 0x24b44998a2503cd 0xe0c4928905055e 0x7120f3c56b1272 0x1e8a0e2c6b70a5e) (w 0x377437f40cf819e 0x20f62978aa48fdf 0x24e40ae832103cd 0x15c2466c92d0ad6)) (q (w 0x34f44ad81ad1b96 0x138c2808cab1156 0x102c20388391be2 0x10a4211841b1262) (w 0x134403a84490896 0x1f4440c8c0510ce 0x248c611885d10b2 0x250c0f385ef119a)))) (q (q (q (w 0x24e4373892b02ba 0x298449686cf0ad6 0x112a0aec383124a 0x31820f3c40b00e6) (w 0x184c5c0438380e6 0x5760ae892e8853 0xd8c1528c650f89 0x22c3d5456b8d6a)) (q (w 0x5760ae893a8f57 0x15a1ecc3d919a9 0x11946144057894e 0x15e253805710cf) (w 0x30ba253c72f150d 0xbca455cb911c72 0x233616a835d1472 0x241629a853b185d))) (q (q (w 0x356c40f87c3067d 0x202c1e883d5182e 0x215c3e887bf0f32 0x8744ba89af10ba) (w 0xb6c16e868d0d06 0x207c4ca825e8f87 0xb7416a879f06e6 0x36f4198425f85b6)) (q (w 0x97c4c389b7132e 0x26bc3e88799182e 0x87418183c712ea 0x26a40a18bed135a) (w 0xabc2e487c31b42 0x248e34483a30caa 0x2cc412f860903a1 0x26bc49188131ab6))))) (q (q (q (q (w 0xb54346868312ea 0x1f0c6d0814305b6 0xe8c32a82af0b92 0x36f44cb425f8d12) (w 0x97c2fa89b7136a 0x2fb44d682af1352 0x29ac00b425f8746 0xeac19e46838daa)) (q (w 0x322219ec6ef05b6 0x2740d1818702ae 0x1b4c21083d882af 0x1bbe3978a8c87b3) (w 0x12643be8da11041 0x20823e1c9f10e42 0xf445a484990cb2 0x1f2c42889f10e42))) (q (q (w 0x1ea453887571416 0x248e5c78b6a8cb3 0x572444c2dd1111 0x14dc61c4925864a) (w 0x37ac18f89529257 0x2a044e68329123a 0x24b606a87390d9e 0x108434b831f18d9)) (q (w 0xca42eb8d0b19fa 0x34ea497c6cf0e72 0xddc2b985790a9a 0x228429e892a9263) (w 0x24bc4eb8931125a 0x249439c89b306ee 0x1a415a492b9346 0x24ae49589c0856b)))) (q (q (q (w 0xad2496c1f914b9 0x17dc12e8e4f147a 0x9e406c80210452 0x73c2e28ba107ce) (w 0x1bfa010c1f905aa 0x3746f5425d8f66 0x266c35e8020856b 0xf9e2e985dd133a)) (q (w 0x24c637186cf1359 0x20be4178a9f18a5 0x1452499c4850579 0x133c54a83c500a6) (w 0x24bc4998d7a926b 0x133c2f4873706ee 0x15e459a8df50a1e 0x1cdc1e38949099e))) (q (q (w 0xd32499c92b063e 0x1a6c3aa819b198a 0x343c3d888730d2a 0xf6c16683df058a) (w 0x19f415e836b176a 0x121401a8895162a 0xbac2298b910a7a 0x133c2bc85230bd2)) (q (w 0x472162c8e50e6e 0x21cc3b7834d832a 0x2bc4166805f0f7a 0x19ec22480dd01ee) (w 0x32a425484a3116e 0xb542f482c5185e 0x1cdc26785790a1e 0x121443342c59bea)))))) (q (q (q (q (q (w 0x214c4978c35057a 0x15e428782c506ee 0x17a439b84cf1bea 0x8410889ba858b) (w 0x1b8c4dc86970d66 0x1cdc1e386cf0e36 0xb144d489130bd2 0x24ac194831f1266)) (q (w 0x66c44942c5924a 0x21c45be8b9f023a 0x238c26a8e0501de 0x2bc445a8e8f15a6) (w 0x1ea43d889f90ede 0x2e6c34c899b1a2e 0x265c06e8d1b10a6 0xb54194890f07ce))) (q (q (w 0x24944958737078e 0x1c9a166c2c51332 0xc7c4a243db8a8a 0xb1616282cd07bf) (w 0x3545da80f70785 0x6c444988b516fa 0xb540c681af0356 0xc7c4a28999059b)) (q (w 0xf0e1628329121e 0x243c1e383e71891 0xca41e189a7132e 0x16fc4d643c387be) (w 0x251c48889ab1bd6 0xf7e18f8e9d01ba 0xf7c00e83e10281 0x17a439b86e2803b)))) (q (q (q (w 0x181c74341418d86 0x26a40d78cc7112a 0x1cdc4a382d50dce 0x1b3c4db86cf0bd2) (w 0x7418f83e50282 0x26a20a0c2c50786 0x27e457888b70356 0x32d416a8b1f0f52)) (q (w 0xf7e1628141128e 0x222c3038bc91d29 0x25240e781af198e 0x1acc4a58957129a) (w 0x17a439b86cf0dc6 0xf1c01043e787ca 0x1cdc36786e30d66 0x1a462b471b8bd2))) (q (q (w 0x22f443c87b101ee 0x3740d581b11a2e 0xb540c689c71376 0x2ed45198c268e4f) (w 0x6bc0d588991176 0x1c9c0fc871b1372 0x1b3c37186970422 0x1c6e16a85e90e6e)) (q (w 0x1c6c4e882b513b5 0x1b8c34b821107ce 0x17a439b83df0d9e 0x50416283c3003a) (w 0xf7e3738e868283 0x6bc66388870c0e 0x17a439b83e51226 0x50448382d51242))))) (q (q (q (q (w 0xc7c16283c3003a 0x2a0200ec9250652 0x24b20a0c6cf07d2 0xfa467e43c385aa) (w 0x275a1f3c2110d2e 0x273435e83e70042 0xca448e89b30282 0xc940ae831f12a6)) (q (w 0xf1c162801d1346 0x43e08782288283 0x1592162cd3703c9 0x5044f443e78a9e) (w 0x2bc456289f287d3 0x1c6e01884428acb 0x79218bc31702b9 0x31d2393c10701fe))) (q (q (w 0x12b2495c5d50842 0x15e2256c41b0aa2 0x2eaa287c5770a1e 0x11022d9c2130b66) (w 0x41c07f87b907f2 0x6c1fb8440925b 0x24b474b8c29002e 0x30a2499c6d7028e)) (q (w 0x1b5c07f8b791d2e 0x1b5428280169273 0x28a249dc6d7020e 0x175472049438a9a) (w 0x2806333877c930f 0xed2512c26105dd 0x25121dac7650f8e 0x21a40d480b709a2)))) (q (q (q (w 0x8d442887d10386 0x297c49b8b49115a 0x914688873f0dce 0x181c6c388d312a6) (w 0x1b0c0ee859b04d6 0x15fc591895706be 0x24fc193815d0b9a 0x31c427e41dd8652)) (q (w 0x8e42108d3309c6 0x347c366841108c2 0x25223e3c5cd0afe 0x12043188a2f8e56) (w 0x15fc3618cdf0b36 0x7760ee8d110b9a 0x251a517ca2f1a21 0x1f2c0a988ad114a))) (q (q (w 0x1cfc1af82ef14e2 0x71c0f18a2f12ae 0x34444688d8f03ba 0xca449f832702ba) (w 0x77439a894883bb 0xbec0b341dd9a22 0x12142408cdf05fe 0x2512452c8d30c62)) (q (w 0x7760ee89470502 0x6a468c3510c31 0x146437c4a2f9586 0x28f631884629473) (w 0x3a3252ec6e715fd 0x23aa530c8b30626 0x9cc60982e709c6 0x316a535c5cd0afe))))))) (q (q (q (q (q (q (w 0x9c40f584530016 0x1b3465c8cdf159a 0x2a1e2e6857f0d86 0x1b9c1778a9f0e01) (w 0x1ae44ae835f01ba 0xc4673815d134e 0x337c0e3827103d6 0x3142e68cb90c0e)) (q (w 0x1cac26b4a8d863e 0x18a40088999152b 0x9c40f5803119ce 0x173466f80c51972) (w 0x16d2546ca8d084e 0x1b3454685bb14c2 0x28f2530c5cd0afe 0x440e08b7f048a))) (q (q (w 0xc3c1898b71084e 0x17342bf86c30d9a 0x10341f98727018a 0x17342bf86cd0e4e) (w 0x3a5c39f430f94c2 0x103400843f38382 0x2a363958998881b 0x1ac423182490df2)) (q (w 0x79420884e30902 0x344418683f3081a 0x31418f86c304e6 0x16dc66a830f14c2) (w 0x173436685b5084e 0x2dfc1c043f38afe 0x166c2318a6b048a 0x3142e6857f0d86)))) (q (q (q (w 0x22e40cb8c8a881b 0x32f42278b370a8a 0x244c4e08961055e 0x22cc1228b7e8823) (w 0x1204208872b147a 0x18d46888e8d081a 0x1b34530830f07e6 0x3142e6857f0d86)) (q (w 0x2252187c1dd063e 0x257c4d989111d7a 0x1f2c3448d4887e7 0x6b41f9440d95fe) (w 0x346e785b30166 0x117425586b109ce 0x19446498311061a 0x914124826b126e))) (q (q (w 0x1cac01a88d3147a 0x17342bf86c30d9a 0x12043038d11018a 0x225415788d88623) (w 0x6b44af89b31222 0x373c2d980b3031a 0x194464984530956 0x9bc01f8245126e)) (q (w 0xc44707859b08c6 0x1b0c4d4872b006a 0xc7c2e68d110afe 0x2d22137c0c502ba) (w 0x112c54343118d12 0x15fc3618acd08f6 0x9c40f580310b9a 0xfce66f80c51972))))) (q (q (q (q (w 0x3892208c72b1351 0x181c1d4859b038e 0x6340d38aff116e 0x1464064857100fa) (w 0x139455488eb0a3e 0x10d461783f901ba 0x265c203840b083a 0x26cc488835f055e)) (q (w 0x15fc36186cd12be 0x3140ae85cd018e 0x26a401a86e707e6 0x16d41098313061a) (w 0x10441f9826f0b6e 0x17342bf86cd1a22 0xd44e2426f863e 0xfce0088dce861b))) (q (q (w 0x9be0ee830f04dd 0x2d22187c6e714bd 0x28e4436441d953e 0x166c01f8a6b0f72) (w 0x1b0c12486210e92 0x32f2124c57f0b9a 0x95c30f82e5161e 0x1b342e5824908c6)) (q (w 0x15fc2e68c2d018a 0x1b0c72d88e90b7e 0x9bc3618e5b1352 0x7760ee832103ba) (w 0x251a124c3211291 0x1d426884490842 0x21443e881c310d2 0x7744a585d917f6)))) (q (q (q (w 0xc9c0ae835f12a6 0x36f44ab8329127e 0xc844a283210492 0xac44bf8b3a84df) (w 0x113e265857885cb 0x37ea255c53f0e31 0x15445b984ff0d56 0x2b2444544e5884e)) (q (w 0x13c24188391d7a 0x11244c98c750c12 0x158c49f89571af6 0x303c27285670abe) (w 0x7744a587391b7a 0x140c27e85d7120e 0x33f435586cd0842 0x2d1a273c2110d2e))) (q (q (w 0x252228cc6e70f66 0x9bc4a3894509ce 0xd8c3d244e792a6 0x16ce18d815c8a3f) (w 0x1a3c343841d05e5 0xbca20ec35f0d72 0x1d5c42783118622 0xd7c35c87fb0ff2)) (q (w 0x172e1af8bfa8b6b 0x31d45bc83fd15a1 0x134449e89110842 0x21443e881c310ca) (w 0xd7c48785d70b96 0x2de423045cb99ae 0x1344210893d18ea 0x26ac4cd86218bae)))))) (q (q (q (q (q (w 0xcec3558ad08df3 0x26ac3fdc5d70842 0x1dac08e80ef1336 0x68403481c30f9a) (w 0x213c37c8876909f 0x172c48a80dd06be 0x1be618f89628b97 0xc7c4ae484f8b96)) (q (w 0x21ac310895e9167 0x1e4c59d88b3063e 0x139c2e481cf16ee 0xc7c484462181ba) (w 0x213c30485cb0c42 0x16cc0ee826f09ce 0x335c44645cb89ce 0x260c38346219132))) (q (q (w 0x6b451a8578909f 0x210454a87931cba 0x35ac4ae8893132e 0x34406e81cf0e56) (w 0x22ce6de8e4902ba 0x266a475c5531a25 0x36f44878dbd1166 0xd4273826f03ba)) (q (w 0x22ce273831b0b96 0x243c4cd8e2312b9 0x24de0ae8143160e 0x57449b835d12b9) (w 0x9bc0ee88b30636 0xd46de84e701a2 0x31d449645cb8b96 0xe1435584c30676)))) (q (q (q (w 0x1084607814715a2 0x16944d185d71366 0x139c0ee85cb018e 0x8b22e5c9c1070b) (w 0x2d8c1ea8ae70086 0x17240e787cb0f26 0x10845684043855e 0x1a4426c48b38bae)) (q (w 0xff40828071093e 0x339c4c98b7909fa 0x175c2108c330676 0x182a49bc6ab0d9a) (w 0x182e16b8351073a 0x2b5a49ec4af18e9 0x182435a880b13f6 0x3a54297884e92ff))) (q (q (w 0x388a427c6bd06d6 0xcea51cc35d01aa 0x1fec4cc4a618d56 0x25840cb88b91ba6) (w 0x1fee18d89a9063e 0x15ec49b880b174d 0x175c2108ad10086 0x1af44d487fb1332)) (q (w 0xc7c0ae8961039e 0x26f448985c90636 0x139c1c285cb1372 0x10e0ee85a504de) (w 0x31bc2698c751075 0x29c43e58b4b10ea 0xc345bc835f05de 0x3744cc8e9d0842))))) (q (q (q (q (w 0x252402181cf0ba6 0xbba137c1dd1372 0xe1606e8b4b146e 0x2582137c26f1351) (w 0x9be4a4826f063e 0x9bc124c2491225 0x42137c9490b66 0x42273cb9f1682)) (q (w 0x1a6408583e715ba 0x33f46e8892b0d2a 0x2c0068735099e 0x14f429b80108b97) (w 0x71c1c288708ff7 0x14840a7814d0082 0x15bc264840f0022 0x139c0d6807b0ff6))) (q (q (w 0x23d43228ca5085e 0x1a5434b86990b6e 0x172c4ae835f1cb6 0x87400586cd03ba) (w 0x174c39a831b02ba 0x1ee189831f0086 0x21443b88a111125 0x2df42b985230e06)) (q (w 0x5364ae835f0366 0x63455d83a91169 0x13542b785770a46 0x1a5c47a8ca5029a) (w 0x1b9c0778d1b020a 0xc6c0ae895d06be 0x265c02185d30e6a 0x87465a8384829b)))) (q (q (q (w 0x57459a835f10e6 0x24ac0858cf5029f 0xc4c03d814d099e 0x1cd40ee831b063e) (w 0x2c00680430ba6 0x1b1468d810c80f7 0xcaa0a6c00b001a 0x874207c655003a)) (q (w 0x172e2678ce089cf 0x174c03d814d09cd 0x396a03dc6b70086 0x10c03d80350d82) (w 0x53672d804280f7 0x23d44888421121d 0xc84189814d0d2e 0x1ee021807b0ba6))) (q (q (w 0x1a6408680e71289 0x34021807b1cb6 0xc94207407b8016 0x28a44a2410d8652) (w 0x2aec52485230a8a 0xd7c45683a9032e 0x43441b893f01fa 0xfb40ae8d8f006a)) (q (w 0x346c34b86c50d82 0x1cd435d807b128e 0x252c13780430ba6 0xea445b410d83ba) (w 0x372c4af895b1576 0x53a0a6c52301f6 0x53408587fd0352 0xc6c6fa856f031a)))))))) (q (q (q (q (q (q (w 0x133c190831f0e6a 0x472085c05b085e 0x2d2458388510ee2 0x6b4663895f0c0e) (w 0x112c02f80770156 0x115c2878415031a 0x42c41a80fb0aba 0x574077842f099e)) (q (w 0xc8418f87350636 0x2012055c6e700b6 0x191405580ff0842 0x23d42db803500b6) (w 0x77434b86b30d82 0x10c2e9807b0d9a 0x10c39a8d0f0626 0x2aaa03dc26f021a))) (q (q (w 0x1eb45a485230c0e 0x29c43ab87cb10a2 0x2ae1af86e7099e 0xbba085c0dd02b9) (w 0xd7c055810b196a 0x7742e98b3502ba 0x33f43598dbd006a 0xc6c4cb80430e6a)) (q (w 0x1e32085c32104de 0x37445a810d832e 0x25742a2835f029b 0xd419d850111c6) (w 0x346c62486990d66 0x574366807b0216 0x10c2e9826f0636 0xcec4a3410b863e)))) (q (q (q (w 0x42c03d8cfd0d32 0x251413780430e6a 0x24b419d40438216 0x11243358c9280f7) (w 0x20fc14880510217 0x15fc021830316e2 0x77629f8eb8829f 0x2c5a137c7371a1d)) (q (w 0x182435a880b13f6 0x18241b58c3c881f 0xe644f2442f8d7a 0x7c45058c1c8733) (w 0x1b9c3d68ab3108a 0x1576193815c89cf 0x317a322c71d1401 0xe8462f46b3831a))) (q (q (w 0x1e361d1874e8e6f 0xfce29b853d07e5 0x3bc3928ac50735 0xe8c27e85030a8a) (w 0x1b3421080e90c6a 0x1ffc6e7483f8086 0x166c01c81e905fe 0x17342bf86c31972)) (q (w 0x22941228ad48073 0xc0c36688430072 0x17342bf86c30086 0x3a045bf814e8073) (w 0x15fc02183030d9a 0xcaa17fcd110b9a 0x10c1818e5b0d8a 0x2a3c31f8bca8fff))))) (q (q (q (q (w 0xabc18180030746 0x222418548a58b92 0x22261818003060e 0x4429d8e190add) (w 0x13fc28084270d4e 0x20e4617442790da 0x14ec00880170036 0x23d65aa8cde9073)) (q (w 0x10a496cbb11779 0x3bc4ef49378746 0x8424adc50301d2 0x277e021830314c2) (w 0x200a4f2c4c70895 0x63453c817d06f6 0x1f246ac8a551172 0x286c4e08b21055e))) (q (q (w 0x16fc3628cfd0e56 0x277c07786ad0502 0x84435584fd0a8a 0x108419380430606) (w 0x1cac489838d0d9a 0x5f619386c519fa 0x2c84157819d1495 0x286c4e088970746)) (q (w 0x13f42a2817d1226 0x10844ef86ab01de 0xc9c02183030422 0x1b1467e872b0d9a) (w 0x33f439589a90b7e 0x1f6c22a417d8d8a 0x53c494445598c6 0x2544444414f8bae)))) (q (q (q (w 0x2a3c1b187db8f7e 0x17d4428890303a2 0x15ec45286090b92 0xc0a78ad11356) (w 0x1adc4d785d70606 0xe8c48889b3055e 0x305c40f41d18086 0x1efc3cc8bd9156a)) (q (w 0x97c428890306c6 0x229430485c90bea 0x1adc4d783030006 0xabc0e288950746) (w 0x6341a78b3c84bf 0x356452a889f116e 0x62a401c3a3055e 0xc2c45b80ef0256))) (q (q (w 0x7c4147828d0e86 0x1c842a286350b6e 0x1f244fc8a0b13e2 0x37e41fc8dcb1006) (w 0x97c4d5857f05fe 0x74454d842506f6 0x1b9c1d181c5112a 0x244472d89b3055e)) (q (w 0x10c47289a912be 0x175c1928cfd064e 0x5f44db86cd0d8a 0x1fec6e583f88317) (w 0x97e5848c7483a3 0x2faa0c5c18b02b9 0x31da1fcc4c3096e 0x24aa0a7c5d7029e)))))) (q (q (q (w 0x155c39f883b0972 0x256a25cc10301fa 0x53c42e866b0f7e 0x175c39f8691148e) (w 0x22e41d0830d0a8a 0x84435584fd0972 0x277c36684210606 0x2ca1d0c04312c2)) (q (w 0xa5e4478651052e 0x2b8457d828f0165 0x13c03b829701d2 0x264c224814f0906) (w 0x13942b1856704be 0x13f41d08e5b181e 0x84421089df0d56 0x10c181817d0316))) (w 0x175c1928cfd064e 0x53e0ae86cd0d8a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,8302034746649542385821),(3,13134550210372281212969),(4,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,136905372475504),(16,287235942837641611328084156457),(18,4501500985682296234013),(20,4612194981814492127285),(21,4990069519723467428909853051265186),(22,7674638256168252850309),(26,138555177050236),(28,2810232856133837447753577196046733740069879965),(29,70124191552762044386263176),(33,16711999542),(35,13208337187768711176199),(36,107598678099293235598630980),(37,37783101291044113333452865),(42,113260906021007),(43,8486484176836352336015),(55,5131994374424140835061297017135237),(61,4706091021332848757699277539786884),(62,12080873621),(64,76472860093842898354847876),(66,262466260059102798556430442500),(71,71334740861516989435453573),(72,130302598054029),(73,389300641935207681905832873525591345864708),(74,38365811920806453636391324482660539411576364630033),(76,114852565098911132782436397),(80,68009715161149554038136982),(85,51346624230808135353569144614829957173),(86,67132261031769992436841700808414363654),(88,62870636590030026458628232),(90,62569327548896197049720968),(92,6247616059698279057990599152410644),(94,129660319644891343849947155),(95,5050894465311373055375357649281173),(96,1153060607929073883),(98,127008962437301),(99,1966243),(101,1139537164662710374),(103,32038969451239472898416646),(104,139103321989303),(105,37782732189509659102978096),(108,93997782959210404992401449),(115,571996308160244828024461213830),(116,1071984270166769830),(117,36876406930837838443765801),(118,13208364209366676987945),(133,77682302498852785398071432),(134,35062317049477068147122196),(135,89464347758918368374218773),(148,1270082716897075218),(150,67102393593621030745907342),(152,262470492037476332791379714052),(153,66195809909387146512580765),(154,86871082803233),(155,1103503968926580886),(156,238048629981215),(157,76472860093845647872565441),(159,111225344864159681416273961),(160,16711688304),(162,708130115659372115451963482134),(163,70125999540869394259697826),(166,60452120674327989137670197),(167,136904701452340),(168,105563720646689),(169,175926223011871),(170,999917328669073543),(171,4888610422728648514998616997470353),(172,633901168695811224612172914893),(174,1474612),(175,4501428928088258117663),(183,1135039063399170237),(187,74356280566225577106915463),(188,8560329699926614810760),(189,5111783782270090635733466593288245),(193,549707643026093256057979797638),(200,389300641935232441916208542080267184160785),(207,11806479192864413949969),(218,11474771087354705494054),(219,9445818460808271995045),(220,9445818456958974550161),(221,9335137996365679403184),(222,9445872500153832145056),(223,940931148534693700615275003949),(224,76473634987712128990503090),(225,1441214007528095761),(226,562985691240595485),(232,68010231742054406217244806),(235,59156568563266547544185103954687098884),(236,10773348923201055662084),(237,6004316231099598000573751083728900),(238,9445872500154033217681),(242,131951194325124),(243,8560320688878599348357),(245,810742502202318980),(246,1026929028479910053),(247,1026919682631049348),(256,10846928735012546469897),(257,3800452653286959759407),(258,633901773675297423283573186764),(263,8707894651364148945029),(264,75264155684704446714396840),(266,819750800968704134),(267,1035923583082487942),(268,1035927981128999046),(269,1035927981531652230),(279,943345372953688209717109497897),(280,126455716831369),(281,37783101291024319036784671),(283,73753182904656193364828329),(284,9187519006128850935945),(286,279808000370424893023302664236),(289,307041168638452088749129244700),(291,170427993702431),(292,136904230486056),(293,262463237744594295481530769412),(296,13245325257006199382081),(298,37783101291024319976538160),(299,102266259734690),(302,20771662175345689966629207120894263316),(303,8560302679977648242821),(305,111225344864159680141066285),(307,11437445226701668032534),(308,8855301950424768430248),(311,1121530463808970945),(313,8560329705974398378119),(314,138554371768461),(316,10957829906074121445417),(317,136902150684724),(318,819742003734659205),(319,9445872497405053116589),(320,75264155698215245596508328),(322,37783101291044110716018729),(323,1071983720276877513),(329,4280140074941199900727),(334,1441187618040913952),(340,1441220604597739537),(346,463926290647785513),(350,633898146602654646518383493313),(353,869296994543485073),(354,72543851180095351255351428),(358,557133471090570215878402940969),(360,15237519568273140015145),(370,34156139369251539911999505),(375,1387141674136010772),(376,37783101291044111051563044),(379,14130714927699797540944),(380,62871706577752443885592712),(383,75264487748623468204507304),(386,8523413693780588830886),(390,16913473660),(391,563009331411722271),(392,7708078258235046549356053585633300),(395,12953509940),(410,1396149423549374486),(411,1040457422434017446),(413,1040449725517078678),(414,1878034033922203674),(415,732933046702085125954817277960),(417,711654507393851420),(418,549705528586604144961552375943),(419,40878629220687649552298099707510833302),(420,11806767449630455439392),(421,9335178538108174377117),(422,10330316304961767612424),(432,14905446628856040898589),(435,11363433064927097757716),(438,14020088508101261893661),(439,262462633392378466706752110620),(440,11363649248705133256724),(441,307041168527758110209454997532),(442,9003096602489420095689),(443,9445746393866841956512),(445,1080963426908545158),(448,138003139313814),(449,8560226111637157126277),(450,2398346974699693834257),(453,77380587593326032837787810),(455,1139514621251829917),(456,76473782561664169112469697),(458,11806208971389683367967),(460,4611978784842451255318),(461,1396151622304178198),(463,14905446628856175190060),(466,1441187618040832017),(470,210021686665247),(474,262462633466165444101101944862),(475,9445746396065931976861),(476,8781690632659889864870),(478,860288145685758111),(480,1842008532686258180),(481,3800484172986658922518),(482,1035950524204638342),(484,2292184663457153335725910523191327),(485,51177428023221085793892452638474272774),(487,4564091872093458728512109260570781),(492,8781695141207789461705),(493,1720497661390209086),(495,563009330606391325),(497,626467786025548770678129852580),(499,9224385467181551575197),(500,16107708528),(502,75264192600716641195188359),(503,30225949706235848704466948),(504,72845344589573134576918664),(505,343045172178530189379176603291717398495389),(506,9076622340864584368191),(507,887298196832829572),(508,8302016732800520552512),(509,950348591616016516),(510,124804368744580),(514,1459221259950268420),(518,53337808919304938368753045164637028372),(519,126035128889807458127282244),(520,141304224751830),(521,125357748953220),(522,125358017388676),(524,179225630400518),(526,4612172452821238980628),(527,8560226112736668483719),(531,23386847576440456187511551665530698380778331717782),(532,2535576056092209226105308012036140),(533,1080969473349263401),(534,732933046185684400274856550438),(535,63145550647121569770728624058783793181),(536,1035941177416278150),(537,1035945575865442438),(543,74357535124984168784773257),(546,604184865318429934631098302600),(550,1612350795918647366),(551,9445746396615486472337),(552,15053020595190753755202),(554,4706026644217794445646830953971857),(556,1085491220019945617),(557,623997043734132916113422647446),(559,10920981455571303841809),(560,80273342496881),(561,604186074354943536044875022504),(562,119860593524899),(564,517249969098023308741178281742587857846316),(568,3969690555134157295794631275832246199942234148),(574,9187577559522687508681),(575,633898146455049163783311794345),(584,13577312604388730724400),(586,13577312604388730724423),(590,1035942826683719814),(595,76473450493253093336817872),(597,9445872506202488275101),(598,71939388270291888180371598),(602,7933050311282644934790),(605,9003056068993060839629),(607,1153045214564819104),(608,72845418376549429549342860),(610,8892375591354986168456),(614,131407076245681),(619,1153060607929049303),(626,609136625549353933923866296488),(627,334876401347877415732779605882843699798066),(629,126035018222850515680141362),(639,122060220711062),(642,1013428127551529110),(643,115154243070420634778779670),(645,210015110414430),(646,126035018123768025208995866),(647,1153045214363517088),(648,1878069770399211546),(649,9445746393866841890961),(650,8892375602350102446216),(651,16980549846),(652,2535581007550171806211996372992020),(654,287230501269325153310247092244),(655,123617277219031559224901678),(677,32040039506528530462162974),(686,16711491636),(690,563001634159239199),(693,37783433323410446352719904),(704,7932955736241568268438),(709,1396149973305188390),(711,13134550210374361489413),(712,124523971655826516107239465),(718,1062977070777794724),(721,51509734935509093791522631834990166022),(729,16711606324),(730,12581242467601325924372),(732,76473745654667421699965096),(734,1616852743728062486),(735,139104932995303),(741,633898146455049152787792527496),(762,37783101282017120587538480),(764,8486484173537817460935),(765,586852192503846489082196140073),(766,876598),(767,277331515939669825596911108140),(768,13577312604388663361577),(769,210014103412795),(770,13577312602189103489072),(773,3726535069304258691113),(779,77380144848956864352297136),(780,169328817692725),(781,37480722248663321169739820),(784,564558692109422070631152033820),(786,9445746393866841620625),(789,77380587570808036982833302),(790,9335097462319832735945),(791,134705074331846),(792,1135039063399170220),(793,1135037413527748780),(796,71334740861516989099909265),(797,108203030288100962167283753),(802,4237311749177297981555786200275051154778791982),(804,8892407117650882560162),(805,8301967182756440096913),(806,131957436235982),(807,131957436235950),(809,131407076245678),(812,28226644333603380128580942163932286717906540470316),(819,1711436585125765173),(820,9187550532427432140998),(822,9076811512392852299977),(826,257522660409538627833044402184),(833,9076811512392852275335),(857,48661662595474572460834838),(868,7932969247040450379935),(874,1108009218089869447),(879,8302034753246343700625),(885,14020088509751603200059),(887,9335137992517187403981),(888,77380587593332631719485585),(891,633901471333153050184327495877),(892,1121521663822561344),(898,1711436585126035516),(900,37783212016539602115731488),(901,8302025743298309906577),(902,1108007568553951367),(908,1153060608667254972),(909,7674750867053080780933),(910,14020088513050473570349),(915,1080982120351064196),(920,76473450452700903064961188),(923,19647258425752038678978582),(928,1751936540138848260),(929,170427993604127),(930,13208377720165559099433),(931,1787965337157812228),(932,9187541525778134745284),(933,1823994134176776196),(934,7932955736241568268447),(935,309519164374105167747145441300),(936,126035128903311657187844116),(937,1391681012119601212),(938,3514653),(939,3547445),(940,1860038327513047078),(941,208915598770267),(942,11474122529421113065480),(943,3481873),(944,126033542186047456325828627),(945,1751958533056086060),(946,1769972931565568044),(949,3449113),(951,3514649),(952,3547417),(954,77380587629366377950445736),(955,3318043),(956,3416349),(957,5132006767728730303081102806540434),(958,262470492037476332793191841836),(959,3383583),(960,549700692145365843257385468049),(961,3514655),(962,3547423),(964,3252517),(965,111225344864161882050388047),(966,37783101119884784887570452),(967,3252519),(970,3449129),(971,3481897),(972,3547433),(973,1139547611433148648),(974,307041169708493860410606764060),(975,1783483730447679532),(976,14942340130748496445506),(977,1819512527466643500),(978,1842030525603495980),(979,1040453574143393993),(981,72845455256526777952116878),(982,1711436585662906428),(985,115154169283443240294711316),(986,2924855),(988,7932987261437885997188),(991,3547447),(992,15385134050509878386741),(993,4259612494375747470105333765986047986839797804),(994,114852565098911131977130029),(995,338961119141196149875543491956098582216817),(1000,3547457),(1001,9297978754048064987190),(1003,37783101318059662709923844),(1005,589387837104115809898497185168511786622980),(1007,3252551),(1008,3318087),(1010,8744801651410163278022),(1011,274854729056031379332627185694),(1012,14610298737421724516418),(1013,1139547611097202752),(1014,3318109),(1015,517249969382001810154369715882618668826668),(1016,117658213589013),(1018,3416405),(1019,3449173),(1020,3514709),(1021,1013431426018943109),(1022,756685010740740136),(1023,9187564043226247069864),(1024,1026900988382969956),(1026,109960961769604),(1027,864771401797632064),(1029,3416421),(1030,3449189),(1031,3481957),(1032,13171497736768433192980),(1034,33249260523574189116170278),(1036,3449191),(1037,3481959),(1039,2150098843603716459575852614696964),(1040,2271899778577775274351287710793772),(1041,4316961487351297048608),(1042,1134987379439861884),(1045,3023157),(1046,3481969),(1047,37783433282871452972195881),(1049,15237560107816880586802),(1050,117657543164036),(1051,819735405523927094),(1052,76472860120873842840051777),(1053,123155101302916),(1054,37783211800349227144708125),(1055,5050894465310893480573382517334069),(1056,8458398706495535807934369781587988),(1057,343045504566678581970258927178231936630952),(1059,15790975927630359339028),(1060,51177428023221085793878941840464576518),(1063,940872212773717115896447926301),(1065,1121528813736173783),(1066,589388335463103144206827516689917627498502),(1071,702640711069343772),(1073,136354073264332),(1075,8043748803320638677191),(1078,8523395679379461947524),(1079,32038858784290777862602780),(1085,2150190453584401461496005454520324),(1088,160950945486629979074735554577),(1090,1121518367436062918),(1092,767554863178799545422083964932),(1096,8560320688878599078021),(1103,11806425149670295044137),(1106,940872212958193563833603645481),(1107,4237311749177358841163997548140120247428825132),(1109,633901772974204042796395135135),(1113,75264487748622920126750921),(1123,1400688211173105726),(1125,59485184138906111196473273614839693356),(1126,2352920464969080453205648971374612),(1127,8301940153461960220805),(1128,169329153237045),(1129,138554573168781),(1130,8892362091551219843205),(1131,72241878047169870420320452),(1132,4611978781543446609949),(1133,2150190453584401461496005454520357),(1134,4612194980714644938793),(1135,125359158239381),(1137,9187491976835109216406),(1139,9445872508951535780027),(1141,9445872500154502996125),(1142,11474383777786751598630),(1143,9335178524913699397813),(1144,14020088513050473963580),(1145,15053034108739421585474),(1146,616567892599445576903825137828),(1147,11363716799951167463444),(1148,14020088513049668231213),(1149,8523395679379462021252),(1150,10551960984264655495182),(1152,74357977846845786440712392),(1153,4612208495362153340976),(1154,1139534415615672526),(1158,8892344063958369771656),(1165,14020088509751603486811),(1169,115465624150917801633890374),(1170,16711688244),(1171,67103315957858958371430554),(1172,1121527164602982598),(1174,74357498236005668173193351),(1175,9187519003930767466689),(1176,9445854496202495410278),(1177,4706076166052303528145285402607748),(1178,42540184500305487750577539494706733216),(1179,136904700338239),(1180,68010010372119423368839315),(1181,8302003219252859297927),(1182,1044945627757191249),(1184,1117003217700716560),(1185,77380144799410672321093833),(1204,1720443784716410974),(1209,9445818456959444811983),(1211,7464233777429549245094465548714012),(1213,11806425149670295044141),(1215,126035128889807458127020068),(1217,93394057986749173678776356),(1218,589329584920792348176835461254),(1219,132506654941347),(1220,9445854496202495098944),(1222,2150190453584585897409895756611588),(1224,136349240836228),(1226,1787965339640979460),(1232,626471413245747492230952173737),(1240,1819512527936544812),(1247,15237519568823499931710),(1253,1108020213407473814),(1258,59487942833847847839469779504709042279),(1265,8892402629996791210129),(1266,8560212598638916018312),(1267,13208422760010325221414),(1271,11474167580812160262173),(1272,210015110283326),(1273,1720443783440949279),(1274,287236245327382478658266857508),(1275,169328817659957),(1276,3383607),(1277,3416445),(1278,7564052382712138514580),(1279,1720442135448969278),(1281,1085469776657268881),(1282,1720545488266518559),(1283,68009604521225754697244822),(1284,1396149973036736534),(1285,3383679),(1286,3137917),(1287,563001634629001245),(1288,1261043631737978888),(1289,4612194981816908087344),(1290,2535603292889062664220725840937040),(1291,11363716799950764785693),(1292,16443154556),(1293,141304224751680),(1294,141303955292224),(1295,8523395679381877997679),(1296,13208364209916567396422),(1297,136350246895646),(1298,11363685274753373151252),(1299,3121473),(1300,9445818456959444811977),(1301,257522057164172478927826354196),(1302,4612194980714175078429),(1303,609140252142259762632718696595),(1304,76171182104311845520310405),(1305,2548021),(1306,1013429776953180305),(1308,4169419059958408093725),(1309,160950945671151468505186172948),(1310,41875631369449486008200257408884637864),(1311,126035128867289459990233148),(1312,210015110414398),(1313,999917328266420359),(1314,31133566403653505653219348),(1315,1720443783441031223),(1316,287230501269325153310246961172),(1318,37783101291024319976439840),(1319,4501500985682430394400),(1320,309521886228302928163606331430),(1321,2629943),(1322,1441187618577842208),(1323,36876296250373396186456102),(1324,169328482099236),(1325,76473450466227645402628272),(1326,4612172442924828983328),(1327,4612235516959917514783),(1329,7933005284632488460420),(1330,9150490364358582894632),(1331,9445872506202152771745),(1332,67103463518288104782012558),(1334,1720437186975481918),(1335,1044947826982305928),(1336,3416373),(1337,9445872508950931939516),(1338,9445872508949925167261),(1339,262470492037476332793527459884),(1341,4058707070319363227680),(1342,279804976653788186213557207060),(1343,7261635009754919340917610303512674),(1344,1153058410315161801),(1345,3383655),(1346,15237519568823500128294),(1348,210013029646387),(1349,9445746396616157946057),(1350,141304224751816),(1351,37783101322570960462135344),(1352,131407076188334),(1353,8855419053362740609158),(1354,1139547610023682263),(1355,1153060608667254963),(1356,15237506058024618049606),(1358,3468280652822214918176),(1359,3121461),(1360,11400650854583918886972),(1361,309521886338902304169849552916),(1362,37783211921949166198513696),(1363,35061247115800046077214740),(1366,1044949476249731081),(1367,5192923323600253524790751226568840),(1368,138555311251631),(1370,1396151622304153638),(1371,549495783079452719),(1372,9076883578784056991945),(1373,37783211921949166332772384),(1374,2531625),(1375,257511175503540295367743766536),(1376,2398324455052759318560),(1379,4501428926438655279142),(1381,881448370989392170525762625604),(1382,623995533130310267332200071364),(1383,1139514621721690274),(1384,616566683673625961724894585030),(1385,9445746393866707402911),(1388,1139531116677685405),(1389,8560320688878868045960),(1390,9445746390018416697501),(1391,1396149973036736550),(1393,8560226109437798129797),(1394,108202698242201282962071559),(1396,1711436585461653596),(1397,1396151622304178214),(1398,519971729674304447843774417452243958054956),(1399,13134545706772720951337),(1400,170427993727007),(1401,8855464076159572877366),(1402,37782326356633689086279712),(1403,287221736446443471758726266900),(1404,633901471333153050184327495884),(1406,309521886338974364513270726688),(1407,37783433354935644281241632),(1408,71939277553794800009076881),(1409,8302025743298712903840),(1410,8117414155484147056661),(1411,12080873493),(1413,1080989268317282413),(1414,302206466937805720125092042900195741319176),(1416,8892402627796626964589),(1417,34155991790803048599052326),(1420,851279847053607069),(1421,13423050773),(1422,1400686561704026167),(1423,169328347856932),(1424,1860038327513047062),(1426,11437445230550092947487),(1427,5192920853160968408155732638793927),(1429,72543150154257864512987270),(1430,4949482415780776796520441406890021),(1431,8302025743298779676831),(1433,1396151622304055327),(1434,136903559479350),(1435,1108005919286091926),(1436,15385147574505182167132),(1437,10920981455571303825425),(1439,229256563433501),(1441,8892371100951109099721),(1442,76473745654672370307825840),(1444,14020088513050138124341),(1445,1441187618913329169),(1446,7084252354570109820981),(1447,37781330218940160975044630),(1448,37783101313563761341874224),(1449,19647332212727234408218646),(1452,8560226109437798293637),(1453,1441220604597764125),(1454,37783101322570959992520752),(1455,1441240395807178812),(1456,107598678076773038303895588),(1457,11806425149670160670752),(1458,9445818464106941358256),(1459,100066027552789),(1460,62870599741582824055120008),(1461,1720442135448969310),(1462,2150128559605231334346751075393563),(1463,3137895),(1465,1040455223410835663),(1466,1108009218089869510),(1467,126034501659974902867107860),(1468,118210789040275),(1469,1117010917370028164),(1470,109960826789897),(1472,33551491928950896100589612),(1473,279807698323500495343442247728),(1474,14020088509750731038780),(1475,8620628266417277851149370780999721),(1476,4612194981816907989030),(1477,122060220711091),(1480,9445872500153832251552),(1482,703177750965524787600768081940),(1483,114852565098911131373150253),(1484,9445746393866908729503),(1485,9445818456958974943392),(1487,9445746396066401747101),(1488,3984960646211910934569),(1489,15237906878391454023718),(1490,9113547359708362563741),(1492,107601666485341776404848676),(1494,9445872513900143747260),(1495,13208377720715449483302),(1496,9076843046387410083975),(1497,73753035317191151377784965),(1498,1387177408264028189),(1499,77380144857962415681773744),(1500,14020088513050674954269),(1501,4169428083101386858537),(1503,1080943079768596521),(1504,73753035317191153861034117),(1505,66497856797758229383905413),(1506,1013429776953188487),(1507,1080973871395774505),(1510,72846082454832482526281868),(1511,9298280544162104180776),(1513,77380587570812985120686244),(1514,122060220211335),(1515,968373436358566035),(1516,170428463505427),(1517,136352395337782),(1518,1117018059497611305),(1519,77380587498728999716487330),(1520,108202698242201285109932073),(1521,108202698242202934377373737),(1522,1117015317564457119),(1523,74962477582580656228262038),(1524,886440029462153668465804509285),(1526,4169428086949476229161),(1527,62871559003799854209179781),(1528,1040455223410417811),(1529,1396149973036711967),(1530,115758115495227372037423126),(1531,633901773896676362166604251298),(1532,9187577559522687508649),(1533,1711436585461653564),(1534,14020088509750529499195),(1535,227057540644958),(1536,1117010915759415428),(1537,14094753691269427855407),(1538,1441214007528054801),(1539,63144577356414825140697486813760495636),(1541,72846562344937562421198993),(1542,1085493418036633764),(1543,1040455223679312073),(1545,108312969494662),(1546,9445872508951536099516),(1547,10920940921525859852293),(1548,11474343214599618478097),(1549,10367538570177045381128),(1551,118210788769887),(1552,118207567093831),(1553,1720442135247331383),(1554,210014103388219),(1555,1396146124410372127),(1556,8043748802220925706402),(1557,14905446628855839596585),(1559,119861130412236),(1560,9150584977888808198276),(1561,968389382095954055),(1562,8560316192426267582662),(1563,4501428928088392564768),(1564,1080983771162443888),(1565,4612194981816908169281),(1567,13208332683068297371689),(1568,1013429776952729733),(1569,122060219670551),(1570,62871780459304331032797317),(1572,1139547611097530583),(1573,2941239),(1574,1616826354777866278),(1575,210560637919251),(1576,227056533618739),(1578,9335174030109158318237),(1580,1400637077774827528),(1582,1135012671898681519),(1583,19647332235249081641074710),(1585,1044947826981871749),(1588,8560257638483815964807),(1589,8560316181430479683716),(1590,609136625549358428175966994566),(1593,15436906723),(1594,1044949476249747589),(1595,8560316185279173566662),(1596,255035295425001063863829135382),(1597,93091014645392451370721300),(1598,923348437818286213),(1599,114852565098911132782657613),(1600,34155954888290109269286934),(1601,8892371098751414640836),(1602,999917328266616967),(1603,1720497661390233703),(1604,72845455265533977341075596),(1606,13245271187419505696800),(1607,1044949476249239623),(1608,117658347823127),(1610,10957861432924002074662),(1611,1396151622304153631),(1612,108210888628098510292271182),(1613,421967749342159459622661963987299036446724),(1615,9187491976835109413023),(1616,13208337187768711651407),(1617,77380587539282836839481501),(1619,623995533130310267332200112324),(1620,9445746389468392456351),(1622,76473782561672966145056988),(1623,9445872513900143747292),(1624,1787965338030366724),(1625,2398355985748044693536),(1626,1026938374059368485),(1627,34155954888307702126534694),(1628,1121526065091354820),(1629,6678478045741919027240),(1630,123159933731020),(1631,9445872502353862172860),(1633,36876406948852789460844624),(1635,77380144848956865694474416),(1636,1445707161794961430),(1637,107598678099293235598630948),(1638,9445818456959444656288),(1639,15680227915793647288358),(1640,67103426737414140121596054),(1641,1396151622304153622),(1642,8781695141208057897161),(1643,4612194980714980483113),(1644,8744801638765309755528),(1645,9187491980684071280797),(1646,1387177409069375541),(1649,5111771407403501709985382783303876),(1650,1044945619904946245),(1652,1022632168259496368033604354070),(1653,9335178538108174434461),(1654,1607818055877165076),(1655,2941237),(1656,1108003719927685270),(1657,1153058410180968679),(1659,9445746389465640984721),(1660,302092432050332777926875299860),(1661,11806208975237504294929),(1662,1153058410180960457),(1663,1396149973036736543),(1664,12544781373949824614420),(1665,15348159470078624301064),(1666,9187518998432538239112),(1667,14130701413602044952646),(1668,886439425257561279649062641747),(1672,140754200355045),(1673,9445872500154972758173),(1674,122060220588179),(1675,11363649242107862130708),(1676,20771398479259925572409333558976823340),(1677,9187577559523157352663),(1678,864795044384989340),(1680,1067476821644779680),(1681,19647258425752038611853334),(1682,9335137996365948010660),(1684,96718677764131257546350633),(1685,1153045214430625887),(1686,1387144422915194909),(1687,1616828004045307942),(1688,11363757332347545362452),(1689,8855513641600037798089),(1691,1013428127148531847),(1692,8302034745000006516893),(1694,1441187618913443871),(1695,11363649245956354154516),(1696,8117288054694580748349),(1697,9003051565391755419781),(1698,8302025738900263403679),(1699,9335137994716411928752),(1701,14020088509751603241019),(1702,8781695141207319584934),(1703,11437445230550093045801),(1704,1720443784716410942),(1705,1445724207446810686),(1706,4612194981816908103728),(1707,63473172402018691619650015179443634207),(1708,175926222913567),(1709,107598678058756990325727277),(1710,309519165997544756919495245870),(1711,8117414157133615939717),(1712,77380587593335930254500013),(1714,11363487112520941248532),(1715,14610384314611744227394),(1716,1139536064882180124),(1717,139103053611036),(1718,9335137994714801275044),(1719,3991983132392807325053001755931206494487461892),(1720,487302628465918862920328353238210247467012),(1721,15975497418159247663142),(1722,108202919607636518030991401),(1723,1720437186975219763),(1725,981897982156128310),(1729,8523332621290513662121),(1731,9003096601389706879145),(1732,981897982156013608),(1733,107598678076772488547999780),(1736,14905446628856040955950),(1737,6198808639032118452264),(1738,131953475846165),(1740,596747854320938922644857962632),(1741,1013398437381013534),(1743,77380144857960215047700649),(1744,1720442135448633391),(1746,13577312604388730609711),(1747,93098061459255695694430212),(1748,1116993323573371012),(1750,16644276245),(1751,1112516666678870180),(1753,1117016417478754461),(1754,1117016417277452433),(1756,1117016417612955807),(1757,77380144848943670346776751),(1758,1139547610426384585),(1759,77380587539285585618550941),(1761,13208891131072969490470),(1762,8560316184729215893636),(1763,3023169),(1764,108203030288100962167349295),(1765,1013431426018943123),(1766,1720442132025958439),(1769,7932964741790884421783),(1770,36876296250373398803701807),(1771,9150301219222755262596),(1772,9150598490336890831049),(1773,13577744987886713684072),(1774,309517049787010571166598676524),(1775,5192893615759873448193380253745328),(1776,911158025127196121707256872997),(1777,33248928320056223494045713),(1778,1139547060267884750),(1779,14093821435703147896863),(1780,1139535514053419196),(1781,3800484172986658922516),(1782,1121524412534521910),(1783,5192923324204937773005101417627688),(1785,8302034753246813462673),(1786,9187564039927510933664),(1787,851279296895164548),(1788,8560320698774204096645),(1790,3800484178484351377449),(1792,8560329707621518287023),(1793,74357793388417197140197542),(1794,119860593524936),(1795,16175145191),(1797,77380144848956864553672879),(1798,123155771826209),(1801,279807698323486957053413761044),(1802,13577871053491706396720),(1803,819741997962616886),(1805,1387144423049437213),(1806,34155954888307702462160927),(1807,9335083938325132976273),(1808,37783101291024319976538153),(1811,9187509983536231809157),(1812,623997044435194768654966980800),(1813,92369446043669),(1815,77379554490089513927573649),(1816,945894393044345653132953894950),(1817,15089945617330784911409),(1819,9445746396616425996447),(1822,1396198901975277621),(1823,8560302670631463428232),(1825,74357461319989076585472166),(1826,8301899612812734611484),(1827,981897982156251268),(1828,1080989268317118505),(1829,1396151622304178207),(1830,7674732831760427630725),(1831,1396146124611772457),(1832,756683909819277361),(1833,62870046294216368882516103),(1834,257509664014224383754369138696),(1835,7084369465202650300469),(1836,8892375592454497812616),(1837,1121530463808970977),(1839,1080990367828746281),(1840,1080990367829262441),(1842,42540427859474805082888178847107416081),(1843,2854839787724705391035535288844856809094455316),(1844,15089733899766565249030),(1847,65894242622850079749456006),(1848,1013431426018992285),(1849,1044949476249731207),(1850,37783101313557161721536541),(1851,9445872508950931792053),(1852,819747495520755752),(1856,609138438975003871658447847592),(1857,4612194981816908365865),(1858,14130768977492395434037),(1859,4612235516959112183837),(1860,210014103363639),(1861,14020088508101865996339),(1863,9445746393866908999839),(1866,1387177408263913501),(1867,1108009218089869462),(1868,9187564039927511089359),(1869,77682376308364121004867720),(1870,1139547611097391305),(1871,35061247124809994245414941),(1872,562985691240636445),(1874,37783101291024319842279472),(1876,37783211921949166198325279),(1877,37783101282033065653624863),(1878,37783211921949164319268893),(1879,4612208471720438521885),(1881,2535581008456939921856172757729324),(1882,105565197238327),(1883,9445746393866908721297),(1886,4612194984563271082013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c25b8bc51cdd 0x10945d8844682fb 0x24246c989208317 0x257c1b28894852f) (w 0x109600b8a928743 0x12e608e8b210ecd 0x26622dbc6c51c51 0x26544444651829e)) (q (w 0xd8c3ed88508d23 0x17d44528903151e 0x1aec18180030746 0x28d42bb47db855e) (w 0x305a401c1ad173e 0x1f6c428888f8f32 0x266c0218b0b114a 0x1f6e4d182af133e))) (q (q (w 0x15143e480f71641 0x69c2b78a55116a 0x38140de847b031a 0xd2c38c86a716e6) (w 0x1cac021853f071a 0x325c45a434b952a 0xe8c2a285531512 0x8843068b60914b)) (q (w 0x2d4c4448a11060e 0x2294213892b81de 0x202c3ca876b182e 0x1f2c3e689f91416) (w 0x224c0ce8a550f92 0x10c36683a30696 0x1aec4cf80c70d8a 0x1cac4d182af1336)))) (q (q (q (w 0x265c3ed830d152a 0x372c29b84248697 0x6c21244278a7a 0x113e0d6844e884b) (w 0x113c5cf86250849 0x132c6f94625835a 0x17342e0834a8fb7 0x19440ae814f12ba)) (q (w 0x574193814f121e 0x25460a789968ca3 0x243c724834b1331 0x63401c434b864e) (w 0xabc44f83d5069e 0x281a01cc0430746 0x10b407788b50fb6 0x7c4146830b1666))) (q (q (w 0x1c8431a89851d02 0x27e45058795114a 0xfcc01c87c90f9a 0x1b9c1d181c51126) (w 0x16dc27283ed1086 0xabc4d386c50d9a 0xd2c2bf890f1346 0x10c181832712ba)) (q (w 0x195c48187ee851b 0x1c846d080990c7a 0x1f243e58a0b13f6 0xe8c0e288930072) (w 0xc0c001873f0dce 0x268c157899f0086 0x269c35b890f12ba 0xc9c4ae834b051a))))) (q (q (q (q (w 0x19444a886c519e6 0x33ca01cc15d029e 0x5740a786c5151a 0x57419286510072) (w 0xc943ff89988073 0xe40ae814f064e 0x17342bf88f48073 0x1a1c58e8306829f)) (q (w 0x3572146c3a30d1e 0xd7474f43078c7a 0x14e42a084248697 0x33cc2ec832a87db) (w 0xe417580430606 0xd4457b43f38d82 0x1cb467e8996885b 0x2af459d44e58d82))) (q (q (w 0x266c43881cf1a2e 0x1094289890f07d2 0x14e626b80dd05aa 0x243a2dbc1ab15a5) (w 0x22d457887b71082 0x16dc4cd853b01ba 0x13942e089990a72 0xca43968d1119e6)) (q (w 0x16fc36080430072 0x139454683f289cb 0x4241f6806e87e7 0x1124006849f09b2) (w 0x82c11a8a6f18d6 0xcec41f84fd017e 0xcac2df88b30d56 0x1cb418186cd0bae)))) (q (q (q (w 0xe8c1a588970842 0x287435f82eb0822 0xe43608cfd0df6 0x1be1f98dbd0086) (w 0xa1c22287c7088d 0x1bc2bf82391a86 0x10444e0832b0842 0x175c67e8dbd0e5a)) (q (w 0xc0c36085bf07e6 0x1be01c82eb0086 0xcdc11c82070215 0xc0c2108281050e) (w 0x2fe68885d70086 0x53c23d8b5903d5 0x91451e8463080e 0xbac39f832905fe))) (q (q (w 0x1b0c2eb806f0072 0x32e2085cd110afe 0x8e468885d71d36 0xc0c361826f0656) (w 0x53e01c82eb0086 0x82e21a866b1251 0x6401582e9145d 0x53c105892d1076)) (q (w 0x2ae41958d431b0e 0x3444085826f06ea 0xc0c36686c30afe 0x175c021803905d6) (w 0x42e10889a88057 0x53e02183030652 0x175c334866b18ed 0x8e621089a88417)))))) (q (q (q (q (q (w 0xac037873f0416 0x62a0a7c14f19fa 0x16ea0c5c00b082a 0x62c636820b846a) (w 0x1b3402183030056 0x155c084426f8bae 0x444d4833b09fa 0x12841378c6b001a)) (q (w 0x10c181866918ee 0xac0a7818b0d32 0x53e11c86cd0bae 0x32f42ab85651171) (w 0x1bc01c8043061a 0x13f463b849f0a8a 0x175c36689a90842 0x53e0a786ab0056))) (q (q (w 0x34120c5c06f0619 0x53c4d48305046a 0xff407e855a8473 0xcec27e807300da) (w 0x1aac4d484211a0a 0x53c22b84530d9a 0x1d44f2414f8472 0xbac75a80428473)) (q (w 0x42a137c14f0072 0x1ebc407858d0af6 0x50430485c914b2 0x26e448981cf04de) (w 0x1ae401580430606 0xae0a780390316 0x26cc4fb87350155 0xd7c35c85d70086)))) (q (q (q (w 0x1bc01580350072 0x37449b874e8217 0xe44af835f0216 0x1bc01580350086) (w 0x15142b288ae8217 0xff441f888517e2 0x2b4411a806d0d56 0x10c1818e5b0656)) (q (w 0x1bc01a803905d6 0x303c12f80bf18d6 0x175c08584210056 0x1a5c1058210829f) (w 0x303c12f8c6b029e 0x1b340858421017e 0xac2eb80430606 0x18243d9884e817f))) (q (q (w 0x26ac65a88950b92 0xbac0d78911160e 0x15e426888728217 0x9743c985231676) (w 0x3742e4860916ee 0x1ae44d58911196a 0x62e2618424829f 0xe4373810b029d)) (q (w 0x3444497806f006a 0x2fc39c83290282 0x5044ae402b8056 0xca41cd895c817f) (w 0x2ed43d489f90056 0x42e021803905aa 0xf1c5b187ff1345 0x10ba0a7c02b121e))))) (q (q (q (q (w 0x19544cd8e49039e 0x82e39c81411a22 0x42c487814f12ba 0x46c08b852f1332) (w 0x1ebc407836b0056 0x1d5c4288a710f96 0xb54037830d176a 0x243a0a7c0430072)) (q (w 0x2844085895d0416 0x1dbc3d7880f0056 0x2ed43ab88510f62 0x14bc021803905aa) (w 0x10143048e868217 0x1f544d184730252 0x1d0472d84f70ee6 0x7c34c84db132a))) (q (q (w 0x52c2a988fb11c6 0x3e408a88b50292 0x42c07780f701e6 0x14bc4cb899911c2) (w 0x35401583030006 0x1fe43aa836b0d72 0x1bc1868bb50f62 0x53c021803905aa)) (q (w 0x144c21386248217 0x2ddc3c98b3b10e2 0x3924585899b039e 0xca432a8d11121e) (w 0x266444981410e72 0x1bc186802b0072 0xb92094c03901ba 0x6342b9414f895e)))) (q (q (q (w 0xe8c2738b4f0a46 0x257435c82d506be 0x22d2105c50101de 0x15142a982118aca) (w 0x1cd434b86990416 0x10c36685d31cb6 0x268a105c02b0072 0xe8c1af80dd0e9e)) (q (w 0xac021820b12ba 0x4a401c806f061a 0x10e1af878c8073 0xe601c802b1331) (w 0x19643e58851037d 0x14ac2928a710eae 0x1ae4181800313ee 0x1be1d186e706be))) (q (q (w 0xac4cb810b0071 0x1c0454f8d308057 0x3541b580398d72 0x4a65bb87928217) (w 0x2572105c1a507d5 0x27ec5dc426f8652 0x2dac172c8570503 0x222c72b86b90dce)) (q (w 0xc840ae894d12a6 0xba6194802b064e 0x21e217fc36b1771 0xd2182c0750386) (w 0x254a174c54505d2 0x28345fd43378642 0x226a1bac9690677 0xac01483a3141e))))))) (q (q (q (q (q (q (w 0xdac17243ed82ba 0xfb44b2888d12d2 0xca4015815d0d72 0x151419380350dce) (w 0x3a842ae42e585d2 0xba4172896b1142 0xbe2172c0350652 0x21f461c84d100ea)) (q (w 0x6340d085550a9e 0xf441e988c10536 0xd7c2ae42e99a7a 0x21743e882e907db) (w 0xcdc2a283a3148e 0xd40a089a312d6 0x154c4d542e585ca 0x2b6c6bd42e99176))) (q (q (w 0x15542a784d100ea 0x2fec45688691296 0x1f444fd81530386 0x25344b4885d10ae) (w 0x151401585ef0642 0x25121f9c03505ca 0xd41f683f30642 0xca4190893e87db)) (q (w 0x125423443ed87da 0x375466180490cce 0xc0c0018609089a 0x216440c880b0c6e) (w 0x1c7435c885b105a 0x25a442b89fb0dce 0x112c036843287e7 0xfe421284070882)))) (q (q (q (w 0x22bc2a985550a9e 0x17bc1f6896315e2 0x25944b4885d0f7e 0x151401a83290056) (w 0x170c1f9441185ca 0xd42a2841107e7 0xac4b283ed05ca 0x10462ae832912ce)) (q (w 0x28fc17984f50e09 0x10be35c8a7113f6 0x377411e84951441 0x1c146a5875b0a56) (w 0x8f221ac5c30c12 0x8f632f866508d6 0xd7c1d180dd0e9d 0xd4208855d088b))) (q (q (w 0x1572208c3ed05ca 0xac4ce83ed0052 0x9bc17280350822 0x154c4cb42e58822) (w 0x21743df8af1116a 0x5744ae83a30e4a 0xc841938329128a 0xac4ce89a30c6e)) (q (w 0x155445543ed8a8a 0x2bc443988b70352 0x21743e887bf180a 0x251c1d186370e4a) (w 0x15144af89b3135a 0xc9c371815d0d9e 0xfb42f783290642 0xac17286c10e56))))) (q (q (q (q (w 0x1454311841485cb 0x2c0368cad195e 0x128c49a84330ac2 0x1b8c34e869f1342) (w 0x17ac01586c11892 0x29744af43ed8e6a 0x181c2cb82410536 0xc9c0ae83ed006a)) (q (w 0x1742f585151a36 0x19540a0806d121a 0x8dc33e405d85ca 0x1a7c267841500ba) (w 0x145400587350dc6 0x17617285eb00da 0x1bdc33e828b1521 0x243402e84070902))) (q (q (w 0x17ac015806d0a2a 0xb941f684cf0e6a 0x1b9c742871e80bb 0xd4193815d0a8a) (w 0x181c4af82e507da 0x8ec6cf8cc70c6a 0xac02e83c5121a 0x1cd468d86550282)) (q (w 0x2eda02ec2e50bd6 0x12a463b890d0476 0x8de26784530946 0x110463a847f1c8d) (w 0x63449a85790a1e 0x133c0158d1b00ba 0xb942f58735046e 0x1194614893480bb)))) (q (q (q (w 0x15e4287847f186a 0x331a208c237099e 0x2a4414582450c66 0x10ce2678c7715f2) (w 0x2bf4231c3a31c2d 0x1ae4190835f0dce 0xc9c0ae83ed006a 0x1743618411031a)) (q (w 0xac17285eb0e6a 0x3743ae8af088cb 0x50c232893f1c8a 0x8e402f85530366) (w 0x181c2408d9911ae 0x9341278cc703de 0x2a441458291048a 0x634193815d0642))) (q (q (w 0x1b0c21983830822 0x19540a083ed00ba 0x133c2f5802b0e6a 0x8ec28a41ef85ca) (w 0x8e6267867b0dee 0x194c14581ef1bbd 0x8dc02e86c30472 0x133c39a85eb0056)) (q (w 0x5ea02ec2e507da 0x265c2a98c490422 0xc84193894502ba 0x5044ae85eb0a8a) (w 0x17602e82e50caa 0x197c3f082591361 0x20b464c8d511996 0x21346508a0b101a)))))) (q (q (q (q (q (w 0x2ba450a88451096 0x182431b82510afa 0x359a0bdc6e70b86 0x12c2498c990fbe) (w 0x18dc2e1817b0a56 0x268c01a82511876 0x1ce439a872b12ba 0x15f435d899f12e2)) (q (w 0x152a0f7c02b133a 0x14ac1ba82118926 0x30ec1af8a5f0a4a 0x25c43738b0b02f6) (w 0x268c35d8583133e 0x325c5298c04846f 0x344c40188b510e2 0xe8c16a834b1126))) (q (q (w 0x8dc1868321128a 0x1aec015899d00ba 0x268c0f7855d132e 0x12f4593423784de) (w 0x3124317890108a6 0x7bc11b85eb17f2 0x17401589970d9e 0xa401a41ef8b06)) (q (w 0x214c37189a30e56 0x5744ae89970d9e 0xc844a283270652 0x7bc4cd86c30bca) (w 0x10ba0f7c02b133a 0x8de30489fb1d16 0x13442b88d010895 0xc1445e88790352)))) (q (q (q (w 0x339432e42398d7e 0x18dc61d85c30092 0x16d4425880d0472 0x182447881c3083a) (w 0x20a437386bf01ba 0x8e61af87cb02a6 0xd7c06e8039066d 0xe8c1908af28477)) (q (w 0x3712127c6c307a6 0x1d461c844b188a 0x21f469c83e709a2 0x6340ce81a11142) (w 0x1b9c460823b049e 0x54c36186990d2a 0x17bc11c835f0f96 0x11fc2b7423b8056))) (q (q (w 0xac39a84cf0866 0x4e440e424f8bde 0x105c08285a91182 0x2e044d984fd0a02) (w 0x262c4eb85250a56 0x1c044a985850d1a 0xbcc1b88bfb0f5a 0x27ec4fb82ef0c32)) (q (w 0x374015823b14e2 0x1a4c1af86e70d7e 0x354c0a941398d32 0xc844a5423b8752) (w 0x4e44e389cd0052 0xd401586c3049e 0x2734014894a8273 0x3f42804259938e))))) (q (q (q (q (w 0x251c367826f89c6 0x79c224834503ca 0x134403a81a916d2 0x29a0f3c3290bde) (w 0x123c24d81d90046 0xbbc5c284510f12 0x1d7c3d2879f0a16 0xe9c5058a7113f6)) (q (w 0x1f3c308860f073a 0x297412a87c90f96 0x21a40d082b30386 0x8ec4a788ad03ce) (w 0x37410e80290c6e 0x964001835f0d7e 0x1e344a640238056 0xd7c06e802b0046))) (q (q (w 0x34c40378aa08047 0x37401189dd12a6 0x8e1af86e70d7e 0x27e40ecce3d0a01) (w 0x26cc3d484db0d9e 0x15f416a8d3119f2 0x37401589d712a6 0x8c1af86e70d7e)) (q (w 0x8e20f3c05d03de 0x8c0f388f113f6 0x7bc2f7805d0056 0x251a011c35f0dce) (w 0x1cd468d80ab13ee 0xd7c09c83210046 0x7bc2f7805d006a 0xd3c35940238d7e)))) (q (q (q (w 0x344c67585731922 0xb541a588950a7e 0x1a7436789470746 0x1b0439583210dc6) (w 0x7bc2f7805d0046 0x1cac4c440238d7e 0x2cac0c141398d82 0x34dc3858d391a8a)) (q (w 0x22344578e4501de 0x1efc59f8af11412 0x25ac6a8885d10ae 0xa2401d81608307) (w 0x61c052805518ba 0x18244b1403b9656 0x1f44468a310216 0x10f407e81e50076))) (q (q (w 0x130c1fc8b751d2e 0x25ac17585711a8a 0x2ed201dc70b1a6e 0x1afc297836b1542) (w 0x39141d8818280ab 0x1b9c16a80550ada 0x2bc41d888c6814b 0x14140778a088217)) (q (w 0x60c42e84270f7e 0x154446896b1aa2 0x7920c1c6e705aa 0x19b420d84e318ea) (w 0xe5c01d8569084e 0x1b8c0528d370306 0xb5402a888d0d9e 0x24fc08588af0dce)))))))) (q (q (q (q (q (q (q (w 0x4e401a896b0642 0xca401589650bde 0x13aa01dc32912be 0x332c0248ae905da) (w 0x205c40589fb046e 0x257c31784171442 0x258c2be86090b86 0x25ac31b803b0d86)) (q (w 0x1b9c01589650d7e 0x17bc1948139006a 0x93c429895e8077 0x17401181390076) (w 0x15740f783290bde 0xee1d18b4e8047 0x126360872b0dc5 0x107a02ec19d10bd))) (q (q (w 0x24c2052c425178a 0x4e601589db0d82 0xaac30681d313e9 0x61e3678b748307) (w 0x79e45481971211 0x59a11cc53d089d 0x27404f8269084e 0xf40198e4d016e)) (q (w 0x3622127c0870346 0x15e42b984c30a9a 0x1cac489425986ee 0xb2144c92104d3) (w 0xdfc0ae402d9406 0x1b3c4e586e285cb 0x16602c821885db 0x113200ec6550039)))) (q (q (q (w 0x105c48a8b3f102e 0xc940c38a8102ba 0x1ce401589170d9e 0x221c488801d123a) (w 0x37bc2138d891242 0x742b9857708f2 0x1ce448781ab1952 0xc142a98910860b)) (q (w 0x81622b8204860b 0x2a2c20d8d010885 0x474487805f096e 0x15444328d09032a) (w 0xf6c0ac41958a26 0x362429d87170dca 0x21744fb834f032a 0x29c43fa881b0ede))) (q (q (w 0x1edc3dd87bd0f7e 0x33fc35f80dd0b82 0xec413d804901ee 0x244448386cf152a) (w 0x1ce449086c101a2 0x245c31b83051152 0x65600e891d0056 0x245c085831f120d)) (q (w 0x22a400e891d0056 0xc940ae8195060a 0x75451541959226 0x7fc06741d58806) (w 0x65448f40cf83fa 0xc162ea8d4c84f7 0x97a192c9d51151 0x18d45884327981e))))) (q (q (q (q (w 0xd16015891e866f 0x434454434b922e 0x221c14b883c86ff 0x64c1c1c6fb1212) (w 0x64e35b8909110e 0x110c04685e30829 0x1ac0d680b70892 0x29347288bc50536)) (q (w 0x11f4211891d030e 0x245c48789131222 0x39448f802b0d8a 0x65c01d815d1976) (w 0x24240c983b101ee 0xac48b419384f6 0xf6e48e873d0c6e 0x1bba1f6c5511d31))) (q (q (w 0x1ae43a843f98992 0x32ec1c189068807 0x104635b8103020a 0x2a92171c2e302b9) (w 0x8ca20ec35f0d72 0x5f473042338332 0x34540828b370a02 0x23cc2b889110c0a)) (q (w 0x25a43d685450a46 0x1e9450589fb105a 0x18443e487cb0f9e 0xd7c35c8aff07ae) (w 0x2464485831b02ba 0x22a437386551192 0x29341d3839d0466 0x5720bec6d1122e)))) (q (q (q (w 0xc040ae42338712 0x396072815c8603 0x572071c0e302b9 0x1b140ae42fd85fa) (w 0xe26365815c8637 0x572191c32302b9 0xc640ae41df83be 0xb7e16f815c8633)) (q (w 0x572170c2e102b9 0x7840ae437986f2 0x7a60f4815c83c3 0xcba199c2eb0665) (w 0xbac195432f85d6 0xcb6175832c8657 0xe4a0f5c2eb03d5 0xbec0ae439385d6))) (q (q (w 0xe361c6815c85f7 0x5721ceca1902b9 0x2b3c0ae441f9632 0x115e5ed815c885f) (w 0x572232cbd702b9 0x23bc0ae446998aa 0x11ee17585b888f3 0x347203ec2eb00f9)) (q (w 0xbac583447f85d6 0x128e1758d94892b 0x572254cdf902b9 0x39dc0ae44d997be) (w 0xe2e1c5815c89cb 0x37da273c2eb1ba5 0x83c0ae42eb85d6 0xdee1bd815c841f)))))) (q (q (q (q (q (w 0x572062c0c502b9 0x159c280415d8822 0x285a208c6990d26 0x18dc64c44eb85aa) (w 0x12642a544f58afa 0x1b9c39089f10933 0x23420384888a73 0x16160e482ee8ab7)) (q (w 0x3ee08080fb1069 0xf1c49289f71669 0x2cd41a789f68203 0x92a2c6c925078e) (w 0x92e16a83091c9e 0x206c27b868b0b55 0x92c3db87bb0fea 0x29641ab81cd0c6e))) (q (q (w 0x5042e381010d7e 0x7e44ba89af07fe 0xd9c291802b135a 0xf1c59a87f1112a) (w 0x4061948911124a 0x15ec2cf85e3132d 0x26cc2e386370b56 0x2cd40fc81c70e62)) (q (w 0x26b41948911078e 0x1eec40d85170056 0x1a042e38bae8b2f 0x7e42cb82f50282) (w 0x345c4d5802b135a 0x24941e38b3505aa 0x1eec40d83291222 0x18dc64a82288b2f)))) (q (q (q (w 0x6dc0f545b58b8e 0x16d44d987310bba 0x73403382f50d02 0xac4d681f9003e) (w 0xb5468b89ab0e5a 0x244449283c7166a 0x1a943a445b58652 0x16e62ee8bad0c3a)) (q (w 0x26bc1ab85970495 0xac4d681f912ea 0x24941e38b3506ce 0xd5e2da83291222) (w 0x1efc42d8e890495 0x1a042d5881d1036 0x171c31b835705e6 0x4042da85b91366))) (q (q (w 0xd9c68b89ab0b1a 0x25d44d788950fe2 0x2cd40fc892505aa 0x26b41948911078e) (w 0x26a2080c72d0056 0x3a24121458d8a7e 0x16ac34082f305ea 0x1eec3df881b10ba)) (q (w 0x1bec0fc82d5135e 0x239465182770286 0x16e44d986370b8e 0x1c643038ba11356) (w 0x2cd41948911124a 0xac4d6872d078e 0x2844d44243870e 0xe5c45b80ef034a))))) (q (q (q (q (w 0xb5456f8c270612 0x28406e82428143 0x26ac6518629185e 0x1c5c30386f31742) (w 0x2494472858d0e32 0x24441e38b3503f2 0x1cb401589ad0652 0x2492050c3870a2e)) (q (w 0x1a7437141a581ba 0x145c38c87170b2a 0x1cb41c3858d0487 0x404396824284ef) (w 0x69452289ab04ee 0xf1c59a892505aa 0x26b41ff83291222 0x90e3db8a710056))) (q (q (w 0xd3c1798681175d 0x11ec4d985c70486 0x9dc538881b0202 0x26ac0fc87b70f76) (w 0x249416a81a5148a 0xca448883c7166a 0x69601589ad07fe 0x8a415380670495)) (q (w 0x29644924243844e 0x8a213bc3c7166a 0x1e5c0a085c7022e 0x69418482770f5e) (w 0x2cd40fc892505aa 0x26b41948911078e 0xeac2d143878056 0x3cc07c838708f7)))) (q (q (q (w 0x26bc0d28adf0612 0x7e449282d512ea 0xca448883c7166a 0xd5a0d2c02b135a) (w 0x1a041798357869e 0x26cc2e386370b56 0x22543f881010172 0x29c440d89ab0142)) (q (w 0xb543db87bb01b2 0xf1c59a81f9124a 0xac4d683291222 0xbba05cc1a50e5a) (w 0x28444a87f106ae 0x2b7c1d585a3034a 0x3e44ba89af01e6 0x249416a80b90612))) (q (q (w 0x26b4194891103f2 0x2861e38b350056 0x1e5c0a085c70485 0x3e42d180a10f5e) (w 0x2b7c18483ab01e6 0xb544ba89af0172 0xf1c59a81f9124a 0xac4d683291222)) (q (w 0x19c1d58c9a8143 0x89c11482a7053e 0x25d44d781410b8e 0x3cc56f87af0f2e) (w 0xb543d489f90612 0xca448881f9124a 0xf1c59a802b135a 0xc2407980f908f6))))))) (q (q (q (q (q (q (w 0x26bc3d489f915be 0x7e449282d512ea 0xca448883c7166a 0x2a0205cc02b135a) (w 0x3664cb89a90e72 0x82a079c0b904ed 0x295c45b826b072e 0x18dc240816f0c62)) (q (w 0x36bc2cd86e70216 0x36434f86d90db6 0x3cc0e38cb50d86 0x22540a086550b8e) (w 0x2844db80b9176a 0x2cd416a891103f2 0x26b41e389250652 0xeac12540a18056))) (q (q (w 0x2e60e681c915be 0x3660fe82a31581 0x1f2a079c22f0dfd 0x62a080cb630806) (w 0x236c115418b896e 0x1a41c28d6505e6 0x21dc53887950b8e 0x1f344be89c9138e)) (q (w 0xd7c5b18cd70f96 0x100420741a581ba 0x27ec3ad8ddd0efa 0x10340e1420b8c12) (w 0x90e1af81a10566 0x1a241798a9f0869 0x20a440b82f103a6 0x92e1af85c3046e)))) (q (q (q (w 0x1e3c08e820115c9 0x1864424879f008e 0xe45a488510eae 0x18241eb82a30496) (w 0xbc40e9857d01ba 0x8dc40b87690f96 0xc020e9c35f0b86 0xb12100c2e106f2)) (q (w 0x294c599423788ca 0x9ae0d788a28497 0x36cc5cf8dd90af1 0xd5428f427786ee) (w 0xb860fc8af4858b 0x1ae453889fb0621 0xc4608688c285e3 0x42474b88670a05))) (q (q (w 0x14821abc66d0d06 0x1b9c6ab43798186 0xfa61f4896a870f 0x30346d78e970021) (w 0x103646a840b0062 0x103e29a853b1851 0x10d6267873b1d1d 0x1dea23dc5290fcd)) (q (w 0xc6c23e451789c6 0x1abc17183568a3f 0x30c4fe43578d46 0x2e4406084248187) (w 0x34cc14340c186ee 0xd1e35583468b1b 0x2f217fc6b705fd 0x37942bc40bd8242))))) (q (q (q (q (w 0x177c2cc45979736 0xdca2d1c4070c3e 0x1efc1e9839b066a 0x9219ac3a30fa2) (w 0x16ae1d18c5f0d12 0x257a2dac3a317d9 0x12ac4db45b98142 0xd3c1ae835f112a)) (q (w 0xcee19d8d508957 0x279a2ddc0a11369 0xe8c52b86891a5e 0x295c40d89e68b7f) (w 0x2bac31b85cd8f76 0xe8c52b45d38746 0x17346a745d783f2 0x32444a345d983f2))) (q (q (w 0x108c5ea84468c1b 0x18c602783148c33 0x10ba02dc05b02ed 0x4020bbc70f1c16) (w 0xa5c11d410186be 0x242401589170dbe 0x2442319c921032a 0x70c45488650e16)) (q (w 0x243c42e87d10476 0x229a328c9691226 0x1b7c28d8d890916 0x21940fe808d121e) (w 0x241c73c8c051626 0x58408f85110b66 0x1f44485891902ce 0x215c4fd809910ba)))) (q (q (q (w 0xa5c1af83550dce 0x1bec4898651069e 0x1adc4b48909123e 0x1b7c2a780a48a23) (w 0x2194454845500d6 0x19544648c050326 0x64c2d989068327 0x19541bd89130bc6)) (q (w 0x1444487819381c6 0xa5c1af885d0fa2 0x242448f86fb0ca2 0x39446ac445592d2) (w 0x14460d381ad1152 0x146c6c485511221 0x301443286df011a 0x59c0b085b3120e))) (q (q (w 0x144422a8e610326 0x244c1a7829706be 0x1694484891f0ca2 0x21743e886fb0caa) (w 0x29fa0c9c27b12d2 0xe5c5b586851506 0x39e46f388a9020a 0x115648886370e4a)) (q (w 0x1b3c3958a81121d 0x64c4908911123e 0x1ca43ba41939226 0x194642989128a37) (w 0x64c48e891f1222 0x21c07281668327 0x31b4203893882cf 0x97c49684410ffa)))))) (q (q (q (q (q (w 0x23246078b430316 0x108436985cf0afe 0x64e0c9834a8caf 0x1b3c0c386d50861) (w 0x15cc1a78b5e8cb3 0x2484372872b0e2e 0x242431b8d510e42 0x282c41887d1032a)) (q (w 0xc9473c4665904e 0x2a0c33283970752 0x24243678637104e 0x5642fc4325832a) (w 0x56635384fd0ade 0x1142332c6d713a9 0x3262333c5470a92 0x1c843b286850fba))) (q (q (w 0x1cbc5144669984a 0x1b3c1348a808cd7 0x102c17582fa84d3 0xbaa33ec5990b36) (w 0x130c22582fb0062 0x19f40b784070b3e 0x4742888e2a8cfb 0x63402f87d10ee2)) (q (w 0x130c690844b10a2 0x181c0b785930e02 0x1b9c35b834f123a 0x62a2c9c0ef1242) (w 0xc41a0844b0a42 0xbec175826d0726 0xde41fe426d8b3a 0x9b4203840b1b12)))) (q (q (q (w 0x19b4280870d0b26 0x1cfc33e86a50d56 0x1b0c0c9854504d2 0x65448485e30ca2) (w 0x247c367890f1502 0x18cc7288a4c84d3 0x39e4454819704db 0x24241fe872701fa)) (q (w 0x1c34280891d032a 0xbee37d86cf0d56 0xd7c273823b1151 0x1721a0c1951212) (w 0xc04385815d06f6 0xd042d981e90212 0x1bec39f82fb001a 0x1aac280870d0512))) (q (q (w 0x245c0c985450d5a 0x65448486c3068a 0x243c5408651123a 0x176134891f0d9e) (w 0x3f445481e704d9 0x12a42d984611cf2 0xa2437d83410e7e 0x64c2a285010e1a)) (q (w 0x24242f18345122e 0x2a04328891d032a 0x17448f86cf121e 0x101c05289128213) (w 0x2962a2861917aa 0x389c671803107c5 0x57620585e30d86 0x167c614803119b1))))) (q (q (q (q (w 0xfec205874902ba 0x42427184e1014a 0x1b0c32885e300ba 0x1514464890f123e) (w 0x1224614405d8326 0x6840be40a58876 0x1b7c48e88650566 0x654484802b1bea)) (q (w 0x17602e89108213 0x576015845d0cb1 0x18dc3438c871a11 0x243c23e891e82fb) (w 0xfea0c9c9111226 0x97c22484e300d6 0x14dc21383cf0cda 0x30143d68865052e))) (q (q (w 0x217442b87d113f6 0x157c2b4856d1846 0x16cc4848a81120e 0x247c0ca85e30d9e) (w 0x1b9c0c9891d0c6e 0x148c46486fb0d6e 0x244432b891700ba 0x64e1c4890f1226)) (q (w 0x79e2f186cf0091 0x24440c98921123e 0x36220c9c90f1226 0x244c02e853d0a6e) (w 0x178c0a3832a84d3 0x2324134827b123e 0x64c4888913121e 0x116c63187fc84d3)))) (q (q (q (w 0xd046428d151ca2 0x24842af819d11b2 0x2a04484891d0656 0x214c2f186cf03ce) (w 0x9a4443891f032a 0x195c48b805d0326 0x17648789131222 0x34aa0c9ce9d123d)) (q (w 0xd7c219810d0a7a 0x147c2f4873501ba 0x245435d891f0056 0x133c13d890900ba) (w 0x64e0c989211226 0x154c0d38df5123d 0x64e48981931152 0x24542a2804b0695))) (q (q (w 0xd2a025c91d00ba 0x247402e89150b86 0x245c192823c84d3 0x247c485802b0636) (w 0x14ac02586df1ca2 0x2643ad8b491a96 0x242448986bb15d2 0x2454304826904f6)) (q (w 0x1b9c0c9891d00ba 0x25a42a281088097 0xac6118917120e 0x144412c891f07b6) (w 0x214442287d11416 0x244c0c9891d0096 0x2484373827b1212 0x148c0bd834a8097))))))))) (q (q (q (q (q (q (q (q (w 0x1aec48c89210096 0x64c48e805d122a 0x1152025c27b1212 0x15bc3e485451416) (w 0x245c12c818b0a22 0x2474015872b152a 0x64c134827b1212 0x247c489804b0a7e)) (q (w 0x5ea025c911121e 0x245435d89190a5e 0x245c025888700ba 0x24740ca89090056) (w 0x15142a9837e8213 0x244402e89150d76 0x5ee025888706ba 0xea43e48c5115ed))) (q (q (w 0x13fc08288a902a6 0xd740bd856f081e 0x2a542d9818b0c6e 0x232408489210e56) (w 0x245c02e89150d76 0x38ac488891d0056 0x24240258887033a 0x1f841b04109832a)) (q (w 0x16f42d584f51b92 0x20e427f848b01de 0x6742be856f081e 0x125c5b6417b8c6e) (w 0x119c3c288fd02e2 0x217415580f71c3a 0x29ec4548d8903fa 0x154c2a88cb714da)))) (q (q (q (w 0x2a540c5817b0a8a 0x18dc1c189210e56 0x242c46489191cf2 0x245c02e89150d76) (w 0x2444134891d0056 0x24240258887033a 0x244c0848907032a 0x5c60258e2a8213)) (q (w 0xbfa084c109121d 0x1a3c3438d2d153e 0x5ee42387f909ee 0x21242c380471421) (w 0x2ac3738c0305de 0x215c1ff851500be 0x5ec3e58769102e 0x147c39a852f167e))) (q (q (w 0x244c0b88921052e 0x42448785e91d3a 0x65448b89090afa 0x1aec48589190056) (w 0x12c443805d122a 0x20e2023c91f1222 0x14ec539404b8a6a 0x1a9c2b084fc80bb)) (q (w 0x42638a87190d3a 0x13c073800d00ed 0x39e21086a70702 0x273c5788b770f6d) (w 0x39c23c80dd1446 0x1f9422180470b82 0xc0c01584211b06 0x14ec2618607078e))))) (q (q (q (q (w 0x2e440d884810c52 0x28c14c40e78e66 0xe0412b8059009e 0xf941ee87170dea) (w 0x1ccc2f886c107c2 0x110c11f80c70362 0x9fc2db83030fca 0x2e44261853b0902)) (q (w 0x188c229864d0e66 0xc8a02cc62901ce 0x1cc04080c900fa 0x2fa45b7872282e3) (w 0x170451189cf0762 0x1bd409e81710896 0x16dc26b86a90dca 0x2e440d784810c52))) (q (q (w 0x15141e3862307d2 0x15bc02c84f909f6 0x8c39984c30a76 0x170c6258be882e3) (w 0x273c4ec83b117e6 0x5c423c82d51446 0xfa43148b910046 0x1ccc29d83c70c46)) (q (w 0x6420b8c05901ce 0x272444c887706ce 0x1ef453888410f06 0x3dc1d88bf30f6e) (w 0x64616a83030006 0x64445e8ba11175 0x4e45ee419181ba 0xa6209cc5c10b8e)))) (q (q (q (w 0x64426c83e507ba 0x5c402382190272 0x193402c84230146 0x31c1f4854501ce) (w 0x18a42b781af0362 0x14ec5c8827f0c46 0x114c23384c30b6e 0x1ccc1e386fb0606)) (q (w 0x8fc03b40598c0e 0x20420a80130886 0x106c3f287330a26 0x9f2051c13b096e) (w 0x2bc4461400d801a 0x17c08e876713f2 0xc8c2f380dd0892 0x110c2ca8448818f))) (q (q (w 0x4c0f380c700ee 0x63400680810146 0xddc2898e8f01de 0x4ec20d84b70a0a) (w 0x4e399830300b2 0xddc31783e10211 0x4c399841b0aa2 0x14ec5338b9080b3)) (q (w 0x1ccc00980590276 0x155471740138b76 0x20662185ae80b3 0x27e4051c0b914b1) (w 0x8ac3c9879114e2 0x2df40fc899f178e 0xca42898e61008e 0x1ccc181800310a6)))))) (q (q (q (q (q (w 0x2692063c5a50026 0x16ec06380e78026 0x2672063c0131336 0x31c4d280130056) (w 0xad44ce40c78026 0x42601581ef121e 0x31e00980c701ce 0x39a09cc54d10c5)) (q (w 0x17ca09dc6550282 0xca437183e1197e 0x1ccc01586c10d9e 0x4ec00989a50a76) (w 0x10940ae89a482e3 0x4ec063801302e2 0x34218862a82e3 0x11dc5e982eb0016))) (q (q (w 0x14ec0de86290af2 0xca437184250be6 0xac36086cf152a 0x4c399830301ce) (w 0x39e0b8813b018e 0x1ccc54a85b70849 0x31c00980e7134a 0x2692063c5bb0276)) (q (w 0x4e00980c7124a 0x2b7a063cdc7027d 0xebc4fc8a0b1b9a 0x4ee36b8b7481cf) (w 0x41c10683bf0b01 0x2a0c5058e3082e3 0x17541ec41918c6e 0x65618c80468327)))) (q (q (q (w 0x6f64da802b1359 0x1e420f7c9ab0b8a 0x1a9438a420d8322 0x18742ee87290b36) (w 0xf1c181832a8433 0x12f40bb423f843a 0x8642ee851b120a 0x86636088e50c3a)) (q (w 0x239438881771209 0x2c20a8e7284b3 0x15bc31187e5078a 0x1a74267802b0e26) (w 0x1b0439585e90dc6 0xa6c6b9844a8017 0x16b45a288df103a 0x96420b84a50602))) (q (q (w 0x1a8c0058905186a 0x265c2f484cf0dc6 0x8644d581ef0afa 0xac4d686c1047e) (w 0x16f20f7c72b043a 0x295419f81138226 0x175c3e4879113ce 0x171c15786370322)) (q (w 0xe8c01589ad1366 0x7b428a4219843a 0x17a46a384cf0de2 0xab402f899710e6) (w 0x87411382290536 0x265a0f6c1c70e52 0x2e8c3c842278bd2 0x7bc00581ed186a))))) (q (q (q (q (w 0x7e4009895f044e 0x26b44d585c50afa 0x2e4cb84cf0056 0x6dc25388e70c91) (w 0x8fc0f784bd02ee 0x2c30e851b120a 0x257c113872911ca 0x26b40fc821d0026)) (q (w 0x8c023400b8056 0x1b443cd400b8016 0x26a4113800b128e 0x4c06889468017) (w 0x26ac5408996836f 0x7be06e8a7d03db 0x12ac3038e1303d9 0x26b406e863703de))) (q (q (w 0x2c4d982af0056 0x1b4402380a112be 0x7b62d989a90e56 0x1e045348c4101f5) (w 0x27412288e50aea 0x18c403c41ef877e 0x2bc059824f0462 0x2342658a970912)) (q (w 0x7bc2a784250c52 0x2a046df809d077e 0x1b44005802b11ca 0x67444a853f00b2) (w 0x6844398197116e 0x7b40c680a112be 0x109203cc9a90e56 0x1e410281ef889e)))) (q (q (q (w 0x225445b853f00b2 0x6840ce819710e6 0x26a439581ed031a 0x2c050895f0d82) (w 0x251c0fc821880b3 0x11c050895f00b2 0x2e005802b135a 0x2e00580231351)) (q (w 0x5ea011c2f70e41 0x25c0b9405981be 0x1e1442e40798a92 0x5ce5fa87228143) (w 0x11a0bdc00b1369 0x312c5f041e183c2 0x81637382fe83db 0x32f210cc6470609))) (q (q (w 0x375a113c5590aae 0x6160c481850136 0xd0a127ca0b0a71 0x65c45c4259833a) (w 0x394a136c10504d3 0x65c461427b80a2 0x9fe0ce88a284fb 0x36d42b842898b66)) (q (w 0x6342a98ad910fe 0xa2429f81a10b66 0x59a14bc5b3136a 0x8ce0c287810466) (w 0x107c0b3827b1321 0x8cc6dc808d1912 0xb7c18a864b1b66 0x36cc0b1423389aa))))))) (q (q (q (q (q (q (w 0xb1c3d584c102fe 0xefc1de841f0116 0x322412b408b89aa 0x36e43d58ba5011a) (w 0x36a40c2809b0466 0x22c26a81671322 0x2f340468db882c7 0x135420f8157013a)) (q (w 0x36a4096802c82af 0x36cc6dc864b013e 0x582016c4d50a7a 0xb40b1812b01c6) (w 0x68443f808b02ae 0x23fc0c685b30512 0x38dc0f7402d8b66 0xa240c68cf7084e))) (q (q (w 0xf1c14b802d0e7a 0x6842d9887f0b66 0x32f2016c5b31386 0x387c61482271602) (w 0x9f2045cad911d2 0x129a016c02d0b66 0x17204fc4cf0bbe 0x194c37b405d8e5e)) (q (w 0x23fc39a8e9d0bd2 0x261c126841508a6 0x4ae0f284cf07ee 0x4ac096c8531321) (w 0x4b40f2412b83ca 0x20ec41a812b0826 0x201474e89908257 0x4b641281e5106a)))) (q (q (q (w 0x62a0abc5ed008d 0x1b045e74161899e 0x5562ac815482c7 0x89a07dc10501f5) (w 0x68443a41678aa6 0x4ce129813282ff 0x7420c2c4b70959 0x1ad43e2418b9ce2)) (q (w 0x7be2e3863a83a3 0x302113c6bf09d5 0x17dc2ff40c1999a 0x9360cb83948467) (w 0x2082129c6431ba9 0x1af40c1427b8bee 0x38607081d48307 0xc1a0eac5df0819))) (q (q (w 0xd7c17842898c7e 0x29621b80a4852f 0x5620bbc71102ed 0x170c27a41598d3a) (w 0x1661b580588533 0xf2215ac6b9180d 0x1ad412e42c78c6e 0xbae2f5804684bb)) (q (w 0x11a160c2c1008d 0x179402342c98592 0xbde2f7804685e3 0x11a17dc5e1008d) (w 0x179c02342ff8ba2 0xc1e2ed8046860b 0x11a18cc321008d 0xc7402343218652))))) (q (q (q (q (w 0xc8e1918046863b 0x11a165c2cb008d 0xadc02342b98572 0x1d603a8046856f) (w 0x11a036c06d008d 0x81c02341df83be 0x8261048046840f 0x11a0f1c1e3008d)) (q (w 0x8d4023407380e6 0xc962ae8046846b 0x852023c241008d 0x87410b4215843a) (w 0x7ae10e81ea842f 0xcc2120c21d059d 0x8742f942cf843a 0xcc610e85f08653))) (q (q (w 0xcca03bc21d00ed 0x8741974333843a 0x87610e832a865f 0x1f0a055c6b90155) (w 0x584220432b8bee 0x9c613881ea867f 0xd0636187490b3e 0x9c62cf82710b31)) (q (w 0x201c41d87350155 0x4b423081410bd2 0xd0e4c8880503ca 0xd7c40381411321) (w 0x11840e7834305de 0xd021a1c0dd025a 0x20044c883418bba 0xff409581e50686)))) (q (q (q (w 0x337418c88368257 0x4b42308141100e 0x1cd405588068687 0x20ec40281410686) (w 0x1184095899105d6 0x2012095c12d03ca 0x264441a883b0a3e 0x5e2096c12b03ca)) (q (w 0x10844d24179899e 0x2f9a1a1c02b09fe 0x16742cd84070d3e 0xd145f28136868b) (w 0x1674203840b1802 0xd1617d8676826f 0xd2e4518dad1729 0xd864f0802b13a5))) (q (q (w 0xd9e4f0814112cd 0x25ba1bcce9d12b9 0xdfe1f481410fd6 0xb0616082b904ad) (w 0x4e21c0c35f1a61 0x333424e41398aa2 0x3bc01d818d0aee 0x151438682ed0c5e)) (q (w 0x1a6418d8163148e 0x1b3c01582eb1a36 0x44096403b8e6a 0x574008c01b002e) (w 0x1cd425f8b9b199a 0x6e04d8216802f 0x13605b804d0165 0xde24380370b41)))))) (q (q (q (q (q (w 0x1c8a04dc35b12f5 0x524344816b02da 0x31d409640b385e6 0x15fc69984a1125a) (w 0x108436982870b9e 0x866fe8020816f 0x33606682d905e9 0x31e20b1c3030439)) (q (w 0x5ae45c826901ee 0x138c039806d0259 0x11a0b6c50314de 0x316459942ed8536) (w 0xad21c1c1f901ee 0x72c11e439393f6 0x25fc73a86eb0dd2 0x171c35a860911e2))) (q (q (w 0x20b43e589fb055e 0xd940ce8b630f9e 0x74e66b81d2872b 0x26ec6f5831f1291) (w 0x8446ba43bf8056 0x26f44bc8a8305a2 0x23b2108c5c70c6e 0x1bf405c865d091e)) (q (w 0x1c744fb8b1f1bba 0x84442287a9104e 0x26f44bc852b0a4a 0x2adc08582d503f2) (w 0x18dc2ec83ab0dce 0x15ec66742118b8e 0x71c05c859b0f76 0x1ea437f8b1f0c0e)))) (q (q (q (w 0x7e437386bf108a 0x124c20c40b985aa 0xc246ba80f981f2 0x2e44fc8a8305a2) (w 0x844417879f0fbe 0xb542ec8ab70756 0x28744a486e703f2 0x178c54086c3063e)) (q (w 0x25e42e383bf1372 0x26a43678999137a 0x26ec4b081410c6e 0xc8406e89c30056) (w 0x270c49289c312c2 0x3f441d40b992c2 0x20ca108ca4309fe 0xb465418a0b02fa))) (q (q (w 0xc2620385df0989 0x23a465e8c291cb1 0x29b461089be877f 0xd9441e43c59416) (w 0xf6e3c8822a8793 0xb821eec0ef19a5 0x2e444b8e0d06ca 0xfde1578c7887c3)) (q (w 0x206c2698c8f17c1 0xc2c15687bb10ea 0xc940fc85c518f2 0x16cc4a483a30bd2) (w 0x26ec2be80b91332 0xfdc19243fb8056 0xac4dd83fb1382 0x2e42d989490746))))) (q (q (q (q (w 0x17a464089c087f7 0xff601589bb05ee 0x134c18581b50891 0xc9439f81f90b8a) (w 0xfec0bf83fd0dc6 0x26ec18d83c70afa 0x16cc4a483a30056 0x26a436780b91332)) (q (w 0x134c4488a62836b 0xfee134817f08ca 0x1bfc43a86071815 0x31e46ee829b055a) (w 0x151427e83fb0732 0x291c31a86410c86 0x1f2442e81bf1482 0x1edc4fc87bf13f6))) (q (q (w 0xefc18586b709c2 0x1cfc192830903f2 0x6d44dc8a810bc6 0x23a44bc89c50dce) (w 0xac4dd83c7137a 0x26642d989490746 0x6d64d486cf0172 0x7e45c387bb0615)) (q (w 0xe8c18d85e3064a 0x26e42da8324837f 0x6d474e89c1037e 0x16cc4a4802b1376) (w 0x6d64d480b91332 0x21d41df81a307e1 0x270414d82ad0bd2 0x2e42da85c50cea)))) (q (q (q (w 0xefa0d1c02b1376 0x171c33a41bf8612 0x178c0df89c1055e 0x22e459b81a31372) (w 0x3bc08b811501ee 0xac4dd80b9036a 0x1b3c19285b31292 0xf820d1c9991352)) (q (w 0x225c01589bb0a5e 0x171c08b8674836b 0x3a744e083f7055e 0x68c70681b5138a) (w 0x25241d189a9064a 0x2e401589bb0b66 0x32ca0d1c9c31332 0xb5405c83e18746))) (q (q (w 0x71c02343f78346 0x2bac58f81f107f7 0x217414d87bf0eae 0x2eec5368a7b05ee) (w 0xff631b82d50746 0xa6c0f882f707f5 0x29545758d4f163e 0xe8c3e887bf0eae)) (q (w 0x138c53143fb85aa 0x3bc00f82110a02 0xe6c5ec8c9b1172 0x26f447489791c96) (w 0x68c16a80b90746 0x84601589bb0d9e 0x124c6d380010831 0x7c42e985b10b86)))))))) (q (q (q (q (q (w 0xc0c1e3821d008e 0xb5458f81c70c6e 0x415782f68003 0x29c43e48a550536) (w 0x1a1410887b713f2 0xfec40e885d13fe 0x1f843c383fd0a8a 0x270406c8d910ec6)) (q (w 0xd6c1a889c51d3a 0xe8c4de83f706be 0x26ec0d182d50172 0x26e2000c9c30056) (w 0xa442e182118116 0x2e40f8821b0ba6 0x19a210dc9bb0606 0x26e42e186051b92))) (q (q (w 0x11c15b864f0116 0x290c1e681c70436 0x1a142a282f305ea 0x26c4ff8a6d0cfe) (w 0x271474e89c10c6e 0x20b43e4885d0702 0x27e43df8a711036 0x282417b87b70f76)) (q (w 0x9a40bf8e0d02c6 0x26ec00081150232 0xf1c4de89c30056 0x68c16a80b90746) (w 0x74c54089b88003 0x26f44bc89c10e7e 0x271435c80b9078e 0x22e01589bb0346)))) (q (q (q (w 0x134c4078ba90895 0xe1417788750f5e 0x37405c81cf0b8a 0x26e418c809b8346) (w 0x26ec35c80b906be 0x22c2f481a30056 0x270c00089490dae 0x43445c4115938a)) (q (w 0x1ee468a8b370a8a 0x2e4474840b1076 0x138461986d70346 0xe120b1c0011292) (w 0x19bc43a859d038e 0xc640b1844b09a6 0x17a408a8a81037e 0x1ae44e180dd0116))) (q (q (w 0x68c05c89c506be 0x22e00089490dae 0x22e208ace9d1385 0x127c16384ff020a) (w 0x32f4223844305ee 0x2e447489791852 0x26ec2e180011292 0x41453f41638056)) (q (w 0x35641ea88b9072e 0x20c441387d11506 0x131c43a82b30cc6 0x170c31b80b9095e) (w 0x26ec2be81151382 0x252404589c30056 0x21020e9c9b90002 0x225c40b85410dc2))))) (q (q (q (w 0xbdc20b8a39089a 0x2e40e9844b0886 0x26ec2e181a301ba 0x27044dc89c30056) (w 0x11320e9c08b022a 0x105c10dcd1719de 0xade225844305ee 0x12bc68b882b027d)) (q (w 0x58c0e082d3056e 0x68c06e80b903a6 0x26ec2e1863718e6 0x4544e089b90056) (w 0x22c4e186c10632 0x58e00089490dae 0x2914409888f10f5 0x20540b183ff15de))) (q (w 0x170c0c18319055e 0x270c01589bb0c6e 0x26f44bc89b901ba 0x44a480b90346) (w 0x58e04581151382 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008924527520972855),(1,1491011),(2,8302034746649542385821),(3,13134550210372281212969),(4,1769950938648330244),(5,16980582614),(6,100066162565253),(8,14631420108),(9,139103321989175),(11,9187564039927511048352),(13,69519654846967387146805289),(14,16712081601),(16,35062981303423047653826601),(17,36876406957862187805835326),(18,4501500985682296234013),(20,4612194981814492127285),(21,2040039),(22,100609676443681),(26,138555177050236),(27,73752924623204367513788549),(28,37783433354932895636430868),(29,945861454538645612335081119784),(33,4612194960923100094484),(35,8560081975006121230376),(36,1139547611433074913),(37,9335065932723051700289),(38,7674638256168252833927),(42,563017027187785757),(43,8486484176836352336015),(44,37783211921950815801483293),(45,9076694405056833142919),(46,1139543211977056444),(54,110510113611816),(55,37782843023111882524778549),(57,110510113595432),(58,110510650499112),(59,648593671881523241),(60,86441110967250403264249873),(61,4706091021332848757699277539786884),(62,10470203445),(64,886432171443916293582604255255),(66,262466260059102798556430442500),(69,9298167937677134987296),(71,71334740861516989435453573),(72,130302598054029),(73,389300641935207681905832873525591345864708),(74,38365811920806453636391324482660539411576364630033),(76,114852565098911132782436397),(77,40047699446706528999088403961480708137),(79,9335137999664482885833),(80,3137823),(81,767615915556053108325867659302),(82,4787225613019065034864830427971724),(85,6267898465674821210152483473072181),(86,67132261031769992436841700808414363654),(88,62870636590030026458628232),(89,4259861607985342453897949220749715571904536596),(90,62569327548896197049720968),(91,8855477612803018793106),(92,1835072),(94,1062177338530972410665328869395),(95,136902620348480),(96,77380587521269540593410208),(97,61964717119177838510112915),(98,127008962437172),(99,97020466483687788613476393),(101,1139537164662710374),(102,1387172460461588499),(103,262474420603587151727434194965),(104,139103321989303),(105,37782732189509659102978096),(108,34155954726156674057756704),(112,3837377684773578096645),(113,86321663205428),(114,86321663090740),(115,1860053720004730927),(116,1071984270166769830),(117,36876406930837838443765801),(118,13208364209366676987945),(121,20771662175347201345296185539804495913),(124,1468225710090280983),(125,100615985488004),(128,309519165370242854677112946708),(132,9187491968581456289845),(133,4612194981813821022239),(134,35062317049477068147122196),(135,89464347758918368374218773),(137,13245257676620287975433),(138,1139543211910029513),(148,89766727071536027625922580),(149,80273342496821),(150,9798992004),(152,262470492037476332791379714052),(153,8080543201829485658269),(154,86871082803233),(155,5030621959530304079452303908962463),(156,1117016417613045964),(157,1013430327111631031),(159,111225344864159681416273961),(160,16711688304),(162,708130115659372115451963482134),(163,70125999540869394259697826),(166,60452120674327989137670197),(167,63170543525470969849479185),(168,105563720646689),(169,175926223011871),(170,118211392823431),(171,132506789158952),(172,5192918373956085552022920720212168),(174,1121520016971981000),(175,4501428928088258117663),(176,123709689569481),(177,8412724222139076509728),(179,122609976574111),(181,554644893970047188255707103273),(182,609136624958968043875427598376),(183,1135039063399170237),(184,7932924208295196221575),(185,36875705765372818387845142),(187,5132046386948660105942762339450932),(188,72846340961486832418758792),(189,2072790),(190,945894397951652459648438296659),(191,123154966519841),(193,34156213151735781605679149),(194,8781663607213298098318),(195,1121520016971980998),(197,8302030241950000717958),(200,15237519568823499866150),(201,8892402627247810994377),(202,12281348136),(207,11806479192864413949969),(209,15033499700),(210,313097663486119759487362309203594194526240),(218,9187487440794183721001),(219,139103322161345),(220,9445818456958974550161),(221,9335137996365679403184),(222,1753190),(223,596757225082708652930213945480),(225,1441214007528095761),(226,562985691240595485),(232,14020088513049668362285),(234,596756318240729450374000459909),(235,59156568563266547544185103954687098884),(236,767597181486164828231710466101),(237,6004316231099598000573751083728900),(238,9445872500154033217681),(239,90718635196456),(240,125905154768936),(241,125905155432488),(242,131951194325124),(243,9335174023513431007433),(244,125905155432500),(245,774709854475821097),(246,93997819861729392307134505),(247,13208377720165357707305),(256,9002853371271070253108),(257,3800452653286959759407),(258,208915598319645),(259,127005338427432),(260,127005875298344),(261,567611759503734256304188129306130849841196),(262,10957874943722883891238),(263,8707894651364148551732),(264,5132038956890351361951382262390884),(266,819750800901324841),(267,1035923583015108649),(268,8892371093252916764838),(269,279805582444908602832110034964),(270,105565330513961),(275,1387141674270367773),(279,943345372953688209717109497897),(280,126455716831369),(281,33853944789819433645621292),(282,11208302632),(283,594279228867341117484577095732),(284,1153045213423575185),(285,4612194981814492168223),(286,500914421643819640010615308132436888911916),(287,35737819324457),(288,7084346957107567919145),(289,309520072839564478126647050257),(291,170427993702431),(292,136904230486056),(293,1445691218205130783),(294,1441187618577842207),(295,1022576255292702173607146012702),(296,13245325257006199382081),(297,4501473984978004402223),(298,37783101291024319976538160),(299,102266259734690),(300,86871888109601),(302,2535603290470878943056944557228052),(303,8560302679977648242821),(305,111225344864159680141066285),(307,11437445226701668032534),(308,123155906043937),(309,1117016415599337500),(310,8265109719557211693089),(311,1108007568553533587),(312,604184865318429929678664278057),(313,8560329705974398378119),(314,138554371768461),(315,77380403053824954267336861),(316,10957829906074121445417),(317,277331515718263861816842534956),(318,136350045577249),(319,136349911359521),(320,15385147574505181773853),(322,37783101291044110716018729),(323,1071983720276877513),(324,37783101327077308130410554),(326,495441593105834006),(329,4280140074941199900727),(331,15385147566805177770004),(332,13209336992383881748558),(334,1441187618040913952),(340,1441220604597739537),(346,7708078290577981584557795260669972),(348,132503030849576),(350,633898146602654646518383493313),(352,1085469776657268776),(353,869296994543485073),(354,15089999660526313381934),(355,279805884750290101520522616863),(356,132504104607784),(357,132503030603816),(358,557133471090570215878402940969),(359,136352328237097),(360,68626385287509873659948683947267604530),(367,12282388532),(368,309516143055693821953406476320),(369,12013690932),(370,106115556941876),(372,1026944425064693790),(373,136905372803112),(374,8560036937908456136744),(375,1387141674136010772),(376,136904835899432),(379,136904835670056),(380,62871706577752443885592712),(381,132506789388328),(382,12684795956),(383,128108608659496),(384,9002857882567748780084),(386,128108474212392),(387,128108608430120),(388,1085493418036633736),(390,16913473660),(391,563009331411722271),(392,614066016335491393406110179348),(395,12953509940),(396,16711606312),(397,16712114228),(398,12953509928),(400,16711688232),(401,12952436776),(402,16710533160),(403,70126220946838673094656133),(404,8855486620552901754921),(405,519972228317351984283084773371408185507884),(406,136352328237109),(407,136351656091689),(408,9150666052579048063017),(409,136352327180329),(410,71946980553112359830469520481849671702),(411,8892375593002575192173),(413,4612194981816908103740),(414,1878034033922203674),(415,8560302679977648242884),(416,616566985794377865343298609193),(417,127008492937366),(418,72846562344935913623519272),(419,40878629220683116080474544848105685142),(420,11806767449630455439392),(421,703224901470710635346438389791),(422,10330316304961767612424),(427,557138004968402315688916795444),(432,876646),(435,7517069376),(438,14020088508101261893661),(439,262462633392378466706752110620),(440,11363649248705133256724),(441,307041168527758110209454997532),(442,4612194981816908365884),(443,9445746393866841956512),(444,9335174030109829496896),(445,1080950232232017972),(447,136897520074816),(448,11363757335096324431892),(449,255035295166683587640348016648),(450,2398346974699693834257),(451,7748189984737403504464144032432159),(452,16443547700),(453,77380587593326032367927348),(454,139100905775156),(455,1139514621251829917),(456,76473782561664169112469697),(457,8458527445913093390243843558252564),(458,309519165776233361033744687133),(460,4611978784842451255318),(462,16442687540),(463,14905446628856175190060),(464,963875883843559485),(466,1441187618040832017),(470,210021686665247),(474,262462633466165444101101944862),(475,9445746396065931976861),(476,8781690632659889864870),(478,860288145685758111),(479,596757224898214188945348567176),(480,1842008532686258180),(481,3800484172986658922518),(482,124829523650764230888316990),(484,4612208471721982033949),(485,51177428023221085793892452638474272774),(487,4564091872093458728512109260570781),(492,8781695141207789461705),(493,15200585517488947904520),(494,1396198901975277618),(495,563009330606391325),(496,2398346975800010883104),(497,626467786025548770678129852580),(499,9224385467181551575197),(500,16107044928),(502,9187564039927376830671),(503,30225949706235848704466948),(504,72845344589573134576918664),(505,309519165886922851918656495669),(506,9076622340864584368191),(508,1139543211977195725),(513,15385147558008749203476),(514,1459221259950268420),(519,76472860120872193237770402),(520,9482729959504903151766),(522,125358017388676),(524,179225630400518),(526,4612100385330925314080),(527,851275997957562420),(530,131956026753228),(531,1080987620459790493),(532,2535576056092209226105308012036140),(533,1080969473349263401),(534,287221736446438968159098896404),(535,1139514621251829812),(537,5192920853160968417173928217772233),(538,8892344071655152689311),(543,74357535124984168784773257),(546,563012080190808117),(550,1612350795918647366),(552,15053020595190753755202),(555,136352394297396),(556,1085491220019945617),(559,10920981455571303841809),(561,100066161860671),(562,968361341596360756),(564,9335174030109158121524),(568,3969690555134157295794631275832246199942234148),(573,20771439044079737523194988997667700765),(574,9187577559522687508681),(575,864795044049289269),(584,13577312604388730724400),(586,10469416981),(588,33551602631941033747300382),(590,1035942826683719814),(593,131948911960085),(596,8560320698774203703348),(602,7933050311282644934790),(604,28412155085388941015285768),(605,9003056068993060839629),(614,131407076245681),(619,1153060607929049303),(626,9445872508950931791924),(639,122060220711062),(642,1013428127551529110),(643,115154243070420634778779670),(645,210015110414430),(646,126035018123768025208995866),(647,1153045214363517088),(650,8892375602350102446216),(651,5132006767729099273997422941159575),(652,2535581007550171806211996372992020),(654,287230501269325153310247092244),(655,9187564039927041171508),(668,945823972857008596563400310814),(677,32040039506528530462162974),(685,584376917663376681140766351505),(690,563001634159239199),(693,37783433323410446352719904),(704,7932955736241568268438),(706,11363464594522804396052),(709,1396149973305188390),(710,8855477612803018834121),(711,13134550210374361489413),(712,124523971655826516107239465),(715,633901773822875877823273894048),(718,1062977070777794724),(721,9003096601389707141321),(729,16711606324),(732,16711860288),(733,1753281),(734,1616852743728062486),(735,4058752127206559244326),(741,633898146455049152787792527496),(742,93998041227164624691322918),(745,34155991790787105210671142),(747,36876296250373396387782697),(748,33249297426074484062199849),(762,37783101282017120587538480),(764,8486484173537817460935),(765,586852192503846489082196140073),(766,876598),(768,13577312604388663361577),(769,210014103412795),(770,13577312602189103489072),(773,3726535069304258691113),(774,117659959279639),(779,77380144848956864352297136),(781,37480722248663321169739820),(784,564558692109422070631152033820),(786,77380107905922524633079953),(789,77380587570808036982833302),(790,9335097462319832735945),(791,134705074331846),(796,71334740861516989099909265),(802,4237311749177297981555786200275051154778791982),(805,8301967182756440096913),(806,131957436235982),(809,131407076245678),(818,7261652348471514111895649307656295),(819,15053020597939398524959),(820,63477898173746689243558689373604397100),(821,9335137992517187502281),(822,9076811512392852299977),(840,8052884167513039563336315427954692),(868,7932969247040450379935),(879,8302034753246343700625),(892,1121521663822561344),(900,37783212016539602115731488),(901,8302025743298309906577),(909,7674750867053080780933),(915,1080982120351064196),(923,19647258425752038678978582),(929,170427993604127),(930,13208377720165559099433),(931,1787965337157812228),(933,1823994134176776196),(934,7932955736241568268447),(937,1391681012119601212),(938,3514653),(939,3547445),(940,1860038327513047078),(943,3481873),(944,126033542186047456325828627),(945,1751958533056086060),(946,1769972931565568044),(949,3449113),(951,3514649),(952,3547417),(955,3318043),(956,3416349),(958,262470492037476332793191841836),(959,3383583),(962,3547423),(964,3252517),(965,111225344864161882050388047),(970,3449129),(971,3481897),(972,3547433),(974,307041169708493860410606764060),(975,1783483730447679532),(976,14942340130748496445506),(977,1819512527466643500),(978,1842030525603495980),(979,1040453574143393993),(981,72845455256526777952116878),(982,1711436585662906428),(986,2924855),(991,3547447),(992,15385134050509878386741),(1000,3547457),(1001,9297978754048064987190),(1003,37783101318059662709923844),(1007,3252551),(1010,8744801651410163278022),(1012,14610298737421724516418),(1013,1139547611097202752),(1014,3318109),(1015,517249969382001810154369715882618668826668),(1016,117658213589013),(1018,3416405),(1019,3449173),(1020,3514709),(1021,1013431426018943109),(1029,3416421),(1031,3481957),(1032,13171497736768433192980),(1034,33249260523574189116170278),(1036,3449191),(1037,3481959),(1039,2150098843603716459575852614696964),(1041,4316961487351297048608),(1046,3481969),(1049,15237560107816880586802),(1053,123155101302916),(1056,8458398706495535807934369781587988),(1059,15790975927630359339028),(1065,1121528813736173783),(1066,589388335463103144206827516689917627498502),(1073,136354073264332),(1078,8523395679379461947524),(1079,32038858784290777862602780),(1088,160950945486629979074735554577),(1092,767554863178799545422083964932),(1103,11806425149670295044137),(1125,59485184138906111196473273614839693356),(1126,2352920464969080453205648971374612),(1127,8301940153461960220805),(1128,169329153237045),(1129,138554573168781),(1132,4611978781543446609949),(1134,4612194980714644938793),(1137,9187491976835109216406),(1141,9445872500154502996125),(1147,11363716799951167463444),(1148,14020088513049668231213),(1149,8523395679379462021252),(1153,4612208495362153340976),(1165,14020088509751603486811),(1169,115465624150917801633890374),(1170,16711688244),(1171,67103315957858958371430554),(1173,146465474530399104701614425182903307937953807208108227323754684420),(1177,4706076166052303528145285402607748),(1181,8302003219252859297927),(1182,1044945627757191249),(1184,1117003217700716560),(1185,77380144799410672321093833),(1204,1720443784716410974),(1209,9445818456959444811983),(1211,7464233777429549245094465548714012),(1217,93394057986749173678776356),(1222,2150190453584585897409895756611588),(1226,1787965339640979460),(1240,1819512527936544812),(1247,15237519568823499931710),(1265,8892402629996791210129),(1267,13208422760010325221414),(1271,11474167580812160262173),(1272,210015110283326),(1273,1720443783440949279),(1274,287236245327382478658266857508),(1275,169328817659957),(1276,3383607),(1277,3416445),(1279,1720442135448969278),(1281,1085469776657268881),(1282,1720545488266518559),(1285,3383679),(1287,563001634629001245),(1288,1261043631737978888),(1289,4612194981816908087344),(1293,141304224751680),(1294,141303955292224),(1295,8523395679381877997679),(1297,136350246895646),(1298,11363685274753373151252),(1299,3121473),(1300,9445818456959444811977),(1302,4612194980714175078429),(1305,2548021),(1308,4169419059958408093725),(1309,160950945671151468505186172948),(1312,210015110414398),(1313,999917328266420359),(1315,1720443783441031223),(1316,287230501269325153310246961172),(1318,37783101291024319976439840),(1319,4501500985682430394400),(1320,309521886228302928163606331430),(1321,2629943),(1322,1441187618577842208),(1323,36876296250373396186456102),(1325,76473450466227645402628272),(1326,4612172442924828983328),(1329,7933005284632488460420),(1330,9150490364358582894632),(1334,1720437186975481918),(1336,3416373),(1338,9445872508949925167261),(1339,262470492037476332793527459884),(1341,4058707070319363227680),(1344,1153058410315161801),(1345,3383655),(1346,15237519568823500128294),(1348,210013029646387),(1349,9445746396616157946057),(1351,37783101322570960462135344),(1354,1139547610023682263),(1355,1153060608667254963),(1356,15237506058024618049606),(1358,3468280652822214918176),(1359,3121461),(1360,11400650854583918886972),(1361,309521886338902304169849552916),(1362,37783211921949166198513696),(1363,35061247115800046077214740),(1366,1044949476249731081),(1367,5192923323600253524790751226568840),(1368,138555311251631),(1370,1396151622304153638),(1373,37783211921949166332772384),(1375,257511175503540295367743766536),(1376,2398324455052759318560),(1379,4501428926438655279142),(1381,881448370989392170525762625604),(1382,623995533130310267332200071364),(1388,1139531116677685405),(1390,9445746390018416697501),(1393,8560226109437798129797),(1396,1711436585461653596),(1398,519971729674304447843774417452243958054956),(1399,13134545706772720951337),(1400,170427993727007),(1401,8855464076159572877366),(1403,287221736446443471758726266900),(1406,309521886338974364513270726688),(1409,8302025743298712903840),(1410,8117414155484147056661),(1414,302206466937805720125092042900195741319176),(1421,13423050773),(1423,169328347856932),(1424,1860038327513047062),(1426,11437445230550092947487),(1429,72543150154257864512987270),(1430,4949482415780776796520441406890021),(1431,8302025743298779676831),(1433,1396151622304055327),(1435,1108005919286091926),(1436,15385147574505182167132),(1437,10920981455571303825425),(1439,229256563433501),(1441,8892371100951109099721),(1445,1441187618913329169),(1446,7084252354570109820981),(1448,37783101313563761341874224),(1449,19647332212727234408218646),(1453,1441220604597764125),(1454,37783101322570959992520752),(1457,11806425149670160670752),(1458,9445818464106941358256),(1459,100066027552789),(1461,1720442135448969310),(1468,118210789040275),(1469,1117010917370028164),(1470,109960826789897),(1472,33551491928950896100589612),(1473,279807698323500495343442247728),(1476,4612194981816907989030),(1477,122060220711091),(1480,9445872500153832251552),(1483,114852565098911131373150253),(1484,9445746393866908729503),(1485,9445818456958974943392),(1487,9445746396066401747101),(1497,73753035317191151377784965),(1503,1080943079768596521),(1504,73753035317191153861034117),(1505,66497856797758229383905413),(1514,122060220211335),(1516,170428463505427),(1518,1117018059497611305),(1521,108202698242202934377373737),(1524,886440029462153668465804509285),(1527,62871559003799854209179781),(1529,1396149973036711967),(1531,633901773896676362166604251298),(1533,1711436585461653564),(1534,14020088509750529499195),(1535,227057540644958),(1536,1117010915759415428),(1538,1441214007528054801),(1542,1085493418036633764),(1543,1040455223679312073),(1545,108312969494662),(1546,9445872508951536099516),(1547,10920940921525859852293),(1548,11474343214599618478097),(1549,10367538570177045381128),(1551,118210788769887),(1556,8043748802220925706402),(1557,14905446628855839596585),(1560,9150584977888808198276),(1561,968389382095954055),(1562,8560316192426267582662),(1563,4501428928088392564768),(1565,4612194981816908169281),(1567,13208332683068297371689),(1572,1139547611097530583),(1574,1616826354777866278),(1575,210560637919251),(1580,1400637077774827528),(1583,19647332235249081641074710),(1588,8560257638483815964807),(1589,8560316181430479683716),(1594,1044949476249747589),(1595,8560316185279173566662),(1596,255035295425001063863829135382),(1597,93091014645392451370721300),(1598,923348437818286213),(1599,114852565098911132782657613),(1601,8892371098751414640836),(1602,999917328266616967),(1603,1720497661390233703),(1606,13245271187419505696800),(1608,117658347823127),(1611,1396151622304153631),(1613,421967749342159459622661963987299036446724),(1615,9187491976835109413023),(1616,13208337187768711651407),(1619,623995533130310267332200112324),(1620,9445746389468392456351),(1622,76473782561672966145056988),(1623,9445872513900143747292),(1624,1787965338030366724),(1625,2398355985748044693536),(1633,36876406948852789460844624),(1635,77380144848956865694474416),(1636,1445707161794961430),(1638,9445818456959444656288),(1640,67103426737414140121596054),(1641,1396151622304153622),(1642,8781695141208057897161),(1643,4612194980714980483113),(1645,9187491980684071280797),(1646,1387177409069375541),(1652,1022632168259496368033604354070),(1654,1607818055877165076),(1655,2941237),(1656,1108003719927685270),(1661,11806208975237504294929),(1665,15348159470078624301064),(1667,14130701413602044952646),(1674,122060220588179),(1675,11363649242107862130708),(1676,20771398479259925572409333558976823340),(1677,9187577559523157352663),(1681,19647258425752038611853334),(1682,9335137996365948010660),(1684,96718677764131257546350633),(1686,1387144422915194909),(1688,11363757332347545362452),(1689,8855513641600037798089),(1691,1013428127148531847),(1692,8302034745000006516893),(1695,11363649245956354154516),(1696,8117288054694580748349),(1698,8302025738900263403679),(1699,9335137994716411928752),(1701,14020088509751603241019),(1704,1720443784716410942),(1706,4612194981816908103728),(1708,175926222913567),(1709,107598678058756990325727277),(1711,8117414157133615939717),(1712,77380587593335930254500013),(1714,11363487112520941248532),(1715,14610384314611744227394),(1716,1139536064882180124),(1717,139103053611036),(1718,9335137994714801275044),(1719,3991983132392807325053001755931206494487461892),(1720,487302628465918862920328353238210247467012),(1723,1720437186975219763),(1733,107598678076772488547999780),(1741,1013398437381013534),(1744,1720442135448633391),(1746,13577312604388730609711),(1750,16644276245),(1753,1117016417478754461),(1757,77380144848943670346776751),(1761,13208891131072969490470),(1764,108203030288100962167349295),(1773,13577744987886713684072),(1774,309517049787010571166598676524),(1776,911158025127196121707256872997),(1777,33248928320056223494045713),(1778,1139547060267884750),(1779,14093821435703147896863),(1780,1139535514053419196),(1781,3800484172986658922516),(1782,1121524412534521910),(1786,9187564039927510933664),(1790,3800484178484351377449),(1792,8560329707621518287023),(1793,74357793388417197140197542),(1795,16175145191),(1798,123155771826209),(1801,279807698323486957053413761044),(1802,13577871053491706396720),(1805,1387144423049437213),(1808,37783101291024319976538153),(1817,15089945617330784911409),(1822,1396198901975277621),(1823,8560302670631463428232),(1825,74357461319989076585472166),(1826,8301899612812734611484),(1834,257509664014224383754369138696),(1839,1080990367828746281),(1842,42540427859474805082888178847107416081),(1843,2854839787724705391035535288844856809094455316),(1844,15089733899766565249030),(1857,4612194981816908365865),(1859,4612235516959112183837),(1860,210014103363639),(1863,9445746393866908999839),(1866,1387177408263913501),(1867,1108009218089869462),(1870,1139547611097391305),(1874,37783101291024319842279472),(1876,37783211921949166198325279),(1877,37783101282033065653624863),(1878,37783211921949164319268893),(1879,4612208471720438521885),(1881,2535581008456939921856172757729324),(1883,9445746393866908721297),(1886,4612194984563271082013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c0b38b3719a1 0x70636b84070816 0xe5c45c85450cc9 0x282c4df8d591246) (w 0x20c441387d11506 0x112c20b84af027e 0xabc0008949088e 0x74e31b85c70172)) (q (w 0xea46ac83c50f91 0x102c0e087271172 0x26ec15785c703a6 0x23a401585e30632) (w 0x270400089490172 0x270c0458163022a 0x26e466b83188117 0xf1c4e2873f1502))) (q (q (w 0xf1208ac9c10172 0x1e4c3c88a710796 0x20540e781fb045a 0x58e2e382af0c6e) (w 0x26e40e085e303a5 0x25e44e0831902c6 0x46c0d189bd11d2 0x22c13682690232)) (q (w 0x26ec00089490172 0xb2a08cc9c30056 0xd7c35c83f10136 0x6fc4e283bf1372) (w 0x26ec08c8e9d0bd2 0x9b459b89c30056 0x634134817f1c1a 0x44a486d70116)))) (q (q (q (w 0x26644d481a30172 0x2a9c0888c5e8003 0x2702045c2d50746 0xd7c31b89c51d3a) (w 0x1afc1cb8a4914f6 0x1442d9858101ba 0xac4dd8bd50a8a 0x1b3c28186af02fe)) (q (w 0xab4029804f1386 0x2664036806b10ea 0x1f22027c0b90002 0x25240fc8a550eb2) (w 0x21d40bf82ad009e 0xac036806b1376 0x151405c89c31332 0x26e2027c00117aa))) (q (q (w 0x27042bd857d0682 0x1e445418a850b5a 0x26ec000805f0456 0xc3c45c40518056) (w 0x35b43038167138a 0x26e44e0859d181a 0x26ec4cc85c50b8e 0x14e05c89c30056)) (q (w 0xa5c35888171b85 0x271455886dd0c0e 0x270474e867b0cee 0x7ac0298051055e) (w 0x8c410b82450522 0x1b3c4cc800103e2 0x2e44e1802b1376 0x13c41d84e301ba))))) (q (q (q (q (w 0x6043d540518a8a 0x225c45c818d077a 0xd7c507810d1492 0x2e44748e9d138a) (w 0x26642d986bf01ba 0x14e1cb85451386 0x9a470681630421 0x1934157863714f6)) (q (w 0xe5c02989c1022a 0x10e421e80510b02 0x10fc6788545082e 0x3fc68a8b7905ce) (w 0x25e441d807709c6 0x13c000805f137a 0x2e401589bb0d9e 0x270c4cc85b301ba))) (q (q (w 0x18b410d89b880a3 0xf6a029c2d30d5a 0x14a036c5c7150a 0x1abc281843f082e) (w 0x45403681f10b02 0xea445c810502ce 0x270431b8a7b072e 0xac4dd86cf00be)) (q (w 0x5fc4e185b301ba 0x1440388875055a 0x151405c80011332 0x73c2ce89b880a7) (w 0xd7c52e83850c0e 0x16cc74e85e9138a 0x5fc01980311386 0x1440388875055a)))) (q (q (q (w 0x1de05c80011332 0x271439f8a810349 0x270c0158999078e 0x2e443a82ad0d7e) (w 0x17ec1f1409b9382 0x1b042f1859f0b3a 0x1e4c53880cc81ff 0x20540c1822d131a)) (q (w 0x3fc4dc81cf0c16 0x14c31b85c70136 0x5fc15680771382 0xc4019807110ea) (w 0x16cc35f8051003e 0x402f89bd12f2 0xac4dd86cf1332 0x8aa019c0b91386))) (q (q (w 0x14615785c7041a 0x27ec3cf8d67172d 0x265416d86430c82 0x2d4c5608a4f0f96) (w 0x7c038817f14aa 0x5ac0698465025a 0x1b9c02789bd12f2 0x3a744e286b7036a)) (q (w 0xe8c0fc80511382 0xac4dd80331292 0x266405c800100be 0xcdc52040539386) (w 0x13c44fd885d0dfe 0x2c941c187b70f7e 0x27042f488b904d2 0x26ec1d181f900a2)))))) (q (q (q (q (q (w 0x2e4000805f0056 0x1adc37389c31332 0xb542a28ac680ef 0x1dc07e84650a02) (w 0x1c4269883b09c6 0x14c14d82ad10ea 0x3a744e286e7036a 0xe8c0fc80511382)) (q (w 0x17c05c80331292 0x1b3c4cc804f0002 0xce4e1802b1376 0x1d40bf808b0491) (w 0xc9435f80b90002 0x14e4e189990066 0x29ec4fc854503b1 0x18dc60283a30f92))) (q (q (w 0xc644e089490566 0x14c1af89c51d3a 0x20ec43a817f09c6 0xcc0398075064a) (w 0x266401586cf1376 0x405c804f1386 0x23da019c9a90003 0xe7c2c5404f86b2)) (q (w 0x3952029c2a51856 0x174a03bc067039a 0x185a045c5c703f2 0x14d4008409b82ae) (w 0x15444b940d38a76 0x19cc15c865281fb 0x19e207fc1570136 0x4463298d610482)))) (q (q (q (w 0x19e208acc151a49 0x89a08cc4c90c4e 0x27400d411b86d6 0x2762aa80108037) (w 0x143c2bc84850021 0x38cc228416386ee 0x6b40d3886082cf 0x3c00a812c82d7)) (q (w 0x584597400f8032 0x662008aca802b 0x6b42248537079d 0x3c26880750dbe) (w 0x149437e823c82ff 0x68e0f882ec8303 0x4aa0d2c3310895 0x6d6038806b1a2a))) (q (q (w 0x85a0dfc4fb18f9 0x87c58f41d3851e 0x3945e1830083b3 0xb7426f883283d7) (w 0x846157824c841b 0x49a10bc35f1699 0xb5c21640bb8176 0x2ee05d8174824f)) (q (w 0x348a0bac2eb1891 0x86e1ae82d501ee 0x2bba10fc0f70e6d 0x42113c1cf19da) (w 0x2dc4e742318aae 0x60c4c68814847b 0x90631b82af0c16 0xba2122c0cb1375))))) (q (q (q (q (w 0x250c0ae4249821a 0xd7c12442698e6a 0x2302124c5450d72 0x43445e426d821a) (w 0xd7c124826d06ea 0x266a14bc5450d72 0x12241ff80dd044e 0x13241a7857902b6)) (q (w 0x5d4008862314ea 0x442983ed152a 0xac12287291d3a 0x27e471e83c4854b) (w 0x2f643a542b78746 0x1ea442e80ad0f7e 0x3841018a6d03fe 0xb541d185d3056e))) (q (q (w 0x14ca070c5c30afa 0x202405680190fda 0xadc0ff81fd0f52 0x170c2be86bf0ba6) (w 0x80e0f389a2815b 0x27340e788411a05 0x21f425180690406 0x2efc36780490b82)) (q (w 0x22d2101c72b0c4a 0xea445d82b783ce 0xae631b813514f6 0x20c438b87d10691) (w 0x12bc0b0813f02b2 0xb5e2b9856f031a 0x2a5c39383f514f5 0x2e44303808f031a)))) (q (q (q (w 0xca44fa81f102c2 0x442c181cf102a 0xb5c2a285510572 0x1b0435f802b0c6e) (w 0x1b3c02485c1152a 0x1cac3128bbf11d6 0x23e10183c7043a 0x4264cd81091289)) (q (w 0x23c18c82f105ee 0x91415280010092 0xa96367802b0a46 0x1ea2037cdfd00dd) (w 0x374124424f849e 0x57c1c288608493 0xd7c3738249039e 0x2b742bc818d0a8a))) (q (q (w 0x4426482390ade 0x214c1f6873504d2 0x1b8425d415f8a46 0x13fc35581610bf2) (w 0xac08288e31d2e 0x154c2b885730d9e 0xf1c10e82498d86 0x209c54186648573)) (q (w 0x3a9409f83971296 0x171c15786371c42 0x21f2173c9cd138e 0x335c1c289a30dbe) (w 0xb9a176c35f039e 0x12bc1af802b0572 0x69c17685530ae2 0x1afc0a642b98aa6))))))) (q (q (q (q (q (q (w 0x374086414d86be 0x2152173c6bf117a 0xe9c42e861103f6 0x38844b48b5100da) (w 0x9b445885c7055e 0xd7c35f80dd021a 0x101c0b08aac80db 0x22fc0a6806d0bc6)) (q (w 0x4417380dd021a 0xac2a285510a9a 0x22d2036c35f0d7e 0xad20a6c9a30476) (w 0x4ac53889fb0816 0xf5c68a8c850f96 0x178c5df8135043a 0xf1c06e814d0dbe))) (q (q (w 0x1b615c806d06be 0x1f243088a0b0655 0x35641878127026b 0x37415781970752) (w 0x1b44c089d7117a 0xae435f802b0b06 0x8ec4e6406d8dce 0x37414b82ed1176)) (q (w 0x335c4eb414d86be 0xac036814d138e 0x1494291815f0572 0x4152830d0a56) (w 0x1b9c2318c3680db 0x15e42a2818d06be 0xc64264856f15ba 0xfb439a82690022)))) (q (q (q (w 0xe8c12789f6829b 0xc1af89dd12a6 0xbc40f18bc082bf 0x1a94579824f8d86) (w 0x4ac27083e70486 0x1b7c69b816110d2 0x57c01480dd128a 0x9bc0b4814d0d7e)) (q (w 0xc642a985710d9e 0x11144a6415f834e 0xac18c815f13ae 0x28941c3415f829a) (w 0x1f243e58a0b14e2 0xea41878153024e 0x262c25188c1032e 0x22b2121c35f0d7e))) (q (q (w 0x90c01483190476 0x182409a424386be 0xea41878153024e 0x275c45e80dd032e) (w 0x1b9c0af82431302 0x5341af86bf0056 0x1f042768380826b 0x57e42e88570eae)) (q (w 0x14ac000806d0269 0x148c152830d0a4a 0x194c501811880db 0x11fc08886f504ae) (w 0x188c264805d195a 0x1b0401583ed0022 0x4460078a950e56 0x127402d817117ed))))) (q (q (q (q (w 0x13fc0b086a70d5e 0x154c082856f0a02 0x1cac36086cf0056 0x89a02dc00f152a) (w 0x268c0f389cd09de 0xac4eb88a106ba 0x148c1e38111092a 0x28e415b82e88233)) (q (w 0x151453d83a91106 0xac291863705ae 0x170454a872b0d82 0x4d615786cf0092) (w 0x7243448a0b15d9 0x49c57b87c90a92 0x14b41ae851d1476 0x226c1d48d590a4e))) (q (q (w 0xac09a8981117a 0x125408c82af0d7e 0x16c12c83030bfa 0xc3429183c7043a) (w 0x2ac69f41198002 0x224c44c85e9026b 0x5c61af88530e6a 0x154c332818d1919)) (q (w 0x18dc44183970492 0x171c11d8e210c42 0x1bc44581711142 0x226c1af83c70a46) (w 0x464297889d0056 0x2b2037c001092a 0x222c44c80e10a12 0x2b6001889b113a)))) (q (q (q (w 0xd740ce8aa71289 0x125435f89a3015a 0x5d418c82f105ee 0x1b3c015830d0092) (w 0xea056c06f0002 0xc642be888b02be 0xac44d88531132 0x222a01dc52f0dce)) (q (w 0xec45080290632 0x1bc056852f1136 0x6036802b0002 0x73c4e784071349) (w 0x56c15684891476 0x8e41a7859710fe 0xea453a86230992 0x3f4461827d10c6))) (q (q (w 0x1cbc06e88eb09ae 0xb0404d89a48077 0x218c53a862306fa 0x3c39784d701fa) (w 0x269201dc03b00db 0x69c56c857102c2 0x25dc6f3406f8aa6 0x2a2204dc2af0b8e)) (q (w 0x8f45ee8d1712ee 0x27642108b79016e 0x2bc44d289550136 0x27e45058a71105a) (w 0x35643e487cb0f9e 0x263c03788c30752 0xabc37d80dd0286 0x148c4e1803b13d2)))))) (q (q (q (q (q (w 0x2ecc023409b8002 0x380c0968e0103c6 0x1b1c17f857f04e6 0x2692023c2090dae) (w 0x6b417c40ad8002 0xa6c159894110fe 0x153409c8a7b02c2 0x11d433040e18a8a)) (q (w 0x1524416879d08d6 0x356453d87cf0a12 0x38436f887f0566 0x263c4f089c30a46) (w 0x37a208cc3a90286 0x335409c8207071e 0xc1c1ec80e9067e 0x18dc4ec8421181e))) (q (q (w 0x9f405681190c6a 0x27a437d806f1186 0x429189c30076 0x2cba01dc00f0136) (w 0x69c4d2809b899e 0x2b600089c30a46 0x2e044ec81931349 0x2904177863504c2)) (q (w 0x1f243e58a0b14e2 0xc3c0a981270a8a 0x230c13e83110752 0x37435f898f015a) (w 0x27b4295852506be 0x2692056c0010076 0x1cf44e181a704ee 0xf1c000803b015a)))) (q (q (q (w 0xa245058a408233 0xc3c0a981270f92 0x464461827d0752 0xd7c29280ad13d2) (w 0x1afc4c7803b13da 0xf9a01dc00101ba 0x2b62708e970d3a 0x4361d488230219)) (q (w 0xd742a285531186 0x46645180d504fe 0xec0adc52f1145 0x3f4008415f8002) (w 0x3f639783f909ae 0x228c07e852f13d9 0x44e1803b0232 0xf1c19940fd8a46))) (q (q (w 0x57c4f641938002 0x72600a89a482bf 0x11340208037139d 0x30a44ec840900e6) (w 0x71c4d2842114c6 0x1f2c5418a7105de 0x6a443f81c30f92 0x105c34c86ab0392)) (q (w 0x345427f85011d2e 0x2a9c4aa86d7020a 0x9fc1ae807d0d7e 0x3c08c88a301aa) (w 0xdc402389ce806f 0x36844ff877d13b2 0x14b465988d10d12 0x15245058a711a2a))))) (q (q (q (q (w 0x1f243e589550a12 0xea40a9821b021a 0x263c4f080371186 0x228c06a827f06ba) (w 0x148c4e1803b0232 0x407e89e90326 0x222a000c00102be 0xee44c889b1bd6)) (q (w 0x2e2011c6370045 0xda43be40478002 0x2e635c8d31009e 0x385207ec3690b09) (w 0x3444aa415f905a 0x56c4f641938026 0x11c000896d0326 0x30042058acc82b7))) (q (q (w 0xf9c05686950d4a 0xc1469c801509c2 0x148c46189a50393 0x44b681af0326) (w 0x21746d080b88437 0x15243db87bf14e2 0x1b9c2b28af10762 0x8f618e89548173)) (q (w 0x278410d82438172 0x149406e89e9131e 0x25b40c989ed0a56 0x86e023815b0002) (w 0x25546af834f0071 0x2cac05689271802 0x34dc5818d39002a 0x1b9c29188c3134a)))) (q (q (q (w 0x273c30480dd035e 0x44b6819313da 0x278410d824313d2 0x149406e89e9131e) (w 0x64c4f6815b0a56 0xe6023800112da 0xe42a982431185 0x278406e85250a56)) (q (w 0x64c4f689e9131e 0xe6023800112da 0xed410dc5490ef9 0x13c6a881f903ea) (w 0x1d5c505822b01fa 0x198c41888270f32 0x12bc03482b116ba 0x21fc06e85250a56))) (q (q (w 0x171c4d286df0ae2 0x278429189d90c6e 0x27a401c86b9131e 0x56c0d7819313da) (w 0x90e023800112da 0x13a124c63f1d65 0x196c3be8645153e 0x1b9c35c829f054e)) (q (w 0x173c69983d884af 0x148c12189a51606 0x44b6815b035e 0x18e443f4243808e) (w 0x2d7466182b10c0e 0x9862e386370dce 0x123434681d90b5d 0x18dc06e82571942)))))))) (q (q (q (q (q (q (q (w 0x1dc6b841d98b8e 0x9840ec818105e6 0x206441680fd009e 0x217442c885b0eae) (w 0x276431b85c716d6 0x130c2038d33050e 0x119c06e8525134a 0x90c2a285510272)) (q (w 0x1ae44c789e10a46 0x27b44f486e70072 0x11c000896d0326 0x53c43f407782b6) (w 0x148c4d286df0ae2 0x64c4f68609035e 0x73c4f4800112da 0x16441248bfe829f))) (q (q (w 0xd641b4814f0a8a 0x1dc4e78bdd11ba 0x263c4f086e702b6 0x44b6819313da) (w 0xe601c89e9008e 0x133c2bc852f04d5 0x1cec0c989ed0a46 0x44b68039134a)) (q (w 0x14bc4414039808e 0x53e190803880ef 0xc3402482f712b9 0x1b3c446852f02b7) (w 0x53c367815a8303 0x56e00080470072 0x138429086a5049d 0x54137812f0256)))) (q (q (q (w 0x42c6cd88af1a6e 0x25943678319127e 0x209c3c5412f8056 0x42c1f982d10a96) (w 0x1b9c35c863705aa 0x76630485c30afa 0x764121c319127d 0x14ac4ae812f12c6)) (q (w 0x25644b386cf0a4a 0x148c4b5802b12ca 0x22bc085824283b3 0x6040ad81d90aa6) (w 0x40a7896512d6 0x53e02380390056 0x15bc1c8816102b1 0x344009894482b3))) (q (q (w 0x37b40d88e6682b7 0x254c06e815b1722 0x4436780490b82 0x1b0454a81590aa2) (w 0x344009802b0e72 0x227405c888a82b3 0x14bc292852b1142 0x1dc18f800301ba)) (q (w 0x1ce42b981ab00ef 0x148c0a78159006a 0x1da0adc0470072 0x56401a815b0aa6) (w 0x11c01c8523029e 0x22d42b2894480ef 0x15142a98161063e 0x6bc66d8579173e))))) (q (q (q (q (w 0x1ce40ac803500ee 0x11c0a785230072 0x140c0358aae80ef 0x2de463e87270256) (w 0x6cc40b844d082e 0x442b785791082 0x79c545816112c6 0x171c36780dd12ba)) (q (w 0x28744b5802b12ca 0xc3410e805b152a 0x258c06e8e6482b7 0x1894435895d03ce) (w 0x171c1868a1d02b6 0x56e4b5802b12ca 0x8720c0c52f1119 0x69c00a80ad020a))) (q (q (w 0x181c2bd8b8283b3 0x105c018859d0b3e 0x93e2058c750896 0x15ec41384171531) (w 0x5846538663030e 0x178c205824f095e 0x182470941878d86 0x3214095818712c6)) (q (w 0x22bc085893f1a2a 0x171c36f842b03b2 0x1bec01589650c6e 0x4ae4b5815b01ba) (w 0x1a342bd8b2d05e9 0x178c19f84170b52 0x101c3ab88190d86 0x4442e885912c6)))) (q (q (q (w 0x15442a689691d06 0x3744ae812b0a8a 0x18dc0ad86b90302 0x1dc4b2896b0b8e) (w 0xe40158001029e 0x7403bc523008e 0x1f043db401d8072 0xc6449f8af109d2)) (q (w 0x181c094822c8257 0x73c5b286730536 0x331c27d87e48253 0xa541458315029f) (w 0x1a6c09486530522 0x257406e85e908fa 0x842e28069127e 0x1b9c11c886b0256))) (q (q (w 0x15f41bc80350302 0x25944b188af0d7a 0x13242b78553003a 0xfb439a82690022) (w 0x1b3c03b865510a6 0x148c02380390056 0x372446540018002 0x1ae45508d30803b)) (q (w 0x73c30485188043 0x141405688628073 0x102c2b4844a808f 0x1cc13b83050392) (w 0x154c69c80471802 0x15f41068c9a80ef 0x10841838326815b 0x1efc07380ad13b2)))))) (q (q (q (q (q (w 0x273c5748851108a 0x11c600801f00ee 0x263c4f085531a72 0xda41ac89e90d72) (w 0x228c00080dd0042 0x1b9c4e182d500aa 0x27ec63f407793da 0x2bc42a387b70172)) (q (w 0x6bc03b88c30aca 0x416a80551146 0x27a435c898f13c2 0x64c4f686e701ba) (w 0x3a5c00840779386 0x1dc11e40ad8a0a 0x107a03bc9a512da 0x3c21740b9801e))) (q (q (w 0x4ae00782c281cf 0x21b20c0c00f1851 0x3c1c541c9801e 0x51e007814683b3) (w 0xf3a11ec00f11f5 0x3c03d4257801e 0x9a6007893280f7 0x292135c00f081d)) (q (w 0x3c0bb40a5801e 0x9b60078a6282ef 0xb020e0c00f0381 0x2f7401c400f801e) (w 0x74c0c44039939e 0x41452186c90686 0x74e2a981ab0776 0x2cc23983ef0239)))) (q (q (q (w 0x74c461818f0296 0xb640e6875709ee 0x2a8c42882d30d1e 0x1ae4373820500aa) (w 0x2cfc42b8769145a 0xdac42387f90eaa 0x270c0c989ed01ba 0x2ce19789e90002)) (q (w 0x290c69c85051655 0x6bc2a98927020a 0x151c2a487d683a7 0x282c0be8b6b09ee) (w 0x1da43b387f51506 0x1a41a6417d8dce 0x110c0998056852f 0x4ac15d8087015e))) (q (q (w 0x34e42688bef036a 0x5f459c4057835e 0x15c43f82970ed2 0x7c20589d90b8e) (w 0x2b409680b701de 0x1ae469c8c851a2a 0x6bc01c86e70dae 0x64c4f689e901ba)) (q (w 0x228c0e988c30002 0x15e4e1832f0166 0x8ac07881cd1319 0x21fc03482971676) (w 0x181c32d8489011a 0x27ec02780fd0dfe 0x215c3b887990eae 0x171c130896910ba))))) (q (q (q (q (w 0x34cc203828713b2 0x154409c855f0ac6 0x74c46180570a8a 0x6bc13b86e70072) (w 0x419780b31146 0x27b435c898f13c2 0x270c06e89e90326 0xe64b689a500ee)) (q (w 0x27b44aa82d507bd 0x6bc45186070326 0xb240ab8cc702c6 0xe44d284cf0e76) (w 0x25b418e89c312da 0xecc2a4809280af 0x1fc041823304f6 0x3f40278707024a))) (q (q (w 0x27ec3bf81490296 0x1da43b3877914e2 0xdac06a86b9023a 0x28cc133404f8dce) (w 0x13a03bc0f70236 0x2b443f80ef00d2 0xaf40b1861f0362 0x19544c789e10002)) (q (w 0x160c0c784cf0e76 0x1dc4aa81470dae 0x10d44618b4313b2 0x25b40c989ed00ae) (w 0x269401c85df1386 0x2e040138d6e809f 0x1de57785c50afa 0x30d466383e50af1)))) (q (q (q (w 0x1dc4ec84211c0e 0x1c1c30386150c26 0x263c4f080010dce 0xdac267873b0d72) (w 0x273c0c989ed1146 0x52c1a581230242 0x203c3aa88510292 0x1ebc3d887571506)) (q (w 0x273c0e78e950f52 0x228c1b5818f009e 0x15c0c989ed0002 0xe44b684351186) (w 0x13e4e189a501ba 0x13c02bc1af04ed 0x25b401c873b134a 0x9fc1f040399386))) (q (q (w 0xb5401c88a306ba 0x1fe3738aa2809f 0x112c2ce84d10121 0x1cc20581e30082) (w 0x1aac6184041860a 0x2dec05681190c5a 0x270c4d280390dae 0x13e0278954810f)) (q (w 0x1f41828041010d 0x1df2020c9c3134a 0x36841b884f70802 0x1a3c5058a710fea) (w 0x1f2c2a385490d12 0x4340938cb30f92 0x37435f83a902a6 0x4142828de480fb))))))) (q (q (q (q (q (q (w 0x403e88c3006e 0x270c4d2898f13c2 0xe4451835d04fe 0x13c02089cf13d2) (w 0x25541d188cc806f 0x1afc6a380410536 0xe413f88a301ba 0x1064e189a5006e)) (q (w 0x135c0dd818114b5 0x9ac61a404f8e5e 0x6cc2a9866b00fb 0x165c020804f0596) (w 0xdc39784cf02ae 0x270c4d28039078e 0x9c2398084806f 0xf4c0a4814b0672))) (q (q (w 0xacc15187cb0eaa 0x236402c8b3f108e 0x1afc4f089e90e12 0x1452013c9ed06ba) (w 0xb4c1ff874d046a 0x1644aa83971186 0x107455d8ea900aa 0x27b41ae86bf0dce)) (q (w 0x9fc01b802702ae 0xe44e180dd1146 0xcb2013c9a50002 0x12bc0af4037878e) (w 0xf54225859d0f9e 0xacc039840b03c6 0x321468a887f025a 0x276431b80e10dbe)))) (q (q (q (w 0xdc0a38d33050e 0x230c1d4827d060a 0x9c29f89e900de 0x10601c89a51386) (w 0x13da01bc0370071 0x1fd44168b1f1bc2 0x1a1c3e587cf14e2 0xacc52783d50d12)) (q (w 0x18dc07086df10fe 0x42e0830713b2 0x270c4d280dd0d7e 0x24f202ac039004e) (w 0x18dc2e1866317d2 0x1ce210832680b3 0x2a0c416805913b2 0xacc1ea87c90f9e))) (q (q (w 0x321468a887f025a 0x82407440598dbe 0x18d431b89d90842 0xdc02a805901c2) (w 0x9f41d48041139e 0xe429f806f1186 0x27a401389c3134a 0x6b439e8276806f)) (q (w 0x100c3e581c310fe 0x27a401b89ed06be 0x37401c83c70002 0xde01389c3134a) (w 0x9c4e1853f00d9 0x69c04d4041806e 0x51c0a98db31186 0x8442889550fa2))))) (q (q (q (q (w 0x27b41af86e70f5a 0x9c01b81570082 0x37435f80390002 0xf1c19989c3134a) (w 0x33bc68b40278072 0x345a01cc745006f 0x48403b404185aa 0x52c13281250246)) (q (w 0x203c3aa8d8b0292 0x1ebc3d884011506 0x37c17782270f52 0x2bba02ac1cf0d7e) (w 0x34a202cc3ff1022 0xd7c1d487ad144e 0x9744c1804080db 0x28a020c1cf0d72))) (q (q (w 0x1be3ab87bf03f2 0x12417883190211 0x2574014894480ef 0xac4ce83210632) (w 0x268c3678077134e 0x22f203bc0271332 0x21635c896500da 0x21e18180130439)) (q (w 0xd3c7478ddb07d5 0x176438188b5072e 0x214437382cd0216 0x4c03789a71062) (w 0x397c39c831f128a 0x268c31b899f12e2 0x1be35f802b133a 0x11bc34681ef0c35)))) (q (q (q (w 0x34b46b2813f0cbe 0x29c441686030296 0x1f3c5418a0b0ef2 0x6745b187c90f96) (w 0xabc06e863706ba 0x224c6b5808e8123 0x12419485830122 0x267472f86cf0df6)) (q (w 0x1bc4ae89a30056 0x401380771332 0xe5c2a986648127 0x100c12a88b5102e) (w 0x24c4d3835f00da 0x257404582af128a 0x18dc35f80dd00de 0x44cc899d1346))) (q (q (w 0x9c01580771cbe 0x1de190896080df 0x22e1028a9f0235 0x15f457482d11089) (w 0x97a049c6e70b86 0x9bc29b81e50302 0x154c69b8d39025e 0x22bc7228963111a)) (q (w 0xb5408580930116 0xc3401589650d72 0xc8417b86cf0092 0x1de03b83210486) (w 0x21a2049c0751c7d 0x13dc1ff80930632 0x70c06e82f30d1e 0x1fdc42887570fa2)))))) (q (q (q (q (q (w 0xd7c35c87ad1096 0x111417b8049061a 0x1dc0198049061a 0x9c17b86cf0002) (w 0x28e4e0807780de 0x128c010831912a5 0x124186835f0dce 0x403b83e90146)) (q (w 0x1bc01382f70d9e 0xde01b80ec8043 0xe616a80391175 0x1b04371872d0439) (w 0x43c16a803680ef 0x18dc0e782790786 0x21c4dd89b903f2 0x287403b8a810b82))) (q (q (w 0x9c367802b061a 0x84181806f07d2 0x17243048040806f 0x1ce406e8a81138e) (w 0x10601589bb12ca 0x1b3c54087390439 0x3a3c5cf816080ef 0x258c01c81af0e72)) (q (w 0x22c01980770076 0x374181802b0216 0xfa43678041050a 0x840138001006e) (w 0xc7c4a6403780de 0x252a01cc02b12ca 0x182412e403b8df2 0x3a3c28b4041839e)))) (q (q (q (w 0x34c0b080ad0cda 0x25240ac84d70a76 0x287418686cf127e 0x1c402c8442810f) (w 0x79408281b309b6 0x24ec05683770cda 0x34c06e816116f2 0x135c135853f0a76)) (q (w 0x21c18f896102b6 0x2a0401d86bd0072 0xee367830d143a 0x1dc57980f31295) (w 0x2b8a02cc6b91292 0x102c0c3842b09a2 0x25a203bc5e30b8e 0x140420b85451a0e))) (q (q (w 0x15ec35586370a06 0x1c9c056840704e2 0x1b0c18f896100ee 0x171c37d86cf0bc6) (w 0x102043c3e90c6e 0x21c18f896301ba 0xe42e3863700b2 0xdc01d86e707d2)) (q (w 0x8403780270002 0x282c6438664806f 0xca01cc6371506 0xee3678a810e56) (w 0x21444d84270571 0x9a2020c3c70056 0x151425788831a72 0x25a409f803900ee))))) (q (q (q (q (w 0x63402085c70c6e 0x227c5b18b5b072e 0x21343e88a0b105a 0x51c3d68851108a) (w 0x1ae41af86e700da 0x87401d830d0e7e 0xf1c3678a810bc6 0xf1c10e403b855e)) (q (w 0x32c51c889a8083 0x23a02cc9bb138e 0x26e404888991ad2 0x1642e386fb0002) (w 0x4fa03bc0270056 0x205c41482991942 0x2162be86370b8e 0x334003858f0481))) (q (q (w 0x1f740428a711016 0x60c40a81f50eca 0x73c35e857d0c16 0x1642e3863700ee) (w 0xabc11f85fd0056 0x1bc01080370076 0xe2003c001004e 0x22ec2e38845072e)) (q (w 0x1b44e387ad1c42 0x1ae466b835f0dce 0xec0208007061a 0x1bc010802b0002) (w 0x112a003c037004e 0x154c0e084d1036a 0x54c5a588c110fa 0xc341af84030f96)))) (q (q (q (w 0xee4e085e303ce 0x16c082826b09fd 0xd7402a40418aa6 0x228429f820280b3) (w 0x104460819700b2 0x1064c5802b13ae 0x104186835f00fd 0x128c01d89cd039e)) (q (w 0x1c4e089530d7e 0xdc11f85fd0002 0x1e013806f0042 0x1c32a8141004d) (w 0x214c019402192ba 0x337418c8944806f 0x1ae43d688510eae 0xee0ba830d06be))) (q (q (w 0x1645cd81a91169 0x44444980d3033a 0x1ca41e384d503ba 0xac4ce899f12e2) (w 0x31ec6b540419336 0x8b43c98a711082 0x1045be8871055a 0x266c0e785c501ba)) (q (w 0xdc015899d1332 0x6e201bc7290076 0x266443888b50e6a 0x21443e88b4b02a6) (w 0xc3435c835f0f5a 0x9c003803b006e 0x3162010c0210002 0x145407b8af100be))))))))) (q (q (q (q (q (q (q (q (w 0xb54743818d1c8a 0x24fc30381630902 0xdfc373831901fe 0x3a7439a8433099e) (w 0x37401585e910a6 0x1a6433686550282 0x15201bc6cf08fa 0x25644468217031e)) (q (w 0xa2c0a785808077 0x4a43298291052a 0x14f44358a2900d2 0x327c457803b0472) (w 0x19b401b821d0b8a 0x1a6c4b1843301ba 0x11f442987350d32 0xdfc4b28961099e))) (q (q (w 0x1b3c015800106ce 0x840a085e91d3a 0xde01380070caa 0x10cc242866d01fd) (w 0x1cd42a9856f0d32 0xac267847d10a6 0xee2f48e9d0d9e 0x12040a680930365)) (q (w 0x19b407f8163090a 0x1cd401d86990866 0xcc267847d10a6 0x3a74367802b061a) (w 0xee32a81410bd2 0x8e406e8c7b02e1 0x2d2c0a988611176 0x1eb405588510fa2)))) (q (q (q (w 0x214c1af86b90bd2 0x10cc10e8c9f0e6a 0x11f442987350d32 0xdc01d830d0066) (w 0x17a474e802b0002 0x1c32a80210282 0x6c0c44001804e 0x44da40078626)) (q (w 0x860cd811c8037 0x1e7c4d886431bc5 0x9e03287470e96 0x9a01bc61f0ab5) (w 0x18d4520402780c2 0x27b40c9896c8077 0x275c17089528083 0x166000899680ab))) (q (q (w 0x4005c00b0619 0xc6400d405b8036 0x4190895e80db 0x42dc406f8036) (w 0x10c4a340778036 0x1dc02d80010fe2 0x14bc3a98e1a8087 0xdac35c804312a6)) (q (w 0x10e036807700b6 0x16c157819d11b1 0x44d9804300ee 0x10c00088948087) (w 0x101c3ab83928087 0xa418c894680db 0x6c0158001135a 0x70a014c05b00ee))))) (q (q (q (q (w 0x15c443984af018e 0x1b442b407f8dbe 0x153c4b4801110ba 0x26ac6a2807f0a8a) (w 0x69c31b85c719ae 0x1b61af823b116e 0x68407d864b10e5 0x109c2b48101049e)) (q (w 0x22dc371806d0a46 0x1b0c2f186d1072e 0x18dc12a823b01ba 0x26b44d589470b8e) (w 0xabc1af80430002 0xcc02c802919ae 0xac03b805b088a 0x44d940298036))) (q (q (w 0x2ac66e40298052 0x1cd44cb8319128e 0xa4175806f1352 0x10e000801b0016) (w 0x1b4454081351355 0x1cd44cb85e9043a 0x1dc1e3835f1352 0x400580dd0086)) (q (w 0x1122000c0290036 0x1a94692400b8b96 0x63c446401b995e 0x10e12d82628053) (w 0x1664db81b712bd 0x45202dc54d0021 0x9cc096406d85f6 0x26e406889d080df)))) (q (q (q (w 0x276c122889a80ef 0x216098854a80ff 0x52043c10509fd 0x8f2045c1a715b2) (w 0x34e4056408f84be 0x16a048c1050dae 0x1d40bf83090aa2 0x1b5c056405b82ae)) (q (w 0x10840474075820a 0x23e2a98307181e 0x19b2051c1470999 0x1b4c2c680b709c6) (w 0x2be00083248157 0x78439782fb0035 0x18dc2eb401b8002 0x2de4f78b328167))) (q (q (w 0x33a2063c0010329 0x42d940cb93f2 0x3461368448819b 0x8c2059c5c70165) (w 0x12a40968a4302aa 0x35600083890b46 0x2b0206ec0011249 0x7e415780b30d12)) (q (w 0x1ac038812c81bf 0x386137812c80d7 0xc02074c001062d 0x417e40f38002) (w 0x3f600082e281f7 0xe22080c0010635 0x416f41098002 0x43600081e88217)))))) (q (q (q (q (q (w 0xe72087c0010719 0x405c41118002 0x39e00080e68173 0x119208ac00108ad) (w 0x423441198002 0x49e00083728237 0xdba094c00103b5 0x4254412b8002)) (q (w 0x4c600084e4825f 0x21ba099c00103b1 0x410741358002 0x50600081d6827f) (w 0x38a062c0010189 0x417240e38002 0x52e000837a8293 0xd5a072c00101c9))) (q (q (w 0x4100414d8002 0x556000851e829f 0x8da0acc00102ed 0x40f0415b8002) (w 0x5c6000832282bf 0xb20bac00103bd 0x40f5402d8002 0x25c05d80788003)) (q (w 0x1e8c6ee86670eee 0xd541d28199058a 0x1e6292852b06c6 0x1ab407e80d50299) (w 0x54c5298b24812f 0x14c1e840bb8746 0x14e442e87d10f7e 0x1e8422882c50176)))) (q (q (q (w 0xe8c0fc86430c82 0x562029c52b0a4a 0x6c03680d3097a 0x27b417d815f0e5e) (w 0x1e200dc03310a6 0xaa41e983870142 0x39a2036c52b0342 0x1d0c333811d03fe)) (q (w 0x27e4590876b17b2 0xe6403687c90f9a 0x15c40d388c301ee 0xe8c291852b09e2) (w 0x1e60d0814313c2 0x3940718a6501a1 0x282c01d83448143 0xf4c57e87c90c0e))) (q (q (w 0x53c079800f069e 0x25c43f81a10142 0x4242678c0d00b6 0x1adc37382fb02be) (w 0x6c1d189a510a6 0xf2201dc03310a6 0xec02dc8a304fe 0x6c01988530d6e)) (q (w 0xf1c42982ce8037 0x25e072812c8077 0x6a02dc6b700b5 0x26da00dc0330076) (w 0x2bc4da403b82f6 0x26d206ac01b01a3 0x32a400840e58036 0x22dc0b583e701fb))))) (q (q (q (q (w 0x1efc1ea8b25055a 0x291c3ac885d0f92 0x21ca0a7c1f90746 0x69c0d68c911102) (w 0xe8c0a785451bea 0x22da0a7c1f90e6a 0x65c6fa850f013a 0x27639a84cf031a)) (q (w 0xe8444a852f05c1 0x26b41e3809d029e 0x1a7434f86a10b46 0x39401587351502) (w 0xcc00d803b0212 0x6e00d899701aa 0x6c04ec17112d9 0x22ba06ac03310a6))) (q (q (w 0x2a072c8c50026 0x47443f805f0362 0x228c6d6818f052e 0x1d0c3de876f00ae) (w 0x276446181f901ee 0x2d0c2ef84cf086a 0x3544d2873b10a6 0xcc429801b12da)) (q (w 0x3562dd895e8017 0x22a005c01b0016 0x19b4213401b8a7e 0x4b42a284e30dbe) (w 0x13445f78c69148e 0xa6c5df885d035a 0x65c5998c790f7e 0x22e0fc83a301ee)))) (q (q (q (w 0x1674356816f01e5 0x52c086840b025e 0x34dc0d3815b1a72 0x22c460814f8aa6) (w 0x152045c9eb0212 0x22842978365033a 0x178c05789eb0116 0xcc4f486cf03ce)) (q (w 0x2c4d185a50016 0x22e05589a480ab 0x1544eb81598056 0x2c1f4800b0066) (w 0x2552005c00b1366 0x2c4a4895310a6 0x69c1db80fc80ab 0x2c02a894681fb))) (q (q (w 0x1eec41680428017 0x325c10f80d90cd2 0x27fc53686890a92 0x3dc2de81970746) (w 0xf741e240438c6e 0x12a02ac3a313f2 0xa6c38581a9016a 0x301452a894110fe)) (q (w 0x4c4b6801b04fe 0xffc6d684f68097 0x24c0bf81270a5a 0x93443f82ab02ce) (w 0x27e43fa87c9180a 0x325c10f80d90f6e 0x19fc37685450a92 0x3a244ff8a6d0d12))))))) (q (q (q (q (q (q (w 0xa340cb83a313c2 0x4c4b6863701ee 0x25040d1409393da 0x1efc602824d1666) (w 0x25b4049885d0fa2 0x29a049c9ed0026 0x2a2053c4b10936 0x29c2a580830966)) (q (w 0x1c2c43f82b3022e 0x334c077850501a6 0x27fc53686890dda 0x1f3c4fc8a0b0ebe) (w 0x12c451827f0f92 0xe8c04988c30036 0x27844f6801312da 0x6b4602887e8107))) (q (q (w 0x16c42e82770fa2 0xf1c1d189ff0e7a 0x27437386fb0caa 0xc18289d90106) (w 0xcc057815f0016 0x2bc04580af134a 0x20e019800b0caa 0x2cc028811313cd)) (q (w 0x7e431b85c701be 0x79c4ce40518746 0x2c02889d913b6 0x27b2028c0330106) (w 0x1734592408b861a 0x279a049c1f90762 0x29e52b8689189a 0x4c4b681e712b9)))) (q (q (q (w 0x14601980510116 0x2ad2054c1230679 0xe8c0f98da10d12 0x2a205aca0b13f2) (w 0x56402840a986a6 0x14600586550066 0x149c26e81250a19 0x1fba06cc6ed0a8e)) (q (w 0x18f42a380990512 0x293c0f98b2113f6 0x2d4c3e487cb0732 0x1b9c07b8211032e) (w 0x37e35b82af0746 0x178c06f814f1179 0x4244ec899d1136 0xd8437d86550006))) (q (q (w 0x14437380b3038a 0xcc041800b055e 0xcc005865502b2 0x2e2c1f3825681bf) (w 0x43407986a90d5e 0x4240a4815b0296 0x44e69b85530356 0x45e4b280dd13b1)) (q (w 0x2a1406580f90b5d 0x13fa065c6371506 0x4dc2d08c01086e 0x8a409481c7003e) (w 0x1a8434f81090b06 0x1d2c26f84f681f3 0x18e0318067080a 0x4a407c801f01c1))))) (q (q (q (q (w 0x32c3c887f300c6 0x183c3ec87e30f0e 0x1e943d187630c0e 0xc2c1836d0dfe) (w 0x295c1d783ab0d6e 0x154c4f086e703f2 0x228c2978dad1a6e 0x18dc04988c30226)) (q (w 0x25b44d280830b8e 0x37c028800b0caa 0x2a0c04040638066 0x154c03188450a0e) (w 0x18dc04981f91186 0x20c019800b0b8e 0x1ac05888e280c7 0x10ac35588d309a2))) (q (q (w 0x61c097859d0536 0x9bc096810d0816 0x22bc2f185531a6e 0x18c36780dd12ba) (w 0x195431b85c70126 0x2c02886fb0106 0x45a028c03301be 0x2c32a805102b2)) (q (w 0x26d4028c0df0066 0x6f2033c0af00c7 0x19c01d86e70166 0x18a033c0510016) (w 0x14603380510b72 0x2552031c24b0421 0x2552033c051015e 0xea4526895703ce)))) (q (q (q (w 0x2c15780511292 0x3f2035c19700ce 0x61c070408195ba 0x34dc4aa86cf03ce) (w 0xabc03588ad0aa6 0x253431b80670b8e 0x14432a89490156 0x3744aa400b8016)) (q (w 0x2e028800b127e 0x2512033c2af1ab1 0x1444a380510016 0x1a028c0c70017) (w 0x345409640078352 0x4142a98d3703aa 0x351c2ef80a280d7 0x20e00580c5013e))) (q (q (w 0x18a4355813f04d9 0x1d428084ff1a2a 0x154c00581050dae 0x27b404189a48127) (w 0x1062041c9c313d2 0x198c23687e90fbe 0x26fc41681fb0c02 0x1f3c37685490322)) (q (w 0x35645278a7b0f92 0x18dc2e382af0752 0x230c04989a4813f 0x27644f689c3013e) (w 0x17f401680c5131e 0x144041800b0606 0x1b7c01b81388107 0x148c29788a3006f)))))) (q (q (q (q (q (w 0x36cc01b4093899e 0x24c55d83651146 0x133c04186b7005a 0xde00585df028e) (w 0x47430384f10dfd 0x2b420580ef0b3a 0x34546428c0d025a 0x8b4049c545038e)) (q (w 0x27ec3ca876b13e2 0x1f243e587cd1416 0x21fc03482ad07aa 0x1adc36b802d006e) (w 0x14400580830dce 0x230a051c9a50bbe 0x28c035c3a900d6 0x2c4d285df028e))) (q (q (w 0x2c06280068147 0x28c4e140ab80a2 0x24c11240a393d2 0x27ec3ca876b13e2) (w 0x1f2c3e685a71416 0xab41ea8a4f0f92 0xb401b887f00d2 0x20c37386b70dae)) (q (w 0x28c4d285c113d2 0x14400580c513b2 0xcc0a3806b0066 0x28c4d285c113d2) (w 0xe43c840378016 0x154c055887f08be 0xe5c3a681f10066 0x27c2e38a4d1186)))) (q (q (q (w 0x42c3738037055e 0xc0c2fe802d00a2 0x3144ec898f0106 0x117c43f40378016) (w 0x2c06680368073 0x146066800a806f 0xde02880371369 0x2c028c0e912d9)) (q (w 0x2e00580cd006e 0xde3be82a1149d 0x25a035c2070431 0x7b4185408381c6) (w 0x140427e80ef082e 0x20c079409383f2 0x25e27f8b8b0206 0x29c54e861308f5))) (q (q (w 0xd9457e82e10176 0xe8c2e286e70d6a 0x7e42df40a383f2 0x2e2415381348157) (w 0x1b9c2e281f901d6 0x18dc304822f17f6 0x1f451440b18d6a 0x2c39784cf02ae)) (q (w 0x1544069813080fb 0x3e027807d001e 0x4b463b841b0ff5 0x69c08c80050136) (w 0x1f60058d37099e 0x273c080847d1335 0x2c4d589cd0066 0x2ee2ea807c8137))))) (q (q (q (q (w 0x34c38884bd1b75 0x42062c0e70e5e 0x57429f811b07da 0xafc06240cb82aa) (w 0xab458640c581ce 0x6841568a5481bf 0x38e1fc807481c3 0x1ba007c72f001d)) (q (w 0x108403d8b790d56 0x1be26785d500e6 0x2694007c157001d 0x19aa03dc08b015e) (w 0x14fc0878a750272 0x11f416740f98e5e 0x22c00983030222 0xb3a081c03301fb))) (q (q (w 0x32e00983030196 0x2416e84df0179 0x47402284190fba 0x1dbc2c78c3f17c6) (w 0x1eec3de880b1036 0x26742be8b250f6e 0x269401588931636 0x40c07b83030006)) (q (w 0xe8c03d80cb032e 0x21c205ec0330116 0x6a40fc8b7d01be 0x26940158017133a) (w 0x2f407e88b50aa6 0xcc04d83a300f6 0x2f63f5896c80f7 0xcc045801300f6)))) (q (q (q (w 0x294044826c80f7 0x13e407d804f0192 0x4c431582bf027a 0x1741fc86230266) (w 0x135c28280ad01a6 0x13e36b810b0e5e 0x110c01f803d01e5 0x135c267805d0302)) (q (w 0x6fc09c405d8e5e 0x1c402e80c50cd6 0x3e40d9804f16f6 0x44423e84cf0b2e) (w 0x13e085808b0e5e 0x2554027855301c5 0x13e045811108fa 0x269402ec0cd1289))) (q (q (w 0x22601983c7009e 0x44423e8193009d 0x3740c9404f8116 0x22c03d8089017a) (w 0x3f4007407b8066 0x170468d89a50116 0x2692007c1110066 0x170468d800f009e)) (q (w 0x444045817b00f6 0x47c0b2400f8066 0x151457e8173069e 0x3fc514860704ea) (w 0x1bec21984530a7a 0x55c01984cf0dce 0x2e4061404f8016 0x1ac5328c7702da)))))))) (q (q (q (q (w 0x1cc21081791906 0x55c26780a10da6 0x184c1c3406b8016 0x27ec505807b8dfe) (w 0x1ad437387690ece 0x83440481408113 0x19428a874b07fe 0xc0c001805f00c2)) (q (w 0x1ed43a1406182ae 0x13cc06d80cf0282 0x1e240448061023a 0x3aa41b187a30f3e) (w 0x1ad40bf887f00f2 0x133c4f083030006 0x94c2be81570746 0xcc02d806b13b2))) (q (q (w 0x230c07b83990dce 0x47c6a0406184fa 0x157c2b38c3702e6 0x184032c0330a8a) (w 0x230c13e80f7009e 0x133c05083a30d6a 0xcc02d806b02ae 0x154c03e40618dce)) (q (w 0xcc02d815700c2 0x27ec42e807a80c3 0x1edc3df805300f3 0x1ad43738b250bae) (w 0x14e1d183030006 0x1e9c0e48bd50969 0x47c582811c80f7 0x2c840b9834f0ece)))) (q (w 0x1ec2418545186e 0x320c20a8c3500be 0x381c039842102f2 0x15ac1cc805313b2) (w 0x1b9c461827d01ee 0xe8c26789e10606 0x2c030803300b6 0x14b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,73752592410659409079017605),(1,1491011),(2,8302034746649542385821),(3,4665511348959956194242052928708649),(4,1769950938648330244),(5,229),(6,100066162565253),(7,16174252144),(8,14631420108),(9,139103321989175),(10,68010194902618253036880031),(11,9187564039927511048352),(12,107598678099291036441133133),(13,9335065929424181649565),(14,487303127007551872742141232024685833019436),(16,10330307297762512871432),(17,36876406948852789460729918),(18,4501500985682296234013),(19,144296839291633569775961749340550531784713),(20,864776894657339423),(21,2040039),(22,12281454625),(25,224),(26,138555177050236),(27,11145176669928732907222506046483705560956768878609),(28,89469660885123594593837094),(29,1753212),(32,136354542354496),(33,945820346079612817913999187999),(35,614086269495920735771723800726),(36,1139547611433074913),(37,53174251895112628284676742945798807592),(38,7674638256168252833927),(39,191583959041507714963126440618199112934088146145239062),(40,16644497472),(41,170158797841039026822645074824562987048991),(42,1022603456381960985033633620018),(43,77380403053824954267607197),(44,123709420437568),(45,1116978477883990071),(46,16711745590),(48,41210956462421842139893791797237178408),(49,4169256924873459286047),(50,42705972730689943831772811694249861142),(51,1441214007527940127),(53,614091105789589587938703024168),(54,3568289390562720434493555030416921000335867921),(55,8892371098751414640823),(57,8560329705424642711685),(58,8302003219252859297951),(59,1026926830194491492),(60,39465194083469728966844012579806576452761303744543),(61,571995401465839574208962699396),(62,596757224935125691491075481757),(63,126452159528988),(64,9445746390018148262045),(65,10537312390),(66,262472003637481721546039025668),(67,999917328065290399),(68,46691668908191803358781003641355862047),(69,2064508),(71,8523409190180961378344),(72,557140120994415011460063420573),(73,40878264097695863098256161605138440233),(74,38365811920806453636391324482660539411576364630033),(75,604181842487245953856395534493),(76,114852565098911132782436397),(77,917604),(78,16643522600),(79,279806489213042282296785502239),(80,614088385116123075771154735144),(81,20771337624603473496183511686159007773),(82,41210956462421843357473477905925808183),(83,4058752127206357917734),(84,15384877323888829390877),(85,4058752127206559244329),(86,9076811512392449597590),(87,2039848),(88,309519165886922851916039135260),(89,4501514517372234817577),(90,15237519547379801776169),(91,2398346975799004094493),(93,596756922703670787833781805213),(95,136902620348480),(96,77380587521269540593410208),(99,1499176),(102,2039991),(103,262474420603587151727434194965),(104,1753128),(105,139103322218702),(106,1753152),(108,229254281551901),(110,2040001),(112,1441187618577784849),(114,8301746470084439105566),(115,16980091054),(116,1581239),(117,36876406930837838443765801),(118,13208364209366676987945),(121,1098981675118133396),(128,2040053),(133,1499315),(135,16980091037),(136,2007164),(138,16644579382),(139,15435874368),(140,118208171581587),(149,32038895677780574146494492),(150,9798992004),(156,1117016417613045964),(157,1013430327111631031),(162,708130115659372115451963482134),(164,12953559197),(166,68010010372119423301869726),(168,105563720646689),(169,175926223011871),(170,1121528813467656393),(173,72543851180095351255441540),(174,1121520016971981000),(176,123709689569481),(177,77379997225455333127299232),(184,1581096),(186,11074052136),(188,72846340961486832418758792),(191,574472188497092523602652307496),(194,8781663607213298098318),(197,8302030241950000717958),(207,11806479192864413949969),(210,5030631862446118527668895565807657),(222,1753190),(232,14020088513049668362285),(261,567611759503734256304188129306130849841196),(266,819750800901324841),(269,2150170653798176430888464083681311),(279,943345372953688209717109497897),(284,1153045213423575185),(286,1040453574142976132),(291,170427993702431),(292,309519166071403799054708588588),(294,1441187618577842207),(296,13245325257006199382081),(297,4501473984978004402223),(299,557140121105158536195325821085),(300,86871888109601),(303,8560302679977648242821),(311,1108007568553533587),(315,77380403053824954267336861),(318,136350045577249),(319,136349911359521),(320,15385147574505181773853),(326,495441593105834006),(329,4280140074941199900727),(331,10330361345905977884689),(334,1441187618040913952),(355,279805884750290101520522616863),(387,128108608430120),(398,12953509928),(404,8855486620552901754921),(410,71946980553112359830469520481849671702),(413,4612194981816908103740),(419,40878629220683116080474544848105685142),(432,876646),(451,7748189984737403504464144032432159),(458,309519165776233361033744687133),(460,4611978784842451255318),(470,210021686665247),(476,8781690632659889864870),(480,1842008532686258180),(520,9482729959504903151766),(522,125358017388676),(524,179225630400518),(530,131956026753228),(532,2535576056092209226105308012036140),(533,1080969473349263401),(538,8892344071655152689311),(552,15053020595190753755202),(556,1085491220019945617),(559,10920981455571303841809),(568,3969690555134157295794631275832246199942234148),(584,13577312604388730724400),(588,33551602631941033747300382),(604,28412155085388941015285768),(639,122060220711062),(642,1013428127551529110),(645,210015110414430),(693,37783433323410446352719904),(711,13134550210374361489413),(732,16711860288),(734,1616852743728062486),(762,37783101282017120587538480),(766,876598),(768,13577312604388663361577),(770,13577312602189103489072),(774,117659959279639),(786,77380107905922524633079953),(791,134705074331846),(822,9076811512392852299977),(840,8052884167513039563336315427954692),(879,8302034753246343700625),(909,7674750867053080780933),(929,170427993604127),(930,13208377720165559099433),(933,1823994134176776196),(934,7932955736241568268447),(944,126033542186047456325828627),(949,3449113),(951,3514649),(952,3547417),(962,3547423),(965,111225344864161882050388047),(970,3449129),(971,3481897),(972,3547433),(975,1783483730447679532),(979,1040453574143393993),(982,1711436585662906428),(991,3547447),(1000,3547457),(1001,9297978754048064987190),(1018,3416405),(1019,3449173),(1021,1013431426018943109),(1029,3416421),(1037,3481959),(1039,2150098843603716459575852614696964),(1046,3481969),(1092,767554863178799545422083964932),(1127,8301940153461960220805),(1148,14020088513049668231213),(1153,4612208495362153340976),(1165,14020088509751603486811),(1173,146465474530399104701614425182903307937953807208108227323754684420),(1184,1117003217700716560),(1265,8892402629996791210129),(1272,210015110283326),(1273,1720443783440949279),(1274,287236245327382478658266857508),(1276,3383607),(1277,3416445),(1282,1720545488266518559),(1285,3383679),(1288,1261043631737978888),(1289,4612194981816908087344),(1293,141304224751680),(1295,8523395679381877997679),(1297,136350246895646),(1312,210015110414398),(1315,1720443783441031223),(1318,37783101291024319976439840),(1319,4501500985682430394400),(1320,309521886228302928163606331430),(1322,1441187618577842208),(1339,262470492037476332793527459884),(1341,4058707070319363227680),(1345,3383655),(1351,37783101322570960462135344),(1354,1139547610023682263),(1362,37783211921949166198513696),(1373,37783211921949166332772384),(1375,257511175503540295367743766536),(1396,1711436585461653596),(1406,309521886338974364513270726688),(1424,1860038327513047062),(1426,11437445230550092947487),(1431,8302025743298779676831),(1433,1396151622304055327),(1437,10920981455571303825425),(1457,11806425149670160670752),(1459,100066027552789),(1468,118210789040275),(1472,33551491928950896100589612),(1476,4612194981816907989030),(1484,9445746393866908729503),(1485,9445818456958974943392),(1516,170428463505427),(1518,1117018059497611305),(1521,108202698242202934377373737),(1524,886440029462153668465804509285),(1529,1396149973036711967),(1533,1711436585461653564),(1534,14020088509750529499195),(1538,1441214007528054801),(1543,1040455223679312073),(1545,108312969494662),(1547,10920940921525859852293),(1548,11474343214599618478097),(1549,10367538570177045381128),(1551,118210788769887),(1557,14905446628855839596585),(1561,968389382095954055),(1562,8560316192426267582662),(1563,4501428928088392564768),(1565,4612194981816908169281),(1567,13208332683068297371689),(1575,210560637919251),(1589,8560316181430479683716),(1594,1044949476249747589),(1595,8560316185279173566662),(1598,923348437818286213),(1601,8892371098751414640836),(1602,999917328266616967),(1624,1787965338030366724),(1636,1445707161794961430),(1638,9445818456959444656288),(1641,1396151622304153622),(1661,11806208975237504294929),(1674,122060220588179),(1676,20771398479259925572409333558976823340),(1677,9187577559523157352663),(1691,1013428127148531847),(1701,14020088509751603241019),(1706,4612194981816908103728),(1708,175926222913567),(1709,107598678058756990325727277),(1723,1720437186975219763),(1746,13577312604388730609711),(1750,16644276245),(1753,1117016417478754461),(1774,309517049787010571166598676524),(1795,16175145191),(1825,74357461319989076585472166),(1857,4612194981816908365865),(1877,37783101282033065653624863),(1878,37783211921949164319268893),(1879,4612208471720438521885),(1883,9445746393866908721297),(1886,4612194984563271082013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x21fc4fc87c901c1 0x7e446780ef0616 0x4b46668671008e 0x69c03e800513b2) (w 0x154c69b80bb0232 0xe8c02d8061014a 0x278a002c033099e 0x18d443f81b102c6)) (q (w 0x206c3b780ed052e 0x133c59287bb0f7a 0x3dc39d80571b5a 0x252023c4351186) (w 0x4742a2887f0ed6 0x1ec030c46708b2 0x5e463b8c3500be 0x45c70380730842))) (q (q (w 0x3dc1d88171008e 0x36b4461852f031e 0x1cec02b84351146 0xcc267800512da) (w 0x2c4f083030006 0x16007809b134a 0x14a430a82830435 0x2dc0128c370a62)) (q (w 0xe64029404795fa 0x267404ac56b01ee 0x26c05f88b5133e 0x42052c02b0dce) (w 0x6340a88b9b0472 0x2bc06e800f014a 0x140aa815d0e6a 0x29400740118066)))) (q (q (q (w 0x140198155015e 0x96401488ae814b 0x1406e8011014a 0x224c051899c8023) (w 0xc04d80bf133e 0x6340d3802b0606 0x2bc0088553002e 0x3c019800502aa)) (q (w 0x2ff421486fe800b 0x15142a3856f0a46 0x1f2c50589fb13e2 0xab467d8a4f0f92) (w 0x1ad413b81ad10fe 0x1b9c2b58033131e 0xfc38d40118752 0xd3c31780f30053))) (q (q (w 0x148c6d98abb0836 0x13c414b403f8066 0x1f343b5852b010a 0x346437f408599f6) (w 0x27c42a3808517fa 0x7d43208a0b13f6 0x2afc52787c90f96 0x21fc03482ad19f6)) (q (w 0x4b400f803f0dbe 0x1ad46428d150106 0x15ac019810b131e 0x20a00fc3a90dce) (w 0x32c40468065009a 0x163c3cf887f0536 0x202c14e8cfb1ab2 0x217442b83550fa2))))) (q (q (q (q (w 0x4e42b38723186e 0xea4008801f0a8a 0xcc4c786e70ad6 0x1cec02b40118afa) (w 0x1bc4ec801112da 0x29ea008c033099e 0x1e7c6158abf0506 0xea407a8cb10e96)) (q (w 0x31c00889a4803f 0x26c074896d04fa 0x144aa85fd001e 0x3ab402840119186) (w 0x228c0c786b50a5e 0x13635a8eae807f 0x25544618011007d 0x46002800f0136))) (q (q (w 0x44002815500b9 0x154c04840118066 0xcc4d2803f834e 0x1bc003405192aa) (w 0x1f440cf89a510fe 0xe5c428874d018e 0xd942978abb0f5a 0x25b401680511146)) (q (w 0x1ad44aa81150216 0x1f2a003c0330aa6 0x222c434819f0502 0x69c0d4893f0fa6) (w 0x3740578017019a 0x140088553000e 0x1ad437386fb0066 0xe1a002c09b001e)))) (q (q (q (w 0x1f2c50589fb03a2 0x5fc43f806d0f92 0x2844ec804f00ca 0x1ad437384cf00d6) (w 0xec40a1898f13c2 0x14ac4aa80f70732 0x170404d89a50066 0x151427884b8800f)) (q (w 0x1cc0bc805f00f6 0x1c2e289a513b2 0xcc00285c10136 0x3c461895501ee) (w 0x313c013400784fa 0x10440794011948e 0x53420a800d02ea 0x2e0401b400d8016))) (q (q (w 0x15242a3800d08ce 0x106c0c585710022 0x17c22584490846 0x3dc03280330732) (w 0x1e2006c6e70762 0x33c3a187b70f7e 0x5fc43f800d023a 0x2764027808900ca)) (q (w 0x1b9c267806b0142 0xec4019898f13c2 0xd3c46180f70732 0x1ad413e8aa506c6) (w 0x26c2e089a512aa 0x9341118b32801b 0x2c8442e87c90f7e 0x5e403d8545148e)))))) (q (q (q (q (q (w 0x17144d289d900e6 0x26c0198007001a 0x3dc00285c1001e 0x2692003c8c312aa) (w 0x2762006c73b00ae 0x31c2e289a500de 0x344b680070023 0x1e019809b000a)) (q (w 0x1c2a9807d1349 0x1e00285c10066 0xd947568399008d 0x3dc0c786b50dce) (w 0x255404e800d8762 0x27844c788a31186 0x36b42978060802f 0x105461a805f00f6))) (q (q (w 0x1cc21081791906 0x17144d28117099e 0xec4006896d002e 0x1704019895501ee) (w 0x230c0c7898f13c2 0x45a006c00b1146 0xc742e289a500de 0x63c006804d12da)) (q (w 0x3645180331186 0x30dc29885290931 0xd941d18aa5004a 0x263c4f086e704fe) (w 0x269200bc9551146 0x4400b4025886a 0x340b4802512da 0x3c35a8033000e)))) (q (q (q (w 0x346a003c0050136 0x142e080070202 0x1e06880058066 0xe64003856b00a5) (w 0x3c373809b032e 0x16e400281bd135e 0x22dc4da89470c1a 0x133c0404007800a)) (q (w 0x33400389970e6a 0x1e0198005136a 0x2bc2dc819d0145 0x26c0078007112a) (w 0x251c0de89af12ea 0x1e00289b5019a 0x1c006c5c5015d 0x26c00289b5037a))) (q (q (w 0x1405789e8800b 0x7e460c8b24800f 0x18944a9842b10fa 0x374395853f019a) (w 0x252007c02b13ae 0x254a008c1970dce 0xd40088017819a 0x275c4ee809b001e)) (q (w 0x3744b583a90056 0x1c4d9803313d2 0x1d82007c0051182 0x2416e84df0242) (w 0x284402284190fba 0x1dbc2c78c3f17c6 0x1ef406b880b1036 0x3dc59287b70f76))))) (q (q (q (q (w 0x25ac4c580cd12a6 0xac4eb857d01ba 0xea4003800f1142 0x3744b5809b1182) (w 0x31d2004c00513d2 0x56c12b8b990dc2 0x13840d3855302c2 0xe8c04980331346)) (q (w 0x275c2be896b12a6 0x154c367809b0056 0xcc4f480dd0012 0x33400380051366) (w 0x2842007c00513d2 0x141403480ef1836 0x6a4069842b10fa 0x58406081f90ade))) (q (q (w 0x124066832912a6 0x275c367872b152a 0x154c06e896b0056 0x5a008c00b1366) (w 0x1c00880350146 0x2400788a1033a 0x275c4ee898b0136 0x27a406e896b0056)) (q (w 0x275c00680050066 0x26c00289e90056 0x1431b80aa800b 0x2c4a589c7000f) (w 0x15240a284f68013 0x110c00e80cf07fe 0xa4c3c283350fea 0xa3442e885717d2)))) (q (q (q (w 0x10c26882ab0b7a 0x250412680f702a6 0x3014461827d10fe 0x1aec04589e10096) (w 0x7f44e7857d0066 0x141d18637014e 0x35dc02a400d8016 0x1400687c91416)) (q (w 0x3324602400d8746 0x3dc03d89410a8a 0x97c4618c6b001f 0x1084607808f060e) (w 0x14019800d13b2 0x269400589550006 0x230c0078448801b 0x303c047816104be))) (q (q (w 0x170c4ec89a50842 0x14019800d0b82 0x360058955139e 0x2954461801b04fd) (w 0x14157803300ce 0xf0400c8450801f 0x7dc34685490a8e 0x140318247140a)) (q (w 0x9fc49540118d76 0x154c00d84ff1146 0x2f6460b80111186 0x282c40587950ed6) (w 0x1f243e587cd13f2 0xcc21086bb001e 0xe8c4f089cf0006 0x2f7400389d9055e))))))) (q (q (q (q (q (q (w 0x26940058955000a 0x9da006c08b001a 0x1cf4019805b035a 0xf1c00286550df6) (w 0x14602887f134a 0x2ba46a58248801f 0x282c4fd8a410132 0x1ad437387c90f96)) (q (w 0xe8c00780050c12 0x344e789e112aa 0x692006c00b0006 0x130c09684210812) (w 0x1d469b826f09fe 0x154c36b80050caa 0x3e00581050066 0x4b4018802f01e5))) (q (q (w 0x42c69b800f04de 0x269401985530dae 0x19c5b188c3069e 0x340168005018e) (w 0x14141a3400f8222 0x19540838c330426 0xcc36b810b000a 0x71c59d887e8023)) (q (w 0x20c00080f3035a 0x145ee80330a7e 0x307c00f40018016 0x1a414b80ef01e2) (w 0x60878000802f 0x3bc00b83ad09fd 0x305c59d82970396 0x390a00bc005055e)))) (q (q (q (w 0x3cc35580e70626 0x1094609803d09fa 0x31f42218139015a 0x42c002865500e2) (w 0x4b409d81610dae 0x660198b790022 0x36b400c801710fd 0x2764008812d0002)) (q (w 0x17f4016810b013e 0x282c088898f0606 0x273c5f48b790f2a 0x31c5ee87c91506) (w 0x22c00787cd0ed6 0x6005800d000a 0x44618553010d 0x1f2454189cf17d2))) (q (q (w 0xcc00780c717ba 0x26940058005001a 0x36942488ddc8003 0x1f3c4fd882d15d2) (w 0xfc46180670f96 0x263c0198ebd1146 0x1b9c016856b17ba 0x1ad406382af1206)) (q (w 0x2c00289cf0c12 0xc0c2fe8001134a 0x18142384001801a 0x334c59082210d1a) (w 0x202c3b5882d1422 0x1aec05480d913f2 0x1f3c05a80f700c6 0x1fc3e487cb0f9a))))) (q (q (q (q (w 0xabc1638067129a 0x360048003000a 0x1a43b580ef1421 0x34c43c87cd0a0a) (w 0x6742b781a914aa 0x22f403f85531732 0x141578033000e 0x2cec2c48600801f)) (q (w 0x1fd43cb882d09ee 0x3bc50887690eda 0x19b4282806909b6 0x6a429180d310d2) (w 0x2e642b7888b16ce 0x253445685530036 0x58400686bb001e 0xabc2e083290012))) (q (q (w 0x2bc54a8049019a 0x1432a80350e56 0x2c01986cf0056 0x3605780008013) (w 0x17242b58c171111 0x271c4fc879501ee 0x1f243e6894d06c2 0x65c1d48067149a)) (q (w 0x2c00282af0dce 0x252c05989c6801f 0x1a42008c00b000a 0x82c3db8793182e) (w 0xd8c31f863d0f3e 0x1c2fa8a8f06c2 0x182448185c90746 0x1e00282af0d6a)))) (q (q (q (w 0x105c1a781c7012d 0x284c2a989f51116 0x22b431b83951876 0x1ad43048007129a) (w 0x34157800f0022 0x40401580050006 0x400486e70066 0xec000c001019a)) (q (w 0x2600089b4800f 0xaac1aa848d0039 0x9446aa833b0046 0x18dc2e1857d1876) (w 0x1824004802b135a 0x26ac00280070dce 0x2c1d18001135e 0x26d2003c001128e))) (q (q (w 0x60008007019a 0x258c03b80131295 0x102003c00b13a2 0x2605780330002) (w 0x117c0728eb710d5 0x20743df87990e86 0xca43a281f902c2 0x2a54371893f022e)) (q (w 0x286c06e802b0d9e 0x195404581110082 0x1400485c900b2 0x2c0198001000e) (w 0x1c0668040800f 0x258a003c0010066 0x2600589cf01ba 0x5c400080af12d9)))))) (q (q (q (q (w 0x14c43c58a768017 0x23e4095800d904e 0x2e2448d8a8315d2 0x94c11783ab14a2) (w 0x3ac0fc8e830e8a 0x24fc01581170c6e 0xc373896712da 0x242e486090d6a)) (q (w 0x23e4006400f800a 0x2e2448d8a8315d2 0x3a0c3a280b1045e 0x1b9c31b80eb03f2) (w 0x142e486090d6a 0x356c2c7881e801b 0x2f645fd868d05b6 0x202c4fd874317e6))) (q (q (w 0x27cc42e88570f7e 0x15c446185450762 0x14bc45181af002a 0x142e486b50a46) (w 0xcc0b080dd13c2 0x85414781848023 0x2cbc69b83b90ff6 0x230c31a8553047a)) (q (w 0x10844aa8eab0a16 0x282c0198c0f02c2 0x4e0028ae9108a 0x1d0c52081f1143d) (w 0xa404b40158762 0x18bc00a88c3047a 0x5240d780130a8a 0x58421080dd12aa)))) (q (q (q (w 0x21443df8033181e 0x1457488451416 0x7c463e80388027 0x8f459783b90a86) (w 0x230c51186350aa6 0x172437d8eab0a16 0x1e6460781610842 0x2ba44228a0b10a2)) (q (w 0x5e00280330012 0x31f402f802110fd 0x2cbc1ff85430886 0x230c51184f7047a) (w 0x13fc00a84db01de 0x36b400b85450f4e 0x282c3fb80131146 0x211442587bf0ee2))) (q (q (w 0x5840088ae910a2 0x1bec0028c0f0842 0x255400681170d6a 0x2400780dd13c2) (w 0x3744d280330006 0x1c000800b001e 0x4066896c8007 0x406a800301d2)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h12 h28 h42 h44 h59 h63 h64 h76 h92 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u44 (R u42 (R u12 Z2227 12) 42) 44)
  have u48 := (R u44 (R u42 (R u12 Z2236 12) 42) 44)
  have u36 := (R u44 (R u42 (R u12 Z2238 12) 42) 44)
  have u60 := (R u44 (R u42 (R u12 Z2239 12) 42) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R u1 Z3 1),(R u1 Z3 1)⟩,Z957,(R u42 Z1729 42),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z261,Z3916,Z261,Z261⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R u57 Z2916 57)⟩,⟨⟨Z555,Z4013,Z555,Z555⟩,Z1339,(R Z2219 u108 108),(R Z3180 u64 64)⟩,⟨⟨Z770,Z4089,Z770,Z770⟩,Z1539,Z2537,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,Z1799,Z2792⟩,⟨⟨Z346,Z3957,Z346,Z346⟩,Z1190,(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,(R u92 Z1429 92),Z2325,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z794 12),(R Z4109 u36 36),(R u12 Z794 12),(R u12 Z794 12)⟩,Z1559,Z2592,Z3522⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z1038,(R Z1865 u108 108),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z437 65),Z3977,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1221,Z2047,(R u121 Z2973 121)⟩,⟨⟨(R Z670 u69 69),Z4051,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),Z2375,Z3317⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4137 u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1601 u127 127),Z2647,Z3591⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3897,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R Z2883 u64 64)⟩,⟨⟨(R u42 Z479 42),(R Z3994 u36 36),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u92 Z3096 92)⟩,⟨⟨Z720,(R Z4070 u48 48),Z720,Z720⟩,Z1514,Z2465,Z3401⟩,⟨⟨Z924,(R Z4156 u60 60),Z924,Z924⟩,(R u92 Z1644 92),Z2686,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,Z1751,Z2764⟩,⟨⟨Z286,Z3944,Z286,Z286⟩,(R u85 Z1158 85),Z1957,(R u57 Z2925 57)⟩,⟨⟨(R Z559 u76 76),Z4019,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2278 37),(R Z3184 u64 64)⟩,⟨⟨Z775,Z4093,Z775,Z775⟩,Z1543,Z2560,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1013 u28 28),Z1809,Z2796⟩,⟨⟨Z379,Z3963,Z379,Z379⟩,Z1196,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨(R Z644 u5 5),Z4037,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1438 92),Z2339,Z3301⟩,⟨⟨Z812,(R (R Z4124 u43 43) u48 48),Z812,Z812⟩,(R u63 Z1563 63),(R Z2615 u59 59),Z3563⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R Z1869 u108 108),Z2842⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,Z1226,Z2051,(R u121 Z2979 121)⟩,⟨⟨Z694,(R Z4056 u48 48),Z694,Z694⟩,(R u85 Z1490 85),(R u63 Z2402 63),Z3322⟩,⟨⟨Z894,Z4142,Z894,Z894⟩,Z1608,Z2660,Z3614⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3902,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1104 85),(R u37 Z1906 37),Z2888⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4000 u48 48),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u121 Z1280 121),(R u44 (R u42 Z2118 42) 44),(R u57 Z3111 57)⟩,⟨⟨Z724,Z4074,Z724,Z724⟩,Z1518,Z2475,Z3433⟩,⟨⟨Z929,(R Z4162 u60 60),Z929,Z929⟩,(R u92 Z1651 92),Z2690,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,(R Z1760 u106 106),Z2768⟩,⟨⟨(R Z297 u69 69),Z3948,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4024 u43 43),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R u92 Z1372 92),(R u101 Z2307 101),Z3204⟩,⟨⟨Z779,(R Z4098 u60 60),Z779,Z779⟩,Z1547,Z2567,Z3508⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1020 92),Z1814,Z2803⟩,⟨⟨Z402,Z3967,Z402,Z402⟩,Z1201,Z2021,(R u121 Z2945 121)⟩,⟨⟨Z651,Z4042,Z651,Z651⟩,(R u92 (R Z1445 u76 76) 92),Z2349,Z3305⟩,⟨⟨Z823,(R Z4128 u43 43),Z823,Z823⟩,(R u63 Z1572 63),(R Z2620 u59 59),Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R Z2856 u127 127)⟩,⟨⟨Z465,Z3986,Z465,Z465⟩,Z1230,Z2055,(R u121 Z3029 121)⟩,⟨⟨Z700,Z4060,Z700,Z700⟩,Z1501,Z2413,Z3331⟩,⟨⟨Z899,Z4146,Z899,Z899⟩,(R (R Z1628 u28 28) u64 64),Z2677,Z3619⟩⟩,⟨⟨⟨Z180,(R Z3906 u36 36),Z180,Z180⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2903⟩,⟨⟨(R u12 Z513 12),Z4004,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1310 u28 28),(R u44 (R u42 Z2130 42) 44),(R u57 Z3124 57)⟩,⟨⟨Z747,(R Z4079 u36 36),Z747,Z747⟩,Z1524,(R Z2483 u108 108),Z3439⟩,⟨Z936,(R u37 (R u1 Z1672 1) 37),Z2695,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,(R (R Z1787 u36 36) u43 43),Z2777⟩,⟨⟨(R Z323 u5 5),Z3953,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,(R u37 Z1972 37),(R u121 Z2933 121)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4028,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R u92 Z1422 92),(R u101 Z2316 101),Z3208⟩,⟨⟨Z785,(R (R Z4105 u36 36) u48 48),Z785,Z785⟩,Z1554,Z2588,Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1029 92),Z1848,Z2812⟩,⟨⟨(R u1 Z408 1),(R Z3972 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2043,(R u57 Z2953 57)⟩,⟨⟨(R Z665 u69 69),Z4046,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1461 21),Z2365,Z3309⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4133 u48 48),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1584,Z2643,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R u101 Z1892 101),Z2863⟩,⟨⟨(R u12 Z473 12),Z3990,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u57 Z1245 57),Z2061,(R u92 Z3085 92)⟩,⟨⟨Z709,Z4065,Z709,Z709⟩,Z1507,Z2426,Z3341⟩,⟨⟨Z906,(R Z4151 u60 60),Z906,Z906⟩,Z1635,Z2682,Z3641⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3911,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z2909⟩,⟨⟨(R u12 Z520 12),Z4009,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1316 92),Z2207,(R Z3155 u127 127)⟩,⟨⟨Z755,(R Z4085 u48 48),Z755,Z755⟩,Z1532,(R Z2487 u108 108),Z3452⟩,⟨Z945,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,Z959,(R u42 Z1732 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z262,Z3940,Z262,Z262⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u57 Z2918 57)⟩,⟨⟨Z556,Z4014,Z556,Z556⟩,Z1341,(R Z2220 u108 108),(R Z3181 u64 64)⟩,⟨⟨Z772,Z4090,Z772,Z772⟩,Z1540,Z2541,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,Z996,Z1800,Z2793⟩,⟨⟨(R Z348 u69 69),(R Z3958 u60 60),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1191,(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨Z621,Z4034,Z621,Z621⟩,(R u92 Z1431 92),Z2329,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z805,(R Z4110 u36 36),Z805,Z805⟩,(R u63 Z1560 63),Z2593,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1866 u108 108),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z443 65),(R Z3978 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,Z2048,(R u121 Z2974 121)⟩,⟨⟨Z671,Z4052,Z671,Z671⟩,(R u85 Z1482 85),(R Z2380 u106 106),Z3318⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R (R Z4138 u48 48) u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1602 u127 127),Z2648,Z3598⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3899,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R Z2884 u64 64)⟩,⟨⟨Z491,(R Z3997 u43 43),Z491,Z491⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R Z3099 u108 108)⟩,⟨⟨Z721,Z4071,Z721,Z721⟩,Z1515,Z2469,Z3403⟩,⟨⟨Z925,(R Z4157 u60 60),Z925,Z925⟩,Z1646,Z2687,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z1754,Z2765⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,(R u85 Z1159 85),Z1958,(R u57 Z2926 57)⟩,⟨⟨(R Z560 u76 76),Z4020,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2296 37),Z3193⟩,⟨⟨Z776,Z4095,Z776,Z776⟩,Z1544,Z2562,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1014 u28 28),Z1810,Z2797⟩,⟨⟨Z396,Z3964,Z396,Z396⟩,Z1197,(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z645,(R Z4038 u36 36),Z645,Z645⟩,(R u92 (R Z1441 u76 76) 92),(R u42 Z2346 42),Z3302⟩,⟨⟨Z813,(R Z4125 u43 43),Z813,Z813⟩,(R u63 Z1566 63),(R Z2616 u59 59),Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R Z1870 u108 108),Z2851⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,Z1227,Z2052,(R u121 Z2981 121)⟩,⟨⟨Z697,Z4057,Z697,Z697⟩,(R u85 Z1493 85),(R (R Z2404 u43 43) u48 48),Z3325⟩,⟨⟨Z896,Z4143,Z896,Z896⟩,Z1609,Z2674,Z3615⟩⟩,⟨⟨⟨Z174,Z3903,Z174,Z174⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2893⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4001,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1288,(R u42 Z2122 42),(R u57 Z3112 57)⟩,⟨⟨Z736,Z4075,Z736,Z736⟩,Z1519,Z2476,Z3434⟩,⟨⟨Z930,Z4163,Z930,Z930⟩,Z1656,Z2691,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R Z1762 u106 106),Z2770⟩,⟨⟨Z305,(R Z3949 u36 36),Z305,Z305⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u121 Z2930 121)⟩,⟨⟨(R u12 Z570 12),(R Z4025 u48 48),(R u12 Z570 12),(R u12 Z570 12)⟩,(R u92 Z1375 92),(R u101 Z2310 101),Z3205⟩,⟨⟨Z780,Z4099,Z780,Z780⟩,Z1548,Z2573,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z1817,Z2804⟩,⟨⟨Z403,Z3968,Z403,Z403⟩,Z1202,Z2027,Z2946⟩,⟨⟨Z654,Z4043,Z654,Z654⟩,(R u92 (R Z1446 u76 76) 92),(R Z2353 u48 48),Z3306⟩,⟨⟨(R Z824 u76 76),(R Z4129 u43 43),(R Z824 u76 76),(R Z824 u76 76)⟩,(R u63 Z1573 63),Z2639,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R Z2858 u127 127)⟩,⟨⟨(R u42 Z469 42),Z3987,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1235,Z2056,(R u121 Z3039 121)⟩,⟨⟨Z701,Z4061,Z701,Z701⟩,Z1503,Z2415,Z3333⟩,⟨⟨Z901,Z4148,Z901,Z901⟩,(R (R Z1629 u28 28) u64 64),Z2678,Z3620⟩⟩,⟨⟨⟨Z183,(R Z3908 u43 43),Z183,Z183⟩,(R u85 Z1111 85),(R u37 Z1912 37),Z2906⟩,⟨⟨(R u12 Z515 12),Z4006,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1311 u28 28),(R u44 (R u42 Z2132 42) 44),(R u121 Z3137 121)⟩,⟨⟨Z748,(R Z4080 u36 36),Z748,Z748⟩,Z1525,(R Z2484 u108 108),Z3445⟩,⟨Z941,(R u37 (R u1 Z1677 1) 37),Z2696,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,Z1796,Z2778⟩,⟨⟨Z331,Z3954,Z331,Z331⟩,Z1182,(R u37 Z1973 37),(R u121 Z2934 121)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4029,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R u92 Z1424 92),(R u101 Z2317 101),Z3209⟩,⟨⟨(R u12 Z788 12),(R Z4106 u36 36),(R u12 Z788 12),(R u12 Z788 12)⟩,Z1556,Z2589,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1032 92),Z1850,Z2813⟩,⟨⟨(R u1 Z417 1),Z3973,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1216,Z2044,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R Z666 u69 69),(R Z4047 u60 60),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1467 21),Z2369,Z3310⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4134 u48 48),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1585,Z2644,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),(R u101 Z1894 101),Z2875⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z3991,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,(R u57 Z1248 57),Z2064,(R u92 Z3087 92)⟩,⟨⟨Z711,Z4066,Z711,Z711⟩,Z1511,(R Z2432 u127 127),Z3378⟩,⟨⟨Z908,Z4152,Z908,Z908⟩,(R u92 Z1637 92),Z2683,Z3642⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3913,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z2910⟩,⟨⟨Z550,Z4010,Z550,Z550⟩,(R u92 Z1325 92),Z2214,Z3158⟩,⟨⟨Z761,(R Z4086 u48 48),Z761,Z761⟩,Z1533,Z2488,Z3454⟩,⟨Z946,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,Z962,(R Z1735 u36 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3942,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z557,Z4017,Z557,Z557⟩,(R (R Z1363 u28 28) u59 59),(R Z2221 u108 108),(R Z3182 u64 64)⟩,⟨⟨Z773,Z4091,Z773,Z773⟩,Z1541,Z2554,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1010 u28 28),Z1801,Z2794⟩,⟨⟨(R Z349 u69 69),Z3959,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,(R u92 Z1433 92),(R u42 Z2335 42),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z806,(R (R Z4111 u36 36) u60 60),Z806,Z806⟩,Z1561,Z2594,Z3525⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),Z1867,Z2838⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1223,Z2049,(R u121 Z2976 121)⟩,⟨⟨Z681,(R Z4053 u36 36),Z681,Z681⟩,(R u85 Z1487 85),Z2382,Z3319⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4139 u48 48),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1604 u127 127),Z2651,Z3602⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3900,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1086 21),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64)⟩,⟨⟨Z502,(R Z3998 u43 43),Z502,Z502⟩,(R u121 Z1274 121),(R u121 Z2109 121),Z3105⟩,⟨⟨Z722,Z4072,Z722,Z722⟩,Z1516,Z2470,Z3408⟩,⟨⟨Z927,Z4158,Z927,Z927⟩,(R u92 Z1649 92),Z2688,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z1757,Z2766⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨(R Z562 u76 76),Z4021,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u92 Z1369 92),Z2299,Z3199⟩,⟨⟨Z777,Z4096,Z777,Z777⟩,Z1545,Z2563,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1015 u28 28),Z1811,Z2799⟩,⟨⟨Z400,Z3965,Z400,Z400⟩,Z1199,Z2009,(R u121 Z2943 121)⟩,⟨⟨Z647,(R Z4040 u43 43),Z647,Z647⟩,(R u92 (R Z1443 u76 76) 92),(R u42 Z2347 42),Z3303⟩,⟨⟨Z818,(R Z4126 u43 43),Z818,Z818⟩,(R u63 Z1569 63),(R Z2618 u59 59),Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1065 85),(R u37 Z1878 37),(R Z2853 u127 127)⟩,⟨⟨(R u12 Z462 12),Z3984,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1228,Z2053,(R u121 Z3027 121)⟩,⟨⟨Z698,Z4058,Z698,Z698⟩,Z1496,Z2409,Z3327⟩,⟨⟨Z897,Z4144,Z897,Z897⟩,Z1620,Z2675,Z3616⟩⟩,⟨⟨⟨Z177,Z3904,Z177,Z177⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2897⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4002,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1293,(R u42 Z2124 42),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z737,(R Z4076 u60 60),Z737,Z737⟩,Z1520,Z2477,Z3436⟩,⟨⟨Z932,(R Z4165 u60 60),Z932,Z932⟩,Z1659,Z2692,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,Z983,(R Z1763 u106 106),Z2771⟩,⟨⟨Z308,(R Z3951 u43 43),Z308,Z308⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u121 Z2931 121)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4026,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,Z1393,(R u101 Z2311 101),Z3206⟩,⟨⟨(R u12 Z782 12),Z4100,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1550,Z2579,Z3510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1023 92),Z1845,Z2806⟩,⟨⟨Z404,(R Z3969 u36 36),Z404,Z404⟩,Z1206,(R (R Z2033 u36 36) u48 48),(R u57 Z2951 57)⟩,⟨⟨Z657,Z4044,Z657,Z657⟩,(R u21 Z1449 21),Z2358,Z3307⟩,⟨⟨Z830,(R (R Z4130 u43 43) u60 60),Z830,Z830⟩,Z1574,Z2641,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u101 Z1890 101),Z2859⟩,⟨⟨(R u12 Z471 12),Z3988,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u57 Z1239 57),Z2057,(R u121 Z3040 121)⟩,⟨⟨Z704,(R Z4062 u60 60),Z704,Z704⟩,Z1504,Z2417,Z3337⟩,⟨⟨Z903,Z4149,Z903,Z903⟩,(R (R Z1631 u28 28) u64 64),Z2679,Z3632⟩⟩,⟨⟨⟨Z186,(R Z3909 u48 48),Z186,Z186⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2907⟩,⟨⟨(R u12 Z517 12),Z4007,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1312 u28 28),(R u42 Z2135 42),(R u121 Z3138 121)⟩,⟨⟨Z749,(R Z4083 u43 43),Z749,Z749⟩,Z1529,Z2485,Z3446⟩,⟨Z943,(R u37 (R u1 Z1678 1) 37),Z2700,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,Z1797,Z2790⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,Z1187,(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4030,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R u92 Z1425 92),(R u101 Z2320 101),Z3210⟩,⟨⟨(R u12 Z789 12),(R Z4107 u36 36),(R u12 Z789 12),(R u12 Z789 12)⟩,(R u63 Z1557 63),Z2590,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1033 92),Z1851,(R u63 Z2814 63)⟩,⟨⟨Z429,Z3974,Z429,Z429⟩,Z1217,Z2045,(R u57 Z2955 57)⟩,⟨⟨(R Z668 u69 69),Z4048,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1470,Z2370,(R Z3312 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4135 u48 48),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1591,Z2645,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),(R u101 Z1895 101),(R Z2880 u64 64)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3992,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R u57 Z1251 57),(R u57 (R u42 Z2070 42) 57),(R u92 Z3091 92)⟩,⟨⟨Z718,(R Z4067 u36 36),Z718,Z718⟩,Z1512,(R Z2434 u127 127),Z3384⟩,⟨⟨Z922,Z4154,Z922,Z922⟩,(R u92 Z1638 92),Z2684,Z3644⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3914,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u21 Z1133 21),(R u101 Z1935 101),Z2911⟩,⟨⟨Z551,(R Z4011 u60 60),Z551,Z551⟩,(R u92 Z1326 92),(R Z2217 u108 108),Z3178⟩,⟨⟨Z763,Z4087,Z763,Z763⟩,Z1536,(R u57 Z2490 57),Z3456⟩,⟨Z954,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,Z969,Z1750,Z2753⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨Z558,Z4018,Z558,Z558⟩,(R (R Z1364 u28 28) u59 59),Z2276,Z3183⟩,⟨⟨Z774,Z4092,Z774,Z774⟩,Z1542,Z2557,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1011 u28 28),Z1808,Z2795⟩,⟨⟨Z378,Z3962,Z378,Z378⟩,Z1195,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨(R Z643 u5 5),Z4036,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1435 92),(R u42 Z2336 42),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z807,(R Z4112 u36 36),Z807,Z807⟩,(R u63 Z1562 63),Z2601,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R Z1868 u108 108),Z2839⟩,⟨⟨(R u65 Z450 65),Z3981,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,Z2050,(R u121 Z2977 121)⟩,⟨⟨Z687,(R Z4055 u43 43),Z687,Z687⟩,(R u85 Z1488 85),(R u63 Z2398 63),Z3321⟩,⟨⟨Z883,Z4141,Z883,Z883⟩,Z1606,Z2654,Z3608⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3901,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1103 85),Z1905,Z2887⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z3999 u48 48),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u121 Z1277 121),(R Z2112 u106 106),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z723,Z4073,Z723,Z723⟩,Z1517,Z2471,Z3432⟩,⟨⟨Z928,Z4159,Z928,Z928⟩,(R u92 Z1650 92),Z2689,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R Z1759 u106 106),Z2767⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z567 12),(R Z4022 u36 36),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u92 Z1370 92),(R u101 Z2304 101),Z3200⟩,⟨⟨(R u12 Z778 12),(R Z4097 u60 60),(R u12 Z778 12),(R u12 Z778 12)⟩,Z1546,Z2565,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1017 92),Z1813,Z2802⟩,⟨⟨Z401,Z3966,Z401,Z401⟩,Z1200,Z2011,(R u121 Z2944 121)⟩,⟨⟨Z648,(R Z4041 u48 48),Z648,Z648⟩,(R u92 (R Z1444 u76 76) 92),(R u42 Z2348 42),Z3304⟩,⟨⟨Z819,(R Z4127 u43 43),Z819,Z819⟩,(R u63 Z1571 63),(R Z2619 u59 59),Z3568⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u37 Z1882 37),(R Z2854 u127 127)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z3985,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,Z1229,Z2054,(R u121 Z3028 121)⟩,⟨⟨Z699,Z4059,Z699,Z699⟩,Z1500,Z2412,Z3328⟩,⟨⟨Z898,(R Z4145 u60 60),Z898,Z898⟩,(R Z1627 u28 28),Z2676,Z3617⟩⟩,⟨⟨⟨Z179,Z3905,Z179,Z179⟩,(R u85 Z1108 85),(R u37 Z1909 37),Z2899⟩,⟨⟨Z512,Z4003,Z512,Z512⟩,(R Z1309 u28 28),(R u44 (R u42 Z2128 42) 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z745,Z4077,Z745,Z745⟩,Z1521,(R Z2482 u108 108),Z3437⟩,⟨Z934,(R u37 (R u1 Z1666 1) 37),Z2693,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,Z1765,Z2776⟩,⟨⟨Z309,(R Z3952 u48 48),Z309,Z309⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u121 Z2932 121)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4027,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R u92 Z1421 92),(R u101 Z2313 101),Z3207⟩,⟨⟨(R u12 Z783 12),(R (R Z4104 u36 36) u43 43),(R u12 Z783 12),(R u12 Z783 12)⟩,Z1553,Z2586,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1026 92),Z1847,(R u63 Z2811 63)⟩,⟨⟨Z405,(R Z3971 u43 43),Z405,Z405⟩,Z1214,Z2042,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z660,Z4045,Z660,Z660⟩,(R u21 Z1452 21),Z2359,Z3308⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4131 u43 43),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1580,Z2642,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),Z2860⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z3989,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,(R u57 Z1242 57),Z2060,(R u121 Z3041 121)⟩,⟨⟨Z705,Z4063,Z705,Z705⟩,Z1506,Z2421,Z3339⟩,⟨⟨Z904,Z4150,Z904,Z904⟩,(R (R Z1632 u28 28) u64 64),Z2681,Z3635⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3910,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1129,(R u101 Z1932 101),Z2908⟩,⟨⟨(R u12 Z518 12),Z4008,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1314 u28 28),(R u42 Z2142 42),(R u121 Z3150 121)⟩,⟨⟨Z751,(R Z4084 u43 43),Z751,Z751⟩,Z1530,(R Z2486 u108 108),Z3447⟩,⟨Z944,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,Z990,Z1798,Z2791⟩,⟨⟨Z335,Z3956,Z335,Z335⟩,Z1189,(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨Z618,(R Z4031 u60 60),Z618,Z618⟩,(R u92 Z1427 92),(R u101 Z2322 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z791,(R Z4108 u36 36),Z791,Z791⟩,Z1558,Z2591,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1035 92),Z1854,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z434 65),Z3975,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2046,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R Z669 u69 69),Z4050,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),Z2371,(R Z3314 u127 127)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4136 u48 48),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1596,Z2646,Z3579⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,(R u21 Z1081 21),(R u101 Z1896 101),(R Z2881 u64 64)⟩,⟨⟨(R u42 Z478 42),(R Z3993 u36 36),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u121 Z1265 121),(R u57 (R u42 Z2074 42) 57),(R u92 Z3093 92)⟩,⟨⟨Z719,(R Z4069 u43 43),Z719,Z719⟩,Z1513,Z2464,Z3395⟩,⟨⟨Z923,Z4155,Z923,Z923⟩,(R u92 Z1643 92),Z2685,Z3645⟩⟩,⟨⟨⟨Z258,(R Z3915 u60 60),Z258,Z258⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u57 Z2915 57)⟩,⟨⟨Z554,(R Z4012 u60 60),Z554,Z554⟩,(R u92 Z1328 92),(R Z2218 u108 108),(R Z3179 u64 64)⟩,⟨⟨Z764,Z4088,Z764,Z764⟩,Z1538,(R u121 Z2516 121),Z3460⟩,⟨Z956,Z1712,(R u101 (R u85 Z2736 85) 101),Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
