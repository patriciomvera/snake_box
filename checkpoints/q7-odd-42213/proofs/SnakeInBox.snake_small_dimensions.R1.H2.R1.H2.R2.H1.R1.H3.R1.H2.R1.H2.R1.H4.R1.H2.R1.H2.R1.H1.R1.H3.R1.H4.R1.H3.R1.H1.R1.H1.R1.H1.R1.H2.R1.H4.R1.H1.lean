import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 53331750412305) (lf 140754602934462)) (node (node (lf 92919001325703) (lf 131954818023496) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 6241820701) (lf 3211569)) (node (lf 117108525670533) (lf 4094074925) (lf 128108608413863) (lf 3309933)) (node (lf 8117414157133615890572) (lf 7896134315035445444742) (lf 140203907735783) (lf 131951596797976))) (node (node (node (lf 872488965) (lf 117659824472116) (lf 872488965) (lf 872488965)) (lf 10920688686960707141640) (lf 123709085556937) (lf 3293443)) (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 62125695639569) (lf 53332690001951) (lf 3506497)) (node (lf 118207768879251) (lf 140200551866527) (lf 62129454227529) (lf 3449251)) (node (lf 8191210140077751713934) (lf 12175328519692063703106) (lf 132507192074449) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 15435874358) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 186923151433748) (lf 3277079)) (node (node (lf 7674638256168252850316) (lf 15772467302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 169328817643540) (lf 140202699612319) (lf 3293515)) (node (lf 1261025489527668744) (lf 55531042054213) (lf 136904835915977) (lf 86871082516496)) (node (lf 6509830161) (lf 7315628109) (lf 1040505) (lf 139648580960286))) (node (node (node (lf 1122313) (lf 15435874371) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 6376087579) (lf 3326245)) (node (lf 46730922074117) (lf 4228358203) (lf 1153045214564843680) (lf 3318163)) (node (lf 102814874558611) (lf 7822338331541218279556) (lf 1941613) (lf 86871619387416)) (node (lf 1368227) (lf 7449862223) (lf 140754200363192) (lf 15301640227)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 62128917192781) (lf 141304358969569)) (node (node (lf 92918464454789) (lf 123159530176596) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 123709890928845) (lf 3473717)) (node (lf 1237015) (lf 103916332548268) (lf 127558852591782) (lf 3285391)) (node (lf 52231030431767) (lf 12101532530700077023300) (lf 140203907735727) (lf 92369446043676))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 123709085556881) (lf 3416479)) (node (node (lf 112710479093893) (lf 125359358771296) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849705) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 118208171532435) (lf 1441185969645944864) (lf 57731139051561) (lf 3187075)) (node (lf 2214846489) (lf 1695939) (lf 9445818464107210014928) (lf 98966650126366))) (node (node (node (lf 4765048839) (lf 16643981366) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 120960574849172) (lf 3424537)) (node (node (lf 10134659219) (lf 16107044971) (lf 10134659219) (lf 10134659219)) (lf 12416622757) (lf 140202699514015) (lf 3244369)) (node (lf 101715094446217) (lf 97926090784102505085681668) (lf 136904835899593) (lf 9664118800)) (node (lf 88521357598865) (lf 14027432077) (lf 1040487) (lf 442403))) (node (node (node (lf 40134925950983) (lf 16107724912) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 14967070875) (lf 3408169)) (node (lf 83418980840616371454885892) (lf 12685107355) (lf 59930430971941) (lf 3440993)) (node (lf 981886983952621714) (lf 56630151028807) (lf 7315693645) (lf 98966247473176)) (node (lf 55528894308389) (lf 16040730831) (lf 25502122044) (lf 1335403)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 62128917192721) (lf 141304291786976)) (node (node (lf 110512261111941) (lf 15772319828) (lf 110512261111941) (lf 110512261111941)) (lf 3288719401) (lf 1008927827197329612) (lf 3522871)) (node (lf 17044108140551) (lf 8523341883) (lf 66527500755045) (lf 3457393)) (node (lf 87421577519247) (lf 12101532530700077006856) (lf 8855513644349823500462) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 132505178546321) (lf 3358983)) (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833297) (lf 123710025162959) (lf 3342663)) (node (lf 963853893275631750) (lf 175926021586976) (lf 66527500509225) (lf 3441021)) (node (lf 6509830175) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 109961766567966))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 122609976533143) (lf 3293467)) (node (node (lf 15944596496403) (lf 17047576702) (lf 15944596496403) (lf 15944596496403)) (lf 101716973658265) (lf 1585320401457348640) (lf 3424597)) (node (lf 828746454143238280) (lf 112713432342661) (lf 132506789159081) (lf 116557896908816)) (node (lf 123705863938201) (lf 15906611405) (lf 843831) (lf 13422362659))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 6510321755) (lf 3522857)) (node (lf 99516339626131) (lf 4094124085) (lf 1603340847951945764) (lf 3539297)) (node (lf 85837127663781805736230924) (lf 127007486189767) (lf 1080994218402152620) (lf 109961363914776)) (node (lf 88253503491431971867082756) (lf 16040845519) (lf 2089087) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 114912858284177) (lf 3195139)) (node (node (lf 110512261243017) (lf 123159664394326) (lf 110512261243017) (lf 110512261243017)) (lf 3288702993) (lf 69825498701915) (lf 3375425)) (node (lf 47830433718279) (lf 4228243487) (lf 62129454243913) (lf 3252619)) (node (lf 8191075032088930599054) (lf 1044945627757707400) (lf 13577312605488510992464) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 14227767350) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 8855446076609906966672) (lf 3326221)) (node (node (lf 97316510998665) (lf 15772450916) (lf 97316510998665) (lf 97316510998665)) (lf 1482805) (lf 123710025097375) (lf 3490121)) (node (lf 10330320810210796666888) (lf 581699) (lf 128108608659625) (lf 3359103)) (node (lf 6509830173) (lf 7315529805) (lf 2039989) (lf 125354929586206))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 122060220711062) (lf 3522847)) (node (lf 15944596496389) (lf 101716906541208) (lf 1153045214564942032) (lf 3359063)) (node (lf 10404224882845128286226) (lf 117111747289221) (lf 893035) (lf 131951059927056)) (node (lf 1008894837821472912) (lf 6376005711) (lf 17249018089) (lf 14362001443))) (node (node (node (lf 79791760605864921497911300) (lf 125357748158536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 53332555767837) (lf 3260715)) (node (lf 117108525703317) (lf 4094074909) (lf 1892455) (lf 3506533)) (node (lf 6936696433977169445004) (lf 127007083520135) (lf 69826572574767) (lf 125354526933016)) (node (lf 95119098552453) (lf 53331750412361) (lf 141304358887615) (lf 98967321215016))))) (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 8412526040113556504708) (lf 62127843434513) (lf 1153061708313116862)) (node (node (lf 110511187370119) (lf 136352864600136) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 123709890978005) (lf 3375413)) (node (lf 6641530511650192507012) (lf 4094074909) (lf 131407143297191) (lf 3342701)) (node (lf 1302559) (lf 8486430125394151096454) (lf 132507192058063) (lf 136349643374616))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 132505178579145) (lf 3318163)) (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 69825498701903) (lf 3522881)) (node (lf 87421443301511) (lf 140200551768223) (lf 62129454227497) (lf 3473785)) (node (lf 1318945) (lf 1695949) (lf 141303419363537) (lf 10603487262))) (node (node (node (lf 1543577607) (lf 876598) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 186922681532436) (lf 3293463)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 169328347742228) (lf 140202699579599) (lf 3342667)) (node (lf 84122774184073) (lf 46734143692805) (lf 136904835915945) (lf 10939924496)) (node (lf 88521357631641) (lf 14027432133) (lf 991335) (lf 11275624488))) (node (node (node (lf 13745036271623) (lf 15436636262) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 1558297154291458074) (lf 3211559)) (node (lf 46732801155093) (lf 4228341787) (lf 1153045214430625952) (lf 3342687)) (node (lf 120407060603027) (lf 8412634141899923931268) (lf 7584194661) (lf 10200834072)) (node (lf 1351717) (lf 7449731087) (lf 7315628093) (lf 15302156388)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 62128917192777) (lf 141304358904033)) (node (node (lf 110510650499205) (lf 125358553464916) (lf 110510650499205) (lf 110510650499205)) (lf 16040452239) (lf 123709890928797) (lf 3506485)) (node (lf 17044108140563) (lf 1564735) (lf 1071984270166769830) (lf 3342703)) (node (lf 86441664369572614550765582) (lf 99135754491495030974873608) (lf 140203773452495) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 132505178579089) (lf 3449251)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 123710025195735) (lf 3342661)) (node (lf 118208171532423) (lf 175926021685296) (lf 66528037642313) (lf 3219847)) (node (lf 53328528793625) (lf 1794255) (lf 9445818464107210014896) (lf 10603642910))) (node (node (node (lf 79187223900077411688054791) (lf 17046683702) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433763) (lf 1761367) (lf 3473689)) (node (node (lf 10403111059) (lf 16108052592) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 9371954918371161129118) (lf 3293521)) (node (lf 6789122479188201341064) (lf 97926681079912863791333380) (lf 136904835899561) (lf 9664225296)) (node (lf 123705863954585) (lf 14832738501) (lf 1040471) (lf 1335350))) (node (node (node (lf 13745036271621) (lf 16643981379) (lf 13745036271621) (lf 13745036271621)) (lf 8707709976289488437388) (lf 122060556427418) (lf 3424553)) (node (lf 86321931657363) (lf 12819325083) (lf 57731139018789) (lf 3473761)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 7315693613) (lf 10200989720)) (node (lf 55528088969221) (lf 14966972615) (lf 208914457788476) (lf 1925283)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 101553901283135817486237712) (lf 141303889133792)) (node (node (lf 92919001391241) (lf 131955623329876) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 995415378645057692) (lf 3522875)) (node (lf 30238650343447) (lf 4228309039) (lf 57731273498697) (lf 3482023)) (node (lf 105014032031895) (lf 114912455598217) (lf 9372026984762365821102) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 548918) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 132506252353681) (lf 3383707)) (node (node (lf 96217938911367) (lf 139653010145376) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 140202833862871) (lf 3408201)) (node (lf 963857191877664902) (lf 175925887369248) (lf 132506789404901) (lf 3473789)) (node (lf 2214830105) (lf 1679437) (lf 9445818463007429755056) (lf 116558836432926))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 14899929286) (lf 3440925)) (node (node (lf 29138736029715) (lf 136355548954736) (lf 29138736029715) (lf 29138736029715)) (lf 136901614280873) (lf 12986944728738600452128) (lf 3473749)) (node (lf 828750302635278472) (lf 117111478853765) (lf 136904835670185) (lf 117657408552976)) (node (lf 123705863938193) (lf 15906480269) (lf 712759) (lf 13423108168))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 6241869909) (lf 3162411)) (node (lf 117108525670547) (lf 499771) (lf 1603338648727093284) (lf 3391845)) (node (lf 88521223397525) (lf 113812943986823) (lf 1080994218401956012) (lf 116558433779736)) (node (lf 88255274378863047984037892) (lf 16040714383) (lf 69826438225983) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 132506252353743) (lf 3227907)) (node (node (lf 7379454313395251101828) (lf 125358687682646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7583703085) (lf 53332690034719) (lf 3408193)) (node (lf 47832447000599) (lf 8523341871) (lf 66527500754985) (lf 3375481)) (node (lf 8191210140627843104918) (lf 1044949476249747592) (lf 13577312605488510992432) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 14362001462) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 1744981) (lf 3293461)) (node (node (lf 6493974569610265067656) (lf 131956697071716) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661720085) (lf 140202833862815) (lf 3162443)) (node (lf 1261025489527685140) (lf 1614019) (lf 136905372803303) (lf 3383707)) (node (lf 2214797329) (lf 5436448781) (lf 1876181) (lf 126454441230366))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 122060220711062) (lf 3178789)) (node (lf 29139004497941) (lf 136351858458792) (lf 1013431976714698912) (lf 3391835)) (node (lf 87421711769747) (lf 125907840311429) (lf 909419) (lf 136349106503696)) (node (lf 303139) (lf 7449747535) (lf 17249018041) (lf 14362632278))) (node (node (node (lf 84122371432583) (lf 126457259802696) (lf 84122371432583) (lf 84122371432583)) (lf 7449468943) (lf 6510321741) (lf 3309867)) (node (lf 99516071190661) (lf 499765) (lf 61029808136231) (lf 3539301)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 110620845065368920025317422) (lf 126454038577176)) (node (lf 125905692598437) (lf 62127843434569) (lf 140203773386943) (lf 11274731560))))) (node (node (node (node (node (lf 286725) (lf 117659019165736) (lf 286725) (lf 286725)) (lf 1368103) (lf 53331750395977) (lf 140203706269886)) (node (node (lf 110512261111943) (lf 139651399532616) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 123709890977949) (lf 3391797)) (node (lf 7822230220957885309074) (lf 103916399665309) (lf 130857454854342) (lf 3162479)) (node (lf 34636696870935) (lf 1646665) (lf 132507192058031) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 10920940888539839889416) (lf 114912724066449) (lf 3326211)) (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 53332689936415) (lf 3547567)) (node (lf 118208171548823) (lf 105015844126878) (lf 66527500738633) (lf 3506553)) (node (lf 2214846493) (lf 1679555) (lf 141303419363505) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 1925174) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 1531274456545656852) (lf 3375385)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 122609976598687) (lf 3178833)) (node (lf 101715631349911) (lf 55531042086981) (lf 128108608430249) (lf 92368640737296)) (node (lf 88521357631633) (lf 14832771277) (lf 991319) (lf 12080021539))) (node (node (node (lf 22541666164743) (lf 1925187) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 14967087323) (lf 3227943)) (node (lf 46732801187861) (lf 1414164371881811994) (lf 1876069) (lf 3375457)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 7584194637) (lf 10939990040)) (node (lf 29140078370853) (lf 14027448519) (lf 25502253148) (lf 15435874339)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 53331750363153) (lf 141303956250849)) (node (node (lf 92919001325701) (lf 126458065109076) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 123709890863261) (lf 3522869)) (node (lf 30238247673875) (lf 4228341815) (lf 1908841) (lf 3408241)) (node (lf 88521357615255) (lf 12101532526851584983048) (lf 140203773452463) (lf 10469425180))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 101716168335497) (lf 132506252353737) (lf 3514795)) (node (node (lf 87420906365063) (lf 15772418144) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 140202833862875) (lf 3162439)) (node (lf 711652314142883974) (lf 175926021685280) (lf 66528037642281) (lf 3391869)) (node (lf 2214846481) (lf 1925327) (lf 8892402629997261095088) (lf 10603749406))) (node (node (node (lf 9597689991) (lf 13422362691) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 52232641372183) (lf 3490073)) (node (node (lf 84672462880915) (lf 16643981419) (lf 84672462880915) (lf 84672462880915)) (lf 34638307581975) (lf 1843297) (lf 3342673)) (node (lf 720660063086346376) (lf 97926681115943859833552900) (lf 136905372803273) (lf 13087408144)) (node (lf 123705863954577) (lf 15906480325) (lf 1040439) (lf 1335363))) (node (node (node (lf 22541666164741) (lf 16644595832) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 1810525) (lf 3457321)) (node (lf 99516071190675) (lf 104466222637210) (lf 59930162274341) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 98531217821735768159698950) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 55528894341157) (lf 16040714439) (lf 208914457788476) (lf 16107044899)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 123709085573321) (lf 3162371)) (node (node (lf 110511187435657) (lf 136353669906516) (lf 110511187435657) (lf 110511187435657)) (lf 7583703087) (lf 1826911) (lf 3277119)) (node (lf 47830836387863) (lf 4228309023) (lf 57731273498665) (lf 3506545)) (node (lf 105014032031887) (lf 1044949476249747652) (lf 1974385) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 1597494) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 8855446076609906966728) (lf 3178761)) (node (node (lf 927837191354310790) (lf 126459138850916) (lf 927837191354310790) (lf 927837191354310790)) (lf 1080961229026328744) (lf 123710025162911) (lf 3424585)) (node (lf 963857191810515078) (lf 1597507) (lf 136904835916005) (lf 3506557)) (node (lf 53328528777241) (lf 5436448837) (lf 2040037) (lf 117658348077086))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14899929238) (lf 3490077)) (node (node (lf 46730922074131) (lf 139654083887216) (lf 46730922074131) (lf 46730922074131)) (lf 136901614280857) (lf 1585320401457250336) (lf 3490133)) (node (lf 828750302635262088) (lf 125907571875973) (lf 9150666052579048063144) (lf 125353990062096)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 2039929) (lf 14227767331))) (node (node (node (lf 40134926016521) (lf 117661166649416) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 53332555767885) (lf 3195179)) (node (lf 86321931657349) (lf 4094124085) (lf 13134568226422339960868) (lf 3424613)) (node (lf 103914386186381) (lf 127008023060679) (lf 1067481769849749676) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 8781650092566125265038) (lf 1720444884026638398) (lf 17046683683)))) (node (node (node (node (lf 873787397950718084) (lf 109963242962996) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 123709085573265) (lf 3252619)) (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (lf 3288670225) (lf 53332690001999) (lf 3440961)) (node (lf 84023517546408279781031942) (lf 8523341855) (lf 57731273269289) (lf 3408249)) (node (lf 8191210140627843104910) (lf 1044949476249731208) (lf 13577312605488242360368) (lf 131951865233436))) (node (node (node (lf 13221798021) (lf 15033172022) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 51132995510293) (lf 3211543)) (node (node (lf 7674566190327676371080) (lf 136354743648356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136010772) (lf 140202699612375) (lf 3195211)) (node (lf 1261021641035644936) (lf 1630403) (lf 132506789404873) (lf 83572547584016)) (node (lf 53328528744465) (lf 6241755205) (lf 1876149) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 1794139) (lf 3227941)) (node (lf 46731190542357) (lf 136351858458776) (lf 1153045214564941984) (lf 3211615)) (node (lf 102815008792731) (lf 125908377182341) (lf 1941739) (lf 139647641436176)) (node (lf 319523) (lf 6375989319) (lf 16712016057) (lf 15033172003))) (node (node (node (lf 92918464454791) (lf 13422649416) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 6510321693) (lf 3326251)) (node (lf 117108257235077) (lf 499757) (lf 13208364209916567142438) (lf 3359079)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 110621361578709332567638062) (lf 10201423896)) (node (lf 99517145063557) (lf 44535523123217) (lf 140754603065566) (lf 11274838056))))) (node (node (node (node (node (lf 286727) (lf 123156577386536) (lf 286727) (lf 286727)) (lf 30239724216359) (lf 62127843418185) (lf 141304358969585)) (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 121510733455517) (lf 3424565)) (node (lf 7822230220957885309060) (lf 103915996946589) (lf 130857454854310) (lf 3211631)) (node (lf 52231030431771) (lf 44535120453641) (lf 140203907735759) (lf 86871887822876))) (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331929608) (lf 132506252353741) (lf 3350935)) (node (node (lf 95118293049477) (lf 139652339056726) (lf 95118293049477) (lf 95118293049477)) (lf 97318524493969) (lf 69825498701855) (lf 3195205)) (node (lf 118207768879239) (lf 4094042145) (lf 66527500738601) (lf 3539321)) (node (lf 53328528793629) (lf 1794253) (lf 132507191877809) (lf 92369580261406))) (node (node (node (lf 2617434119) (lf 16107044918) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 1531274456545656852) (lf 3408153)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 1387141674136010772) (lf 140202699579551) (lf 3211601)) (node (lf 101715094462601) (lf 55531042021381) (lf 136905372803301) (lf 98965710602256)) (node (lf 123705863954589) (lf 15906513101) (lf 991287) (lf 12080930868))) (node (node (node (lf 40133852209159) (lf 16107044931) (lf 40133852209159) (lf 40133852209159)) (lf 15906250925) (lf 14832853147) (lf 3309863)) (node (lf 46732801122309) (lf 12819341499) (lf 59930430971973) (lf 3408225)) (node (lf 981886983952629915) (lf 1630279) (lf 7584194605) (lf 92369177608216)) (node (lf 55528357437477) (lf 14966989007) (lf 25502253116) (lf 15436374118)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 62127843385361) (lf 141304291852528)) (node (node (lf 110511187370117) (lf 14227955796) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 121510330736797) (lf 3359031)) (node (lf 47830433718291) (lf 4228341791) (lf 62129454243941) (lf 3441009)) (node (lf 105014166282391) (lf 12101532530700077023240) (lf 9372026984762366017742) (lf 10469531676))) (node (node (node (lf 10000343173) (lf 136351522422836) (lf 10000343173) (lf 10000343173)) (lf 101716705222793) (lf 123709085524113) (lf 3547567)) (node (node (lf 96217938927759) (lf 131956428636256) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 123710025195679) (lf 3211591)) (node (lf 963857191877664914) (lf 1441185969645944864) (lf 62129453998121) (lf 3416479)) (node (lf 53328528793617) (lf 1794243) (lf 9445818464107209818288) (lf 13087522846))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 1540282755446259734) (lf 3522841)) (node (node (lf 1220629) (lf 16644923512) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 1585320401457348688) (lf 3391829)) (node (lf 828750302635278484) (lf 117111747322053) (lf 136905372803241) (lf 109960827043856)) (node (lf 88521223381137) (lf 13758931085) (lf 843863) (lf 1597603))) (node (node (node (lf 40133852209157) (lf 17046683715) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 53332555817045) (lf 3506473)) (node (lf 117108257235091) (lf 1548349) (lf 1603340847951945796) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 130307497500845) (lf 13087473688)) (node (lf 55528894275589) (lf 13893165199) (lf 208914457788476) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 12080037940) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 132505178595529) (lf 3187075)) (node (node (lf 110512261177481) (lf 139652204838996) (lf 110512261177481) (lf 110512261177481)) (lf 3288703017) (lf 53332690034775) (lf 3350935)) (node (lf 30238247673863) (lf 8523341879) (lf 66528037642343) (lf 3539313)) (node (lf 105014031999119) (lf 936859236700815496) (lf 62129722499121) (lf 123155772080156))) (node (node (node (lf 13221601413) (lf 13422362678) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 8855378520966094717072) (lf 3293449)) (node (node (lf 26939175837705) (lf 15301697636) (lf 26939175837705) (lf 26939175837705)) (lf 1080961229026328720) (lf 140202833862863) (lf 3457353)) (node (lf 1253401) (lf 565315) (lf 128108608659657) (lf 3539325)) (node (lf 2214830097) (lf 6241787981) (lf 2040021) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 14430027926) (lf 3522845)) (node (node (lf 46732801122323) (lf 139654620758136) (lf 46732801122323) (lf 46732801122323)) (lf 136901614182553) (lf 1585320401323032608) (lf 3539285)) (node (lf 1269787) (lf 125908377247941) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 725166411895472272) (lf 5436465223) (lf 25233924200) (lf 14228414548))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 4228243471) (lf 6510321749) (lf 3244331)) (node (lf 99516339658901) (lf 4094074925) (lf 1062977070777794724) (lf 3457381)) (node (lf 121506840682645) (lf 118210990497927) (lf 1957999) (lf 123155503644696)) (node (lf 99517413531813) (lf 1712209) (lf 141304358887647) (lf 17046986878)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 57727649128485) (lf 132505178595473) (lf 3260675)) (node (node (lf 9887797121270329483268) (lf 14362173526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703081) (lf 69825498701911) (lf 3473729)) (node (lf 87421443301523) (lf 96114251522628260181950494) (lf 66528037642341) (lf 3424633)) (node (lf 8191210140627843072142) (lf 745549) (lf 13577312604388730732592) (lf 136349911810076))) (node (node (node (lf 7231862348606289805445) (lf 15301640246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483373) (lf 186923151433796) (lf 3227927)) (node (node (lf 7674638247921714299016) (lf 139653278580836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328817643556) (lf 122610245099679) (lf 3244363)) (node (lf 1261025489527685128) (lf 1613893) (lf 132506789404841) (lf 85771570872336)) (node (lf 6509830169) (lf 7315497029) (lf 1745077) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 15302418532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 6376104027) (lf 3309861)) (node (lf 29138736029701) (lf 136351858360472) (lf 9445746397716005126304) (lf 3293535)) (node (lf 120407194837147) (lf 8412670172896167502018) (lf 1958123) (lf 85772107743256)) (node (lf 1351843) (lf 7449731143) (lf 141303956185273) (lf 15033720928))) (node (node (node (lf 110510650499207) (lf 15772221512) (lf 110510650499207) (lf 110510650499207)) (lf 12819243183) (lf 6241820749) (lf 3178801)) (node (lf 99516339626117) (lf 499741) (lf 131407277777095) (lf 3178861)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 110621361574202983892762670) (lf 15771828248)) (node (lf 125905424130181) (lf 62128917192783) (lf 140754603065534) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x69446cc3150659 0x192439086e891b7 0x80418382ca91bb 0x1cc42f248df81fe) (w 0x13d437a88e18c56 0x238e2b183410a42 0x113a379c72f0de5 0x4fc32286330db2)) (q (w 0x1b6607182c0889f 0x1a3a472c4c308a5 0x23a632288e78e76 0x1b9c475c72f0e59) (w 0x23be26885e511db 0x23c6032806d0011 0x5ec0c082e902d1 0x1d6c14e881291e7))) (q (q (w 0xec247ac07b0102 0xec247bc4b9095e 0x115247cc4b7095a 0x1cec39c48fb824a) (w 0x47c091801c91fb 0x12c41b78458823f 0x2406475870c91ff 0x240e17c80db0581)) (q (w 0x194a482c2810431 0xaf40b886870e42 0x194e397869a857b 0x204a483c72b0d79) (w 0x1a1a484c2d105aa 0x1cac33a490b8e42 0x243e2638454921b 0x1b3a488c5530bc1)))) (q (q (q (w 0x245637389138e5e 0x1bb248bc3750a11 0x246e35089198dde 0xca448ec6530d09) (w 0x248634282c2923f 0xdd422b49238c52 0x249e39086d0924b 0x20ba494c4b508a9)) (q (w 0x242648487f905ae 0x131c495c37708b1 0x24be259892a925b 0x1a62498c73b0d31) (w 0x242c163493391ce 0x15342f049358d3a 0x24e61a78448926f 0x1952311c6230c85))) (q (q (w 0x1b8436046438c5a 0x195612083a10cf6 0x19f249dc3770039 0x135a33ec2410c4e) (w 0x131c47d493d8dce 0x18fe38c863e91f7 0x1fea49fc91b0661 0xe6a4a0c81705a2)) (q (w 0x1a124a1c3990786 0x21b400e49458e5e 0x1bbc345486d8fe6 0x252616186d5128f) (w 0x1c4c369494b8886 0x245426b494d8dee 0x123c0798448929f 0x24c439c4951869e))))) (q (q (q (q (w 0x24c648e83328e73 0x24ea4a9c6ef0da9 0x78411b493b867a 0x1c8438f495583be) (w 0x1cec37e49578d3a 0x19ee33d82408dfb 0x25660e584bb09c1 0x8e24adc46709b9)) (q (w 0x257e2a2895d842a 0xe6c1e583710761 0xec24b0c545073a 0x138c1f584650796) (w 0x58c235496389c2 0x49c090801c92cb 0x1e943d7801c92cf 0x49409381210f5f))) (q (q (w 0x215c08f87b492d3 0xcb24b4c9690fb6 0x242c398496b9266 0x17a44b6c2c11217) (w 0x36c23e830312df 0x25ce390873092e3 0xb1c4bac90b0bd1 0xa7c49882c692ef)) (q (w 0x158c2f7497983d2 0x25f6247893892f7 0x5324bfc91d0581 0x1d4c4b48981812a) (w 0x260e0d181c10362 0xafa4c2c5cd114d 0x7a44c3c2fb12ea 0x16e441082d7100a)))) (q (q (q (w 0x221c23b85b51136 0x68c19949898b6e 0x1c342cf498b851e 0x24cc167498d8ac6) (w 0xb5440b4933865a 0x1a64196498f8ed6 0x724c8c1a30c66 0x1cb24c9c0f501d6)) (q (w 0x265e19689958ca6 0x2666342872f0cd1 0xa7c29182bf0446 0x242c15f499b83d2) (w 0x267607a81549217 0x267e33587210d39 0x1daa4d0c21b05b1 0x6c43b049a38ba6))) (q (q (w 0xe844838706934b 0x6c418e8330934f 0x26ae39086b49353 0x1d439e49ad8dd2) (w 0x26c638c861a935f 0x19aa4d9c0090cee 0x26c435f466b8e42 0x179a4d8c3a10012)) (q (w 0x1cb42f449b58ac2 0x17a24dcc629136f 0x26ee26b88ed91da 0x179a4dec2fb057d) (w 0x1afa4dfc6290e5a 0xbec2f449c18e32 0x1b4431587311387 0x11dc4e2c341087e)))))) (q (q (q (q (q (w 0x16e42da87690ef2 0x1b3c39786b2938f 0x16dc4e387729393 0x272e48a843e938f) (w 0x7a427949cd89ae 0x18963138624939f 0x189e31486cf087d 0x268c3ba49d18d66)) (q (w 0x271e4e3877106ea 0x274e29181e90445 0x238a4eac5b50ef1 0x17344c748e383d2) (w 0x11e4072844093af 0x18ac368843e93b3 0x276e2f4862b8e62 0x27760f4852909e5))) (q (q (w 0x277e268891b0659 0x205c4f0c5d31041 0x18cc34782ce93c7 0x6ac08984d10dca) (w 0x205c4f084c70f52 0x125423b82050b72 0xbec36c46338616 0x1b54316868b13c3)) (q (w 0x38c23b844113cb 0x1342319c63313cf 0xbec16049e9837e 0x1b54316868b13d7) (w 0x38c4f7c44113db 0x20fc2b1884693e3 0x140c31985fe93e7 0x265c2f44633938e)))) (q (q (q (w 0x247648e832c932f 0x102c26b49f58582 0x27e62e9881693ef 0x18ce28186330bf9) (w 0x16a24fdc8ed09a1 0x221a4fec5b104ce 0xbec49949ff8b6e 0x16dc41c881f0226)) (q (w 0xc2c140821705a6 0x7840d585e10bfe 0x17f2499c05d040a 0x27fc2db87b3098e) (w 0x174c41c49339266 0x24cc501c5b71403 0x15d2499c5010a06 0x85a2d4c5a913fa))) (q (q (w 0x24ca4fec27d0456 0x179a319c9c70c66 0xbec1998933932a 0x281e11582b4940b) (w 0x18b4337829f044d 0x14bc205838f0d72 0xbec2b385e68c5b 0x1ae637786b89413)) (q (w 0x174c425466f8cde 0x173441c4a0b8b96 0x193e317864e941b 0x225a507c5631409) (w 0x18cc508c5b7141a 0x2856084813e9427 0x205a50bc341087d 0x3743c54a198b9a))))) (q (q (q (q (w 0x28762e688309437 0x249c3984a1f902e 0x1794511c4471443 0x16e44f38a1e944b) (w 0x1cd44a98440944f 0x27ba515c5e91453 0x186c00449ef88ee 0xbec4b74a2d8c3a)) (q (w 0x28c64f389c6945f 0x15d2519c5b51135 0xf1e2d585b1078e 0x179251ac5290719) (w 0x5740cd4a378ac2 0x28ee2e687fa9473 0x271c3198a271425 0x284e2e588208c67))) (q (q (w 0x289e43c85631101 0x28d251ec5d3114d 0xd044124a3580ee 0x11dc21f4a3f903a) (w 0x20fc1a088369483 0x29161df85e49487 0x1a42338c62f0ce1 0x27c450c46918c5e)) (q (w 0x291e4e385b908ee 0x902524c62f0d19 0x26b426b49b39366 0x248607189209497) (w 0x1102526c9f10ff1 0x1b9c527c6290d9e 0x294e205838894a3 0x1b4233bc6770481)))) (q (q (q (w 0x28a42f248e191c2 0x295629488ba9453 0x94a35fc6bf0741 0x17ba182c307060a) (w 0x1c4c3884a57932a 0x135c2cf86eb0e23 0x18a439685e494b3 0x135c4d6838894b7)) (q (w 0x102c1a089ad8a42 0x6fc20589ac94bb 0x209451f8607105a 0x291c2dc881d1062) (w 0x18cc23b85b51462 0x26b61ba89c706ce 0x28c61a085210711 0x291e260815f08d5))) (q (q (w 0x191a52fc3410885 0x1aca530c6850e5e 0xa7c4e94a638de6 0x504491864693a7) (w 0x167c31787169247 0x173441f462f8d46 0x1ade38986b694cb 0x211250dc0e31435)) (q (w 0x2840c04a678b9a 0x29ae34e833094d3 0x23c2536c8dd09ad 0x110a537c61d0c36) (w 0x244c3234a71867e 0x185c30a800894e7 0x185e0f489228c2b 0x191a491c15b0335))))))) (q (q (q (q (q (q (w 0x19b253ac141149e 0x29de325866d8e26 0x16e423b89f11041 0x29e44f389f894f3) (w 0x26e434d4a798b72 0x4ea53ec33314f7 0x17a253fc44114e6 0x45c09f4a8185fe)) (q (w 0x186c47880091507 0x29e44e3461b8c3a 0x1c84324461d935a 0x4ec478c69d0c93) (w 0x29e62e58830935b 0x1b3a4fec1e113f9 0x18a449046538ca6 0x172c41d46cf83d2))) (q (q (w 0x2a1608a87aa9243 0x225a543c5d3108d 0x18409f4a898b9a 0x18a434282c09517) (w 0x2a36478813e8d0b 0x26ea547c317132d 0x181c54449bb8816 0x2a4e17d85e69523)) (q (w 0x502500c61d1401 0x14a41124a9581be 0x243436e4a9783d2 0x117c1f084a90482) (w 0x135c2cc8315061a 0x1b9c386832d09aa 0xa5439686290d36 0xbec50285e70536)))) (q (q (q (w 0x224c44787d5037e 0x158c29085cd1522 0x224c20585b51116 0xdd443988391522) (w 0x207c3198a01110e 0x16dc2dc861d138e 0x18a634d832c8c3b 0x1934319c9470581)) (q (w 0x3024a3c13b121b 0xd7422449c78562 0x280603b8a9686bb 0x94c548c3210c09) (w 0x2a6e14f8a7c9533 0xb022f5c5610bd5 0x246c26b4a9d8d16 0x2a8604380bc953f))) (q (q (w 0x102c518866f13a5 0x29942e68837108e 0x29964a789d88cdf 0x70c0a74aa388f2) (w 0x3944b74aa59326 0x174c4c24aa78606 0x2a262db8a88930b 0x11dc2e68aa70f41)) (q (w 0xcf402e85db154a 0x2aa6544812503c2 0x1cbc18a81b10c51 0x17a42e6872d0f82) (w 0x2a2423b8aa905f6 0x27ea314c61d130a 0x129c396c2fb0362 0x394223498588ee))))) (q (q (q (q (w 0x290c55286d10f1a 0x1cc41ba81250e42 0xbec2e585e91076 0x212c23b89850f56) (w 0xcf40f086291072 0x16dc2da861d00ba 0x3944f746298bb6 0x261648e82be8da3)) (q (w 0x27ea4f7c5630bc9 0x18cc36a4a898372 0x1b564ec80e50c67 0x1cb623b84a10e59) (w 0x18ac2f785970665 0x1d4c04a839d067e 0xfdc205841110ea 0x1a6c373859789ae))) (q (q (w 0xbec0d889b70e5e 0x1874280872d1146 0x1cb623b86290c0e 0x12a41d089070db9) (w 0x165e23b85968dbb 0x27f410b82830175 0x254050815505ae 0x68c0f088751306)) (q (w 0x7043a981b90f2a 0x260e0508aa0920f 0x241c2058a311465 0x165c0dc87951326) (w 0x1cbc34d86b30dce 0x78445182fb136e 0x11dc02e833d06ce 0xba617483088b2f)))) (q (q (q (w 0x3040c0817b04c6 0x2e4503815484c7 0x85a05cc60704fa 0x1e9a483c1e1049a) (w 0x5f40ad87b911c6 0x30c04989070612 0x98c05185b50172 0x7844c98983003a)) (q (w 0x18b43c440b98572 0x2a62131c0610126 0x30c05e827d04ca 0x2e43c3826384c6) (w 0x68c23b81e1040a 0x174c3a442658372 0xfbc24882650c5b 0xe8c1d583eb07ca))) (q (q (w 0xd9c1c28381075a 0x10ec266805d067a 0x9960e086070b2e 0x238e16b809902a9) (w 0x5f2483c1c10c59 0x119423487871326 0x10941d886050982 0xa0c14083090186)) (q (w 0x90c126824f04fa 0x85a4dbc09503c2 0x7844c989d991c6 0x27624c9c05d067a) (w 0x18cc22049d983c2 0xdc44db89d9019e 0x1874281805d067a 0x6624ecc4770572)))))) (q (q (q (q (q (w 0x260c00e811f02b6 0x47e1f583e507de 0x27641c087b10f22 0xcf40f08265120e) (w 0x1cb42cb850300ba 0x140430e86290c0e 0x6660dc81a305f6 0x264a08fc33d023d)) (q (w 0x1d6408f8381136e 0x7040cc879d0f7a 0xcf40f081a30372 0xae430e850300ba) (w 0x66639686290c0e 0x1e1a132c6d513b1 0x9940e481cf0daa 0x102c55142658c3a))) (q (q (w 0x73c3de87b10f0e 0x47c3de46d58392 0x2e43d849078f3a 0x17419e81e1023e) (w 0x1e4205cc3ef07ca 0x241c05c878704c6 0xfbc24886d50da2 0xe8c1d583eb07ca)) (q (w 0x8141328381075a 0x17419e836703c2 0x11dc21d84cd0a06 0x187431486070e5a) (w 0x17a205cc19905f6 0xcca08fc6ef0e6a 0x135c37686ef0d42 0x99614e833284c7)))) (q (q (q (w 0x1bb426b84110c59 0xa8c3a4462d88ee 0x2a1c08f862c8da3 0x11dc17d81990172) (w 0x187431486070b2e 0x16dc41c40b98a02 0x27fc05c8a02823f 0xbec4cd40b98172)) (q (w 0x1a8446c88388333 0x6c426a86ed0dde 0x165e24a84c70f66 0x1ecc16781b112d5) (w 0xc2c22a88fb0212 0x20e417d82050c0a 0x224c439840b0b2e 0x29722cbc2fb0c0e))) (q (q (w 0x20dc41f862d8362 0x11dc2da88fb0f56 0xa0430246d5908e 0x1bb60f082d7042e) (w 0x234347899102a9 0x4244b382cf042e 0x181422a830b0502 0x1b544b780cf0dda)) (q (w 0x11dc17d81e1040a 0x1ec420587bc8d1f 0x23b426784d10362 0x11dc3478495098e) (w 0x181c02e833d06ce 0xdd42db859705f6 0x187428186290172 0x209431687a88173))))) (q (q (q (q (w 0x181c41685b511f6 0x165e23b85b9103a 0x20c4314c13713ad 0x1e2c17f8a888c5b) (w 0x49422a8aa5092a 0x6c44e584d08d1f 0x28fc34787a9094e 0xcf40f0862d0b6a)) (q (w 0x16e4418847700ba 0x207a2cbc3670b2e 0xdd42dc85970b6e 0x2e44f180b90c3a) (w 0xb5c2f040b98b72 0x784347c2170b2f 0x2e430e850100ba 0x1bb62db8a0c8dab))) (q (q (w 0xdd451d866f1431 0x16d41e385cb1312 0xd9c10285e10b72 0x84c14085ff1422) (w 0x1b54121824f04fa 0x1404281861d0172 0x22fc0cc88d48c3b 0x16e42da8831078e)) (q (w 0x84c2ff861d102a 0x90c127827d0502 0x140410280b90daa 0xf1c46a40b98a06) (w 0x22fc17d82431336 0x16d44188217102a 0x17842dc82d713fa 0x18760f0820511a2)))) (q (q (q (w 0x18742ff82810d1d 0x226230ec05d03c2 0x1a3e41e866f8ba6 0x78410b82810bfd) (w 0x194c19846d580ba 0x211c3a482a30886 0x194e18585d31072 0x221c396c9e50885)) (q (w 0x33c4f186530eea 0x68c00e80bf019a 0x138c19f8351079e 0x23e42108961073a) (w 0x91c12882eb078e 0x4cc19280b50b6a 0x17fc0f084ad0976 0x17f41f583810b6e))) (q (q (w 0x1b542dc8213045a 0xcf4281850113fa 0x94605c868f00ba 0x38c16788e90275) (w 0x208c44481130352 0x131c25987b7107a 0xbec4b685e6878f 0x17f2329c56301c6)) (q (w 0xc2c2db8205078e 0x12cc2fe43c78bfe 0x9441e387770dab 0x94605c85030b72) (w 0x17821e3c5d31079 0x28f2128c50104a2 0x38c39648d986ea 0x16dc45f88970682)))))))) (q (q (q (q (q (q (q (w 0x1cb646c88850b6a 0x1cb446cc5b91061 0x187412887851096 0x136a128c5010a06) (w 0x16d445f4501896a 0x1c8439885e68a07 0x1cb636c861d8d0e 0x16dc45f88970ac6)) (q (w 0xbec30688d50b6a 0x23a612880b91166 0x28f230ec2fb0c39 0x5540a7808d12ce) (w 0x33c07287a103a2 0x2054425861d0582 0x22fc44b81990ac6 0x1e142da85b70bb6))) (q (q (w 0x78410282fb11d2 0x22cc30688d5067a 0x66646c82510172 0x18761a0862b0bdd) (w 0xcca315c9ad0665 0x2a9a46cc2ff0366 0x238421f48e98902 0x2892470c5630682)) (q (w 0x37424085630682 0x241e2b185e691f3 0x258639086f509dd 0x25ae2f389678e62) (w 0xdd443b85210682 0xcb24c1c2fb0ac6 0x70c47149898346 0x1a1c4b985ee9323)))) (q (q (q (w 0x20f44c1866e8d0f 0x16d445485b71112 0x16e44118607115e 0x2e412881990c12) (w 0x1a9434682c28333 0x120451542518e6e 0xa0e14180b48d1b 0x14bc4b9c077044d)) (q (w 0x264e06e878c9307 0x30a4cdc4810881 0x10b42aa49ad815e 0x6024dbc3970732) (w 0x27241c849d78146 0x276625884529393 0x1d3a4fec4ab08a5 0x18023a7c07700e2))) (q (q (w 0x1cac35349ff8976 0x37434646a78d8e 0x281e0f182ca9407 0x164a508c49309b1) (w 0x298c1c64a1987da 0x28ee390870e944b 0x394162c3030589 0x2a1e51085ec947b)) (q (w 0x13ba37ac7210de9 0x23dc3d44721929a 0x138247bc81b1056 0x12c42704a89896a) (w 0x12342714a998836 0x1372551c4271543 0x2672552c4ab090a 0x15dc2fe4aa7811e))))) (q (q (q (q (w 0x28f63448a3c9553 0x53a555c7130ded 0x1782556c153005e 0x1ad2557c60d0a76) (w 0x1bdc4ee46b59476 0xd0437bca3d0e26 0x574176471383d2 0x281e0678a0685db)) (q (w 0x167a51ec0530a11 0x22558c5e51202 0x1d41c846258c4a 0x14b429388ba9567) (w 0x2ade05680c2956b 0xe6a55cc4810bdd 0x28ec38f4abb86f2 0x28ee25984548e3f))) (q (q (w 0x2af6006800b0269 0x2afe14f829d0eb1 0x1a8a560c5631265 0x103c2cf46a38d4a) (w 0x2b1621980c49587 0x4ba1fac0b107e9 0x266a097c1330026 0x295c197413381ca)) (q (w 0x1a9432c499b8ac6 0x2b1e4ab83308cb3 0x1e6a564c2ff0f19 0xc2c3004acb85fe) (w 0xe844e086a8959b 0xc8430049c18696 0x15c1414acf84a6 0xa0e2af858e80af)))) (q (q (q (w 0xe0a2c7c55f0b21 0xcf41c04383867a 0xd7e19d835e8703 0xd821b2c33b06c9) (w 0xcec1b143618676 0x85e0f0821686c7 0x164a10cc1e10431 0x15742b945918abe)) (q (w 0x15c62ae85708ae7 0x80a2bac55d0ae9 0x784482420383be 0x24162af8a188b27) (w 0x15b250cc60d126d 0x774108456d8ab2 0xd3619b834c8423 0xdaa1a5c3370695))) (q (q (w 0xce41b6436b8672 0x7c60ed81f086db 0xd222bec55b0af9 0x156c2bf4349866e) (w 0x15ee2ad857a8aff 0x7d20f9c1db03e5 0x4ac49641f583b6 0x257e042895e925b)) (q (w 0x224b1c33b12c5 0x186400446218c42 0x2630f80088c33 0x902025c6310095) (w 0x19d4120461f8ce6 0x90633c82408c63 0xe82172c69305c9 0x1af41d046738d76)))))) (q (q (q (q (q (w 0x19e636083a08ceb 0x118a1d0c6c30741 0x1cec02544638db6 0x118e39784628097) (w 0x195a326c6ef0c99 0x1a9417246578d4a 0x1a4e39486ac85cb 0x187a352c7290e09)) (q (w 0x1ca4339461f8e52 0x186639586188ce7 0x19d2318c72b0c61 0x1c6432e46758e56) (w 0x199638c86648cbb 0x22354c7190d51 0x1c2412040098e12 0x18de37086368483))) (q (q (w 0x194231dc6e10c75 0x1b8436546518dc2 0x1aee37086de8d5b 0x19e2310c6e10c41) (w 0x1a5c33046798dc2 0x18e634b86388cc3 0x721d4c3a90039 0xcd400e433b8676)) (q (w 0xcf619e801c866b 0x721d2c3a50039 0x1ffc00e43af875e 0x1af642f801c8d2f) (w 0x72360c84f0039 0x21c400e46c390a6 0x1b6e434801c8d97 0x7236fc8570039)))) (q (q (q (w 0x218c00e46e1906a 0x1c163b7801c8ddf 0x72384c85b0039 0x1d3400e47199036) (w 0x6e00d83b0803b 0xec2394c7cf0761 0x5c1d840118022 0xec63f58728802f)) (q (w 0x1a5a19ac7cd0669 0x1f8c35e46978f86 0x1b063e986c08d7b 0x1b2a361c7d70d85) (w 0x1fbc36d46cb8fee 0x1b7e3ed86de8db7 0x1bba370c7cb0dc1 0x1d9438246ef8fce))) (q (q (w 0x1c263ef87088e0b 0x7238cc7c70e31 0x7a4161401d8e86 0x1cae0f482be8e53) (w 0x1cbe298852710f1 0x21b239dc9450e55 0x233c00880170036 0x1d3637984f08e87)) (q (w 0x158c3b7c90b0bcd 0x12dc00b47cf83d2 0x98410147eb895a 0x8542a2895f046e) (w 0x206e4ab832c8fff 0x20d615185631585 0x213e21685510735 0x214e45f83411109))))) (q (q (q (q (w 0x215e18e83151095 0x216e41f851f108d 0x217e28f852b10f1 0x218e41f8525106d) (w 0x21a6288851f1185 0x21c617d82ff0f15 0x255e25b841b09b1 0x1c344afc8eb120d)) (q (w 0x24c649882be9587 0x2ea568c1bf13ed 0xcca13fc27f050e 0x1102569c29f1582) (w 0x111a56ac47901ba 0x29cc2234ad781ba 0xe4256dc14115b3 0x4345164a4b9496))) (q (q (w 0xffc20483a095bb 0x2b8624d84d095bf 0x2b8e09f82cd044d 0x166a572c29f0665) (w 0x88a2adc5590ab6 0x332573c1dd03b6 0x3c4574c15b0252 0x19c43278ae295d7)) (q (w 0x28457586bc95c7 0x474004864095db 0x35408b86248013 0x19060a0813f01c2) (w 0x2bbe08680d50275 0x190403680650c49 0x19b4391464195de 0x2bc63f88ae70bae)))) (q (q (q (w 0x22f238fc71f0bad 0x10fa579c52d0a46 0x11bc5704af588de 0x354085813a88df) (w 0x294652884d095ef 0x235a57cc11314fd 0xf3c0554afb8b9a 0x2b8c53786768157)) (q (w 0x17044534a6f8626 0x2bfe1b788e495fb 0x1d0a35ac6b50721 0xcca580c4c5097e) (w 0x2c0e2eb87270d46 0x2c1603b83410721 0x234400880170d95 0x28404580c4960f))) (q (q (w 0x2ade03f8ab69613 0x4fa585c40909ad 0x1f82586c0650222 0x1662587c1db09e2) (w 0x45c56e4b1187c2 0x2c4e03b813e95bb 0x2c563c883750f35 0x13ba495c12b1255)) (q (w 0xcdc42e8b178ac6 0x2c6e23b84d69633 0x9aa58ec5630e99 0x3fc0c0820107a2) (w 0x1af457682530022 0x2c4057815f02ba 0x1f8c0cf819b015a 0x1352100caeb1172))))))) (q (q (q (q (q (q (w 0x2b7c1d0859d07c2 0x23ac4f7426b8ab6 0x29ba58fc47715db 0xbcc17e883f15de) (w 0x6fc58f83330662 0x1bcc58c864f0d46 0x1c9c3388ae70e3a 0x175c39187110ab6)) (q (w 0x1794238826a94df 0xbf420482790cfa 0xcc42cf859b05e6 0x222c2b181bf0666) (w 0xa7c573855b14de 0x23ac39386710d46 0x1c8c38887251232 0x175c38e86f31632))) (q (q (w 0xdc1b1426b95e6 0x131422c4409879e 0x9ae2df826a94df 0x2ade5848ab710d9) (w 0xc2c2f9860311ad 0x15dc24a86130662 0x1c4448c859b09a2 0x1cdc39987350d46)) (q (w 0x165426681bf13de 0x4ac4364b218ac6 0x2bcc5904b238252 0x2c8614f826b117a) (w 0x2c9623b85bf1129 0x10fa135c26b1642 0x11c1124b21866e 0x19c43278065027e)))) (q (q (q (w 0x2ca601584f4964f 0x17f2595c37508a5 0xac0a04b2d8b02 0xce419b8a34965f) (w 0x9c413782ce9663 0x2cd60f582249667 0x89259bc5590bc9 0x17ba59cc1dd03b6)) (q (w 0x2cf62b58b3b84b2 0x104a59fc3450c4d 0x10fc33d83410d5a 0xf6459b85e905e6) (w 0x2d0e17985e89683 0x16b25a0cb4109ad 0x13f43f285810a7a 0x1a4c352836b0afa))) (q (q (w 0x1dc20987d10d8a 0x1fb45878b390ac2 0x2d040ee80070fea 0x1c9c338828f0522) (w 0x1c6c37e86f31226 0xf641fb88eb167a 0x2cfc392891909ae 0x1e14e85d70e3a)) (q (w 0x600085c70239 0x3a21b5c5690bc9 0x126c2f482ff0002 0x50409f8655018e) (w 0x1ab420980771662 0x193c33d863b0c46 0xf6459b86b90e4e 0x1c9448c84d706d6))))) (q (q (q (q (w 0x175c38e88eb1686 0xd2435384128003 0x76c59c84f300ee 0xae41488001000a) (w 0xf6459e87270ce2 0x24640df84d706d6 0x1c7437988eb0e4a 0x1704003829d0bae)) (q (w 0x24644f4826b037e 0x502000c5d70e4a 0xd26036800581c2 0x2cba025c04b0c89) (w 0x193c39344fd80da 0x16c62c085b08afb 0x175a349c1eb1651 0xdd428246a58afa))) (q (q (w 0x1b162c0853d0d4f 0xe3a37ec4c70f55 0x9642f3471b80ee 0x1bf442542598ad6) (w 0xf601e833a8dfb 0x20e23e8c5e309e9 0xc3c19649e98b7e 0x11dc4f44b0f85e6)) (q (w 0x600089e98b8e 0x11dc594c5bf1115 0x170445f4b2f8002 0x2a0e0328a829663) (w 0x2c9a59cc0d50881 0x19dc310865d03ea 0x2ce45a18b278cf6 0x21743f088b70572)))) (q (q (q (w 0xa440df864f0692 0x244c4758b29052e 0x2ca62eb87270e3a 0x4400d80170d79) (w 0x2cee12e8b3a967b 0x60008b2f1651 0x180430285810c25 0x7ac03682289653)) (q (w 0x2cbe53b822883d7 0x1ae43924b418282 0xf60ef803c968b 0x104c06a8a2d0d91) (w 0x2c8403280710882 0x2d1e1da86268d93 0x8a421f84ed0bc9 0x2d261ec83490d92))) (q (q (w 0x246426b84d1168e 0x193c338891311d6 0x2bc4393871d0e4a 0x189c38e4af18bae) (w 0xb2a5a3c3410bae 0x42409d80cf05be 0x9cc11181e308aa 0x2d0c17782fd0c62)) (q (w 0x86c09b8b030662 0x19c4573864f0d46 0x246426884950e4e 0x1c744758b370e4a) (w 0x104c36380010bae 0xf6438e88eb06d6 0x1c9448c84d709a2 0x2d2e13589e90bae)))))) (q (q (q (q (q (w 0x2d2a5a6c2ff1605 0xc641984b4b80e2 0x19dc31f811c969f 0xcc45a18ae304e6) (w 0x11c59b8ae70d46 0x5040638671044e 0x1c9c31fc64f027e 0x2b9e2eb871d11d6)) (q (w 0x79c57381890661 0x193c351813f0452 0x246426887270ce2 0x2d2a0c4c5d70e4a) (w 0x27a4000818900ee 0x104c31c86cc8313 0x17f204fc3bb013e 0x2d1c57846398b0e))) (q (q (w 0x107c06046cd84d6 0x6fc0c449e98162 0x2bdc18c8b268313 0x1af2573c64f0692) (w 0x2bac1008b090256 0x16943024201838a 0x1c43aa82010c02 0x125457387b90c7e)) (q (w 0x135c268879907ee 0xae423b8b4d05fa 0xbbc42e87e1116e 0x1c9448c871d11d6) (w 0x1a8c19882e10616 0x6fc58185d70e4e 0x20fa100c5bf1116 0x6c19e42e195c6)))) (q (q (q (w 0x1dc10088788b4b 0xcc413588bb05c2 0x6fc2eb87270d46 0x20fa100c1890002) (w 0xcc410088bf062e 0x6fc2eb87270d46 0x1792000c1890002 0x2bdc4d841898772)) (q (w 0x8061a4846f161a 0xd245868af71365 0xa44351864f161e 0xf6432a42e1852e) (w 0x13442378b430312 0xb84378873709ae 0xb8623b82970522 0x2cc41dcc5810a09))) (q (q (w 0x146c45a8375156a 0x4293850d0e5e 0x18fe46e813e8003 0x141a45bc5c31139) (w 0xa5c33d49b18b02 0x1c26849b38522 0x9ac2f884770d9a 0x149c2eb87251232)) (q (w 0x42df88871136 0x20ea000c00115fa 0x5c36f40078b8e 0x1b36450801b0022) (w 0x2ada000c1bf0001 0xb843df8aeb038a 0x1fc421885bf112a 0x1d6c147886b119a))))) (q (q (q (q (w 0x31c07442e1853a 0x292c09f814109fa 0xb844418077160a 0x1bc432782b902d6) (w 0x26cc31d86e91356 0x135c37388eb1686 0x1e7a074c7f1119a 0x1b9c47580e91502)) (q (w 0x265458740e989ae 0x5ae32a86dd1686 0xb8c25486bb1365 0x195c196816f030e) (w 0xeec2f787370d46 0xbfc1ec839f0ad2 0xbf418c816a82df 0x192434e83330662))) (q (q (w 0x18c20c3c6dd0402 0x249c36387311686 0x1b403886c90826 0xc7e34a831e8403) (w 0x118a1ddc37508b5 0x267c113415982b2 0x442444638662 0x18ee17f88ec89fb)) (q (w 0x18c439b830d05c9 0x104c23086c70bd2 0x135c1ec816f02d6 0xb843cf82ff0c76) (w 0x21ac46687f11106 0xa4414e88d3114a 0x2cd4516416b852e 0xc3408682cd0cee)))) (q (q (q (w 0x19c41968a83027e 0x17a439b86a30c9e 0x354323861a82df 0xd0456d862701c2) (w 0xb3633b85bf112a 0x5ac03b816f05e6 0x23343f88291052e 0x13f4592826b10d6)) (q (w 0x18820b5c001117a 0x16fc33d889515de 0x7ac5a1831305fa 0x23ac19883331506) (w 0x1b9c351864f0ce2 0x21ac46687f10de2 0xc5437184a882df 0x1a6c32383310c82))) (q (q (w 0x135c1ec8187167e 0x78c5978a82830f 0x35407082cb145a 0x19dc1008a75019e) (w 0x19243358b4883d7 0x1a6c34e891311d6 0xe7c0f583130662 0xbf42df8895030e)) (q (w 0xf6453e82ef05e6 0x23343f8816f09ae 0x118a0c3cb2510d6 0xbf416682070626) (w 0x61c03b8a7d05e6 0x23343f88b2502d6 0xb7c45e826b10d6 0x409b821b09fa))))))))) (q (q (q (q (q (q (q (q (w 0x44c086815882d7 0x1dc1fc813f0cf2 0x19443cf82e11106 0x3a44d9863b06d6) (w 0x193c43588cd0fe2 0x1b9c4758b430de2 0x13440b78b2509a2 0x229445e816b164a)) (q (w 0x13f4000826b11a6 0xee2074c4fd0b9a 0x220c4248afb06ea 0x143428a8529118a) (w 0x9ac46988a501d2 0xe5a000c001117a 0x13c3a18423069e 0x2bfc2298457097a))) (q (q (w 0x1a7419640e986ee 0x23c40a041598c92 0xcc439c85f482d7 0x61e327834882df) (w 0x7ae32586b70721 0xe6a100caf90f7d 0x2135c53d06ea 0x244c56a4001837e)) (q (w 0xb863038b2c859b 0x1a6a000c5b90001 0x5ac19842e58c4e 0x114c02d812c873f) (w 0xd24516446188aa 0x10fa231cb0d15ee 0x174444644a994e6 0x186e191860089fb)))) (q (q (q (w 0x11f431dc2ff132d 0x192e499832c8c83 0x126625184990cf1 0x128e468801b160d) (w 0x194644284c70f61 0x1a5643784c70f59 0x4fa35dc52f14a9 0x1b2611386c794ee)) (q (w 0xcc236fc5630b3d 0x11dc26846e395c6 0x4241b3845a8dd3 0x24ce1bf84568e73) (w 0x169252ac4770c4d 0x1b6a2d2c36f06ee 0x29ce465801b002e 0x109453ac3510739))) (q (q (w 0x2a062e888c294ef 0x296a541c5d110c1 0x295c1994ab788ee 0x2b8e17e856715ab) (w 0x13161b784c508a5 0x2b9e4a183650731 0x14242828285042d 0x2bc62e888c095df)) (q (w 0x29da535c64914d5 0x17444634a778116 0xb36166869a95f3 0x2bee1cd80330729) (w 0x225a57ec3650729 0x17243cd4b078b92 0x2a044234b098f42 0x20fc2e888b4961b))))) (q (q (q (q (w 0x21042e4884a964b 0x17f4144858e964f 0x24642684b2f8c02 0xd4421283969663) (w 0x172445a4b358116 0x16a25a3c8bf167f 0x2bc0604b498b0e 0x162419185fe9697)) (q (w 0x2d462e8889c969b 0x2d4e253831d02dd 0x1352358c6b106d9 0xf761fc838907ba) (w 0x21425a7c293169d 0xd9c2294b559642 0x2d66475836a96af 0xcca002c06b0009))) (q (q (w 0x129426a406b8532 0x2d6e25e84528533 0xb3a5aec25f03e1 0x111a5afc113062a) (w 0x141a5b0c34701c2 0x2d8e2f885050332 0x13fe27f83ed0705 0x16c1f584510701)) (q (w 0x2d9e065816896cb 0x13525b4c9190e49 0x13825b5c1bd081a 0xd044ed4b6d882a) (w 0x288e51185ee96df 0x1ad620786b51069 0x11125b8c46d09b9 0x13fc2fe444592a6)))) (q (q (q (w 0x15a62b485ec96e7 0xe0a5bac3410719 0x4944944b7780a6 0x1460288a3c96f3) (w 0x241a51ec0e50f11 0x259c2f74b7b85f6 0x27ea5bec2fb0ac6 0x13525bfc47d0606)) (q (w 0x147c4084b8196d2 0x21c0aa4b839012 0x17825c3c0f5170b 0x10442cf4b898c0e) (w 0xa8c2088a589717 0x11541f5838294b3 0x198456f4b8d88ae 0xd1c0f884d708de))) (q (q (w 0x53c0278154971f 0x2e4e05180c49723 0x141a5cac5631561 0x52a5cbc5050172) (w 0x2b5a5ccc0f5010e 0x14d45cb4ad78682 0x2e6e32e86be8a6b 0x1d325cec3750729)) (q (w 0x10b42d94b9f83c6 0x2e8e1a084469743 0xcca278c50f09e1 0x2e9617e8b3b9676) (w 0x11025d3c42d09c1 0x8741984ba988be 0x1a4435c82cf071a 0x14a437d86f90d46)))))) (q (q (q (q (q (w 0x1ff42da885d13ba 0xce42e3886b05ae 0x213418a81b1066e 0x2eae1ba8a82843b) (w 0xbe406d81b3128d 0x1db4096815f0f1e 0x2eb623484550212 0x219c5d7c2fb0f9d)) (q (w 0x16d426e885d0c1a 0x514084821d10b2 0x1ff422a81250f5a 0x114c5d68bab05ae) (w 0x32c419846708d2 0x206210ec46908aa 0x87610e8bab8b72 0x6d423c8ad90275))) (q (q (w 0x6cc5474ad981ba 0x182443782ff0902 0x1e3c56c885909ba 0x4dc096818d02be) (w 0x21440848833066e 0x11a422a80cb0b6e 0xc5431d4ad988ce 0x18ee3d68481034a)) (q (w 0x136c043860d086d 0x7440aa8aa709ba 0xeac31d878f01ea 0x16dc4288469074e) (w 0x10344e6463b88ce 0x2a9c043884d0e96 0x11dc07a833702aa 0x21841ba884c939b)))) (q (q (q (w 0xa741728330975b 0x11dc4e681cf0e96 0x173443742e5866e 0xb94320878e939b) (w 0x18ec42c83150362 0x2b643b681250f5a 0x32c19a85b710a2 0x874234883308aa)) (q (w 0x18ee046899c85cb 0x60c0d3812d0f1e 0x1db20d3c1a3066a 0x57c092878f036a) (w 0x69e06581a70f5a 0x20ca4cec1b509ad 0x150c1c14ad98b9a 0x143c5d64bb18aa6))) (q (q (w 0x69c23b8b7d14ba 0x206442c886710ba 0x16e430486070b6a 0x16dc4288bb10bc2) (w 0xcdc19c845508a6 0x1ff410e84690756 0x69e56c886f05ca 0x4ea10ec4771641)) (q (w 0xc5419842e5837e 0x2c862e9885494bb 0x2a720d3c833034e 0x72c26e4445888a) (w 0x2ec621684d8975b 0x2ece08083530891 0x21aa5dac43309bd 0x20cc0d38bb78b8e))))) (q (q (q (q (w 0x2ee62e38832834f 0xe325ddc0a911e5 0x12dc3014b45968a 0x6c0088334977b) (w 0xb025e0c41b177f 0x10345254bc381ca 0x2f062138bc09497 0xe625e2c5c310c1)) (q (w 0x2bec57e4bc786ea 0x273e19b89ce95fb 0x1bea5e4c41d09c1 0x2f2e16186fb9492) (w 0xfae22a83eb08ad 0x11124c0c1c91301 0x2f3619b844581ca 0x23925e7c7370bd1))) (q (q (w 0x16dc4354bd186f6 0x27dc4334bd39772 0x2a0a5eac1bf0c0e 0x2734261845b06f6) (w 0x20cc57f89cc97af 0x2f6e47289cc97b3 0x11845ea81930c05 0x1812230c0cb0eda)) (q (w 0x23ec0b48bd585d6 0x21ac23b81a708c2 0x244c37380cb1772 0x2f4c4288859043a) (w 0x2f6c5b283ed139a 0x20cc5eb8bd9109a 0x152458c446190aa 0x21343a58a770a1a)))) (q (q (q (w 0x2a0a2a4c40b0822 0x6fc26b474b85c2 0x443a588670a92 0x32c09283350eda) (w 0x21942e6886f08aa 0x1b4c555885508ee 0x216410e89130dce 0x2cac426433590a2)) (q (w 0x163c0d884d70816 0x1804302860710ce 0x11522a4c24d05d6 0x1734437854916ce) (w 0x215423b83350f5a 0x216410e89130dce 0x6c4268433590a2 0x1b9c23b87ad0a93))) (q (q (w 0x125442c821d1226 0x60c2e686948da7 0x215442883350da6 0x1a5614e8330866b) (w 0x1b4e1ba85411285 0x69c41984610669 0x174c5e98bb910d6 0x21945e043359066)) (q (w 0x1d2e175860088c3 0x13844ac81d102ce 0x1f3c3fe416788c2 0x219c16b82fb10ba) (w 0x59c2f088190b6a 0x173443786090b72 0x12cc59047ad8a1a 0x11b45d64a77939a))))))) (q (q (q (q (q (q (w 0x20641448b7d064a 0x217443385fd0c02 0x16d40b3874b0b72 0xcd43d683370c12) (w 0x20cc0d38bb910d6 0x20cc53b8833139a 0x64c0964167866a 0x28ec25980cb0c02)) (q (w 0x18240b388331642 0x21ac19a8ad910de 0x7a45e541679772 0x1dc51241a7939e) (w 0x1504433884d1632 0x139419b83390a76 0x73427042898a1a 0x114c02d8454866b))) (q (q (w 0xcdc19c8a528f5b 0xdf61be8458939f 0x289618a81b10661 0x1422529ca4913c1) (w 0x16422b4ad986fe 0x2eb630489cc96cf 0xdfc5e0cb670a11 0x273c52a86b29797)) (q (w 0x219c42685b710a2 0x2f2c286853b0a82 0x12cc3d649cf866e 0x21bc4e7885917a7) (w 0x20cc2e885cd10c2 0x74426e416782ce 0x11dc2b18a86939f 0x214442e82fb043a)))) (q (q (q (w 0x16e42db85b51032 0x2f660e384dc97af 0x2f6e19b80e30885 0x14841c48a631631) (w 0x298e19b833910ba 0x2c825eec073027d 0x20cc5db883302ce 0x11a6234895a82cf)) (q (w 0x2d524adc42109b5 0xcb25aac46d0916 0x11825efc3150352 0x3b40664461802e) (w 0x12cc26c4be18242 0x2efe00b8bbe97c7 0x118620d886508c1 0xdf25dfc865177d))) (q (q (w 0x9a42b9437d824e 0x2f960d9813a8ae7 0x2efa319c6330885 0x11aa5f3c4ab0962) (w 0xc0c5e64be9895a 0x11b42468bcd8f1e 0x2fb604c839a97d7 0x21425f7c08f072d)) (q (w 0x13625f5c48917d6 0x21ac5d68beb14ee 0x2a0a53bc8331772 0x29dc5d54beb8a76) (w 0x138a53bcbb910d6 0x1db43c781d116aa 0x1ff40d3828901ca 0x254c2e888610a86))))) (q (q (q (q (w 0x214458c885d0df2 0x16e42db85b51032 0x14345dc886b1066 0x11b42428bcc834f) (w 0x162c5df8be90513 0x174443089cd16c6 0x16e42db881910a2 0x21ac0b38833034e)) (q (w 0xcd20d3ca771772 0x103c2ce43358976 0x16044e6478f8546 0x219429d85b50b52) (w 0x20cc0d388671506 0x2eb453b8bb910d6 0x69e5dc886b1066 0x2142430cbe71641))) (q (q (w 0x16dc40c846b0512 0x2ee443581670b72 0x298a0b3c83310c2 0x219c42682898b6a) (w 0x59c5df8461082a 0x69c1fb8bb910d6 0xe2c4d5869c82cf 0x21ac144886688c3)) (q (w 0x108442683f71772 0x59e0d38167084e 0x17ba0d3c29f0b39 0x2f5c42c428985f6) (w 0x2f04577486182ce 0x2732432c54106ea 0x1b1454149cd8c0e 0x219c41985cd10de)))) (q (q (q (w 0x298e4198b2110c2 0x21844338beb1065 0x219c4e6883294ef 0x25344ee486190c2) (w 0x21442da885d043a 0xb5c40c87fd0b6e 0x29dc43085e105aa 0x21340b38859066e)) (q (w 0x294062416794c6 0x2f6c5d5442b8856 0x16e44f0881890b3 0x214442c86d71492) (w 0x59e0b3876d0b6e 0xe6a2abc21b0aad 0x6e4196476d86e2 0x21661c1845290a3))) (q (q (w 0x2eda42ec1b10659 0xe720b3c83302ce 0x20c0a94833885a 0x219e38e85d690c3) (w 0x14224a6c6650421 0xcb24e6c3750a8a 0xf341b24a6385f6 0x2d2253bc39515f6)) (q (w 0x2a0e30583a30836 0xc14176c32105d9 0x2c6615882ab04a6 0xfd2477c47711dd) (w 0x6c43a043f58832 0x6fc4d24b218382 0x35c0738624934b 0x2d5629585d69693)))))) (q (q (q (q (q (w 0x4400b801b0e09 0x108400b47058efe 0x445394bab882a 0xbc1184a739196) (w 0x97c2f74bad8072 0xa2c1f9858e84bf 0xc0412f82be8b1f 0xc2212fc8eb128a)) (q (w 0x26f2126c243049a 0xbec48e81db83b6 0x2cc4345491d8f8a 0x15ea4dec1db08ee) (w 0x56409d457b8e0e 0x1c414e839e82b3 0x1c1e1a084f2873f 0xe72598c6a50275))) (q (q (w 0x171c3e44bb7885e 0x2efe10d82de9773 0x1fc22ffc5810bfd 0x11dc2204bb99772) (w 0x2f362dc8bb89783 0xe025ebc40d09ad 0x1f125edc50707da 0x2d8a5f3cbcd03b6)) (q (w 0x29245f34beb8b02 0x2c2e23a8b0a97e3 0x2faa5f9c3e709c5 0x2fc439b4beb8a76) (w 0x16d43f082fb120e 0x2fac3f68bcd0f8a 0x172c3fa85c50fe2 0x24723f2c5cf0fca)))) (q (q (q (w 0x26f43ee47f1979a 0xc2c30084950966 0x1f543f287d90fe2 0x1f565e687c50b6e) (w 0x42418582cf0f91 0x7742598a3b0c02 0x1e8a0eec7e50fb2 0x6fc0d8876311f6)) (q (w 0x239c0ee87dd0faa 0x2f343e281db0d06 0x76e30387e50fb2 0x7765d0898b09c5) (w 0x76c3fa85cd0f91 0x16d45bd87e083b7 0x2f343e281db0fda 0x76e5f38a490e6e))) (q (q (w 0x2492341c4b309b9 0x10cc27047638242 0x76c5dc47a383aa 0x11242dd840883b7) (w 0xf4c2b944098302 0x1f1630589568ae7 0x2d623e4c5211069 0x4c5c647d588fe)) (q (w 0x1f660d68b4e8027 0x1ffa3eec3ad1505 0x14a458247e18016 0x19060dc86408fcb) (w 0xe7a3f6c1b116a5 0xa6c571439f8376 0x1ad629086b48fe3 0x416082800d020d))))) (q (q (q (q (w 0xdaa083c0850fc1 0x11fc0c4436b876e 0xe6401d8ae68fc3 0x146c29388b48077) (w 0x204c04b875a8feb 0x20d606484568fff 0x1d3e3a789af0ee1 0x24762c584b70bf9)) (q (w 0x10fa161c1ef0585 0x2ed24abc3411392 0x1bec279498b8c16 0x26f645c8b3c935f) (w 0x10fa4e4c4b30f45 0x291421f4a8388e6 0x2b8e475891308fe 0x53a582c0fb1709))) (q (q (w 0x212a59ec12101da 0x22025a7c5c10b8e 0x217e42f88bb0a4a 0x22925a9c5c5000d) (w 0x2d665a988490ba6 0x137a5bdcbf309b9 0x17a25c6c427091a 0x6ec0354bb585fa)) (q (w 0x13c029845880d7 0x2f3609484549773 0xdd44fe4be7896a 0x1cdc351832a97e3) (w 0x10a420e801097e7 0x2fde0d4813e97eb 0x2fe626a83b709a1 0x186230ac1db0c29)))) (q (q (q (w 0x76c312461983b6 0x28b60ed8a2c8c4b 0x19ea310c1db0c41 0x76c33e467b83b6) (w 0x19de0ed86768cfb 0x18c230fc1db0c3d 0x76c120463183b6 0x260ed80088483)) (q (w 0x26ca32ac1db0ca9 0x76c23149b383b6 0x2b760ed8adc88c7 0x19520edc1db1691) (w 0x3d44364b4987f2 0x14dc35340eb81d6 0x2ff6310867a97f7 0x21225ffc5bb1179))) (q (q (w 0x1bb62e685c10dda 0x1ba2600c0e313e9 0x1bb419686a11232 0x1bb618e81b1094e) (w 0x18d2118c0930461 0x197a30ac0790c2a 0x300e0f986358c42 0x1c22602c40b0b39)) (q (w 0x22b400d8011002e 0x8e401882328e13 0x38c06d87928063 0x49c5dc814c980f) (w 0xb040148c029813 0x160421b4c03857e 0x2b62605c3e50706 0x125c35f4ad9842a)))))))) (q (q (q (q (q (q (q (w 0xbe45e14c0d893a 0x303e23b85489787 0x30461a980fd0891 0xd4c224802f072d) (w 0x305629985069827 0x141260bc1e90451 0x30662af850700ba 0x306e0a980c902a9)) (q (w 0x89a2b3c5670ca9 0x1f3c4154c1d80e2 0x30862e688d0983f 0x157c2838c19042d) (w 0x2b1c2eb4c19849e 0x29061a08a40958f 0x2112611c34114a9 0x14ec612c8cf0b8e))) (q (q (w 0x93c12482b51832 0x150c5b18c208493 0x9242af85c7119e 0xa40f84249908a) (w 0xad62af86d4849f 0x20aa36ac5d11089 0x172446848cf8b72 0xbc417b867c9833)) (q (w 0x22862e788a09843 0x24c2613c0950735 0x1eb442c4c2983d2 0x1b5636a88c09857) (w 0x6fc19842498492 0x30be23985e4985b 0x116215ac2b51141 0x2ddc0a64459824a)))) (q (q (q (w 0x1745b348a188ae 0x1c2e33e870a96cf 0x203c16b872d0efd 0x224417d85630f9e) (w 0x16d42db882b1172 0x9242d588cb0b72 0x9262f0855d0abe 0x27422aec2730ca9)) (q (w 0x2e5c57845ab8682 0x23422afc8450abe 0x157c456860914ce 0xad445642498492) (w 0x102c23b84ce856b 0x24641d68b2f092a 0x22441a084ef0df2 0x158c2a9887f0b6e))) (q (q (w 0x150c286854f1196 0xad4124854b1172 0xad612485431182 0x30621d6c0e30d09) (w 0x9242a188c1056a 0xad6124880f0bb2 0x924465853b0da9 0x157e17d88ce8493)) (q (w 0x25820b5c16b0665 0x307a2ecc7310682 0x16d445c85b90abe 0x8a2124c2b50492) (w 0x241a15ac333133e 0x2d74277455f97e6 0xbec39546d589e6 0x96612c8bfc8e5b))))) (q (q (q (q (w 0x2a0a3bfc48b0a01 0x26cc199480f8682 0x79c14b82289057 0x19c30c868083cf) (w 0x22340c2a500de 0x9cc60e48459672 0x224603b839090ff 0x28b2456c42f09b5)) (q (w 0x167a45cc6770416 0x117c2f248c1853e 0x43c08c86249197 0x233e17a85e6821f) (w 0x234617e829b0655 0x135a4cfc1bf14c5 0xc4433d447588ea 0x206c2eb49d18636))) (q (q (w 0x27761a089dc9037 0x1a52533c3410c4d 0x29245e14af18382 0x2dde101823496bb) (w 0x2a4a124c2491849 0x182c26e4bf38ab2 0x14f421683949833 0x307e29e8394983b)) (q (w 0x179a612c1f50445 0xf7c2cc4c3185e6 0x9741144c3387ae 0x17e056805e986b) (w 0x1afa1dcc5330771 0xafa61bc47f08e6 0xc6433b42f585ea 0x160460a4c39861e)))) (q (q (q (w 0x94e1248252982b 0xc124b1c24912c5 0x9242d443058492 0x2b3e1248ace8b53) (w 0x5a008c2490021 0x92400d40178492 0x1fae12487ea8037 0x2c622d2c2490b49)) (q (w 0x9245d54b198492 0x9261248bf49757 0x19ea5fac0110e31 0x6c3704c3b8626) (w 0x10542514c3d8022 0x5c3774c3f8842 0x2fd2620c0110036 0x311600d8c43802e))) (q (q (w 0x311e008801b0d2d 0x1daa624c32304a5 0xfa625c81701c6 0xbdc33d4c4d8142) (w 0xbfc3c44c4f85e2 0x1ddc071882298a3 0x213e04c884e98a7 0x31563c080e31059)) (q (w 0x286c3af80e50ed1 0x3166071877898af 0x1cfe0e181c90e7d 0x1cfc3c381cf0e81) (w 0x316e04981548e7f 0x206a62ec5511741 0x158c27a4c5f85e6 0x318e05780ba98c3)))))) (q (q (q (q (q (w 0x94a031c063027d 0x154411a82a9055e 0x319e1f685fc98cb 0x2cb24c9c9930ed5) (w 0x5c6234c698c16 0x30f600b8c3c988f 0x31ae06a80e10c49 0x12e625784b91889)) (q (w 0x2a1a636c41b09bd 0x2a1e09984810606 0x209a637ca171039 0x2f6c2844c718b9e) (w 0x3743c14bdb8a86 0x17244134c738f3e 0xfa63bc54318eb 0x20b201fc4f70ae6))) (q (q (w 0x28844f7457397d6 0xd0403986b498f3 0x31ee30489108d6b 0x141a053c0a702f1) (w 0x12143a145858b0a 0x1074214874298fb 0xbb6176825298ff 0x2f5a640c16104a5)) (q (w 0x10cc2714bd78382 0x285c205894e9907 0x32162258b58929f 0x17824cdc2a31335) (w 0x2d8a643c54f0c1a 0x253a644c5430b1a 0x28b46064c8b8372 0x322e23c8c8a991b)))) (q (q (q (w 0x285a647c6a30e2d 0x16e46424915922a 0x2eb610c8bac9923 0x324e2e785d31081) (w 0x159a64ac47714fd 0x123400d45658aca 0x1c8421f4567890a 0x323c19847218ac6)) (q (w 0x27e664889f8992f 0x7445538c1b0e31 0x167c1ed859a9923 0x326e01284429933) (w 0x4fa535ca6b027d 0x186c56741eb83d6 0x2b3e2468c7c8c37 0x31f625684b70e85))) (q (q (w 0x310e24285671885 0x18245054c9d891a 0x10843a14c9f990a 0x150c2a9887a9943) (w 0x128625085489947 0x2962518c6b31461 0x73c4714a598382 0x20dc3c680cf0e92)) (q (w 0x2dbc5438a2914b2 0x174c41f884713e6 0x282c30383c708ee 0x27e417d8c85193e) (w 0x1cdc48388ae9453 0xb044598a490c0e 0xae462988a90b96 0x27e417d8c85193e))))) (q (q (q (q (w 0x279c4d14c9f9452 0x16d44fc8a29193e 0x9f410c4a29990a 0x327e11d823704fb) (w 0x19524c4c6a31311 0x1c82652c47f08e6 0x104426b47218682 0x28e2654c1bd194f)) (q (w 0xa8c0b54a398642 0x138a0b5c1bb00e6 0xb5c6434cab884e 0x173c5f58840995b) (w 0x282e5058c850ba6 0x251a319c3410c65 0x259c4834caf822a 0x17842a18c929963))) (q (q (w 0x268c6428a2905ae 0x28a625d8bd89347 0x1cdc48385b5107d 0x174c16088471492) (w 0x27e40718c8505f6 0x18ca4d1c9a31416 0xb5c488463381c6 0x282e5f5884a9223)) (q (w 0x32160ef81e10465 0x32ce0e082a30661 0xcca317c62f0655 0xc4c5fe4cb58382) (w 0xa8c5c54bfd861a 0x30ee1868c3a9717 0x252e0f483411295 0x25260f489490881)))) (q (q (q (w 0x2aca65bc915099d 0x2cc1294ab3881a 0x22f429088d28167 0x32ee02c85089973) (w 0x25525c1cab51705 0x251439449558132 0x22ec28b88b48e53 0x32f627582c68a2f)) (q (w 0x26b253bca770b65 0x59423542ab8556 0x32fe2e88836935b 0x3122660c5cf1015) (w 0x2be44254c498642 0x33160e384e29987 0x2d0603881bb1681 0x1cec663c69b0655))) (q (q (w 0xc544ff87a89993 0x19409f49ff8616 0x33362e888269997 0x313a667c1d109c5) (w 0x253461c4cd1852a 0x29a24a6c3150632 0x25fc1954a6981ea 0x3356034822699a7)) (q (w 0x2aa66bc07b10d9 0x182c4e440ab806e 0x1dfe0e3877e9393 0xbb266cc60d174d) (w 0xcdc4e042ed860a 0x15662ac8564866f 0x1daa2b2c1cf02a9 0x1cc0a049c185ae))))))) (q (q (q (q (q (q (w 0x10540084cdb8376 0x1c2c2bf4cdd8842 0x337e0af819a8e17 0x2db2670c0eb029d) (w 0x6ec5354ce3896e 0x17443bd4a6b80e2 0x104454f8cb299cb 0x21c0a64cb38382)) (q (w 0x33a6533869a99cf 0x1e6a675c0e50f19 0x6c5fa4ced81ca 0x1e6a3f5c4ad0fd6) (w 0x231206ec77b01ba 0xa5433e4bf58ba2 0x1cbc4004cef8536 0x33c4292880899e3))) (q (q (w 0x32f42214cf18e5e 0x14462888798997b 0x26c60f089b10fed 0x300a28bc8690a2d) (w 0x185a11fc23f05e2 0x14a4412461780ee 0x11410848698ff2 0x300e4e98229008b)) (q (w 0x9cc31886630089 0x4ea022c2f105ee 0x1a940a0466391ba 0x33ce03b85310d4b) (w 0xcc267ac2f11365 0x2744668c32d19a2 0x64412480bc99ef 0x2c40cf419182be)))) (q (q (q (w 0x906120831e99f3 0x274218fc31d13e9 0x71c0c849d18536 0x274419941918142) (w 0xf0c1b149d1865a 0x274411e8c4e99f7 0xa4c61649d199ee 0x33de079886c989f)) (q (w 0xbdc16382570665 0x33f60df881a84af 0x2e065aa840b1701 0x21e208cc1191995) (w 0x1aee35d88810a46 0x6a67fc1bb17b9 0x46c5424d0192ca 0x2d545b48ad08237))) (q (q (w 0xdc01980bc950b 0xa7c15187448067 0x341605680bc9a07 0x5a683c43709b5) (w 0xb1a684c3c307d2 0x7ca4ccc2291332 0x36c4a34027804e 0x174c3704d0b836a)) (q (w 0x90c12383249a1b 0x342e17c8d0a848f 0xb1a687cbeb0fcd 0x12b459642c78df6) (w 0x2ae05580be9a23 0x2fb205fc5c70ed5 0x3240814bed8a8a 0x344e14883308207))))) (q (q (q (q (w 0xc6c6894d158626 0xcb414d8c3a8637 0x1ec0a54d138666 0x345e0368a948297) (w 0x77c0f082310039 0x8c600c800f002a 0x175a2d9c28f0b65 0x10643b64b6996d2)) (q (w 0x8c01284f48edb 0x211c295883689eb 0x346e2e487849a33 0x347620b84230021) (w 0x2052456c1d31159 0x19fa68fc80b0b92 0x235a690c2a50c3e 0xbe46144d238b92))) (q (q (w 0x17344244d258372 0x34a625984529a4f 0x192a26fc1d309bd 0x12cc5954d2b85f6) (w 0x34be1b784529a5b 0x34aa2c1c5830a09 0x4ea695c1a9063a 0x15042824d3181c6)) (q (w 0x190618a86409a67 0x1cda103c2071171 0x14bc60248b996ba 0x349614f8d2496bb) (w 0x15b269ac8eb0bdd 0x172444643bf877e 0x34e60e084d49a6f 0x166a5c4c54f1711)))) (q (q (q (w 0x242a69dc5630a46 0xc061808a0903da 0xe0a343c6870581 0x349c46b490b8f5a) (w 0x4fc39c838e9413 0x1c9c392864f0d72 0x2a5c13782288e73 0x13ba137c1e900ee)) (q (w 0x12c46974d3d8682 0x2db62588b6c9a5f 0x310419d85a51839 0x5c00d801114e6) (w 0x1bbe2e886ee9883 0x12c45e44d3f8dc2 0x18fe03b863e9793 0x3840a08025088d))) (q (q (w 0x1b9c48986f10c9e 0x35062438a46804b 0x350e2c5837b0a09 0x6fc14b82fd0569) (w 0x2e945a18676856b 0x156e2ad88c89a8b 0x23263a380951039 0xee61dc805d1829)) (q (w 0x157a6a3c33d08a5 0x11b4144455f862e 0x1a6c1fb88eb09b2 0x1824566832b0c5e) (w 0x158c2af86cb0966 0x352e2e386e09a93 0x222a6a6c2f90dd9 0xbec1954d4f975e)))))) (q (q (q (q (q (w 0x354e0dd82649aa3 0x1f6c1ba81e10a11 0x130c25e8c449aab 0x35662e686e09aaf) (w 0x356e00c800f002a 0x6416b88651a7d 0x327a6aec015001e 0x1f0c2a98099139a)) (q (w 0x356c3fb4d5f975e 0x24de30389369ab7 0x1c6449b8d5f0fdd 0x35742da85b90d7a) (w 0x640f081df1ab6 0xada6aec015001e 0x9141198c9f0126 0x92c0f081df002a))) (q (q (w 0x1f7c3518cb49abf 0xa8c3c78d490e2e 0xbec00a800f0032 0x25a40a94cb58a42) (w 0xcac19983150346 0xa3c2cd87170d46 0x32d400e82310126 0x1b8422585210ac6)) (q (w 0xbec00c8015001e 0x32d62da87e2803b 0x2ebc65a401d803a 0x3c00e8697196b) (w 0x343a00ec019002a 0x1b8400e86db0ba2 0x7600c8015001e 0x1cac3eb86fb0e0d)))) (q (q (q (w 0x1af42db851503d2 0x2e242da8d0f0d2e 0x1bee00a800f0032 0x18bc18a88fb0f49) (w 0x646a487df0816 0x146417d8015001e 0xa8c118462f8ac6 0x152c3f14231851e)) (q (w 0x8c427c862f1abe 0x1bec3f78cb50f86 0x16e438c86e105f6 0x3c00c8d5d0d82) (w 0x150c2834231802a 0x32d43e182310fce 0x742bb86fb0fde 0x7842dc871905f6))) (q (q (w 0x540078d5d0d82 0x32d43f7401d8032 0xb5c34b8d0f0463 0x5400e82d50e32) (w 0x1b842e88019001e 0x356c00a800f0032 0x742e787da803b 0x343c2e587f68a97)) (q (w 0x1fcc00e87db0a96 0x1d942a587f28c5f 0xb5c2a189548a97 0x1b060f0801517b6) (w 0x1f9c36082310d2d 0x16e438c862f0a96 0x643b287f3003a 0x352a00ec015001e))))) (q (q (q (q (w 0x8c600c8015001e 0x1f1a2a5c1b11035 0xda41c4462f8b7a 0x1b06246895a86d3) (w 0x7237dc31513e9 0x12545ab401d8462 0x1d961f283828463 0x1fda3d2cc971809)) (q (w 0x12542bb85f30c0a 0x16ec3f145f38616 0x166423b85630d86 0x6fc5c0840b0be6) (w 0x175c3918711150a 0x3c436852b003a 0x19522f9c0150032 0x317c23d85e31622))) (q (q (w 0x6fc40d87e90f9a 0xa6c391871108be 0x1c9c3518c2d052a 0x2e04542801d0bae) (w 0x740df840b0a56 0x1f9e2dc87c68537 0x7437886a3133e 0x1b0a3fbc29b0fe6)) (q (w 0x27dc4aac4770b6e 0x6414d87f30fee 0x740df8015001e 0x1f5c4f387e68537) (w 0xa6c2f9801d0b6e 0x102c23b8cb68537 0x1fce071894a8be7 0x175c3eb8ab70e39)))) (q (q (q (w 0x21b428f87c70b7e 0x158c00a8019001e 0x1d3415d89068fef 0x1fdc2eb871d11d6) (w 0x3c436851f0ac6 0x179215dc0150032 0x16ec361474d88e2 0x54007801901c6)) (q (w 0x7415d87e30c5e 0x16ec4f387d68577 0x6400785bd0e32 0x18be00e87e3002a) (w 0x23f1c72910cd 0x1a5c3f187c70b8a 0x18bc28f801d09ca 0x64007886d0576))) (q (q (w 0x43437047e3802a 0x10c27a8b8b0c2a 0x1bcc388813b0282 0x1c9c38e87230c9e) (w 0x743e681bf0bae 0xaec317851f0ac6 0x5400c800f10da 0xaee3f1821b0536)) (q (w 0x25c15b44f58b72 0x179a15bc237190a 0x37c17d81ef04a2 0x16d435e84f50e32) (w 0xaec00a800f0032 0x16d42b186bc83df 0xaec00a800f0032 0x77c12282b684a3)))))))))) (q (q (q (q (q (w 0x7ba122c24b03c2 0xbec3f341ef84a2 0x2b745458234856f 0x1cdc33b828f0c9e) (w 0xc045028313061a 0x7840ef864b0bce 0xb4c38c87e90f9a 0x2b4c3e18553048a)) (q (w 0x16d435e825103de 0x165414d87d30576 0x5400781bf0dc2 0x7415d82b70032) (w 0x7be245844883bf 0x4b44f8818f16e1 0x1f5c30084550e32 0x182425985b70b72))) (q (q (w 0x16542838509120a 0x3c00c824b03c2 0x1f7c00e8137002a 0x2ebc38c41df83be) (w 0x5400780190b72 0x1af40ef85430d2e 0x5400780190b6a 0x241c4808d3a83bf)) (q (w 0x34343ed4245853e 0x54007801903be 0x3c00c86ee83bf 0x640ef86e1002a) (w 0x13720efc015001e 0x2162125c4ab0906 0x6ec19942518956 0x352c436429b8546)))) (q (q (q (w 0x54007801903be 0x1c9c52489ea83bf 0x140215bc0e30bae 0x170443642bb885e) (w 0x13d60ef8d468603 0x12cc28fcd590d95 0xcf422b44f589ea 0x6c4382896903be)) (q (w 0xebc27a8709037e 0x112c0ef83a50752 0x77c2598d4689eb 0x352c2dc87428c2b) (w 0x77c1d283af0752 0x12544aa84d08c5f 0xcb4350891908a6 0xcf4317871905f6))) (q (q (w 0x1d0c30a870909ea 0xe941d783a91a96 0x131c6a344f583be 0x77c37083150f5e) (w 0x188227ac51f09ea 0x164228fc0d501c2 0x18562848505050a 0x1b32317c0a302f1)) (q (w 0xea41d784f51a1a 0x28c21d4c1df074a 0x1eb21d7c40b1846 0x12ac3d646bd8962) (w 0x1bbe07189468d9b 0xea2382c6091451 0x6c384ca730022 0x12b43d7c4211756))))) (q (q (q (q (w 0x182426e8b7b09c6 0x1fe03f8d048f9b 0x2b923e9c0e3195d 0x6cc3ebc5ef132a) (w 0xdc457e47db85fe 0x70413243718a82 0xa740d6833284cb 0x1f8e03e895c8fbf)) (q (w 0x1f9e202847b09ad 0x11522c1c37b0b05 0xbec4c247e9897e 0x103454f82648fef) (w 0x219e14f8d5090b3 0xfc628283f108a5 0x4fa480ca5b0e39 0x1ce2482c067008e))) (q (q (w 0x32ec577494780ee 0x1dc3638a9692ab 0x123c24380108d8f 0x25761bd89d892b7) (w 0x32aa4b4c4ab08a9 0x36c16249d98912 0x5a62338168858b 0x135c26883d90825)) (q (w 0x5ec17481808827 0xbfc0db833285d3 0x18342a385e088cf 0x106c30684d88a8f) (w 0x28161ba8c1c93ef 0x1a520f7c0f903dd 0x182c2d84695835a 0x28c643887d68b63)))) (q (q (q (w 0x272a52dcc390661 0x11dc3f084d7148a 0x29162da88249397 0x42542c5c91061) (w 0xdc22d2c5a506de 0x34cc30a83a307d2 0xf9c1e28c449517 0x17dc30843e788ca)) (q (w 0x106c2418c4488cb 0x276425c84e109ba 0x23da25cc60d0396 0x23de26e84e3084e) (w 0x151c412886912ad 0x23dc23684b9103e 0x1d41fb81830396 0x10b440e84330e8e))) (q (w 0x208225cccad0ff2 0x20c447d8b2d1926 0x263c0db8871151e 0x1d1c242878b0972) (w 0xf9c20d8433188a 0x23dc2368137084e 0x25cc1830396 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,10330559504839539302405),(3,14362288214),(4,212945636025492529259076435972),(8,119860593524869),(9,1035946125218201747),(11,119860593524871),(13,119860593524883),(14,1335320),(18,13023815693936053395461),(19,10773348923201055662093),(24,8560118009301034123397),(25,7674732831760427630725),(29,70126110207819738898407560),(30,108312969494662),(31,594281345004011761899538546821),(34,262474118261465293877613486089),(37,84929621543246900267909127),(40,127558852092039),(43,113260906135695),(47,59847953106111429574983815),(49,10330320810210796642311),(53,1441184869127495697),(63,62871558931741709610090631),(79,277323052425788736680382013444),(83,56825896815999337094086789),(85,515042602433362833698198765704),(89,6862963503626974257287),(92,1121523314164293729),(95,10201538584),(110,8486204919017993052181),(116,631424382328659081766752018552),(117,9150292209824074612856),(129,6641530511650326749316),(130,954862087519273109),(131,69823878703367138647023751),(135,15089828501747556081668),(140,10330568516987066195975),(141,86867257270295),(143,16710795318),(151,117658348617879),(153,186922681409565),(165,55616491349509745386070151),(172,2287666498711490576404),(179,67),(180,995397782834733202),(181,4169292956418183430161),(183,4685968442362444513312),(195,15975263196342934249477),(196,208913383956557),(200,557121078272726585324201902213),(204,1121523314164293758),(211,13577312605488242360361),(237,15089819494550180372486),(238,53174312725013603862994049607858200636),(239,1335409),(243,10920940921525658525704),(245,257515709381282286892631638024),(247,1013427027301343385),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(256,5030428807029197617490431284813844),(257,1026919682631049348),(259,2150098843603716459575852614696964),(264,10847144912193109417990),(267,95668787273862),(268,126455515504774),(270,186923486978115),(280,14429184071),(287,762601289780520574314646487046),(288,311992928758686608703401328670),(290,508967237810880553),(291,12819210398),(292,1013429776952729733),(293,9445746396066402181280),(294,12685050031),(295,10773132750418941878293),(296,69521536649080876564021382),(297,102266259734690),(299,11807303344999421444116),(300,63140479985285328391709244904983019524),(303,229254348841005),(305,3579082725449863135264),(306,1441205211099373585),(309,8892371093253386739848),(311,732891939054826197901163962393),(318,126455716831366),(319,7047444454062500708488),(321,1144046262788341966),(324,208914457788469),(332,12986944721041146249247),(333,1441214007192264721),(341,72845455265533977341075592),(346,31435650181015183831539720),(347,544992735221162009),(349,68010194889099754821902481),(350,227799103071321209012989624332),(353,1387164214124249093),(354,1387137824704405529),(355,1607818055877165076),(358,1445708812404367385),(368,1148554810352263390),(370,1261061223655587860),(372,66497561681378247422673036),(374,77075699505508196780597405),(378,169328750534692),(384,1116972980930379903),(386,851279847053607069),(397,1441221702901375008),(399,4685743239839074213908),(410,9445881507353287975057),(411,262473514794756239832910438404),(413,887298196832829572),(414,896305396087570564),(420,10330559509787811454981),(421,11953940561512800755716),(422,11953940565911115702276),(430,1031445275242299525),(431,1026937276964864197),(432,954875284611965060),(433,1026932878649892996),(434,1026937276964839556),(436,99135754595081671299113028),(437,208913987936333),(438,12027736550504854511622),(440,616563963442872296830263722185),(446,999917328669024391),(448,963883583378350214),(449,1035941177416278150),(463,279245718563225617),(464,15053020595190753755202),(466,923326993851793540),(468,80273342496881),(470,1878047777884643353),(471,4169419077552741883974),(472,119860593524899),(476,1148550411634647175),(477,1040453574143320214),(479,13429734148748914237484),(483,15033172055),(494,871608923411475773052359835680),(499,1004424226965717044),(501,14430101654),(504,1044962121573064902),(506,71939277553794800009076881),(516,66498779292603295183642772),(521,7140240110045289796707033200984080),(533,72845344589573134576918664),(546,3394583752918306299933),(551,28412966809682178847457288),(556,999917328065093785),(560,97020134307169429919137800),(561,983009019136208714960300400665),(562,1157557061670404319),(563,175925081907217),(564,1153045214363123867),(567,12986944727088862855199),(570,12986944723789992796192),(588,122408425186410819356295234),(592,1585320401323089951),(593,1144034165945630846),(596,154487558414404),(604,5192913425520474355873262005854260),(610,118211393167519),(623,77379554490089513994657937),(632,13134590746619634556964),(634,968354193227153521),(638,126458064961591),(639,1076488417469587590),(640,8302025743298779676831),(641,139654687866980),(648,8412417925680926089244),(651,1080990369707925609),(655,14942245541958624911366),(666,1121527164602982497),(676,1585320401457348639),(677,4464580493529433210911),(683,9150634525732254580777),(684,34156176199688194714189870),(685,1657456611449176112),(686,2150158270771006118244577152696359),(687,4685981957009483161648),(690,6789108968389184987272),(691,1013431426018943123),(692,1711423389912637500),(694,13429734148748914294828),(696,131957302001836),(697,9408961000904760098868),(698,130307430383788),(701,14462751817976295047214),(702,3088665),(703,13503584176538181550126),(705,1085495069049020623),(706,1085495069048692902),(711,131957436235919),(712,1144046262788145326),(713,126456656355462),(715,1153058409375146137),(722,8043748802220925706402),(724,77380144857964065150599372),(725,1481739808916807753),(728,77077913376038260135559344),(729,9445818463007429754929),(748,14056905430107817680969),(757,208923114831932),(761,4169419077553345962057),(767,1153061708514517182),(778,9372026980913873797318),(779,30528070408617470642561044),(780,1769950938648330244),(781,9445881505701604638879),(782,3984951634066867298364),(783,1751958533056086060),(784,1823994134176776196),(785,3318039),(786,1842008532686258180),(787,229254349103172),(788,1121498022309519412),(789,2213825479221123923988),(790,9372067487468573892660),(791,56825896815999337094086801),(792,1769972931565568044),(793,3726625148993857298457),(794,1319590975911280644),(795,3318025),(796,1153061708514443471),(797,6789163015433608175749),(799,13023730101353877544982),(800,53330005188637),(801,3514653),(804,3449113),(805,59377789141024),(806,3514649),(807,3547417),(808,8228216240753963761694),(809,508962288934756377),(810,262470492037476332793191841836),(811,3547421),(812,3547423),(814,3252517),(816,3350821),(817,1589788262325731348),(818,3252519),(821,3449129),(822,3481897),(823,123159664394295),(824,3547433),(825,14352044320389790793794),(826,14499618272979467206722),(827,1783483730447679532),(828,14942340130748496445506),(829,1819512527466643500),(830,1842030525603495980),(832,152458630924802334858062705820768063848457),(833,9445881507354093740192),(834,229252201357332),(835,486439341317857300),(838,46733270949908),(839,15034138720),(840,3547447),(841,107598382910851807147368453),(842,1441185968370737169),(843,756685010740740136),(849,3547457),(850,4464580457792821952520),(851,1071984270166909129),(852,3252549),(854,3318097),(856,15053002578593220976646),(858,4169419070954866417681),(859,3481929),(860,3514697),(861,1080989268317118505),(862,123709488226439),(863,14610298737421724516418),(864,8302034745000006516893),(865,954843394345042004),(866,1148550411634532553),(867,250085952787394322802864758806),(868,257506036793998641153001570312),(869,1143994578694602878),(870,123709756727431),(871,15385039467768931754009),(872,79172420943921),(873,9187518998432538239112),(874,881501563393400291938766487556),(876,1387155418501259289),(877,1080944183911415920),(878,2555846082063747991168796903096350),(879,13577312602189506150448),(880,80273342496822),(881,8783075671440416604968886089228296),(884,1585320401457291296),(886,69825498415135),(887,3136216737647471829014),(889,3416421),(890,3449189),(891,250089580302844535075651223581),(893,2213857015963857444884),(894,1004420922859765790),(898,9408960997608909955229),(899,13134550210373489336356),(900,8855419053362740609158),(901,311994441502579288907440308268),(904,3481969),(905,3726625148993387438109),(908,810728206269186100),(909,99135754491495030974652441),(911,24764162152),(912,4169432590551117111369),(916,1878056573507805204),(917,1387164214594281513),(918,169331569106985),(919,1026930674324283433),(924,7647018130937722546051923184918536),(925,1878056573977665577),(927,725163654659670032),(929,1117012568181407864),(933,1153061707239088283),(934,208914457829467),(935,900803498021822473),(945,1040449724912705683),(946,1035942826683719814),(950,8560329695528098078856),(951,59377654865956),(959,8302003224201131188381),(967,13577312605488242302993),(977,9445818456959444263057),(978,279807698175895001061283725344),(982,14899929223),(983,8855450585157538005193),(994,1148550411231920335),(996,1657386792057905169),(998,77078208559968937636864160),(999,508962287257034793),(1000,107598235323384022354599972),(1001,26297272793355832021737497),(1002,229254953082957),(1003,4169450599999676424224),(1004,175925014814737),(1005,4169450599998401257497),(1006,9408924972660719100111),(1007,1441184868859109393),(1008,208912914194509),(1009,70126220762169645747806343),(1010,99135643833552435346219033),(1011,1585320400316342304),(1012,120410952949910),(1013,77077323039681759478710324),(1014,572017632325533727),(1016,62128581353504),(1017,3726625148993387438105),(1018,1035953266741813289),(1019,34088417525792),(1023,9150490359409638965264),(1031,1531279404750774345),(1037,544992733677715488),(1045,122113314174699270501113888),(1049,8892375602350102446216),(1050,118210788761747),(1058,462799306878925532512718438117670727499780),(1063,8892344063958369771673),(1064,1441205211233746973),(1065,9371972920119111884869),(1067,17046167583),(1068,29319845655360080942727185),(1069,1080989263015518262),(1070,1441205211233746975),(1071,1080989268317249641),(1072,7416419867933875028103),(1073,1026930674324283446),(1074,1121523315238314152),(1075,1441214007326711849),(1076,8412526037910505988148),(1078,1116972980930379896),(1080,12080873533),(1087,732891937652761055009616109585),(1096,99135754491495030840434713),(1104,569517405435038579036746072212),(1110,8302034753246343700625),(1115,126458199482454),(1116,209462669778973),(1120,13577312604388730732585),(1124,6641516992599805034512),(1125,208914457813083),(1127,208914457518133),(1128,175929444253741),(1132,175925081907225),(1133,1441184869798633501),(1134,2892057),(1135,828761848849604741),(1136,508962289404780617),(1137,9187383865151929393300),(1138,140202162643142),(1139,3383607),(1140,5704687645),(1141,3416445),(1142,23690182716),(1143,486442092378890272),(1144,2629913),(1145,544759509646406076895413289100),(1146,9150274186628532469809),(1148,4169419070954866450457),(1149,140202162249881),(1150,3383679),(1151,1013428127551529110),(1152,25300926556),(1153,169328347684889),(1154,10330505465492771381255),(1155,208914793406524),(1156,833250051756556328),(1157,8486502191234996043975),(1158,154485410668564),(1159,140202162249878),(1160,1153058407294771353),(1161,3416405),(1162,1589826199973699657),(1163,1044962121573015718),(1164,3514721),(1165,2892097),(1166,1153061707843379407),(1167,1391646373744869408),(1168,14362337334),(1169,67102393472023290916814995),(1170,127008023060630),(1171,3449173),(1172,123709487833238),(1173,999917328266420359),(1174,1148536115969646727),(1175,9408852905719019782279),(1176,270245117921886240),(1177,127008022642823),(1178,1445688469291827220),(1179,1148554810352017592),(1180,990909029768831124),(1181,7933005284632488460420),(1182,1873550777474744352),(1183,194067963445280),(1184,833250047327371304),(1185,1044947826982305928),(1186,3416373),(1187,7647018130937722546051923788955673),(1188,3726656680787848798228),(1189,3726625148993387438100),(1190,32040297639329678275895302),(1191,34155881083315910609543200),(1192,959379434061930643),(1193,3514709),(1194,1044962120431894679),(1196,9445881507353287975065),(1197,995412629462950021),(1198,127008694264015),(1199,229255758520380),(1200,1896074823731028036),(1201,9445746390018014355616),(1202,999920078253432979),(1203,1715930838636208196),(1204,123709756727446),(1205,486445941139210300),(1206,209460992057364),(1207,50581561843732),(1208,53329870954521),(1209,89464347903039054343880729),(1210,20737392700),(1211,414364154623983636),(1212,34155880916661280966967316),(1213,1711429987586506812),(1214,959379434061930644),(1215,176475643224084),(1216,7416307274094698725521),(1217,89464679944432381115809817),(1218,279256165802868768),(1219,6174449700),(1220,238055072448572),(1221,77077913344508114605703313),(1222,15348200033265623105584),(1223,1121498015665127448),(1224,75263048623324056102576276),(1225,702645110458204181),(1226,3121473),(1227,50581696118816),(1228,257509664014224383754369138696),(1229,34155881060781418120216593),(1230,12986944727638283100185),(1231,1441205211233689625),(1232,101716906410025),(1233,92915712581717),(1234,86871619936289),(1235,13540387581146570522690),(1236,1441221706256875551),(1237,3449161),(1238,999920078253678749),(1239,1391669466240679972),(1240,1085495069048594558),(1241,1819512527466668073),(1242,25503309884),(1243,5030607103040759198264794079887496),(1244,27985150012),(1245,4169401060404647919648),(1246,1026940575633997924),(1247,27985281084),(1248,1121498023382663192),(1249,25502122037),(1250,454914145604149301),(1251,72845455256526777146785932),(1252,9408924968811555397777),(1253,1711421190419619872),(1254,1040449724912836774),(1255,9445746397716004708505),(1256,122113314269304002955354144),(1257,10920981453922841731110),(1258,136899399024664),(1259,66497856833787026402869393),(1261,50583239688252),(1262,13134536690777708732457),(1263,3579091739246321958944),(1264,169330495365145),(1265,14362771508),(1266,187472437223449),(1267,53332018634777),(1268,72845418376549429549342860),(1269,20669964308),(1270,22884556820),(1271,208914793406556),(1272,50583239565337),(1273,131956697047094),(1274,279256165802835988),(1275,9187564039927511089359),(1276,712756),(1277,436900847075950624),(1278,123709756727494),(1279,77380661308222735485689908),(1280,89464237222577360865640473),(1281,46733270949913),(1282,8892371098751414640836),(1283,846777897162416149),(1284,17047683192),(1285,1121528813869580342),(1286,14228119636),(1287,508962286787231776),(1288,633893310382804293647429370012),(1289,117659824807988),(1290,1261090910939324424),(1291,1531279404817883209),(1292,1121528813467541688),(1293,810733700538114069),(1294,139650056773684),(1295,17047126068),(1296,3121493),(1297,3984911097820789309460),(1298,1441205210763886623),(1299,1080989268317151304),(1300,9445881507354093281437),(1301,50583239622676),(1302,1787965337157812228),(1303,6174449684),(1304,54407417775775447936999456),(1305,136903559774294),(1306,99135643779503741924089881),(1307,25503309916),(1308,77077212197062438848536726),(1309,140202833797270),(1310,6198808617041080418325),(1311,8412616116498780954676),(1312,1531279405153427529),(1313,1026930671908069430),(1314,136901278072884),(1315,1148538865956675741),(1316,3547445),(1317,257520848017014461657402974216),(1318,6641584521856076283929),(1319,229254349103124),(1320,3579091739247865233428),(1321,238049972101145),(1322,229254684647492),(1323,176478864769084),(1324,4169450606599229636625),(1325,119695462535463414142337055),(1326,1441182120549810207),(1327,1531279404348022804),(1328,2531609),(1329,175926021627936),(1330,29319845709414272392757277),(1331,1878056576125411401),(1332,66497856775238581711151237),(1333,2287612460463764455441),(1334,1265564827779727392),(1335,968387732626989206),(1336,186930197864468),(1337,1080983771162443888),(1338,8560226111637156855941),(1339,5192893615759873389646585097928880),(1340,139650057035828),(1341,21542699068),(1342,50581561802784),(1343,3394583733124747935764),(1344,131956831289399),(1345,186923084324932),(1346,139650057166900),(1347,59379332587549),(1348,9445746393866908729503),(1349,5152348606011197913644325781708998),(1350,1445673074249875464),(1351,572007734237913120),(1352,1148548761762881695),(1353,25502253109),(1354,10330415389651463372805),(1356,9445818456958974943392),(1357,508957339454611488),(1358,235299515310100),(1360,9445746390018416705693),(1361,9445818456958303469725),(1362,9445746396066401747101),(1363,7416419867934143488133),(1364,140754602934383),(1365,3481957),(1366,828750302635278469),(1367,1121528813870391480),(1368,4169450606598893994032),(1369,99135754568056224505733137),(1370,1080989263015518249),(1372,1711427237733433373),(1373,8560329696077853819015),(1374,117658348609669),(1375,131951059410985),(1376,176479200387132),(1377,202867479453756),(1378,72846082459336082153635976),(1379,544992733677617184),(1380,10469482550),(1381,126454307012669),(1382,140754602934335),(1383,9150598491985956544632),(1384,12987016787981905764377),(1386,486439341317816352),(1387,102762421323924269040902169),(1388,1044962121572753543),(1389,27808430103891370167140360),(1390,14647012062339038109700),(1391,123314603042287727034376258),(1392,12986944727639021322271),(1393,27985092685),(1394,1441214007192395808),(1395,70126110207819738898301060),(1396,968361341596369043),(1397,968373436358566035),(1398,229255758520412),(1399,1044962120431894662),(1400,1441205211233591313),(1401,1117018059497611305),(1402,1531277205727518788),(1403,10330559504839942021139),(1404,139653412798519),(1405,1044949476249747589),(1406,70126110207823587592184006),(1407,140202162643145),(1408,9150589481488032718968),(1409,544992733543399456),(1410,6789217058628868120709),(1411,139652204650580),(1412,139653413044252),(1413,12987016787981436035104),(1414,16108011632),(1415,175925820129311),(1417,10330505466592283009046),(1418,7932996253789706584092),(1419,1603343596731015236),(1420,631422264494694302494345109649),(1421,1585320400853270560),(1422,1878063174000615460),(1423,1878063173799256149),(1424,86871083065377),(1425,9150553421901131186296),(1426,15436906596),(1427,17047535670),(1428,9408956497308086419646),(1429,127008492937417),(1430,1153061708514517214),(1431,9445881515601102094542),(1432,4464580457792821968916),(1433,1396146124343336982),(1434,923348437818286213),(1435,25502244956),(1436,1531274456545304595),(1437,14020966698481579565088),(1438,7932928713543084351635),(1439,126459139055716),(1440,31433842382078812268691473),(1441,25502122043),(1442,13909313446075121041416),(1443,139653413634148),(1444,17614238560735380151456110419145769004),(1445,62870636662092569238446220),(1446,1153061708514058399),(1447,2080889),(1448,126458199195703),(1449,1753209),(1450,206716307120201),(1452,2031830),(1453,140202431144134),(1454,111225344864155832655675433),(1455,1396146123605008409),(1456,12544240884268098854917),(1457,1148554810150944999),(1458,122608969900183),(1459,14429773959),(1460,23690420328),(1461,12986944728737324933137),(1462,9445746393866841956512),(1463,454914145604149308),(1465,77380661344274631443931270),(1466,99135754586077220420763656),(1467,4706083583113257583045430704406660),(1468,123709487833241),(1469,1153045214430617760),(1470,4169432590551116972085),(1471,436900844458475549),(1472,4464621025928227135520),(1473,1080989266169765993),(1474,6789122479188067098757),(1475,6789122481387425898629),(1476,1148554810351878313),(1477,13577312604388730871825),(1478,77380144799411770892746909),(1479,2157838287861475596282392047636698875659506828739548020767),(1480,828750302635262087),(1481,62870636653085369849487496),(1482,4169432590551117070384),(1483,1121527164670107745),(1484,55616491367525793297211525),(1485,10810269458237556883522),(1486,8560329699926614810820),(1487,1878091761571397733),(1488,77380144848956865694474416),(1489,12544240884268099248148),(1490,1711543786435616800),(1491,9445818456959444656288),(1492,1531276106215890964),(1494,569508035153014832595291127941),(1495,62129185398825),(1496,9445818456959444811977),(1497,990909029500035205),(1498,25502122029),(1499,8560302670631463428232),(1500,122060220211335),(1501,4462669916623847844076646281920645),(1502,9445881514501254799550),(1503,136351858229289),(1504,186923486978068),(1505,169330495365149),(1506,15436030019),(1507,8560329699926145007752),(1508,9445746393866841620625),(1509,127558852731015),(1510,122060220391571),(1511,28991782972),(1512,140203236450511),(1513,140202833797255),(1514,1148548761762881691),(1515,1585320401322975249),(1516,9445746397716004724893),(1518,10330505461644010897425),(1519,1441184869798633497),(1520,968373436022988947),(1521,9445881507354093740240),(1522,1261023840260243476),(1523,123709487833235),(1524,1148541614803345562),(1525,140204444623079),(1526,8523332621290513440921),(1527,7674750867053080682629),(1528,1040455223679312073),(1529,25502244917),(1530,136354877866039),(1531,1261024939771871240),(1532,1585320401457225760),(1533,1071983720276877513),(1534,262463237929061735117369688068),(1535,136353737015396),(1536,3136225748696426610713),(1537,3300910480223486312211331095030585101226680356),(1538,111225344864159682557190192),(1539,954848886466486293),(1540,8191322730618124664967),(1541,631421661064923781390836826246),(1542,119687567288493311217205314),(1543,1585320401457291295),(1544,990909029500002437),(1545,8117526773515532419205),(1546,1148550411634647206),(1547,89464348029142593159110664),(1548,9408924968812025708704),(1549,828750302635253896),(1551,8892371089404626256068),(1552,1842030525804879918),(1553,1878056576460955721),(1554,49187358565167906820731697376048496644),(1555,8560226109437932413073),(1556,3726512548007251353632),(1557,1035949974515990728),(1558,1441205211233648665),(1559,208914457780309),(1560,25502253115),(1561,13577312604388730724423),(1562,89464532510089730620424200),(1563,14610298739071461736514),(1564,1783483730783207455),(1565,1819512527802261548),(1566,119860593524790),(1567,9371959419221405409406),(1568,4564081967666118052877509807964262),(1569,68010231742057156204273716),(1570,981897982156111924),(1571,981897982156013608),(1572,1148522919883980959),(1573,810731501515096085),(1574,59243416400319521383055493),(1575,11806353090425982754833),(1576,92369446215720),(1577,8264952076524132671509),(1578,8855247886883912065045),(1579,810733705034899477),(1580,8412399899736201928725),(1581,6789163015433339699345),(1582,77380144848953015792959657),(1584,13134590744420476813348),(1585,53199193144132843315757192),(1586,596747854320938922644857962632),(1587,1153061707239252167),(1588,1148550411634614494),(1589,15089819494548301324294),(1590,77380144799411771899764896),(1591,102766074175576428109275188),(1592,126455917502516),(1593,9150287705672744869909),(1594,126455917830196),(1595,9187527986387922968628),(1596,187474316664924),(1597,9408960997607635091625),(1598,9408956494009484279928),(1599,9150598490336890331256),(1600,6420241645857810899091),(1601,9445818456959310102673),(1603,1121528813467402409),(1604,1148554809680715945),(1605,4169419077552741883933),(1606,2150175607069896720337864199553028),(1607,3023169),(1608,4564039868334647805547381726953524),(1609,1884247),(1610,3579051173861843451924),(1612,13577312604388730724400),(1613,1531270603892400133),(1614,8302030241948725649460),(1615,70126183868677649702387846),(1616,74961702832839809687953528),(1617,1121524411662123080),(1618,262471398990104467996261335084),(1619,12987016787981905428497),(1620,12987016787981905371153),(1622,1121528813467279513),(1624,4169450606599497875516),(1625,508960090381336593),(1627,30528956037008634526957641),(1628,9150666049822886010953),(1630,841892317876440079152498253844),(1631,13422616648),(1632,126455112196136),(1633,17047535742),(1634,9445746396615687790749),(1635,228702579818544),(1636,3726521559055132393513),(1637,10330361346455935041543),(1638,126455917240372),(1639,9445746396615687774361),(1640,122113314206249756928679968),(1641,279256165802967060),(1642,89464347903039054343880711),(1643,74959046177398833338679416),(1644,9187564039927510933664),(1645,1261048029516038161),(1646,1013429776953188485),(1647,67103463518288104782012566),(1648,614073875976916142143262736504),(1649,9445881507353221210272),(1650,126454038192152),(1651,5903647236803349586053),(1652,1445711011897843785),(1653,702608274738290709),(1654,8486204891529061244949),(1655,1842034377115516977),(1656,1026930677478531177),(1657,4464440851152645595156),(1658,14905446626656480796713),(1659,74961259836229473207877752),(1660,67103020796430335752716433),(1661,1026935627428962436),(1662,4464580493529433210905),(1663,1261048029516054545),(1664,8191345273908451582099),(1665,92368641335345),(1667,4868335444997579806729083160887440),(1668,1076480171736342663),(1669,436878302859436054),(1672,9445881516150925041883),(1673,122113314206249756794478624),(1674,1441182120482775072),(1675,10330415394599735599109),(1676,1080973869852729398),(1677,139648178118680),(1678,1085487370991116421),(1679,139653413142568),(1680,277330607474187983474303238160),(1681,139654620708967),(1682,4169419077550594138141),(1683,16644038776),(1684,140202833797318),(1685,572016529860976665),(1686,1148544913673740489),(1687,123709488226505),(1688,10330559516384881221654),(1689,1121527164602753222),(1690,229255422902332),(1691,126458065313876),(1692,1585320401457250321),(1693,13577312605488040771625),(1694,13134568226422340100169),(1695,126453636186244),(1696,1148538315798208669),(1697,1148545463832207567),(1698,119697677108554468604362784),(1699,8191322731717166416004),(1701,80273342496889),(1702,572010482547023901),(1703,8412670122860602630185),(1704,175926021627952),(1705,1441184868859060241),(1706,1044962120633180246),(1707,9408843898519966613556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c43148aaf18e1 0x12e454489591042 0x238441244b98396 0x18a65bc89e28a8f) (w 0x2ac247bcd350e19 0x1074622495787ee 0x174440b49598852 0xe9c2468bba93b3)) (q (w 0x2dec2348c449513 0xb405481550bb6 0x3d40e8818102fa 0x249c1b88c6e88d3) (w 0x2ac4622873107ee 0x11b424684850bca 0x207c177887108d2 0x148c14f85630b6e))) (q (q (w 0x205a54bc5b5104a 0x209414f8a970abe 0x18ec3c54a978b6a 0xc5419781a3034a) (w 0x20845bc87a9102e 0x7540aa432f8b96 0xa8c11d87470072 0xcba54fc08d051e)) (q (w 0x158c2f387370d46 0x74431d432f953e 0x1fe4484832f10e2 0x16d441285d5152e) (w 0x21c464e8468865f 0x1c5c351832b05de 0x263c14f89ff1a76 0x2d8c2f085771212)))) (q (q (q (w 0xcbc4188609123a 0x16d441285d5026e 0xe2e4d5838a88d3 0xfdc34a807508c1) (w 0x1e8c27088690e8e 0x2194228881d147e 0xc54577813506ce 0x1fe43d4898f028a)) (q (w 0x32b430684b9155e 0x16d409b8469105a 0x16dc40f800b001a 0x2abc5f5862c826b) (w 0x1184197882c88c3 0x11a607a814c865f 0xcc419581a310e2 0x34ec04787170d46))) (q (q (w 0x2bbc14f89ff0702 0x165c2bb8909131e 0x24745b18a3b0bc2 0x20b419788310c12) (w 0x175409b813508c2 0x4d600585b5104a 0x263a145c28b0169 0x4dc30485e10ba2)) (q (w 0x209c5428135104e 0x51447f4135826a 0x177409a432f96da 0x1f24647869488c3) (w 0x3d45448c428973 0x173c410462d801a 0x55401a80c48f47 0x1d1c0ea80870866))))) (q (q (q (q (w 0xa3c65687f9053a 0x17bc2ec881e90d3 0x18ec0aa887101fa 0x1fe43a3808d03aa) (w 0x20b42b1829f0546 0x209409a850d10d2 0x28fc51145d98b6a 0x3f407a881f10e2)) (q (w 0x103c558463b819e 0x17640aa80870e8e 0x158c31d881d08c2 0x4d4286846d104a) (w 0x23dc3e445d98b6a 0x7540e8874710e2 0x16d441285630bb2 0x119a2ecc81d08da))) (q (q (w 0x114c410463b94ae 0x2c2fe85cf09fe 0x2abc413860d026a 0x21a65578c7489ff) (w 0x13fc47bc4b30f45 0x2abc41388691062 0x118623085d9105a 0x1ea227fc1a31461)) (q (w 0x21c43eb81a50c52 0x1e2c2da88250ac6 0x11b40058c910bb3 0x20b42a987f9011e) (w 0x21a609a84610a9a 0x18b40a6832f1579 0x176431481d101ea 0x20b43fc88690bbe)))) (q (q (q (w 0x11842a68553011e 0x13fa197c13508da 0x11860e8878b0902 0x158c23087cd1509) (w 0x20b43fc8827103e 0x15342a985411822 0xcbc2da8825026a 0xbbc561859e89ff)) (q (w 0x1d1c0c082a1081e 0x3d42b18087005a 0x60405484368543 0x138c5bd82ef14d2) (w 0x263c2ef829f0abe 0x209409b82a102aa 0xcbc09a850d0b6a 0x7442ca84ff103a))) (q (q (w 0x2a243f542a181ea 0x182451484dd16f6 0x74407a82a11062 0x27ba150c32f001a) (w 0x28fc09a850d12ce 0x16d4412856309fe 0x1e2c2db881f0902 0x2dcc69442a18542)) (q (w 0x18244fc88210966 0x13fe27f81350016 0x13fc4188c770269 0x31d2150c2a10ff2) (w 0x4d4150882d0a76 0x13642d085fc89ff 0x209c27f883111ee 0xa84416860d0a76)))))) (q (q (q (q (q (w 0x209a09ac135065e 0x12cc4f142a193b2 0xcbe40b85cd1062 0x18ea27fc14508a9) (w 0xa8c2b188710902 0x7540e887470f16 0xcbc2da882509ba 0x18ea2afc81f105a)) (q (w 0x1d1c3c588710546 0x20942b181d503a2 0xa8c55845a18b6a 0x143441688250ac6) (w 0x17842da874707ee 0x20b423685a109c2 0x151a2ecc55f065e 0x10bc40e881f0b6a))) (q (q (w 0x11b42d084e10bb2 0x151e197882d0abe 0x118414f895709c1 0x158c2a389090a46) (w 0x207c416832f0baa 0x157c23685b5104a 0x48438c44618b6e 0x4d42a3c4550f5a)) (q (w 0x2abc41387a3065e 0x2cb4666455f88c2 0x157c4c78461065e 0x33622d0ca79026e) (w 0x1f741c144ff89fe 0x17742298b2d0f5a 0x173441884ff0bb3 0x157c4c785a11042)))) (q (q (q (w 0xcbc2da813708c2 0x20c42a38a1288c3 0x4d419784610c12 0x10345368cda826b) (w 0x4ac0948d46865f 0x109c622446188aa 0x12ac4ac44ff8836 0x31122a3c4dd09c6)) (q (w 0x151c2428bc9091a 0x12043ed454783a6 0x17b45108ad68abf 0x151c3c588710902) (w 0x16dc40f86b50e8e 0x4d43b488250ac6 0x16d42ec45a18b6a 0x16844168a1f0966))) (q (q (w 0xdd459745dd870a 0x1824259845306de 0x16542728a8a86df 0x20742db83750a82) (w 0x143c27745ed948a 0x133a316c5630c53 0x1b72267c47711da 0x244c40747a387fe)) (q (w 0x198e33184d68fb7 0x11523f5c5c7102d 0x242c5ad48699aae 0xa2e1f9828a91ef) (w 0xfce03780671459 0xf0c1c985bb06c5 0x2da426b43638892 0x20942908b948727))))) (q (q (q (q (w 0x1d1c40e82a30b6a 0x13fc4ac8415105a 0xf1423683f7188a 0x28aa27fc7eb105e) (w 0x121440f887118ae 0x4d423684ff0906 0x13fe41187eb105e 0xa821f2c3e511c9)) (q (w 0x1d92150cb5b06ea 0x2d6c150843505c2 0x13341e283e70f5a 0x1fac41783ab09fe) (w 0x15642bd42a193c6 0x2d0c2f28bb50c62 0x17d42e483e304f6 0x196447588fd0316))) (q (q (w 0x134c37886e70dca 0x287a0c5c4a7063a 0x16dc248427b8542 0x13fc26683c504f6) (w 0x333213dc7eb105e 0x16dc41742a186ea 0xf9e094871887c7 0x10fc220802b066d)) (q (w 0xcde09289808057 0xdd429b82850a11 0xe5a141c2830b22 0x10bc19a42858106) (w 0xf601e8398866b 0x2a61a880a907a9 0x7d41a180290885 0xd0e299858283eb)))) (q (q (q (w 0x10d6270827b09b9 0x20ba015c4970055 0x13fe40b85b70b8e 0x20ba2acc05308ad) (w 0x126c32a457b8fd6 0xf9e09583e68b07 0x164625584b11889 0x136a2fac1bd17b9)) (q (w 0xfe414c463183a6 0xa1e14380b48cb3 0x136426e81d31815 0x1c322fcc5fb0bf2) (w 0x158c2908599137e 0x3407a8a888bf7 0xf3c1b046e583a2 0x244c52f4037806e))) (q (q (w 0xdd42a28ae686c3 0x32c0bd43cf8132 0xf23b2c83508ae 0x1fa01ec76306ea) (w 0x14c42eb407f884a 0x42c0888a2c906b 0xea61d486da91fb 0x1dc2988b451069)) (q (w 0x77e0ef87ee8db7 0x2b923f7c5c11029 0x694572490b951a 0x3c407f83a8923b) (w 0x1d3c55f822692af 0x175c4dc871c844f 0x23a43cf495985f6 0x6c43d24967912a))))))) (q (q (q (q (q (q (w 0x120c2448c468f4b 0x263e17d896a9303 0xe624f7c29d08cd 0xcf419d83a90a7a) (w 0xd3c211839c93ff 0x48e091814a9443 0x262a0a5c43309bd 0x11c45a444df83a6)) (q (w 0x262e5fc84d109aa 0x297a511c7e70ca9 0x28ae033865f0a3e 0x28c624184890e85) (w 0x29a24d8c9b103bd 0x73415d4a45839e 0x295e2928b748577 0x31021f8c37b07e1))) (q (q (w 0xe8c1b84a698762 0x29b614e8b4086e3 0x18ea535c29d14d5 0x6f4197463b85fe) (w 0x22861f588a0865f 0x351242cc1c110b1 0x6c40c54a89966e 0x176630485d88317)) (q (w 0x26e2546c42d0b61 0x344221ec2fb087a 0xbf40354a978c16 0x2a7e22f85e880d7) (w 0x11d255bc60d1905 0x170c6914405880a 0x245e29b891688eb 0x273a03fc0a500fd)))) (q (q (q (w 0x12c426d49cf890a 0xc746694abd883a 0x58c09080cc9587 0x6fc31f8ad082c7) (w 0x13040e18cde8c7f 0x13741e284e095a7 0x2c460ea8c5a95af 0x11a2596c529182d)) (q (w 0xf2c57e4469811e 0x258c4194b37872a 0xcd630483349683 0x2d160af848508d5) (w 0x1b5a5a4c581172d 0x2bba0c3c10f030e 0xdd461343818702 0x48e0e4812296af))) (q (q (w 0x1a9a5b4c4a50cf1 0x327c57d823b0b4e 0xdd464f45a78aa2 0x21822d3c5510b4e) (w 0x48451d4861824e 0x19d439a8c2e96e3 0xdb452f86af12a6 0x101c1fd804709f6)) (q (w 0x25cc2cd813d146a 0x19a4359870d0b3e 0xd842b1829f0c8e 0xdb603b83410a52) (w 0x13ee5558733120d 0x46233acc6b0d61 0x31ac08780650096 0x61c64a404b81c2))))) (q (q (q (q (w 0x9cc13b804b0882 0x19e432a89b3185a 0x125c24e81bf0742 0x1cd40c48b1a8097) (w 0x6fc48989530dce 0x2c6c57186e680cb 0x6fc032843f076a 0x34ec2b94065903e)) (q (w 0x7d411041878696 0x209c0c38077142e 0x1c442e2882f0b9e 0x20c413c82730dd6) (w 0x303418d8c2d09a2 0x1aac32f867b1366 0x464635851f145a 0x1a8c3278671174a))) (q (q (w 0x1940df88191052 0x110407080d5087e 0x61e410881f1686 0x195413c8d3b0055) (w 0x20b45d28c2d0c7e 0x209c32682e10d42 0x173c08789b30232 0x20c41d08679145a)) (q (w 0x127424b8c0d105e 0x1ba42e28495093e 0x2d0c0c386f10e2e 0x1940df88191052) (w 0x208422080e101aa 0x3234374402b903e 0x1cd432789190232 0x354070802b0e6e)))) (q (q (q (w 0x6fc40c88290882 0xae032881f1042 0x11341d08c6b0275 0x2d0c025849d092e) (w 0x1cd45d281190dd2 0x254c351864f0dce 0x19401586d71226 0x6fc40c8829103e)) (q (w 0x15ac56a402b9042 0x207a025c29705fa 0xf4c2ba406589fe 0x6bc26b411984d2) (w 0x94462241878822 0x6be3058bb08313 0x1da20fac2a308cd 0x26ac41187e5026a))) (q (q (w 0x167c386870f1846 0x1c62110c5630a46 0x284051826d1902 0x5f40c0867d0082) (w 0xbbc17982fd145a 0x3542368c370742 0x203c2f380cf0d26 0x1bcc47583610c4e)) (q (w 0x206441487c71226 0x10fa020c5630a46 0x13ec4a982f3194a 0x34ec13a84ef0df2) (w 0x19a4386897303ce 0x1dc14f85630a46 0x286c0e9804082fb 0x4d43b4817d06c2)))))) (q (q (q (q (q (w 0xfec20788230e8e 0x28fc110840b080e 0x139440c8829103a 0x1bcc58b4041853e) (w 0x15045ce417d8a46 0x10ec23b802a83cf 0x88624a8acc8057 0x20c42278a6b0c12)) (q (w 0x1ea43a385cb022a 0x1da40d181c703a6 0x94603083671042 0x29ac17982fd0ab9) (w 0xe84087890b0d92 0x43e14f84030376 0x1c642b387cd14f1 0x94408787470116))) (q (q (w 0xe541ce837900c2 0x2084015882306e2 0x5f419f834703ce 0x165427288191052) (w 0xfdc02085410876 0xdac2b18c2f0ed2 0x284a015c52311d6 0xe14087c8310bda)) (q (w 0x1fac41780650082 0x1042a08b63104e 0x209c3f5882f00ca 0x1c3414f8d3b0aee) (w 0x1da42af878b0056 0x1fac41780650ac6 0x31e421f402b904e 0x1044464839d067e)))) (q (q (q (w 0xac09a882308ee 0x1042a0838507ee 0x209c3f5882f00ca 0x208c23b8ab08057) (w 0x158c291829f026a 0x79e0df8b1a82fb 0x2ac2128c46314b5 0x9a62b18523053e)) (q (w 0x43a136c4631871 0xbf413687a90e0a 0x206441483310666 0x43a136c46d053e) (w 0x11b413681a30f9a 0x1e2c0f3882304d2 0x24640be87690abe 0x1c5c38a86a30c9e))) (q (q (w 0x1041c2802b0b3e 0xa7c3f5882f00ca 0x209c2b185230b2a 0x11dc032402b93b2) (w 0x18342ee8aae8083 0x43e1ac844880cb 0x31720bec51f0881 0x71c5504269845e)) (q (w 0x1c0450b83be84db 0x147c21f85e5103a 0xbf448988eb11fe 0x265c34d81090222) (w 0x206434a8a6b073e 0x20842ca81350ed2 0x16a213ac31d13f2 0x153c22985b507da))))) (q (q (q (q (w 0x68c13a42778c1a 0x20c213ac60d086a 0x9dc3fc82750c72 0x1d1c40f87a9188a) (w 0x151c24581c7090a 0x164426c846d086a 0x9d64fc88210c1a 0x17541d583e30925)) (q (w 0x2084306859109b2 0x62213bc27513f2 0x3114366881d00ca 0x28620c4c9f91042) (w 0x4d40c4831b85b2 0x15d41598c5c868f 0x17640c7824703ae 0x205c54788310c02))) (q (q (w 0x9dc1a38c870b6a 0x11b413a887108aa 0x164421a84d90346 0x18344fc8821026a) (w 0xf44134883284eb 0x12cc50e42698796 0x9d4306826909b2 0x208464388170a9e)) (q (w 0x177440e426993f2 0x27e44108c8704d2 0x12cc54242698c1a 0x207403288271856) (w 0x9d41d189f91042 0x19609a82690636 0x10b4213841b0311 0x1684410406580ca)))) (q (q (q (w 0x4d6032882d13f2 0x207440b836f1439 0x1944fc8821026a 0x1943048a1e80cb) (w 0x4d60d888ee80cb 0x25c0c4c6d31999 0x207c23b8cb30e8e 0xc5403288230b6e)) (q (w 0x9d61f3845484d3 0x20c213bc09114e9 0x209c2e48275098e 0x9d61f3845706ea) (w 0x154c13487a904ee 0x1e2c23b863a84d3 0x13d42db8765103e 0x250c04c808503b2))) (q (q (w 0x19441182750542 0x16d441285630aa6 0x1d1c15183c904f6 0x6220ecc269084a) (w 0x18520c4c1d90122 0xdd41f884531aae 0x62466685950aa6 0x8bc2118a768313)) (q (w 0x16d42298ae71aae 0x154c3038b890b6e 0x62441682a1143a 0x4468e827683b3) (w 0x31240fc8c64845f 0x180409683210b26 0x8bc1d384bd10d2 0x181c5f5891115fe)))))))) (q (q (q (q (q (q (q (w 0x2c04885cd1062 0x62441681d9001a 0x208a0c4c7c70aa6 0x205a020c0650082) (w 0x8c41d741898312 0x18e461541d98be6 0x17344188beb0c0e 0x20940ec882d102e)) (q (w 0x20742db881f0b6a 0x76603288230312 0x131c3d48915181d 0x207c2da88250082) (w 0x208c0c4881d0b6e 0x28740ec849500ca 0x2fac6664189902e 0x1a8c198829f105a))) (q (q (w 0x1fe402085490de2 0x19441181b10312 0x125426387a9062a 0x2872020c817143a) (w 0x196413882d05c2 0x7661d183ab0921 0x209401589d900c9 0x6243fc88170b6a)) (q (w 0x80a015c9e30082 0x8e411b82610072 0xee2a9803b0172 0x6e417f847d04c5) (w 0x1f5437384048083 0xe842b68c2e80cb 0x14c438d40b98e06 0x80e05189c68313)))) (q (q (q (w 0x8be5aa857d19fd 0x2d72118c47d1339 0x12cc63442618aee 0x4fc0888c6a84c7) (w 0xe8435f83f30282 0x11bc202865915ee 0x9d607a8ce684d3 0x18c2134c1ab04d1)) (q (w 0xeac59742778916 0xae015857a84f7 0x31b2150c3b10b49 0x247c160431b896e) (w 0x238a190c0e505f2 0x17bc01d87371312 0x226440284770132 0xac30482fb0f9e))) (q (q (w 0x150444385b90bc2 0x158c2e8889d0b6e 0x229445385b51136 0x17bc45c8794868f) (w 0x1ed423b803b1322 0xd1c63d83151132 0x16dc4438099114e 0x16e401582d705f6)) (q (w 0x13942b185cd114a 0x1b3435e8016868f 0x1dfc6a082488697 0xd664f3802a8493) (w 0x24ca1b5c489021d 0x3cc1d443af824e 0x129c52843b18202 0xf2e2578b44876b))))) (q (q (q (q (w 0xea45d984c512b5 0x24ea1e8c92b179a 0xea21e9c4bd12ca 0xa163b18375050a) (w 0xe721f1c4891271 0x304c01783750aaa 0xd4c210848906d6 0x14f41ba8afa805f)) (q (w 0xfb62e288b687cf 0x2ec2201c5c50f29 0x14f46aa44078956 0x11062e2889c886b) (w 0x1a32226c5c51135 0x113e564878d1326 0x119e6a889951525 0x1daa1acc3591381))) (q (q (w 0x10f4313449793ce 0x1dc45ae896f0e1a 0x1dcc23b829f05f6 0x1e044f38892893b) (w 0xd6e1ad8010893f 0xaa253c4ad0c01 0x12de4f384af8b72 0x24445cb846508a5)) (q (w 0xdd401589e70ed6 0x119641e85430b72 0x12840d18ca70e7d 0x246401d81550266) (w 0x1cc439a8099124e 0xac4f382890ed6 0x20fc2b1843b0b72 0xd6201dc4770b6a)))) (q (q (q (w 0x119441d803b05a6 0x238201dc83d108e 0xec41b813388ee 0x20f442385b5107e) (w 0x290c221403b823e 0x176c4b1411f9896 0x25c217839b073a 0x1a8c14d8749039a)) (q (w 0x241c69587370f56 0x16d441f85630a86 0xb4c01582fb108e 0x1b4431543598076) (w 0x1f3408d81a303a6 0x27c43c6846d1452 0x20ec41c8c4b150e 0x212c304836f0b6e))) (q (q (w 0xb4c01582fb06b2 0xec2da883f0ac6 0x32f208dc137108e 0x1cdc3988a49124e) (w 0xbec41d8a931346 0x2a2c0158c4b06ea 0x16dc63d85b91072 0x158c2a181370236)) (q (w 0x211c01d85b5107e 0x212c1ba89208237 0x27042db8c7b1516 0xec2da85430236) (w 0xbec5218cb08077 0x16dc01588390ac6 0x20fc41b85210b72 0xee423803b0b6a)))))) (q (q (q (q (q (w 0xb6208dc42909c5 0x2ebc25743598572 0x1fec2da883f0887 0x241a01dc8470076) (w 0x1cd42f3446592da 0x1d9a250ca5f12a6 0x158c25044c58886 0x13ee5d787988943)) (q (w 0x290227fc5b71125 0x270a2a3c68b12a6 0x2ebc3bc45498e6e 0x15ae48681388abb) (w 0x8a22b6cbaf0055 0x2b9419889d3008a 0x148c0f4869b0cd2 0xdd45454045853e))) (q (q (w 0x16d42ae42298a82 0xdee1bd8a6e8a47 0x8a22aec477129d 0x2e5c22985e10bee) (w 0x2212114c54106ea 0x401545738266 0x15d62db82288003 0xc4617883111991)) (q (w 0x22a22bdc2b91499 0x16dc444457d975e 0x38c49a8d528b23 0x123424280108b43) (w 0x173e0f486f68b53 0x16a22eec42d1681 0x138426e878d0836 0x20dc5218b650b9e)))) (q (q (q (w 0x26840a381450bba 0x16e40158aef0bc2 0x16dc2da883f1072 0x2c01d853b0c1a) (w 0x6a40ac45e78436 0x11b45ec878c8bdb 0x12d417d896f11d2 0xac098812d1896)) (q (w 0x1fec41c85b9195a 0xec30685b70bce 0xea098c00b001a 0x1fcc3c245e79416) (w 0x17ce40a88bf110a 0xac62589ed023d 0x1e342368cc4823f 0x47c47489f1085a))) (q (q (w 0x20e42da85b90056 0x1dac01d860d0b6e 0x17b2097c83d025e 0x4a417d87ab10ae) (w 0x2f2c0158c4b0dc2 0x4243b5812f0b72 0x20e42f385f10262 0x20f401d853b0b6e)) (q (w 0x2d9420d84e0825f 0xcf42ee81210702 0x51c0a2895500b6 0x1f2c0978cad155e) (w 0x4c401d860d0a76 0x15840ee405b907a 0x1cdc2f48a9308da 0x10b44a28a490d36))))) (q (q (q (q (w 0x6a418f412f85f6 0x212c49289208263 0x51e01d805b17d6 0x16dc09b811f1071) (w 0x47e2dc85b5028e 0x776213848d199d 0x20ec4ae8969187a 0x290c2e785cb0f1a)) (q (w 0xac4258147106e 0x32b42dc87fb17d6 0x20fc41c811f0ed6 0x20f430685b700b6) (w 0x12ba02dc03b0b6a 0x254c39a85e905f6 0xd0402d8477087e 0x16dc2da883f1072))) (q (q (w 0x105c2118c3c823f 0xb662dc82d8828f 0x1eac1fb81090315 0xe9c25f8afd124a) (w 0xdd4421816708ba 0x1b820c5c83908ee 0x132c22b804f0252 0x51c13583e706e2)) (q (w 0x133429d85b50316 0x2fac425837500b6 0xec08f88371076 0x20ec1ba84530b6e) (w 0x212a08fc11f106e 0xec29d85cb1692 0x225a01dc11f00b6 0x279c000405b8b6e)))) (q (q (q (w 0x51e2db888a823f 0xea0c5c28f0061 0xc7e453826b8ba6 0x19521b8c29f1a75) (w 0x77425143818fc2 0x2354306895d154a 0x2aac4598c6103a2 0xc7c1a086890a8e)) (q (w 0x17cc2e787a10e5a 0x1394294834103d2 0x776281821b110a 0x1f042b1831508cd) (w 0xc7c2da8b79117e 0xbec25043e78076 0x1e14281841781c6 0xf9e44283e708bb))) (q (q (w 0x22cc250c5730a05 0xe427a43e787ce 0x2c443f1823b1836 0x150c16b809303aa) (w 0x1d7425088b308ba 0x2054442831f0546 0xf9e1f3828f03ba 0x2f5c3ae80930ac9)) (q (w 0x29543d080cf0dce 0xbec23b88e912de 0x1e1416b85b510a6 0x77440a888513ce) (w 0x2adc0e987a088bb 0x111c3ae846d0902 0x1a2c323895319b6 0x38c17d86d9075a))))))) (q (q (q (q (q (q (w 0x16d465688530f0a 0xf9c46a845d1166 0x12bc44281dd102a 0x8a401e85a683bb) (w 0xb5c04c83cf020e 0x150421d84b70f0a 0xf618f81dd0b72 0x19343e081130271)) (q (w 0x1d743458be70376 0x25c36c80e30d96 0xbec3c28061010a 0x30fc5f68afb0736) (w 0xac01e88b317e2 0xdd42a0803b0b72 0x774432831f03ba 0xf602d85b5063e))) (q (q (w 0x16e2698315127d 0x43a042c5630d0d 0x2cea087c01112b6 0x191c32688eb0d42) (w 0x34241cd413985fa 0x1dd20eec3990a16 0x16dc3b9422984d6 0xe6e2e6803c863f)) (q (w 0xf9e01d83cf97d6 0x118222ec5cd0075 0xb5c18f44a1898e 0x12de304839a8947) (w 0x134e2a184a30bc1 0xc543d2818b0d85 0x1ecc09081990a42 0x23ec22a845310e6)))) (q (q (q (w 0x9ac443857515b2 0x2e5c44585770bee 0x134c30488890b6a 0x117401e8beb09fe) (w 0x150c01d831f0b6e 0x9ac44c418b8946 0x1dd425b85968947 0x128c2e9803b0a86)) (q (w 0x102c2fd44a38076 0x2fac451834710ea 0x226c17d85cd007a 0x2e5c2bb85b50baa) (w 0xec2dc802b0a86 0xea1a3c4a304d6 0xd1c11444a38736 0xd1e23b818a8453))) (q (q (w 0x3241e482e702fd 0x32242fc832502c2 0x1eb422a812d06de 0x114c2fe84d90c02) (w 0x1824259870517d6 0x23a43af845d007a 0x8a40c583470eee 0x5fe23685b90056)) (q (w 0x1de42b1861d0ee1 0x2fac2da878106de 0xac17d817f0316 0xec1cd82290b72) (w 0x1dc404b8bc6868f 0xcfc2da877911c2 0x1cf41708781087e 0xcb44d281c1098e))))) (q (q (q (q (w 0x1cdc39886a3124e 0x1ddc2e6803d0a86 0xac0bf82fb068e 0xec0c582290b72) (w 0xac0bf82fb0bd2 0x158c4ea42e18b72 0x1cf404584a08793 0x13ac3b88b8b178e)) (q (w 0x62c2a1833f0682 0x1d8421f801d0452 0x1c443988927062a 0xafc1e482890e66) (w 0x2d243c085491492 0xbec2e6803d05c2 0xd1c3bb803b0316 0x16e4015817f0a86))) (q (q (w 0xbec498417f93aa 0x78c01c81550346 0x2340188237051e 0x11540cc81210752) (w 0x2fac5b185f708a6 0x2b6416b85e1007a 0x5fc01d85cd0a86 0xc611485b90056)) (q (w 0x178201cc1270751 0xc4306853b05b2 0x15dc122417f8eee 0xc4c385418b8c06) (w 0x110c3c04199862e 0x1d9c2da877902fe 0xc5c01e417f8062 0x162c5de42298076)))) (q (q (q (w 0x7d464787c8848b 0x1e9c5d787bc85b3 0x1ef2170c4bb0f72 0x62e3dc87a70316) (w 0x29cc6238baf1379 0xbec0c581cb15ae 0xc542dc802b05c2 0x129c5f585b5048a)) (q (w 0x62e185803b0c12 0x16e4457856d1151 0x9164038beb0b6a 0xc40bf82290316) (w 0x128c01882448317 0x75455f83288453 0x2f0c3cc42458346 0x92c44942e19116))) (q (q (w 0x22041f2870714e6 0xdbc2708ad70d76 0x18242e988a30966 0x2aac34d82451176) (w 0x7a43958689128a 0xf45f582fb1176 0x8a401d818b0b9a 0x2042122c5b502fe)) (q (w 0xc401d8245079e 0xe601c8454848b 0x200a122c245095d 0x1a5c4c085a9147a) (w 0x2dc46048bc909ba 0xb0440280cf0966 0x340c0d18a490ba6 0x241c233864b0e6e)))))) (q (q (q (q (q (w 0x16d4404856305f6 0xec30485b90056 0x13740e882e08497 0x174c44d84b30b6e) (w 0x251447585e908da 0x92c43387cf0d36 0x16d42dc802b05f6 0x91422e803d0c12)) (q (w 0x8a4018818b0076 0x16fc015417f82fe 0xe409084548317 0x8a62d58ab28073) (w 0x2aea122c2ef137d 0x9ac519424b80a2 0xb8601888050886 0x228a1a3c1e90fed))) (q (q (w 0xec2e982e107ce 0x2c145c884f485c3 0xb5616a8b3d01ee 0xac5d785b50f71) (w 0x1e9c3c38b2105aa 0xb8401887610f7a 0xb560bf81b90346 0x741e4c4a10735)) (q (w 0x13ea221c2e10076 0xc413a87890b6a 0x119e0bf81b90346 0x1d145d785b50ea9) (w 0xc4092844308ce 0x110e0bf81c105c2 0x14d42db85770939 0x1d9c5d788650ef2)))) (q (q (q (w 0x5fc018802b0886 0xc4432444385c2 0x4cc18f446785c2 0x5fc2de87790ee2) (w 0x16e4221431f88ce 0x49413a83c88887 0x110c3c0879d0eb2 0x68c0dc81c105aa)) (q (w 0xb8400e817f0076 0x173447d803c85ab 0x1ec21e4c2e10076 0x2194388857716ba) (w 0x2b943dc869f0a6a 0xb840bf82fb175e 0x12bc01887a7053e 0xb8616a83c90f7a))) (q (q (w 0xc7e170831f0f01 0x1a7c29a871104c1 0xbec5d78ae50ef2 0x119c3b8831f0056) (w 0xb843b38781053e 0x9860bf803105aa 0x17a44838477028d 0xcb434d88eb0b6a)) (q (w 0xec18a802b05f6 0x16e40bf82610362 0x22ec1a384ae828f 0x6c40a388110b6a) (w 0xec0188261062a 0x200a018c3e702fe 0x6720a3c8010682 0x18ba0bfc0af0646))))) (q (q (q (q (w 0x56c0bf82ed060a 0x28c176419d81e2 0xcf2130c17f02f2 0xe9216ac5a90ace) (w 0x337457d40a98152 0xc7e17f8a0285c3 0xde61bc80510731 0x166027805903b9)) (q (w 0x1c220eec2ff0f29 0x159c24283c9802e 0x6c1e443e7891a 0x46e0e9811a8793) (w 0x46c5528bc90791 0x10a4318444383a6 0xfec619838888cf 0x2fda1c4c70d0d66))) (q (q (w 0xbbc503449d8226 0x1bcc4af836118c2 0xb92251c5210682 0x298416144a7821a) (w 0x1be06f806f152a 0xb0e08b820b0d8d 0xc413589e7110d 0x12de01d866f095e)) (q (w 0x150469985a315f9 0x2c1b2837889a7 0x1784269843886cb 0xfa4284822d012e) (w 0xd945778d3315fa 0xde62a085b50b6e 0x249422984bf0259 0x2b9c0068011096e)))) (q (q (q (w 0x34cc57e83e906f2 0x16dc1b28031026e 0x224a1b2c5410b6a 0xdd425b43799a9e) (w 0xf21b2c5b706ca 0x4a41d244398bee 0x7840488beb0996 0xdd4369857508a6)) (q (w 0x41c25b89cd124a 0x16d425782b90b6e 0x41e1b283a70746 0x4a64e6822d0da5) (w 0x41c1b285b7096e 0x10e2083c03b0cde 0x1a9c2f084530b9a 0xec08383750252))) (q (q (w 0x12da083c3650a82 0x41e08385b710ca 0x228c36c860d025d 0x1504018826b110e) (w 0x4a608384af05f6 0x1ed43a983350735 0x251434d8bdf0536 0x4a413588870db2)) (q (w 0xc401d84af05f6 0x1852094c5b7020e 0xfc4694822d190e 0x16dc57388650a12) (w 0xdd42da8bf105c2 0x41e08385410252 0x12ba094c47b0ad1 0x12ba097c03112e2))))))))) (q (q (q (q (q (q (q (q (w 0x24a43d941e191d2 0x221c5f281090226 0x193406d81e11112 0x12bc09789030d16) (w 0x4be2db80310076 0xc20f0c5bb1151 0x2ff2116c4af13ce 0xd1c16180d3056a)) (q (w 0x1dc294861703d2 0x9ae0df806f02ce 0xfca15ac2fb0edd 0xb94161c13f01a6) (w 0x2b7448387370c9e 0x158c15a81ed0cee 0xc4c01e8b491126 0xbec0b3830d062e))) (q (q (w 0x223c43981bf00de 0xec01884af020e 0x2b7448282ce83db 0xf741d086bf0c4a) (w 0x4a42f484ed08e2 0x1bc44781670c96 0x34c3fb810710e6 0xec0df82fb13ea)) (q (w 0x1a6c475869911ce 0x246434e86491356 0x12bc018899f0d42 0x4a4274864a8253) (w 0xbec01881bf0fee 0x150c0f64129895e 0x222c13588030252 0xc401d888f10e6)))) (q (q (q (w 0x16d42db8107095e 0xf3c3ce4129845a 0x1e642db8793082e 0x41c018803b0f22) (w 0x1c443e441ed895e 0x21cc44588930ea2 0xbec1968c010d3e 0x38c3238cda845b)) (q (w 0xc2c0d1822c856b 0xf9c30084dd0886 0x18242598bd117d6 0xc4257845d007a) (w 0xf62db81ed020e 0x41c43b86330061 0x164425782fb1152 0x4bc09485b5007a))) (q (q (w 0x16d452f889a807b 0x38c36c868b12a6 0x41c43a8031110e 0x16dc01e84af05f6) (w 0x2e82018c03b0ba6 0xc2c194828f0bd6 0x136430081a308da 0x16e401582fb19b2)) (q (w 0x2d4201dc42d0c12 0x16d42ec403d8966 0x1cdc01e803b10ea 0x1b644a28a490d36) (w 0xac2e9803105f6 0x16dc01884fd0b72 0x25c1598b768077 0x164c0eb8247001a))))) (q (q (q (q (w 0x180416a818f025a 0x2e9c1bb8a3b1762 0x20ea006c4b308a6 0x16d43ee800d1926) (w 0xc401d88370f96 0x3630485b90b2e 0xee3bd85d10ed5 0x18242cb8031001a)) (q (w 0x319c597400d990e 0x174c43a84b308a6 0x343048031106e 0x226c32988a2807b) (w 0xdbc6498775110e 0x16e4015800d0b6a 0xf401885970b6e 0x338c1f3400d8c12))) (q (q (w 0x30aa01ec6090f9a 0x328a083c45318ce 0x360068553197e 0x2842094c4b3020d) (w 0x2cbc2fe83a307d2 0xb4c015412f84f6 0xc40068b2683db 0x230c2e488d4845b)) (q (w 0x1ee425a889a85a7 0xb8668d877a85ab 0xb962e6803115f1 0x8b4018800d15f1) (w 0x124a006c22d0b9a 0xe8c26c84e103a2 0x17243bd422d8756 0x173442043298062)))) (q (q (q (w 0x2df219ac5c90062 0x172446143658a1e 0xc469b439b8062 0xc5e18b89f48747) (w 0x33021e7c33f0c51 0x172440543f18062 0x6a43d344398062 0x46e246811a88bb)) (q (w 0x124e5e48aa5188e 0x137421084ab188d 0x1fea25bcb6d09c6 0x178c69e44bf8ba2) (w 0x244c37983ad088e 0x3042265c0e30a26 0x28dc2d744d3878a 0x13d607c897c89d7))) (q (q (w 0x202a264c4c919f1 0xc440944ff8b86 0x14f4546450b9016 0x10e621c88128a6b) (w 0x124a29dc5c71025 0x12c44fb449383a6 0xc425f880a8a7b 0x15065cd86d4897f)) (q (w 0x2a522a1c4c70c35 0x3dc015454787e6 0x15264898bc081ef 0x5ce0d08173033d) (w 0x23da2b2c1c919cd 0x27ea2b3c3ab097a 0x3f41b5456988e2 0x434010862086d7)))))) (q (q (q (q (q (w 0x4ec0a08171022e 0x1a8c32786571a26 0xbfc5e7413b8366 0x614120456d8902) (w 0xcb45f2829505c6 0x1a8c3f8813b11b2 0x6cc32b816d0c9e 0x195c0b8413b85fe)) (q (w 0xaa0c2c481179e 0x7dc0154307860e 0x15ce46f802a83ef 0xaa165c2cb0055) (w 0x3c401540ff81fe 0x3b6076802a81e3 0xaa07dc0fb0055 0xb2401545758b7a))) (q (q (w 0xb46168802a8593 0xb720fec1fd0055 0xae416d42dd8572 0xc2615c830885b7) (w 0xaa182c3050055 0x2f84015459395d6 0x93615c824c8b2f 0xaa2d1cb190055)) (q (w 0x2c1401545a7967a 0x41615c81048b57 0xaa2dcc2b918a5 0xae462a42ed85da) (w 0x40e15c81028b7b 0xaa15cc2b905d1 0x67401542e992ae 0x986130802a833b)))) (q (q (q (w 0x2232015c4a30055 0xa1a251c8950062 0x3d46264197832e 0x4360868620850f) (w 0x16fe04b85450ed9 0x13122e5c2ff0fad 0x1de43c08385001a 0x2d42262c7830b6a)) (q (w 0x36c0c545cf8062 0x27605e809d02e2 0xe5a2eccae51025 0x16fc1f788c5079e) (w 0x1e7c45e88d3013a 0x2740fa875a813b 0x1a8c32b86f50bb2 0x28c42f787370e62))) (q (q (w 0x22f42b184db08da 0x1e7c0d982ff11a6 0x257c34d81f4813b 0x7d63ad879f05fe) (w 0x257c34d8bdf1091 0x7d40e687bf05fe 0x31f446984c5013a 0x1e7c2dd88bd07c6)) (q (w 0x25c56085d8813b 0xbfc45e81f5117a 0x7d20e6c79f0366 0x13140e6809d085e) (w 0x27646985bb117a 0x73615181bb141d 0x7d64af869b0535 0x31f424588ad0eb6))))) (q (q (q (q (w 0xbec0c543cf87c6 0x22f4262809d079e 0x211a04ec8d30b76 0x25fc57243cf8ba2) (w 0x2762db809c87df 0x301c27d830307dd 0x224c08a8a7e8b7f 0x1eba08ac8a30f7a)) (q (w 0xc409745dd882a 0x1f4c401412f8c12 0x31442f1c7a7100a 0x45660381150b7e) (w 0x1ef22dfc1b309f5 0x117622e85bf0352 0x228c3de87d31125 0x13ec2408d4e8b7f))) (q (q (w 0xbec2f182fb0b7e 0x12ec259845d022a 0xe1400684af025e 0xfba08ac4c5013a) (w 0x2662097c0e305f6 0x1d640f4851500e2 0x2afc09788bb1186 0x1d12038c0e305f6)) (q (w 0x1c4408880903ea 0xde4401407185f6 0x68c0e984af00e2 0xc40068115007a) (w 0x1c604e84c5070a 0x91408acb9f0595 0x158c4098baf15e6 0x78c165412f917a)))) (q (q (q (w 0x19a42ec822305de 0x4bc409829f0d36 0x22f44098baf15e6 0x454177895e825f) (w 0xf6c0cc41f58ac6 0xdc446082f305fa 0x1a6c38685d90662 0xb7c097820d03ea)) (q (w 0xa7c57988cd1092 0x22f42b18813175e 0x18b2097c07111a6 0x9e43858655068a) (w 0xc144eb82ec8333 0xbbc16f811483eb 0x204c5d78af312be 0x1c446988bd0ac6))) (q (q (w 0x28404580bc822b 0x2c41fa837310da 0x1d0c03f80a88117 0x90c0bf857102be) (w 0x15dc0458acf03ea 0x10bc08a870d06e2 0x1efc3ad84bb033a 0x4bc0d181a90376)) (q (w 0x204c5d7855f0f3e 0x27444a84c503be 0x1c446988bd0ac6 0x22e2e8884880ff) (w 0x9ea04ec6a30ad9 0x13845d385dd17e2 0x328427140a98966 0x2f65b68acf154a))))))) (q (q (q (q (q (q (w 0x4561ba8bef0509 0xc12097c4c708b1 0x115a0efc26102fe 0xddc111c397009e) (w 0x9865d98cf6848b 0x9e6256848509bd 0x6ba142c0fd06b9 0x3cc1d241af8966)) (q (w 0x27f42ee42df9766 0x348c46242ef9826 0x1b2c2db8300868b 0xf22180c3a9035e) (w 0x23121aeca690b2a 0xdc642085b70b8e 0xdce697835d17e2 0x3241cb804f0751))) (q (q (w 0x2814492837505de 0x10841a783e306e2 0xb745d6404f86e6 0xf542b8824304ce) (w 0xea46088035005e 0x13c27c85bb0192 0x9140c585b707c6 0x11d2017c421069e)) (q (w 0x16dc027802f1476 0x3bc00e833c805f 0x2d3a01ac1371822 0x16dc504802f035e) (w 0x42017c02f035e 0x1154081818d08d6 0x1d6a0c6c02f1a5e 0x22f43c188d3039a)))) (q (q (q (w 0x115a0d7c42d0b86 0xd2c09689690542 0x736017812d9a5e 0x32447f89690035) (w 0x6bc26d40c9805e 0x12d40c5818d0b6e 0x16ec06481cd0576 0x50c4db40c9809e)) (q (w 0xcec22b884f0b6e 0x16ec1a580350752 0x3bc608802f09f2 0x760278137003a) (w 0x4b41d4842d0efd 0x3245d980f30696 0xc0200ec02f003a 0x741a5844906a6))) (q (q (w 0x32c235401d805e 0x7400d84ab08aa 0xd7200ec02f1a5e 0x16dc6978a310b86) (w 0x7600e84830912 0x17f2017c1c71719 0x15d40004035897a 0x3260ea85aa809f)) (q (w 0x30d2065c4030f3d 0x1f4453340ef83ca 0x1c82079c3410de6 0x173c452412d8a32) (w 0x10f452a41439076 0x5520c6c477145e 0x170c3bd41af81ee 0x22aa0eac971039b))))) (q (q (q (q (w 0x170c42041e58b86 0x99e2e2883a848b 0x34e2150c5c70ff5 0x97454942ef881a) (w 0x116a12ec2fb0666 0x16dc40943018212 0x16d440942a18542 0x170c409433b8b86)) (q (w 0x17141f888128697 0xd76529872686a7 0x204a1b8c0310a75 0xdc440543738b82) (w 0xe0a19dc7fb0676 0xc41d589fd0d9a 0x4ee09d8bce86e3 0x1d9a1bcc4bf1025))) (q (q (w 0x177c29d43838af6 0x48434b87fb154e 0x12c41be8b6d166e 0x311c2d2841511fe) (w 0xa843e1848d090a 0x204a1bec1d10676 0x1fec55385c70bb6 0xdf425b81210d2e)) (q (w 0x2dc468f439783a2 0xe5c23486970ec6 0x177c1b9439783a2 0x21844978ae7102a) (w 0x2c1bb81270106 0x7441be84b7072e 0x2e3a1b9c33b0542 0x295458e87f10512)))) (q (q (q (w 0x6c4475856308ee 0x205409787a706ef 0x1c7439289190b82 0x20344088b830bae) (w 0x204c19d88090ffa 0xa844018373100e 0x1b143f7437386ea 0x204c27f881306e6)) (q (w 0x1b1427f4373897e 0xde41bec5c1102a 0xe962d288e4872f 0x175401e817700fd) (w 0x16945958b370aaa 0xa843e1848d090a 0x12cc1cb83730676 0x32640cc859a807b))) (q (q (w 0x2c3c198806b185e 0x1a8c37988eb0e22 0x175c393871d0e46 0x204c3d385631706) (w 0x1d1468181a3038e 0x136445684db0c12 0x200c3fe880d007a 0x1d9c19d88090542)) (q (w 0x17c41cb881106e6 0x1c7c409403d8966 0x143c30485630b3e 0x340c5f8880b04f6) (w 0xf41fb842f0bba 0x204419d88090966 0x1d343d1403d872e 0x158c0f386e906ee)))))) (q (q (q (q (q (w 0x2464585871d11d6 0x2e0c0df85d70e4a 0xf440384bf1026 0x20243fe880d0be2) (w 0x112c15088030676 0xe5c40883730ece 0x205421c87ef007b 0x143c285403d807a)) (q (w 0x204419d88091706 0xcec2b1880880ff 0x175c38e86f309de 0x200429082a1028e) (w 0x66619d8809007a 0xde213dc4af1025 0x295438e41998332 0x204c67883738bae))) (q (q (w 0xcec4048147097e 0xdde1508803007a 0x27dc0e8846d0705 0xdc462384b11532) (w 0xf415088030c1a 0xddc40381991022 0x200c1e08a6686f3 0x2024150803d1002)) (q (w 0x204c2eb871d0676 0x1bcc27783b306f2 0xde440985d70e3a 0x2024150803d028e) (w 0x142a1bcc3b30676 0xcec4048cf10a26 0x1f5438e43839002 0x200c01888130bae)))) (q (q (q (w 0xe5e19d88090542 0xe5c40585c304f5 0x9ee01e838306f2 0x183454c8aa3188d) (w 0xf41b881991022 0xad21bcc377100e 0x51c40088030996 0x12bc19d88090542)) (q (w 0x1d141bc81d10ece 0x664408860d0926 0xd2c01e8377100e 0xe441eb8a56856b) (w 0x5542e389408697 0x1b54515876703a2 0xa40a386f30ffa 0x297c0678377100e))) (q (q (w 0x1c74489833b1012 0xa8440183830bae 0x204c030803d1002 0xde615a880b0062) (w 0x2a0c1bc834b0a81 0x51c3fe880d0052 0x1c9435c86f304f6 0x244c19d880914be)) (q (w 0xc440985d70e3a 0x200c1c182b51016 0x13cc01e88010542 0xcec40482a1028e) (w 0x204c2eb871d0de6 0xe0c15a880b0062 0x12cc60c427b807a 0x11b40e885c1102a))))) (q (q (q (q (w 0xbec1d686270ece 0x202415081471006 0x201c0cc88110676 0x204c2eb871d06ee) (w 0xe0c15a880b0062 0x201201ec27b007a 0x201201ec03d06a6 0x12fc409835306fa)) (q (w 0x1e2424086268333 0xcec4048147007a 0xa8440185d70e3a 0x6641c184bf1026) (w 0x2024628897a828f 0x51c408803d0676 0x1e2415088030902 0x175c38e88eb007a))) (q (q (w 0x51c03f84bf1026 0x1fe2988cd4807b 0x21b20a3c4ab0e85 0x2ec01e808900fa) (w 0x2b920ccc28f053e 0xa863c0827b85f6 0xad61d583a7086d 0x1c7219dc2fb12bd)) (q (w 0x19642c14353831a 0x11dc41c43779316 0x13e423b84a286f3 0xe0e2e3883886fb) (w 0xf2024c0490719 0x10d41d4423b8476 0x49c436438d93fe 0xd0411443918242)))) (q (q (q (w 0x15640a842298a52 0x103402d4151824e 0x125444181c10f7e 0x20c47a875b025e) (w 0x212403d80531772 0x16e17f89de80a7 0x1a8c0e78af10eb5 0x303c02d86f10f3e)) (q (w 0x12543df83150346 0x14c0a6845511f6 0x5444248909024e 0x49c51d40538286) (w 0x22c423b805280b7 0x50c0c5889500b6 0x16e04588c480a7 0xaac2d18b9305d9))) (q (q (w 0x1eac0c387488107 0x171c41e4151907a 0x206040803c830f 0x4e01881210025) (w 0x3600687cf0079 0x17ba090c5d11079 0xf2155c30308fa 0x1d8c1c64237846e)) (q (w 0x137c174438d8896 0x17143ad41818302 0x6a43bb42e98ea6 0x1e1a1cbc9a50f6e) (w 0x1e0a1d3c1b90362 0x1e121d5c7bf0352 0x6cc3c143298652 0x2b7c14c43ad8f3e)))))))) (q (q (q (q (q (q (w 0x6c417b8c210caa 0xf5e3058be28783 0xf21edca9f0ad1 0x1540cb43e38aa2) (w 0x65e21685dc80ab 0x2e6213ac1cf04e9 0x182c18d43f1839e 0x406080810e8637)) (q (w 0x22b2087c48d08cd 0x130c59543f58916 0xa1e04382868807 0x9ba20ac031165d) (w 0x6a452e426f8a52 0x10be0188b288843 0x67219cc3390ce9 0x7140ef419d8032))) (q (q (w 0x1c62ea807083bf 0xd2a0fac1c503e9 0x38464d434b8a4a 0x10e61818444886b) (w 0x178416bc2d70079 0x11162a7803c887b 0xf2156c2ad0079 0x7e401e42af855e)) (q (w 0x7de0fb803c83f3 0xf222ec5530079 0x14fc01e44678a72 0x11ae2a2803c88d3) (w 0xf2159c2b30079 0xa9c01e42a98552 0x8ae115803c854f 0xf2049c0930079)))) (q (q (q (w 0x26401e4097812e 0x236046803c8133 0xf2044c0890079 0x7f401e407d80fa) (w 0x84e109803c83fb 0xf210ac2150079 0x7fc01e41fb83f6 0x246048803c83ff)) (q (w 0xf2168c2d10079 0x8cc01e41ed83da 0x8e611c803c8467 0x85a01ec2350079) (w 0x86c04d42178436 0x8d610d83588137 0x2b8210dc21b05b5 0xd4c2eb42db88e2))) (q (q (w 0x11d604c839886b3 0x34fa10bc281042d 0xa066a5886d0062 0x16044d8833d0a09) (w 0x2a3a19ec6cb0752 0x11c12c448985f6 0x28041378b2d05ea 0xcf212cc07703d2)) (q (w 0x2b12137c3a908d2 0x6fc58142f583a6 0x28415982f4867b 0x31cc17f813a8927) (w 0x4ee3c188cd0f3e 0x31240c98307014d 0xaf2053c0ff031e 0x220a011c0230042))))) (q (q (q (q (w 0xef41db83f51122 0x23346528655112a 0xaa4129418f90d6 0x1241124193855e) (w 0x126359866900d2 0xafc3448aab13b9 0x344a034c2fb03d2 0x12c40a3422592fe)) (q (w 0x21ac240813a828f 0xa9c5a5413b8f3e 0x31402680c0857b 0xc1e0408280809b) (w 0xa020f9c02903e5 0xa0c1f4824b15f6 0x92e1ba8bfb0a6e 0xf4a141c95b1765))) (q (q (w 0x2bfc1418b5b090e 0x3360b080cc876f 0x11a406681930b59 0x17c42c083af04de) (w 0x123c1ab844882c3 0x1114303843c84df 0x8665b3821886af 0x2772125c7630495)) (q (w 0xb2a163c1e9058e 0x8da0fec0fb03fa 0x8ea13ec23b04fa 0x2cc140423b855e) (w 0x66c0cf815b02ba 0x576354834c8167 0xf20cdc0d30581 0x84c2c241f983f2)))) (q (q (q (w 0x106c116434d88d2 0x5c0088280845b 0x5e20d80118036 0x6400780150501) (w 0x560468280801f 0x33bc1d040198102 0x2062e382448037 0x5521dec1bf0ed5)) (q (w 0x3dc0e88c09002a 0x71c3a0401585a2 0x2b5c00843d383a6 0x182c2b3822d03a2) (w 0x2c4008422d8966 0x12cc30586008163 0x16243a5832487d3 0x182c242803517d2))) (q (q (w 0x161c27540358966 0xa661ff829887eb 0xc3c1e0801b0665 0xa6433c8cd10632) (w 0x59c39386a31616 0xa66392891908de 0xd762eb835d0ed5 0xa621e0c1970a01)) (q (w 0x132400842998362 0xa920e4c1c915a6 0x7dc11d42a58cfe 0x2b2455c878c8477) (w 0x32641c0859e8837 0x171c4234381985e 0x12141d28010887b 0x182c5d8800f091a)))))) (q (q (q (q (q (w 0x77455c43a58966 0x6ba065c5d50196 0x17413e41af83a2 0xd4c5aa405d846e) (w 0x77641b8847107a 0x141c284837f0515 0x171c0ee405780ae 0x158401984f683bb)) (q (w 0x16742cd874907ee 0x15dc0a2828f0f1e 0x119c2838237007a 0xdc05d403383fe) (w 0xfc00882b50456 0x3d437284db02aa 0x23a43c681d107ce 0x175c39187110066))) (q (q (w 0x49402b8b710032 0x12cc01c81ff1476 0x171c04084671a86 0xde2e388368067) (w 0xce0ee80bf0066 0xcc01ec5c71a31 0xcec41f4033887a 0x217c2e385d70e3a)) (q (w 0xada019c033087a 0x17545ac8033007a 0x11d41aa838c8067 0x8541ba846b0132) (w 0x279c0c3403f922e 0xfe01f80bf00af 0x2d6c20189430791 0x7761ba846b0132)))) (q (q (q (w 0xc04598422b817e 0x20f414c81bf0dfa 0x38c1ba8843108e 0x216a11bc5c70bae) (w 0xfc11582370b8e 0x2d4c04080330be2 0xcc6968b52807f 0xa02019c03f0102)) (q (w 0xcfc0088c4d02c6 0xafc21f842b03c6 0x249c04982b3039e 0x1cdc39887491492) (w 0x1b9c2f480cf17ae 0x1e341bc818d145e 0xbec4748837107a 0xcc1a183b90b8e))) (q (q (w 0x276a01fc0bf0102 0x171c41e8a4306f2 0xfe02b803f05f6 0xfa02bc4971079) (w 0x2d4c04080330d8a 0x58e2138010807f 0xcc01f826316a5 0x24042eb40338102)) (q (w 0xde42ba885b13e6 0xdca01fc033107a 0x20f42ba88631486 0xcc040803f0d8a) (w 0x8de4d3857e807f 0x71405182ad0189 0xaa41098238818b 0x171c01f427d88d2))))) (q (q (q (q (w 0xcc2ba403f96a6 0x1f4095805e8517 0x5202fc37f042a 0x19ca00ac4b316e2) (w 0x7c432d8a2b0696 0x244c1b086b90052 0x1c7439282fd01e6 0x543b585d712d6)) (q (w 0x30bc20d85e508fe 0x27cc41f89610e62 0x210c0b38a43106e 0xcc1458d2d10be) (w 0x2d4c2e38081007e 0x541318b58802b 0x5601f80810baa 0x117c252847b0035))) (q (q (w 0x2e041c98b03061e 0x6c4205852b0a96 0xb0448381f28053 0x206c61c865d057e) (w 0x14ac17d81a904ba 0x23ac3938a490d46 0xa32019cb550e3a 0x84c19180af054e)) (q (w 0x32401c403f8b1a 0x541c140c985a2 0x2b1c67a881a802b 0x1fe107807e8257) (w 0x7c60c1839704a1 0x5420f9c52d12b1 0xe40978011166a 0x5461ba8b5b0806)))) (q (q (q (w 0x5441e837903e5 0x30e409541f38b8e 0x2924516862104ae 0x42c088806d0d46) (w 0x175c59886a50e4e 0x7cc21e406d8356 0x1e345c387488257 0x2b943ef81a30436)) (q (w 0x175c47487270d46 0x5417d852d0baa 0x2de43d541f38b8e 0xe40f985c7041f) (w 0xd72095c12b0966 0x171c09580150a5a 0x1342095cb53087a 0x1a8c14f83310442))) (q (w 0x175c39289190e4e 0x184c0f9c4770a5a 0x3012109c0150baa 0xa7c0a888371552) (w 0x246438885c708ee 0x184c2eb87250e46 0x20400a852d0baa 0x5462e38213077a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(2,10330559504839539302405),(3,14362288214),(4,212945636025492529259076435972),(6,75263933814806123486085173),(7,163),(8,14631420108),(9,1121514518138265747),(10,140201960611880),(11,1085491219885859020),(12,84122438541352),(13,279806488733480985624857493553),(14,123709488275657),(17,227799103071303192964608630789),(18,13023815693936053395461),(19,10773348923201055662093),(20,299615645572612772726657482783),(21,126037305605606505513033780),(23,77380144799411770892738717),(24,2040039),(25,299615645572504675338739245081),(26,631422266118196961304340840605),(27,13422764104),(28,1080985970789261444),(29,15436283928),(30,131954818097257),(31,9408879905323732836392),(32,53331683049501),(34,8437762201608271202776146350776352),(36,125732122491488924701327367),(37,454914142919532576),(38,7674638256168252833927),(39,436896446344929305),(40,127558852092039),(41,631424379081730340732447408180),(42,113262516691087),(43,1008889885119397941),(44,70126220915305778919956615),(45,16644882552),(46,70126183936239890450153512),(47,8523364123394603802664),(49,10330320810210796642311),(50,3726679198787596525600),(52,454910296507981865),(53,175924880547857),(54,20106723629185686712428703183861391380),(55,3726571094801333297157),(56,631424684523279050668852314260),(62,79723788034088),(63,89464975227459293654884359),(64,1884281),(65,42374030941390697243467870422810296372),(66,4169419074802284929044),(68,79723788017704),(69,16643981415),(70,84121834528808),(72,110510113595432),(73,84122371432488),(75,110510650499112),(76,110511187370024),(77,7379346223155702169641),(78,21542641693),(79,277323052425788736680382013444),(83,631407152220891777286089515060),(84,9445881507353758081184),(85,515042602433362833698198765704),(88,981896879624298639),(89,4503165401215386987793049950797956),(92,67798335378010706176731892876610912300),(94,633900261816934025358023565432),(95,10201538584),(98,62870525909568882736169000),(100,594279229125658581611953160232),(101,114855848772481388856918101),(102,842259452048605331),(110,8486204919017993052181),(116,631424382328659081766752018552),(117,9150292209824074612856),(118,84122639949876),(119,89464532510094128935411720),(120,86321663205428),(121,126034354072502719557902372),(123,86321931657268),(125,84122639835188),(127,86321663090740),(128,981901830580838533),(129,5756068781163868618805),(130,954848893111279669),(131,9445881510103007027400),(134,122406174453910658544091140),(135,1013431975707648145),(138,72544072541028086879649945),(140,15906668685),(141,1153045213423575185),(143,8412152194060115058713),(144,15033229408),(145,6789117975588439728263),(148,9445881510103208353992),(149,9408920458058793656373),(150,4169428086951489740873),(151,1148536115768320153),(152,4685743239839007055892),(153,508962289740324937),(154,486442092378890271),(156,154487558086688),(157,74959156884874426858741845),(161,14362280022),(163,9150598493086072537208),(165,77380144799411771899355281),(168,42374010698613310765604353804895789141),(172,2287666498711490576404),(174,14647165200672710238212),(176,23295369906022628391937077839463862105642412048424),(177,1085491219885859022),(179,67),(180,995397782834733202),(181,4169292956418183430161),(183,4685968442362444513312),(185,67102393467518591308046478),(190,122416283436329225825755142),(191,77077212143019243320066193),(192,347125403299978365944941107727243114758196),(194,3136216726102398369804),(195,15033376864),(196,99136381680793537099407385),(197,1744948),(198,229254684647477),(199,16472635357616457992596467179800017214463997698517066297188377),(200,557121078272726585324201902213),(201,1085469776657268776),(203,123709689569481),(204,5030433766649328198130347639971889),(205,1387141674135920659),(206,631416521322206814367086944308),(211,13577312605488242360361),(215,8301863581822665949236),(228,631411082262823192958776557713),(230,126454038732824),(234,8486186887576717533213),(236,123160135106767),(237,15089819494550180372486),(238,77077876478037715384999976),(239,5172564143275981133106339327909940),(240,123159597318240),(242,126458870571104),(243,1585320400853270553),(245,257515709381282286892631638024),(246,136901613223976),(247,1013427027301343385),(248,3568500385237318224431173835748942943757787161),(249,633902373599736159285862015008),(250,5172559195142712139902418035023924),(251,95118829191208),(252,70124191570776442023223336),(253,125905692565544),(254,6936804518167793008680),(255,125905155432488),(256,5030428807029197617490431284813844),(257,72845455256526777952116878),(259,2150098843603716459575852614696964),(263,1013428123926446110),(264,10847144912193109417990),(266,127004801294376),(267,105014568730665),(268,126458267025575),(269,136351857418281),(270,186923486978115),(273,7933036810931808010375),(274,1000289707807971365236871790612),(275,732933046185504256289761730598),(276,30528956027997586175893521),(277,631421964108084964431772319768),(278,5172611205551648142463878839902361),(279,4464621012729456672785),(280,1585320400517308441),(281,8560118009300832780328),(282,101715026550825),(283,2555858464789129588783943663501358),(284,8560118009300832550952),(285,72846340749789057327202344),(287,762601289780520574314646487046),(288,311992928758686608703401328670),(290,15436030006),(291,12819210398),(292,631417430045956568927079374981),(293,76775645023141755612635289),(294,12685008949),(295,10773132750418941878293),(297,102266259734690),(299,11807303344999421444116),(300,34714098604281454777340731317363161720595004145668),(302,1711543783818371104),(303,229254348841005),(304,614084758264845706201608011896),(305,1148550411634614487),(306,1441205211099373585),(307,14362288182),(308,7140101458947501073167453675315225),(309,262473817284443030977853595673),(310,9445746390018416697501),(311,1031441426414805140),(314,707149264204210309),(315,8302034749398522765457),(316,9408924968811823866001),(317,1441214006722633760),(318,8892371076208741384232),(319,7047444454062500708488),(320,9798992004),(321,959379983817744517),(322,1031445275242340485),(323,7231862353554964619397),(324,208914457788469),(333,1441214007192264721),(336,96722920690901997731446808),(338,117269936793993214347771920),(339,97318524297256),(341,1711427238538682397),(342,97318390079528),(343,132503030833192),(345,132503030603816),(346,1080984321119551632),(348,66497266479428222669914165),(349,8302025743298309906577),(350,62870599701049876713406504),(353,8052809881137044388154088483897365),(354,1387137824704405529),(355,30528513220557678989090836),(356,12416491572),(357,846777896022474804),(358,1445708812404367385),(360,101715093651496),(361,139654084739184),(362,8412728730129971986462),(363,136901614051368),(364,508962288129253393),(365,1585320401255530527),(366,136351858229301),(367,544758000149532182776164556934),(368,139653413011480),(370,17047691319),(372,136353804320784),(374,77075441242078467832651828),(375,1585320401457192977),(378,72846082459334432886194312),(386,851275997957562420),(387,689131016531509288),(388,103916332482613),(392,4685927890723740713001),(395,4685743240939995136020),(397,9408924968811891384480),(399,5704491033),(400,3136225744847800369181),(404,139654688079896),(407,3579082721599223398417),(410,2039935),(411,7933005262641651941521),(412,252565763055637102942576877574),(414,4464580493529298894873),(418,139654621610104),(419,454897650781986848),(420,10330559509787811454981),(421,812125239503877955159625072648),(422,132506654728232),(427,1148554810351624232),(428,544992736026730549),(429,1031444175261311109),(431,1026937276964864197),(432,1878056575655550996),(433,8117526774061730963588),(434,4169428086951489601589),(436,99135754595081671299113028),(437,1013427027905290373),(438,18777495625969806758875034782032666644),(439,9408961005855583166665),(440,1121520016971981000),(443,479135186863207427197262271050928605102111),(444,116554742865974),(445,1040449725315408022),(446,1040448070208987229),(448,4237642502142462221483859180451749910788030508),(452,125732454690528032190963780),(453,127243279797535159286792200),(456,9150553418602596302968),(459,123155906756641),(461,136905304825968),(463,279245718563225617),(464,15053020595190753755202),(465,136903425777748),(466,9408924968811555791005),(467,86871888371745),(468,131951194325124),(469,1116979579208007713),(470,1116978479696379937),(471,127008022667399),(472,1080981019094589574),(474,38386973855492673059938324),(475,77077101642727926034350237),(476,1148550411634647175),(477,1040453574143320214),(478,83569393713185),(479,13429734148748914237484),(480,68010194902618253036880031),(483,15033172055),(484,131956026753228),(485,123709756268701),(487,16107044967),(488,72543740499637508886487197),(489,1013398437380734992),(491,9408924968811891450064),(493,1711421190822133792),(494,871608923411475773052359835680),(497,132506789158952),(498,140202162659535),(499,1080987620459790493),(500,1148550411231879358),(501,14430101654),(502,15436791929),(503,4169234405775810756628),(504,6789108968389319204997),(505,14647043593583743614985),(506,940911810518269304655685484636),(513,1148544913002586313),(514,12986944723789791436832),(515,77380144799410672321093833),(516,66498779292603295183642772),(521,7140240110045289796707033200984080),(522,9445881520549575508174),(523,4169419070954866647065),(528,1441182120549802009),(533,72845344589573134576918664),(535,1148544913606688958),(538,1531270604227944453),(540,414377899526103069),(542,16107118704),(544,126458199482470),(545,77380107905922524633079953),(550,125358687854692),(551,85772108210230),(556,999917328065093785),(558,136904835670056),(560,999917325649174660),(561,983009019136208714960300400665),(562,508962287257034772),(563,128108608659496),(564,132506789404712),(565,128108608430120),(567,12986944727088862855199),(570,8560194582591139160104),(580,572007733902352416),(585,72846082373759442292351016),(588,122408425186410819356295234),(590,1261038134314082312),(591,8855392002071988019253),(592,1148536113352401028),(593,116556286443604),(595,10330613560679451492371),(596,154487558414404),(599,2039860),(604,34155880975213023925100561),(615,436900846606352444),(617,7859254340435821404293),(632,13134590746619634556964),(634,959379434061930649),(637,8412417921279389409308),(638,126458064961591),(641,139654687866980),(648,8412417925680926089244),(651,1080990369707925609),(655,14942245541958624911366),(657,9187163157976681095192),(666,9408924972110761762992),(670,9187564039927376830671),(673,9445881501853313941663),(675,8052809881137044388154088483864581),(676,229254684647444),(677,4464580493529433210911),(683,9150634525732254580777),(685,1657456611449176112),(686,4169419077552741883936),(690,5866753748655930482821),(691,1148544363515273416),(693,18135842793220184280825864),(697,828757449729155124),(698,1876020),(702,8412724166056936382505),(711,131957436235919),(712,136904230830164),(713,968361341596360756),(715,968358592548855860),(720,25691887514813037763829777),(721,631422264347052794260856381492),(722,8043748802220925706402),(723,7932928701997742448692),(724,1013431426018943109),(725,6789122479187865673780),(728,77077913376038260135559344),(729,9445818463007429754929),(732,8264825944947502260245),(734,8855121764102300934165),(741,4169450599998401282077),(762,10330613570575056158737),(765,4169459612148075929660),(767,1153061708514517182),(780,1769950938648330244),(783,1751958533056086060),(784,1823994134176776196),(785,3318039),(787,229254349103172),(790,1603343596663906372),(794,1319590975911280644),(795,3318025),(796,1153061708514443471),(800,53330005188637),(801,3514653),(804,3449113),(805,59377789141024),(806,3514649),(807,3547417),(808,8228216240753963761694),(809,508962288934756377),(810,262470492037476332793191841836),(812,12986944720490987782175),(814,3252517),(816,3350821),(817,29319845686869884097708052),(818,3252519),(821,3449129),(822,3481897),(824,3547433),(825,14352044320389790793794),(827,1783483730447679532),(828,14942340130748496445506),(829,1819512527466643500),(830,1842030525603495980),(832,152458630924802334858062705820768063848457),(833,9445881507354093740192),(834,229252201357332),(839,15034138720),(840,3547447),(842,1441185968370737169),(849,3547457),(854,3318097),(858,4169419070954866417681),(859,3481929),(860,3514697),(863,14610298737421724516418),(864,8302034745000006516893),(866,1148550411634532553),(870,123709756727431),(871,15385039467768931754009),(877,4464440867097980248089),(878,2555846082063747991168796903096350),(879,13577312602189506150448),(881,8783075671440416604968886089228296),(882,8301958157964865118341),(884,1585320401457291296),(886,69825498415135),(887,3136216737647471829014),(890,3449189),(893,2213857015963857444884),(894,1004420922859765790),(898,9408960997608909955229),(904,3481969),(905,3726625148993387438109),(916,1878056573507805204),(917,1387164214594281513),(919,1026930674324283433),(924,7647018130937722546051923184918536),(925,1878056573977665577),(929,1117012568181407864),(935,900803498021822473),(945,1040449724912705683),(994,1148550411231920335),(996,1657386792057905169),(1002,229254953082957),(1004,175925014814737),(1005,1878056576058302537),(1006,9408924972660719100111),(1007,1441184868859109393),(1008,208912914194509),(1010,99135643833552435346219033),(1011,1585320400316342304),(1012,120410952949910),(1014,572017632325533727),(1016,62128581353504),(1018,1035953266741813289),(1019,34088417525792),(1023,9150490359409638965264),(1045,122113314174699270501113888),(1050,206716306792489),(1058,462799306878925532512718438117670727499780),(1064,1441205211233746973),(1065,9371972920119111884869),(1068,3579082721601572380689),(1070,1441205211233746975),(1071,1080989268317249641),(1072,7933005276386017091719),(1073,1026930674324283446),(1075,1441214007326711849),(1078,1116972980930379896),(1087,732891937652761055009616109585),(1104,69521167628600769326006420),(1110,8302034753246343700625),(1120,13577312604388730732585),(1125,208914457813083),(1127,208914457518133),(1128,175929444253741),(1132,175925081907225),(1133,1441184869798633501),(1134,2892057),(1136,508962289404780617),(1139,3383607),(1141,3416445),(1142,23690182716),(1144,2629913),(1145,544759509646406076895413289100),(1148,4169419070954866450457),(1149,140202162249881),(1150,14647012049144898576388),(1153,169328347684889),(1154,10330505465492771381255),(1155,208914793406524),(1159,140202162249878),(1161,3416405),(1164,3514721),(1165,2892097),(1166,11806425146920106450973),(1169,67102393472023290916814995),(1170,127008023060630),(1174,1148536115969646727),(1179,1148554810352017592),(1181,7933005284632488460420),(1182,1873550777474744352),(1185,1044947826982305928),(1186,3416373),(1187,7647018130937722546051923788955673),(1188,3726656680787848798228),(1189,3726625148993387438100),(1190,32040297639329678275895302),(1192,959379434061930643),(1193,3514709),(1198,127008694264015),(1199,229255758520380),(1202,999920078253432979),(1203,1117009266290393141),(1206,209460992057364),(1207,50581561843732),(1208,53329870954521),(1210,20737392700),(1211,414364154623983636),(1212,34155880916661280966967316),(1214,959379434061930644),(1217,89464679944432381115809817),(1218,279256165802868768),(1219,6174449700),(1222,15348200033265623105584),(1223,486445941139210293),(1226,3121473),(1227,50581696118816),(1229,34155881060781418120216593),(1231,1441205211233689625),(1236,1441221706256875551),(1237,3449161),(1238,999920078253678749),(1239,1391669466240679972),(1241,1819512527466668073),(1242,25503309884),(1244,27985150012),(1245,4169401060404647919648),(1250,454914145604149301),(1252,9408924968811555397777),(1253,1711421190419619872),(1255,9445746397715937599641),(1256,122113314269304002955354144),(1257,10920981453922841731110),(1258,136899399024664),(1262,13134536690777708732457),(1264,169330495365145),(1266,187472437223449),(1267,53332018634777),(1268,72845418376549429549342860),(1269,20669964308),(1271,175924612145169),(1272,50583239565337),(1273,131956697047094),(1274,279256165802835988),(1275,9187564039927511089359),(1284,17047683192),(1286,14228119636),(1290,1261090910939324424),(1296,8892375595753301155976),(1297,479135186863242091029777826669338405732384),(1298,1441205210763886623),(1299,1080989268317151304),(1302,1787965337157812228),(1303,6174449684),(1306,99135643779503741924089881),(1308,77077212197062438848536726),(1309,140202833797270),(1313,1026930671908069430),(1314,8117414155484079988869),(1315,1148538865956675741),(1316,3547445),(1317,257520848017014461657402974216),(1319,229254349103124),(1322,229254684647492),(1324,4169450606599229636625),(1329,175926021627936),(1330,29319845709414272392757277),(1331,1878056576125411401),(1333,279245718563242001),(1334,3837107434709196111889),(1336,186930197864468),(1341,21542699068),(1342,50581561802784),(1343,3394583733124747935764),(1344,131956831289399),(1345,186923084324932),(1347,59379332587549),(1348,14611532850164400504864),(1351,572007734237913120),(1352,1148548761762881695),(1354,10330415389651463372805),(1355,1148550411634614491),(1357,508957339454611488),(1358,235299515310100),(1363,7416419867934143488133),(1365,3481957),(1366,828750302635278469),(1370,1080989263015518249),(1374,8302025743298712567953),(1375,131951059410985),(1376,176479200387132),(1377,4685743239840147955732),(1380,10469482550),(1381,126454307012669),(1383,9150598491985956544632),(1384,12987016787981905764377),(1389,27808430103891370167140360),(1390,14647012062339038109700),(1394,1441214007192395808),(1396,968361341596369043),(1398,229255758520412),(1400,1441205211233591313),(1401,1117018059497611305),(1402,1531277205727518788),(1407,140202162643145),(1408,9150589481488032718968),(1409,544992733543399456),(1411,139652204650580),(1412,139653413044252),(1413,12987016787981436035104),(1414,16108011632),(1415,175925820129311),(1417,10330505466592283009046),(1418,7932996253789706584092),(1421,1585320400853270560),(1423,1878063173799256149),(1425,9150553421901131186296),(1426,15436906596),(1427,17047535670),(1429,127008492937417),(1432,4464580457792821968916),(1433,1396146124343336982),(1436,1531274456545304595),(1439,126459139055716),(1441,25502122043),(1443,139653413634148),(1446,1153061708514058399),(1447,2080889),(1449,1753209),(1450,206716307120201),(1451,70126220901798828529885329),(1452,2031830),(1453,140202431144134),(1455,1396146123605008409),(1456,12544240884268098854917),(1460,1002763471934474052088797610015),(1461,12986944728737324933137),(1463,454914145604149308),(1464,1148541614467260563),(1468,123709487833241),(1470,4169432590551116972085),(1471,436900844458475549),(1474,6789122479188067098757),(1477,13577312604388730871825),(1478,77380144799411770892746909),(1480,828750302635262087),(1489,12544240884268099248148),(1492,1531276106215890964),(1495,62129185398825),(1497,990909029500035205),(1499,8560302670631463428232),(1503,136351858229289),(1505,169330495365149),(1506,15436030019),(1510,122060220391571),(1512,140203236450511),(1513,140202833797255),(1514,1148548761762881691),(1515,1585320401322975249),(1519,1441184869798633497),(1524,1148541614803345562),(1528,1040455223679312073),(1529,25502244917),(1530,136354877866039),(1533,1071983720276877513),(1535,136353737015396),(1537,3300910480223486312211331095030585101226680356),(1540,8191322730618124664967),(1543,1585320401457291295),(1546,1148550411634647206),(1549,828750302635253896),(1551,8892371089404626256068),(1553,1878056576460955721),(1554,49187358565167906820731697376048496644),(1556,3726512548007251353632),(1558,1441205211233648665),(1559,208914457780309),(1560,25502253115),(1564,1783483730783207455),(1565,1819512527802261548),(1572,1148522919883980959),(1575,11806353090425982754833),(1580,8412399899736201928725),(1585,53199193144132843315757192),(1589,15089819494548301324294),(1593,9150287705672744869909),(1599,9150598490336890331256),(1605,4169419077552741883933),(1609,1884247),(1612,13577312604388730724400),(1618,262471398990104467996261335084),(1620,12987016787981905371153),(1625,508960090381336593),(1627,30528956037008634526957641),(1628,9150666049822886010953),(1631,13422616648),(1633,17047535742),(1635,228702579818544),(1636,3726521559055132393513),(1637,10330361346455935041543),(1640,122113314206249756928679968),(1643,74959046177398833338679416),(1645,1261048029516038161),(1648,614073875976916142143262736504),(1650,126454038192152),(1652,1445711011897843785),(1653,702608274738290709),(1654,8486204891529061244949),(1657,4464440851152645595156),(1661,1026935627428962436),(1662,4464580493529433210905),(1663,1261048029516054545),(1664,8191345273908451582099),(1667,4868335444997579806729083160887440),(1669,436878302859436054),(1674,1441182120482775072),(1675,10330415394599735599109),(1680,277330607474187983474303238160),(1682,4169419077550594138141),(1683,16644038776),(1686,1148544913673740489),(1687,123709488226505),(1688,10330559516384881221654),(1696,1148538315798208669),(1697,1148545463832207567),(1702,572010482547023901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c109c1b10df9 0x17c42ea861303e6 0x5460c3801502a2 0x7ce564891d0f19) (w 0x16a40b4858b17a9 0x2c259818102f2 0x9fc302400b8142 0x28400583050b1a)) (q (w 0x3ec5b884b3010e 0xe042ba89f28017 0x1f643ef8b0f05fa 0x1c8c35188eb0e22) (w 0x14b42eb87270e3a 0x5414f884302ce 0x2c3a4812b035a 0xe40c1812b001e))) (q (q (w 0x2e0a884b30102 0x2763c6809d03e5 0x5404e81d10015 0x171c0a8820f02a2) (w 0xcc417e8c388017 0xa7c0d4846315ca 0x1a8c42181cd013b 0x14b42eb87270c9e)) (q (w 0x2c00a816702d3 0x60604e876a82f3 0x1b045f884030791 0x83e2ba883e83e7) (w 0x1c742ea8bbf0056 0x54095852d0bae 0x12cc0f988370016 0x2c227808102a2)))) (q (q (q (w 0xc7c3c8412b8b8e 0x1d8418a818083e7 0xcc417f875f038e 0x68c3be829f15ca) (w 0x1c9c32786a302ce 0x4720c0c52d0bae 0x1b8c0b3844b02d2 0x31c02386190c7a)) (q (w 0x2afc3a7813f0282 0x1a8c0b381d3044e 0x68c0c083490ce2 0x14b42eb87270c9e) (w 0x2414f807e82d3 0x33cc09f80dd01aa 0xd24338816700ee 0x14b42eb87270c9e))) (q (q (w 0x5a42e3817903e6 0x4ac0c081a30896 0x2600a81510016 0x474198823d1299) (w 0x11c27c844b0422 0x1864333863d0dc6 0x50406380470a3e 0x2afc3a7855b027e)) (q (w 0x19c435181d3044e 0x11e32781a30692 0x1c9c3518ac915c9 0x11c2e3852d0bae) (w 0x4ac0d181810012 0x1c8c388872702ce 0x544296800b0bae 0x34b40e64009802a))))) (q (q (q (q (w 0x2e0a880090016 0x1a8c3278bc50139 0x11e29685d70e4e 0x11c1e9887f0481) (w 0x2b9419882f305fa 0x19c435181a30be2 0x2afc29685d70e4e 0x2b2a023c84303a6)) (q (w 0x1c9c3518ae50b86 0x68c023852d0bae 0x540a8800b0256 0x54400484b31656) (w 0xd441e440098b8e 0x100c08a803916b6 0x4942b2400b86ea 0x99c004843c808f))) (q (q (w 0x166c3f082368013 0x1fe14f88c11932 0xfec1c783df034d 0x171c004409d80ee) (w 0x31e3f383768013 0x262e380091071 0x77a06ec29f0841 0x19e2095c4c102be)) (q (w 0x54623784050cb2 0x1a8c19981b11079 0x57e17d85d70e4e 0xbec0d8847714f9) (w 0x5e6362887682d3 0x57c28d85311156 0x1a3c00a81690012 0x1b1441b415f82d2)))) (q (q (q (w 0x241ac8531048a 0x7920b4cb53002a 0x1edc263830b085e 0x5a4347816902be) (w 0x303c16d8b6882bf 0x246433d821d1396 0x1c9417e891311d6 0x6c42eb8b030e3a)) (q (w 0x6062ba87f482d3 0x6042ba86c50e5d 0x5a40c0c0150012 0x5a6421830f0632) (w 0xeec41b8c23041d 0x1c743b581250102 0x17c437e87ab0bae 0x9cc3308c24834f))) (q (q (w 0x272c1ec82410172 0x2c6c37484e505fa 0x47c19e81bf0692 0x1c9c338864f1086) (w 0x244c10e87251232 0x175c38e88eb1686 0x16542f881a708ee 0x5a422580150012)) (q (w 0x99c0af818102be 0xefc2f7415f907a 0x5a623b88eb14aa 0x1a3a0afc5c702bd) (w 0x57a0d3c8770d8a 0x20ec185800907d2 0x182c2ff415f8b8a 0x57e2e3815e83e7)))))) (q (q (q (q (q (w 0x1102107c3e90011 0x5428d820f03e6 0x33c15c41f38012 0x2b40438280841f) (w 0x6740cf81c90856 0x1d243d581250b46 0x2bc40d88213077a 0xbec17f878d107a)) (q (w 0x1a8c198832b0346 0x3c2f885d70e4e 0x171c0af8009002a 0x67662487aa815b) (w 0x12440ca83c50405 0x4ac0ef824303ea 0x1d240ce87ab01ee 0x2bc40d883bd0426))) (q (q (w 0xbec17f878d107a 0x1a8c198832b0346 0x3c2f885d70e4e 0x2b40af8009002a) (w 0x30541dc8216815b 0x1c2e380ac832b 0xf2c01a40ad8b8a 0xd431c8010806b)) (q (w 0x68c5648b8d07d2 0x1c9c35183310656 0x175c25980090c16 0x171c133815f015a) (w 0x63417d8cc6806b 0x146c455815f015b 0xd40c08015006a 0x5e40568180833b)))) (q (q (q (w 0xd4298815f033a 0x2262056c009002a 0xcac34d85c5031a 0x11320afc15f05f6) (w 0x149c056815f0aea 0x20fa056c015006a 0x3dc19b415f832a 0x60628d884082f3)) (q (w 0x149c0af8035002a 0xd40f98009002a 0x2e201ac5c7015a 0x272c26b841307f2) (w 0x1ab437f8169064e 0x2d0c33d861f0cfa 0x23ac489821d08ee 0x20dc0bc87aa815b))) (q (q (w 0x6c41de878d0e92 0x26cc35684130372 0x2d0c0c687d51846 0xa744218477015a) (w 0x1c7447582970522 0x2b62eb87251232 0x242ca8015107a 0x540c083ed006a)) (q (w 0x188428f84a68173 0x171c05c415f82ce 0x5405682668173 0x171c01a80090b2a) (w 0x10c45ab40ad830e 0x13c39787550ef2 0x112c14e89870aea 0x149c28680b90012))))) (q (q (q (q (w 0x5401a80ad043e 0x11dc4c3404f88ee 0xd4056821f0aea 0x2b4293844d002a) (w 0x14c40d3804f002a 0x2400a80b9015a 0x11b41fa8010809f 0x113c0a58279091a)) (q (w 0x182c3a489c90866 0x175c38e88eb0966 0xd414e828f0012 0x2102056c04f002a) (w 0x54056851b04c6 0x2b62e38009009e 0x1841a540b987da 0xbd43ea83410caa))) (q (q (w 0x226c0658c2f1862 0x21d429985610232 0x160429a85b10b5e 0x1c9447586b90172) (w 0x182c14785d70e3a 0x215444f82970522 0x2b417484330b8a 0xd400a829d0baa)) (q (w 0x110205cc009009e 0x2e4286851b0b62 0xa7405682e90866 0xa3c00480150baa) (w 0x171c41c804f006a 0xe1c50a845a8013 0x1cc340401586ce 0x1f404483a8806b)))) (q (q (q (w 0x1ce2e18b14809f 0xa02056c5bb0a2d 0x1f4044817b02b6 0xacc215848f014a) (w 0x1ce40cd803480fb 0xd61fc87271492 0xa205cc9030f19 0x59c42187ab05f6)) (q (w 0x61c01b843d0b8e 0x20459588fb0053 0x66c483823e8197 0x1ce414a80670482) (w 0xbec0df833d04ba 0x20dc2058033133e 0x1a8c0b385f1108e 0x2cac05f87271492))) (q (q (w 0x1c744758bf30102 0x61c2e380cb0bae 0xf60408b2b007a 0x171c4f9898f107d) (w 0xf242418449067e 0xe41b580fd0b76 0x2401e808112ba 0x128412480b880cf)) (q (w 0x8bc01987490f56 0x244218a3b0212 0x2d543938a49001e 0x2cac42388370ed6) (w 0x171c033803d0102 0xcc2dd885e8067 0xce00480811656 0x2ea01ec25d018d))))))) (q (q (q (q (q (q (w 0xcc0c54067855a 0x25442d240338012 0x2bfc14183b71276 0x246401e40b9801e) (w 0xc3c18c86a311d6 0x152c393871d0e4a 0x1eac17d81b10bae 0xf60b38843106e)) (q (w 0x61c59580bb8b8e 0xbbc15240cb8102 0x9c401a86dd0ce6 0x267c19e83db0fce) (w 0x20dc3b582fb037e 0x59c2ca85f10896 0x1c9448c87270d46 0x175c38e88eb17e6))) (q (q (w 0x60c59585c70066 0x2a44129825511f6 0xcc065834d0b02 0x62c0c3800f0102) (w 0x14443cd40358012 0x218a065c0b912e2 0x2cac01a80fd8b76 0xd62e380090102)) (q (w 0x74131860b020d 0x2401980350233 0xcc29880ba8067 0xd601b80bf11f6) (w 0x1b6c35f825902b9 0x1f9c1ed80d307f2 0x33cc68b8947002a 0x10ec17d81bf1626)))) (q (q (q (w 0x19c432785310012 0x1c7447587271492 0xcc41a87251232 0x20d438e88eb17e6) (w 0xd401b81670066 0x545958080802b 0x23f46658a2c802b 0x30e406f80d30c9e)) (q (w 0x33f40368727052e 0xd60df85d7067a 0x1ca036c5bb0e5d 0x61a039c0b903aa) (w 0x56004818b002a 0x4454b8baf108d 0x16ec040883f12ba 0x1dac5b8828106d6))) (q (q (w 0xcc004801517a6 0x13ec3ce40bb8b8e 0x1124270848b0c16 0x33c06d83f70b76) (w 0x4fc09e81890346 0x1c9c392864f0d72 0x1b6c03b833f106a 0x28ec08480330176)) (q (w 0x2400a845306ce 0x7401b80090316 0xf200ac009002a 0xce2e3883d01fa) (w 0x5426384b30012 0xf6004818b070a 0x1c7417d873b03c1 0xcfc4c740bb8bae))))) (q (q (q (q (w 0x16ec2248879144e 0x123c01e80f909ea 0x5426184bd0022 0xa205fc0bf0012) (w 0x8ac00a84b3098e 0x77404040298102 0xf8c04c8a2081a7 0x584228850481bf)) (q (w 0x3e422483c3079a 0x12f4008848f0202 0x3c2c084690986 0x131c259803281fb) (w 0x130c25e801101be 0x732019c009002a 0xd3c211839506ea 0xa4019877107c6))) (q (q (w 0x130c25e80110012 0x1caa014c03d002a 0x21e419f81e9135e 0x123c07c826f0892) (w 0x2dfc3c8403385f6 0x12f400884950066 0x2401e80150986 0xa02019c00900da)) (q (w 0xebc3b1811509a6 0x440198081069e 0x2400a84c3097a 0x4561ba8c1e81bf) (w 0xd3c06f84230102 0x130c25e80110066 0x26e2019c009002a 0xa843af869b08fa)))) (q (q (q (w 0xa401982fb017e 0x108c08a81cc817f 0x4401e8771069e 0x2400a84c3097a) (w 0x1e0429680be81bf 0xa6014803301be 0xe5a019c1b10ca1 0xa41d3803309ea)) (q (w 0x131c25980090be2 0x5426184bd0022 0xa6004818b007a 0x202019c03d006d) (w 0x33c5988109124a 0x2464268846d0892 0xa424a85d70e4a 0x130c25e8011069e))) (q (q (w 0x40a01bc009002a 0x2441e2836305be 0x24941cc839500b2 0x166007834f06ea) (w 0x108c2dd80cb0729 0xdc2868059015a 0x440048033069e 0x4dc00a84c3097a)) (q (w 0xbec01a40338052 0x1944036887d109a 0x54014803d0be2 0x1cc22b40358012) (w 0x33c5988109124a 0x2464268846d0892 0xf424a85d70e4a 0xd41a78029026e)))))) (q (q (q (q (q (w 0x130c25e80110066 0x2ad201bc009002a 0x1fd2036c0090b76 0x1b421185bb022a) (w 0xcc01a834f006e 0x130c25e80110012 0x10941114033802a 0x123c05c897d05be)) (q (w 0x19443c38741069e 0x17c40da81bd0356 0x130c25e8011098e 0xcc0c54035801e) (w 0x540048029006a 0x34c43b4029807a 0xa400a84b3007a 0xd623580588067))) (q (q (w 0x12f400880330102 0xf401488770986 0xce00480150966 0xd3c211811503c9) (w 0x12cc01e802910ee 0x5426184bd0022 0x22019c0330012 0x5425980290176)) (q (w 0xdc29381e0806f 0xa400a84b30012 0x56004818b0066 0x71421580b10185) (w 0xce20f80108053 0xde159842b0052 0x9a201ec1ff09ed 0x1a7435086491232)))) (q (q (q (w 0x57c12b8c3a80b3 0x1b6351864f1492 0x1a8c327815f19a1 0x28c62480b280e7) (w 0x2a02051c00f0142 0x71401b40ad8062 0x336c0a0875b00c2 0x36c17c86fa806f)) (q (w 0xe444d6810080c3 0x2f441a68455064a 0x1e0c47d80fd085e 0x22543cf84cd00b6) (w 0x2ce16181588163 0x2cc085854711f9 0x192448c86590d7e 0xbec4cf869d0d42))) (q (q (w 0x25f43a140b3837e 0x3a457f83b704c2 0xc5442440b9801e 0x21ac46680b30177) (w 0xf72061c883017f 0x192c35f84e909da 0x8cc10282cf15ba 0x78c47389ab1232)) (q (w 0x1fdc34c869d0d42 0x6fc03782fb14c6 0x1bc185842e80df 0x2334266884905ba) (w 0x22f4234813710d6 0x131c54881930b76 0x16c2c080c30f7e 0x235c05880b91106))))) (q (q (q (q (w 0x2254238847b08da 0x3c23e879f08ee 0x4940e188a080df 0xa02058c78301f2) (w 0xfac3f4810115d2 0x1e0c07c8125075e 0x1be693806e8187 0x1efc18a81b114c5)) (q (w 0x73c0a681251092 0x1c345c5875b0126 0x32e42b1895f0d36 0x1e0c07c85bb117a) (w 0x2fc065c8d305f6 0x22f205fc8951106 0x180c2bb85bb0bf6 0x16641f0801a81a7))) (q (q (w 0x158c46786df09aa 0x32e447587111232 0x1a6c34f86a1117a 0x34c1858a630b76) (w 0x102c17d886b119a 0x220c06581bf11a6 0x2fc3df8a09098e 0x1bec42440bf912a)) (q (w 0x1d0c4be80cf0197 0x6c446b8aff076e 0xd12069c00f0dda 0xf4459184c7124a) (w 0x2fc5d980d30f7e 0x22543cf806f0c26 0x11f417d847b08e2 0x1be266846d08ee)))) (q (q (q (w 0x128c05fc5d106f1 0x1be03785b708ee 0x128c06fc5d11071 0x128c2db80be81d3) (w 0x1bbc0868224817f 0x3e6377811701c6 0x2ffa05fc5b7017d 0x220c466884904d6)) (q (w 0x6c405d832c81fb 0x30c05840bb85f6 0x1cec34d80bb0f7e 0xbec07e85bb117a) (w 0x2c8c492805a8163 0x2c45d980d30f7e 0x2c617d88950f3e 0x34e1e685b31851))) (q (q (w 0x11dc23e80bf0161 0xa02037c06f08da 0x2492058c12307e2 0x4c43bc40bf824a) (w 0x101c1b8410185aa 0x42e0b181038c1a 0x2b0a074c5b701d1 0xbec080410d85f6)) (q (w 0x13641f284148203 0x225c08ac6090966 0x1824341413d8b92 0x48609088aa82b3) (w 0x2bc0b9415b8062 0x28e415c82531892 0x56a057c00f038a 0x3164080415b80de)))))))) (q (q (q (q (q (q (q (w 0x1d842d087408203 0x57418e898482bb 0x40617d810103d2 0x14540f480e314d9) (w 0x231c45f875d0f0a 0x9b427181a30202 0x109c08d83d709b2 0x14f430681030022)) (q (w 0xc4236844b0b6a 0x107421480108203 0x220445687588237 0x16f43c082c70b42) (w 0x57617d81e9175e 0x140c01885b5167d 0x57638284b502ba 0x1dec3dd80e30261))) (q (q (w 0xbec01881618b92 0x6a41f7416382ba 0x1e1407187c111aa 0x58c0ae82fb022a) (w 0x56c074846d0202 0xcd40ac8cc28203 0xc4236810103a2 0xbec0b0410182b6)) (q (w 0x109c1eb826d1986 0x14f430681030022 0x194c45f41598062 0x45446a87850b6a) (w 0xa020acc159066a 0x26455388611836 0x49c07a828082bb 0x4c00c815302aa)))) (q (q (q (w 0x5640e882d702ba 0x11b4074815b0202 0x109c1eb8b0681d3 0x4f429e81030022) (w 0x3d62db84a31112 0x42a080c4810f2d 0x12cc08a84d913ee 0x120458441038c12)) (q (w 0x11b407a81010206 0x3a6074803100de 0x2ebc5ff40f59a4e 0x2d40cc410191a6) (w 0x167c050824d0217 0x33ec2048a4712ca 0x74c55e8c7f07ee 0x1c3414d875b04ee))) (q (q (w 0x32e42b1895f0d36 0x234c22485bb117a 0x12cc5e981190762 0x220c17d80f511ae) (w 0x22c42368895003a 0x456074878300de 0xc6c305802f0021 0x3bc03f413d838e)) (q (w 0x1dc297809d031e 0xa6c3ad82bb1106 0xbec27c886b119a 0x1c4435b866d08e6) (w 0xc3452487370d12 0x251434d88670626 0x16c42488d313c2 0x45423683cb027a))))) (q (q (q (q (w 0x1bc45884b30f06 0x1fe07480f511ae 0x2c8c1ad89b507a9 0x29c427b409d8022) (w 0x27405781fb0ade 0x1a2c52489530e6e 0x350c00880a513c2 0x5ac3ad846718fe)) (q (w 0x22f417d80e300b6 0x71c1e08883082e 0x12cc1e5813d11a6 0x454236807f0f06) (w 0x3a445880f511ae 0xbec065407f80de 0x38c03f87bf0756 0x1fe0748783022a))) (q (q (w 0x52405a82430571 0x294215804d0182 0xac4107810c813b 0x27467040af851e) (w 0x1efc05280af009a 0x14cc028809a809b 0x1cac46288bd17f6 0x17242bb8945029a)) (q (w 0x27d40b7869b019e 0x1d6c0d68695053a 0x109c18e8391009a 0x12cc0a388d70dca) (w 0x2de43df84950962 0x2822026c1d105f6 0x134028c4dd0c16 0x12cc504404d83a2)))) (q (q (q (w 0x1fc0e880510137 0x3a4236806f1162 0x1bc04d88b080a3 0x86c5c2409b81d2) (w 0x31fc366803901d6 0x23ca04ec1d109b6 0xe4047802d056a 0x86c4f580cf02aa)) (q (w 0x1d6c3ef869b128a 0x235c5b882fb013a 0x1445bc87bf01ea 0x1fc0e8809b09b6) (w 0x11b403780e91162 0xc2405a8066805b 0xe452280a1049a 0x31fc5f486cd02ca))) (q (q (w 0x640e884db157a 0x350c21b406796e2 0x231445e8d2d08ce 0xa0437285d1120e) (w 0x1a6c06788eb1812 0x6b415183310df6 0x2dc417d80670eb6 0x212407a831511ae)) (q (w 0x234c04d84db005a 0x7445bc87bf00a2 0x3a4458846d00fe 0x4c43df402d80de) (w 0xbe425984b511ae 0x1463cf878301b6 0x225408c80f511ad 0xb4028879f0902)))))) (q (q (q (q (q (w 0x146074806f1162 0x22f203fcbc31129 0x120444a85bb08ca 0x1e0c06d805111a6) (w 0x3a4016879f05f2 0x4454b856680a3 0xf5c3e2842d084e 0x26e56088bc811f)) (q (w 0xa140d2831514c6 0x23ec1c887bf1092 0x234c24088951476 0x14407a88d7011e) (w 0x22c4016879f05f2 0xb6236806f01d2 0x1782028c2a718c5 0x2b7409f406f88ba))) (q (q (w 0x2341c8409d87e6 0x158c4b682aa811b 0xc0c06d85bb117a 0x24604881f8814b) (w 0x2bfc1db848f0021 0x2a52057c00f0172 0x293c07c86470046 0x2252011c0db05f2)) (q (w 0x23340168023014a 0x234c3c181bf10d6 0x220c17d89ba8047 0x22c446981bf005a) (w 0x174401a88c4814b 0x235c57f83b70022 0x6fc01682fb151e 0xd600788b10f06)))) (q (q (q (w 0x1bc4012811700d9 0x32cc2088ca90cc6 0x94a036c0e3037e 0x28e41fb80c5057a) (w 0x9459184d70146 0x3c0e284c7003e 0x1b5c08b8072803f 0xffc36e8ba914fe)) (q (w 0x6fc58584d109ae 0x45c0af402581c6 0x1a8c3278cd11a62 0x960df80250de2) (w 0xbdc33b8add14fd 0x9407c830d0626 0x21ac2258183003e 0x1d6c46b80e3037e))) (q (q (w 0xb446688d300da 0x173403687ff0402 0x29401a889501c6 0x233401680230f3e) (w 0x22c44698783037e 0x2c2c24c84d0803f 0x193c35086f113a2 0x1b9c65440238c9a)) (q (w 0xc59c80791226 0x10c31b8623023a 0x244c21a88448007 0x10c00189d10d36) (w 0x6fc01181411a62 0x38c0df83b501c6 0x7e00f88488007 0x36c17c802d12dd))))) (q (q (q (q (w 0x2252011c7830f3e 0x350401b402593ce 0x1a1437d86470f7e 0x28c4f4403585f6) (w 0x1f404480111646 0xacc6a081c50052 0xc5424d80b28053 0x12541fb80290f7e)) (q (w 0x134426b87e70eb6 0x21ac466802d17ae 0xd406788ed037e 0xb42e688d705f6) (w 0x22c401288b1037e 0x7c01188491106 0x243c46b40238f06 0xbe468583170212))) (q (q (w 0x6fc03087bf01b6 0x2bc50440299092 0x8c01280290f3e 0x7e4588783003e) (w 0x22c43c180250202 0xc0c4ba82c48047 0x1e7c2dd88bd03d2 0xa600f8783005a)) (q (w 0x235c01684891091 0x2c3c4154035815e 0x6fc01a80fc806f 0x7c45887830052) (w 0x22c43c180250046 0xc0c06d856a803f 0x9600782528047 0x168a014c00f0609)))) (q (q (q (w 0x3c1764035801e 0x18600784608087 0x150a036c00f0941 0x3c0414073801e) (w 0x1f600780a680f3 0x25da007c00f0255 0xb8c33b865d004e 0x5c446c832d052a)) (q (w 0x1fc4321869b02da 0xb42728a9d0d0a 0x36c1d688d3119a 0x9e3cf82f90f06) (w 0xbe401380851179 0x1e0c016879f01b6 0x27c444a402791a6 0x9340ba810a8107))) (q (q (w 0x34041e58be90b3e 0xec400883f70812 0x12cc5e9810f04ee 0x74c2218abd0c1e) (w 0x1a8c388829b0eb6 0x158c14487370e66 0x122c2dd88bd1972 0x234c01382fb0106)) (q (w 0x220c3c1801f005a 0x235c2598118804f 0xb4041801f1a4e 0x2822013c0270f06) (w 0x20c00f848b011e 0x28ec0848022810b 0x1e7c1d68d2711ae 0x220c0138077003e))))))) (q (q (q (q (q (q (w 0x2ffc04140238f06 0x1e0c01688d3175e 0xb40118085004e 0x7404140238f06) (w 0xb43c1801f0046 0x16ec04d88da803f 0x2254011c8fb0f7e 0xb42e688d714ca)) (q (w 0x1e7c17c81b9003e 0x22c446988830816 0x265414440279092 0x23ec3df856311b6) (w 0x16ec45e85c911ae 0x7c17c88d3005a 0x55c0d04083918a 0x131c302816d0b1e))) (q (q (w 0x1efc1858643024a 0x1bec4fa88d70d16 0x225407285cd1786 0x6e400f802d0106) (w 0x1e7c458884905f2 0x1efc58084588107 0x7744a188d71a9a 0xdd400f809908d6)) (q (w 0x16ec4a2807e810b 0x2b9403fc8bd0d36 0x21417c81b91a4a 0x1e7c45880270106) (w 0x694244402791a6 0x7c0168b790f7e 0x119c01e40839092 0xcfc1a08561117a)))) (q (q (q (w 0x8c44a8439150e 0x20c46b84b30072 0x220c00f88d3005a 0x9c02d884905f2) (w 0x332403f40238f3e 0x2de43df831511b6 0xa7c17c801f1092 0x234c3cf80270046)) (q (w 0x8c00e89668047 0xfe41b44023804e 0x23ec32087be804f 0x22c42e688d7003e) (w 0x235a01ec8490f3e 0xf402d8d2704c6 0xfc443640238046 0x1a6c01b403d8246))) (q (q (w 0xde17d81b11372 0x1fe0a680cf145d 0x4942638bcd0032 0x8c00f802d0386) (w 0x744016807e8033 0x124c1c8801f0046 0x12240d6875b0126 0x8c00f8849005a)) (q (w 0xc544cb407f91ae 0x643df82fb0362 0x2124458802d1412 0x20e09b80c28033) (w 0x135c37886a304f5 0x125413a8060810b 0xbec42c84cf0eb6 0xb40928083112a))))) (q (q (q (q (w 0x102c02d8023003e 0x212030c8b111a6 0x1843df81b10816 0x22c4441802d11a6) (w 0x1a400c40618032 0x65449140699106 0x86c46b803d098e 0x8c0e1805b0b9a)) (q (w 0x1d6c424801f024a 0x28bc42c88bd019e 0xbec041889500d2 0x16c011801f005a) (w 0x18400c88b11106 0x1cec34d80ba807b 0x22c42dd88bd05f6 0x18600c803d0f7e))) (q (q (w 0xdc0c686e702a1 0x6c444188cd10d6 0x22c40168061112a 0x6601e87bf0032) (w 0x16ec45e8cb916f9 0xb444a81ef067e 0x6446980231106 0x19c6834037803e)) (q (w 0x350c01c8acf0dca 0x119c2e688d70966 0x16c5bc8849117a 0x6400f802303a2) (w 0x234c441802d11c2 0x2de400f4039806e 0xb3c5a18206807b 0x42447388eb04be)))) (q (q (q (w 0x219c0a786990d36 0x1efc42483150436 0x33c07380d7007a 0xb401b8039145e) (w 0x640e888cd10d6 0xde469801f0046 0x1efc02d826300fd 0xe600c8037007a)) (q (w 0xe4026895d159d 0x8c00f8019006e 0x774504401980b6 0xde02d8019003e) (w 0x19dc33586651805 0x173417b85790d3a 0x1efc37687ed1352 0x2bcc0f48311017e))) (q (q (w 0x233446b824b117a 0x16c00c801f09f2 0x22c401b88d3053e 0x6c417d8a9a8073) (w 0x22c401c812f0f7e 0x641ba801f005a 0xde01b88d300b6 0x8c0e8860f0179)) (q (w 0x8e00c801f006e 0x65c01184b30015 0x16c00f803717e2 0x1b14504400b8032) (w 0x2e02d80190016 0x2a00cc9f11111 0x148445a401f8b6a 0x16e45d140238a32)))))) (q (q (q (q (q (w 0xb9459340379112 0xf62db800a8073 0x225a026c9f11119 0xc402685c913e2) (w 0x2c018802d05c2 0x2794223404d807a 0x186172800a80b7 0x19e2598609020d)) (q (w 0x1a644681331169 0x174441f81331071 0x1a62da803100d2 0x16dc03480ad108d) (w 0x22a4096859080d3 0xb403488ab115e 0x1a600585b50062 0x223445a834116f9))) (q (q (w 0x214c1b240238046 0x8c2e488bf112e 0x16dc2da803105a6 0xc4016806900ce) (w 0x32fc43d40238016 0x8e00580310046 0x212c41e80031071 0x210c2db81670ed6)) (q (w 0x8c1c2844b00c2 0x2eda001c02d0016 0x1d7419f8061812e 0xe1400689d480cf) (w 0x1fe4f883a280d3 0x1a6c1b2829b00cd 0x38c2da8685117e 0x1a403f88c7112e)))) (q (q (q (w 0xb4001801d05f6 0x8c005845d0062 0x23541cd800a8007 0x279c27e40038006) (w 0xdbc00c85b70062 0xb40188ce50b6e 0x6600580230006 0x279c2db80df1119)) (q (w 0x27c42c840678062 0x643b5836f00ce 0x2c0118003005a 0x16dc367888c8007) (w 0x1dec45a81bf008a 0x16d42e488430062 0x16f44a4401985ca 0x16d445d803d1126))) (q (q (w 0x2c001802d0032 0x274c10482408033 0x191c3348c2d03e2 0x1ca417b82f10d36) (w 0x16dc44b80e312f2 0x6fc14f85b5117e 0x1e14463886f11aa 0x210c01884cd0032)) (q (w 0x66005800305ca 0xc42da8baf167d 0x2c1cd800b0006 0x1f041f382ba807b) (w 0x6cc0d4875d0f42 0x34bc17d83ef0376 0x7444b80e311aa 0x6401e87851166))))) (q (q (q (q (w 0x41200cc0030046 0x40c30480a902ee 0x47c445403d80e2 0x112c2db849f175e) (w 0x15f445740458b6a 0xf44544067803a 0x16d40228067175e 0x22bc00e803c80cf)) (q (w 0x7602285b500ce 0x6400e85230f01 0xe00580230006 0xbec018800d168d) (w 0xe14018861105a6 0x3616b806f0b6a 0xcfc0f1805d08e9 0x158c04c862d09e2))) (q (q (w 0x1eec18a885c8033 0x1a8c37a80191082 0x158c14487370e62 0xa2200ec2fb164a) (w 0x642b18aab0e66 0x2c3400e88ab1152 0x1174006836f11f6 0x3601885b505ae)) (q (w 0xc44618baf1169 0x765d7883e8033 0x3400e85d10031 0x3400f8019079e) (w 0x2c01680230006 0x364f3888c8007 0x283200cc0571071 0x214c02d401d93e2)))) (q (q (q (w 0x16dc00e889701c6 0xb400583290b6a 0x13342e88018803b 0x2c2db8031001a) (w 0x181c0188128801b 0x21dc4f280368033 0x16dc00c88891152 0x74016800d0b6a)) (q (w 0x1de200cc00b0006 0x1dcc3b885b5138a 0x2c01680190b6e 0xa0415780908033) (w 0x2d345e68219046a 0xc403984c7125a 0x762a686070bc2 0x25c15980ab00c1))) (q (q (w 0x75c11a8055048e 0x12cc0548a3b0c02 0x181c2f083a5085a 0x7600e8aff0a9a) (w 0x74018800d0241 0x2c0018019009a 0x3600580310076 0xd1a00cc0310071)) (q (w 0x1eec45a83150362 0x2284092801d9082 0x1d5c0678ced039e 0x223445a82291296) (w 0x16d42db803110f6 0x174400fc01906ae 0x440ec88f28047 0xe8414083b30142))))))))) (q (q (q (q (q (q (q (w 0x9c57a8125024e 0x1acc4a981db1142 0x299c37c8049039e 0x7a40678ceb0e92) (w 0x8a4521851d13ba 0x59c41b883f1296 0x133401885670026 0x7c00c83570b6a)) (q (w 0x16dc01188391086 0x8b4389879a8027 0x21ec455888d116a 0xd5c01885b50b6e) (w 0xa741858320803f 0x1d543008799036e 0x22a44e484b3045a 0xd5c30385b71116))) (q (q (w 0x1e32011c0310b6a 0x20f441b8713045a 0x7c01185d11072 0x641ab80130b6e) (w 0x34c00840138062 0x25421884bd073a 0x99418587490c02 0x1cec0d8869b065a)) (q (w 0x174441f87ab05f6 0x51451d401d803a 0x23ec00e81210152 0x181c2da835715fe) (w 0x4c2a68019126e 0x2c0188003001a 0x2e5ac8003805a 0x362fa88dd16d5)))) (q (q (q (w 0x335a009c1bd00c5 0xc0a14019810e 0xe00580311926 0xa005c4190021) (w 0x1704001401d8b8e 0x1a00ec01d1096 0x742e28003002a 0x5445940038006)) (q (w 0x109c00b40079132 0x2e212800a802f 0xa0200ec009112d 0xc0c5401f80f6) (w 0x9e00184ae8047 0x2fd2016c0030ae9 0x2d3c50440318b8e 0xe63628bf4806f))) (q (q (w 0xee00181c500f1 0x2c3c4738b330ca9 0x11bc19886450272 0x44c18a826900b2) (w 0x1f9c26881e707b2 0x16ac140403d837e 0xc07b81cf1722 0x12602c8bde808b)) (q (w 0xb2a026c0030ae5 0xc07640558006 0x16e00180fa80af 0xa202ec0030591) (w 0xc2c940298006 0x6001800080c3 0xd2031c0030b2d 0xc2d340358006))))) (q (q (q (q (w 0x10e001804280cf 0x3da034c00301e1 0xc015406f8006 0x1c600180fe8057) (w 0xb4203cc00303d9 0xc029407b8006 0x1fe00181f680a7 0x6ba041c00303f9)) (q (w 0xc11d40858006 0x226001824e810f 0x32203ec00300f9 0xc007408f8006) (w 0x53413a801e8007 0x1c4140400f80de 0x7600e8894803f 0x53a003c0071161))) (q (q (w 0x1bc0e88085011a 0x144021407180f6 0x13c08d80a3018a 0x6440bf4051838e) (w 0x1440628b230086 0x184259804f0236 0x1a027c3cb038e 0x16c0234051878e)) (q (w 0x374478849c808f 0x1704693405b80ee 0x49403080b0810b 0x6c40e087bf0eb6) (w 0x1fc012408d80de 0x15c031805505d6 0x7a02bc0830502 0xbfc5b7401f80d2)))) (q (q (q (w 0x1a6013808480c7 0x19c0a98aad060d 0x19e03d81cb024a 0x2b6a042c4a90939) (w 0xff43f240918682 0x44463589ab0742 0x1a54535839f0d3a 0x11cc23f814b0eb6)) (q (w 0x24204ac86b08da 0x4dc44a8c730902 0xe4422a40918f3e 0x1e403d87828133) (w 0x22c27c808080f3 0xbcc186832c80f7 0x2a0c27388ca8103 0x1f5447589130dba))) (q (q (w 0xc4c627408b80d2 0x79c200808a8137 0x4c32786f109a2 0x244c5b0817d15ba) (w 0x26c33b867b08ee 0x22e03581bf0102 0x140af8add0025 0x19ec33b808b0c8e)) (q (w 0x6fc03580810136 0x841ec809e800b 0x8c4268825b016e 0x191c37388d90282) (w 0x15240c282cd0276 0xbfc09b8c73075a 0x1a400e879f0902 0xfc06280428027)))))) (q (q (q (q (q (w 0x2d62005c0970016 0x9200acb4f002a 0xa0403f834d019a 0x14c04180550722) (w 0x1bc03c88a511ae 0x1d6a010c0690f06 0x9f4373809317ae 0xd0401080290c4e)) (q (w 0x22f401184a306fa 0x1e0c362888300f2 0x235c452826300a2 0xb4034807b118a) (w 0x85417380568043 0x21c11c8025085e 0x125404982b304fa 0x1b9c5eb84d10eb6))) (q (q (w 0x8c25183410c4e 0x843cf81b908fa 0x98c36280511106 0x1ec46288bd08d2) (w 0x1e0c03c88a511ae 0x24f2010c02d00d2 0x22f4046837d1846 0x128c469840b00f2)) (q (w 0x231401081dd1106 0x1e0c46b88a500f6 0x1e7a012c02d00d2 0x8c25180251916) (w 0x77444188d3117a 0x235c452807b118a 0xb400a80210f06 0xbfc4cd402580d2)))) (q (q (q (w 0x12043ad8315034a 0x128c3cf808f0f7e 0x8c03884b300ce 0x844698025000e) (w 0x212446b88bd0f06 0x1a400a88a500f6 0x1ac5114021805a 0x1a8437887d90102)) (q (w 0x126c252864d0c9e 0x44c0df800d19fe 0x23ac04e8a88801b 0x1b9c14986a30c9e) (w 0x10406c80d10de2 0x6fc206832f17ae 0xc4c690402588fa 0xbfc42880810666))) (q (q (w 0x1a445998d208053 0xbcc17e86f10842 0x12401e8059001a 0x1f422a400d8226) (w 0x1efc263806d085e 0x59c3628883001a 0x128c2ca8849119a 0x1c011837d0042)) (q (w 0x229403d88c504c6 0x36034801511ae 0x614199825b0051 0x31cc17f82cd004a) (w 0x128c006879f0026 0x98c00381bf0046 0x212446681670b2a 0x229446b807b118a))))) (q (q (q (q (w 0x1a40108137002a 0x2c2c3ea86e6801b 0x20400d84208027 0x2bb434d401b837e) (w 0x4d424d84a50036 0x296200dc4770ac6 0x1623b8563000a 0x2c02f801f0005)) (q (w 0x32a448d80048017 0x6c3df800b0eb6 0x23340b384770026 0x235c4628849117a) (w 0x6fc03d84a3114a 0x8c00a800d11a6 0x1601680690042 0x6fc002855d1105))) (q (q (w 0x344698021117a 0x1ec00a80230946 0x32944704005805a 0x3541f9400b852a) (w 0xfec1c481eb06c2 0x234414a86770016 0xd042b180810842 0x18d2005c3150226)) (q (w 0x38406a8089120a 0x3cc3248b5f05fa 0x1a74473895f06c2 0xeac00586990d36) (w 0x1ad43ad804f0f7e 0x1c69688831972 0x59c01184a3000a 0x212446b88bd119a)))) (q (q (q (w 0x4dc452807b118a 0x5400688d30042 0x220a002c069005a 0x131c48c8ad11656) (w 0x19042f787bf0e6a 0x22f42b188d708fa 0x1a4016879f05fe 0x220c47c84a28017)) (q (w 0x2c0038d2d0046 0x3446980050f3e 0x235c45e88a50042 0x1ec00a88c51092) (w 0x21242e9802d00d2 0xca002c027002a 0x71401a803b0856 0x8c013801c8017))) (q (q (w 0x3454002400d80d2 0x1a400080068027 0x2122000c005005a 0xdc00488830072) (w 0x2c7c34d40078046 0x34002829f144a 0x244698849117a 0x2fd200ac02d0046)) (q (w 0x1efc26381250776 0x1e0c4248007002a 0xdc00488a51106 0x2445880010046) (w 0x21242e98023006e 0x1e01180370012 0x31c32a87db0dcd 0x6c40258b0f0026))))))) (q (q (q (q (q (w 0x4e002800d08ee 0x5600280751495 0x4c25283f9196d 0x33a400681b100ca) (w 0x21ac466803106fa 0x3401b8009117a 0x2a009c02d0046 0x1bc00480030032)) (q (w 0x70400a40038046 0x18423b80030eb6 0x14a41a080130f7e 0xdc0048783117a) (w 0x140168023001a 0x1e7c23c80628007 0x2445e88490006 0x8c016800d006e))) (q (q (w 0x14a4611898c8007 0xa7c002800d0816 0x229445e800311a6 0x8c00280370012) (w 0x244588001005a 0x174c0118007006e 0x8c01b80091092 0x220c6968bf48003)) (q (w 0x442480230012 0x2d6401180370012 0x273c00b84e08007 0x254042400783a2) (w 0x22f41a088cd062a 0xb4002800d00ee 0x2c8c1bd85568017 0xbc008804d0fba)))) (q (q (q (w 0x2c3df83cb00e6 0xe140038783177e 0x430584b30006 0x1401b80091092) (w 0x242003c023005a 0x27243c183ad00ee 0x120453d89ef0eb6 0xc003879f05fe)) (q (w 0xdc0008009117a 0xb400680050046 0xe4402e8286800f 0x114087800f06be) (w 0x74c00484b316e2 0x1e0a005c023005a 0x12e43ad800b00b6 0x234c1c288bd062a))) (q (q (w 0xb401180050012 0x103c1c5870e801f 0x1d6c1b380750f92 0xd041c2800b025e) (w 0x2446988bd0a52 0x340168023000a 0x82c10683388017 0x19a43598983146a)) (q (w 0x2efc1b6802b0712 0x3c3df800b0f06 0xd0443588cd1092 0xa7c22580030a52) (w 0x1c46980010ac6 0x3401b8009117a 0x2e011802d000a 0x69404c80470f7d))))) (q (q (w 0x12043c1875b0b96 0x22f447c82d90ac6 0x234c00084b30006 0x24005879f000e) (w 0x8c002800d006e 0x138b59005a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h62 h64 h91 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,Z2020,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z175,Z4110,Z175,Z175⟩,(R u85 Z1166 85),(R u62 Z2348 62),Z3546⟩,⟨Z503,(R u62 Z1518 62),Z2630,Z3816⟩,⟨Z723,Z1813,Z2837,Z3936⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4040,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1010 u28 28),Z2048,Z3325⟩,⟨⟨Z284,Z4128,Z284,Z284⟩,Z1201,Z2389,Z3618⟩,⟨Z542,Z1595,Z2659,Z3861⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),Z2891,Z3960⟩⟩,⟨⟨⟨Z88,(R Z4058 u91 91),Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3427⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2424,Z3668⟩,⟨(R (R Z591 u28 28) u44 44),Z1726,Z2681,Z3897⟩,⟨(R u32 Z797 32),(R u37 Z1913 37),(R u59 (R u57 Z3000 57) 59),Z3980⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z2291 37),Z3496⟩,⟨Z474,(R u21 Z1449 21),(R Z2486 u108 108),Z3756⟩,⟨Z650,Z1760,Z2753,Z3919⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1972 37),(R (R Z3103 u108 108) u123 123),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z2025,Z3296⟩,⟨⟨Z179,Z4115,Z179,Z179⟩,(R u85 Z1170 85),Z2366,Z3568⟩,⟨Z512,(R (R Z1548 u96 96) u126 126),(R (R Z2644 u113 113) u123 123),Z3823⟩,⟨Z743,(R Z1839 u44 44),Z2841,Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1015 u28 28),Z2052,Z3331⟩,⟨⟨Z291,Z4133,Z291,Z291⟩,Z1215,Z2408,Z3635⟩,⟨Z551,(R u32 (R Z1627 u28 28) 32),Z2663,Z3866⟩,⟨(R u32 Z783 32),(R u101 Z1894 101),Z2906,Z3964⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R (R Z2165 u105 105) u108 108),Z3434⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u122 Z1329 122),Z2428,Z3691⟩,⟨Z605,Z1734,Z2687,(R Z3902 u91 91)⟩,⟨Z808,(R u101 Z1935 101),(R u59 (R u57 Z3010 57) 59),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z151,Z4096,Z151,Z151⟩,(R u85 Z1112 85),(R u101 Z2317 101),Z3509⟩,⟨Z484,(R u85 Z1481 85),Z2554,Z3760⟩,⟨(R Z670 u69 69),Z1771,(R u62 Z2770 62),Z3923⟩,⟨Z898,(R u101 Z1987 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,Z2031,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z183,Z4119,Z183,Z183⟩,(R u32 Z1187 32),(R Z2376 u126 126),Z3579⟩,⟨Z517,(R u32 Z1557 32),Z2649,Z3829⟩,⟨Z761,(R Z1844 u44 44),Z2855,Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,Z2056,Z3340⟩,⟨⟨Z335,Z4138,Z335,Z335⟩,Z1224,Z2413,Z3651⟩,⟨(R Z562 u91 91),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2667,Z3876⟩,⟨(R u32 Z787 32),(R u101 (R Z1904 u69 69) 101),Z2910,Z3969⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),Z2214,Z3447⟩,⟨⟨Z460,Z4161,Z460,Z460⟩,Z1434,(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨(R Z615 u108 108),Z1751,Z2692,Z3907⟩,⟨Z816,(R u101 Z1939 101),(R u59 (R u57 Z3014 57) 59),Z3993⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,(R u21 Z1131 21),(R u62 Z2332 62),Z3515⟩,⟨Z491,(R u32 Z1501 32),(R (R Z2563 u49 49) u58 58),Z3764⟩,⟨Z697,Z1797,(R Z2801 u126 126),Z3928⟩,⟨Z904,(R u101 Z1998 101),Z3211,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z988 u91 91),Z2044,Z3319⟩,⟨⟨Z187,Z4124,Z187,Z187⟩,(R u32 Z1196 32),Z2385,Z3614⟩,⟨Z521,(R u32 Z1561 32),Z2653,Z3854⟩,⟨Z772,(R Z1868 u108 108),(R Z2880 u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4054 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1040,Z2061,Z3380⟩,⟨⟨Z391,Z4143,Z391,Z391⟩,Z1288,Z2417,Z3658⟩,⟨(R Z586 u28 28),(R u37 (R u1 Z1672 1) 37),Z2677,Z3880⟩,⟨(R u32 Z793 32),(R u37 Z1908 37),(R u122 (R u121 Z2976 121) 122),Z3973⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4085,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R (R Z2221 u108 108) u123 123),Z3467⟩,⟨Z470,(R (R Z1441 u91 91) u96 96),(R Z2482 u108 108),Z3716⟩,⟨(R Z639 u5 5),Z1756,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨(R Z828 u96 96),(R u37 Z1960 37),(R u122 Z3089 122),Z3997⟩⟩,⟨⟨⟨Z164,Z4106,Z164,Z164⟩,(R u21 Z1144 21),Z2342,Z3522⟩,⟨Z498,(R u32 Z1512 32),Z2594,Z3782⟩,⟨Z718,Z1801,Z2815,Z3932⟩,⟨Z921,Z2016,Z3246,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,Z934,Z2021,(R Z3262 u123 123)⟩,⟨⟨Z176,Z4111,Z176,Z176⟩,(R u85 Z1167 85),Z2356,Z3563⟩,⟨Z506,(R u62 Z1519 62),Z2639,Z3817⟩,⟨Z724,Z1814,Z2838,Z3937⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1011 u28 28),Z2049,Z3326⟩,⟨⟨Z287,Z4129,Z287,Z287⟩,(R u32 Z1202 32),Z2390,Z3619⟩,⟨Z543,Z1599,Z2660,Z3862⟩,⟨Z777,(R u101 Z1889 101),Z2893,Z3961⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4059 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3428⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2425,Z3670⟩,⟨Z593,Z1727,Z2682,Z3899⟩,⟨Z804,(R u101 Z1932 101),(R u59 (R u57 Z3001 57) 59),Z3982⟩⟩,⟨⟨⟨Z146,Z4090,Z146,Z146⟩,(R u85 Z1104 85),(R (R Z2299 u41 41) u61 61),Z3500⟩,⟨Z475,(R u21 Z1461 21),(R Z2487 u108 108),Z3757⟩,⟨Z651,Z1761,(R u62 Z2764 62),Z3920⟩,⟨Z883,(R u37 Z1974 37),(R u62 Z3178 62),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z2028,Z3298⟩,⟨⟨Z180,Z4116,Z180,Z180⟩,(R u85 Z1171 85),Z2368,Z3569⟩,⟨Z513,Z1553,(R Z2645 u123 123),Z3825⟩,⟨Z749,Z1841,Z2849,Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z2053,Z3333⟩,⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,Z2409,Z3641⟩,⟨Z556,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2664,Z3868⟩,⟨Z784,(R u101 Z1895 101),Z2907,(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z113,(R Z4064 u91 91),Z113,Z113⟩,(R u85 Z1065 85),Z2170,Z3436⟩,⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1335 u89 89),Z2432,Z3694⟩,⟨Z612,Z1735,Z2688,Z3904⟩,⟨Z810,(R u101 Z1936 101),(R u59 (R u57 Z3011 57) 59),(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z152,Z4097,Z152,Z152⟩,Z1128,(R (R Z2325 u105 105) u125 125),Z3510⟩,⟨Z486,(R u85 Z1487 85),Z2557,Z3761⟩,⟨Z671,Z1787,(R u62 Z2771 62),(R Z3924 u91 91)⟩,⟨Z899,(R u101 Z1995 101),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z2034,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z184,Z4120,Z184,Z184⟩,(R u32 Z1190 32),(R Z2380 u126 126),Z3596⟩,⟨Z518,(R u32 Z1558 32),Z2650,Z3830⟩,⟨Z762,Z1857,Z2856,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4051 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1037,Z2057,Z3341⟩,⟨⟨Z343,Z4140,Z343,Z343⟩,Z1227,Z2414,Z3653⟩,⟨(R Z563 u91 91),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2674,Z3877⟩,⟨(R u32 Z789 32),Z1905,Z2911,Z3970⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3454⟩,⟨⟨Z462,Z4162,Z462,Z462⟩,Z1435,(R Z2459 u64 64),Z3712⟩,⟨(R Z616 u108 108),Z1753,Z2693,Z3908⟩,⟨Z818,(R u101 Z1941 101),(R u59 (R u57 Z3015 57) 59),Z3994⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,(R u21 Z1140 21),(R u62 Z2335 62),Z3517⟩,⟨Z492,(R u62 (R u32 Z1504 32) 62),(R (R Z2565 u49 49) u58 58),Z3776⟩,⟨Z698,Z1798,(R Z2803 u126 126),Z3929⟩,⟨Z906,(R u101 Z2000 101),Z3231,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z2045,Z3321⟩,⟨⟨Z190,Z4125,Z190,Z190⟩,(R u32 Z1197 32),Z2386,Z3615⟩,⟨Z522,(R u32 Z1562 32),Z2656,Z3858⟩,⟨Z773,(R Z1869 u108 108),(R Z2881 u64 64),Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4055 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,Z2117,Z3418⟩,⟨⟨Z400,Z4144,Z400,Z400⟩,Z1305,Z2418,Z3661⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2678,Z3881⟩,⟨(R u32 Z794 32),(R u37 Z1909 37),(R u122 (R u121 Z2980 121) 122),Z3974⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1079 21),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨Z471,(R (R Z1442 u91 91) u96 96),(R Z2483 u108 108),Z3735⟩,⟨Z645,Z1757,(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),(R u122 Z3091 122),Z3998⟩⟩,⟨⟨⟨Z172,Z4107,Z172,Z172⟩,(R u21 Z1145 21),(R u62 Z2343 62),Z3524⟩,⟨Z499,(R u62 (R u32 Z1513 32) 62),Z2613,Z3783⟩,⟨Z719,Z1808,Z2829,Z3933⟩,⟨Z922,Z2017,Z3257,(R Z4018 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,Z936,Z2022,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z177,Z4113,Z177,Z177⟩,(R u85 Z1168 85),Z2359,Z3564⟩,⟨Z508,Z1532,(R (R Z2641 u113 113) u123 123),Z3818⟩,⟨Z736,Z1818,Z2839,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1013 u28 28),Z2050,Z3327⟩,⟨⟨Z288,Z4130,Z288,Z288⟩,Z1205,Z2391,Z3620⟩,⟨Z545,(R (R Z1600 u91 91) u96 96),Z2661,Z3863⟩,⟨(R u32 Z780 32),(R u101 Z1890 101),Z2894,Z3962⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4060 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),(R (R Z2142 u41 41) u58 58),Z3432⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,(R (R Z1313 u25 25) u58 58),Z2426,Z3689⟩,⟨Z597,Z1729,Z2683,Z3900⟩,⟨Z805,(R u101 Z1933 101),(R u59 (R u57 Z3002 57) 59),Z3983⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,(R u85 Z1105 85),(R u101 Z2304 101),Z3501⟩,⟨Z478,(R (R Z1470 u25 25) u61 61),Z2541,Z3758⟩,⟨Z654,Z1763,(R u62 Z2767 62),Z3921⟩,⟨Z894,(R u101 Z1985 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z2029,Z3307⟩,⟨⟨Z181,Z4117,Z181,Z181⟩,Z1180,Z2370,Z3570⟩,⟨Z515,(R u32 Z1554 32),Z2647,Z3827⟩,⟨Z751,(R Z1842 u44 44),Z2850,(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z2054,Z3337⟩,⟨⟨Z331,Z4136,Z331,Z331⟩,Z1220,Z2411,Z3642⟩,⟨(R Z559 u91 91),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2665,Z3874⟩,⟨(R u32 Z785 32),(R u101 Z1896 101),Z2908,Z3967⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),Z2188,Z3437⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4156,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1358,Z2435,Z3696⟩,⟨(R Z613 u108 108),Z1737,Z2690,Z3905⟩,⟨Z812,(R u101 Z1937 101),(R u59 (R u57 Z3012 57) 59),Z3991⟩⟩,⟨⟨⟨Z155,Z4098,Z155,Z155⟩,Z1129,Z2329,Z3512⟩,⟨Z488,(R (R Z1496 u89 89) u125 125),Z2560,Z3762⟩,⟨Z694,Z1791,Z2776,Z3926⟩,⟨Z901,(R u101 Z1996 101),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,Z2042,Z3317⟩,⟨⟨Z185,Z4121,Z185,Z185⟩,(R u32 Z1191 32),Z2382,Z3610⟩,⟨Z519,(R u32 Z1559 32),Z2651,Z3831⟩,⟨Z764,(R Z1865 u108 108),Z2859,Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,Z2058,Z3351⟩,⟨⟨(R Z352 u69 69),Z4141,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1230 u96 96),Z2415,Z3654⟩,⟨(R Z564 u91 91),Z1659,Z2675,Z3878⟩,⟨Z790,(R u37 Z1906 37),(R u122 (R u121 Z2974 121) 122),Z3971⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3456⟩,⟨⟨Z463,Z4164,Z463,Z463⟩,Z1436,(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨(R Z617 u108 108),Z1754,Z2695,Z3910⟩,⟨Z821,Z1957,Z3052,Z3995⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,(R u21 Z1142 21),Z2340,Z3519⟩,⟨Z496,(R u62 Z1507 62),(R Z2567 u58 58),Z3778⟩,⟨Z705,Z1799,(R Z2804 u126 126),Z3930⟩,⟨Z908,Z2009,(R (R Z3235 u61 61) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z2046,Z3322⟩,⟨⟨Z247,Z4126,Z247,Z247⟩,(R u32 Z1199 32),Z2387,Z3616⟩,⟨Z538,(R u32 Z1563 32),Z2657,Z3859⟩,⟨Z774,(R Z1870 u108 108),(R Z2884 u64 64),Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4056 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),Z2135,Z3424⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,(R (R Z1309 u25 25) u28 28),Z2420,Z3663⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2679,Z3895⟩,⟨Z795,(R u37 Z1910 37),(R u122 (R u121 Z2981 121) 122),Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z2276,Z3491⟩,⟨Z472,(R (R Z1443 u91 91) u96 96),(R Z2484 u108 108),Z3752⟩,⟨Z647,Z1758,(R u101 (R u85 Z2736 85) 101),Z3917⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R u122 Z3093 122),Z3999⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,(R u85 Z1156 85),(R u62 Z2345 62),Z3525⟩,⟨Z500,(R u62 (R u32 Z1515 32) 62),(R Z2617 u49 49),Z3784⟩,⟨Z720,Z1809,Z2830,Z3934⟩,⟨Z923,Z2018,(R (R Z3258 u123 123) u125 125),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4025,(R u1 Z10 1),(R u1 Z10 1)⟩,Z941,Z2023,Z3295⟩,⟨⟨Z178,Z4114,Z178,Z178⟩,(R u85 Z1169 85),Z2362,Z3566⟩,⟨Z511,Z1543,(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨Z740,Z1825,Z2840,Z3940⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4043,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1014 u28 28),Z2051,Z3328⟩,⟨⟨Z290,Z4132,Z290,Z290⟩,Z1214,Z2392,Z3633⟩,⟨Z547,(R u32 Z1620 32),Z2662,Z3864⟩,⟨Z781,(R u101 Z1891 101),Z2895,Z3963⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4061 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨⟨(R u1 Z408 1),Z4153,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1314 u28 28) u58 58),Z2427,Z3690⟩,⟨Z599,Z1732,Z2684,Z3901⟩,⟨Z807,(R u101 Z1934 101),(R u59 (R u57 Z3003 57) 59),Z3984⟩⟩,⟨⟨⟨Z150,Z4095,Z150,Z150⟩,(R u85 Z1106 85),(R u101 Z2311 101),Z3505⟩,⟨Z479,(R u85 Z1475 85),Z2553,Z3759⟩,⟨(R Z668 u69 69),Z1765,(R u62 Z2768 62),Z3922⟩,⟨Z896,(R u101 Z1986 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,Z2030,(R (R Z3312 u96 96) u126 126)⟩,⟨⟨Z182,Z4118,Z182,Z182⟩,Z1182,Z2373,Z3572⟩,⟨Z516,(R u32 Z1556 32),Z2648,Z3828⟩,⟨Z756,(R Z1843 u44 44),Z2853,Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,Z2055,Z3339⟩,⟨⟨Z334,Z4137,Z334,Z334⟩,Z1221,Z2412,Z3644⟩,⟨(R Z561 u91 91),(R (R u32 Z1630 32) u64 64),Z2666,Z3875⟩,⟨Z786,(R u101 Z1898 101),Z2909,Z3968⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R (R Z2192 u41 41) u44 44),Z3439⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨(R Z614 u108 108),Z1749,Z2691,Z3906⟩,⟨Z814,(R u101 Z1938 101),(R u59 (R u57 Z3013 57) 59),Z3992⟩⟩,⟨⟨⟨Z156,Z4101,Z156,Z156⟩,(R u21 Z1130 21),Z2330,Z3514⟩,⟨Z489,Z1500,(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨Z695,Z1796,Z2798,Z3927⟩,⟨Z903,(R u101 Z1997 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u91 91),Z2043,Z3318⟩,⟨⟨Z186,Z4123,Z186,Z186⟩,(R u32 Z1193 32),Z2383,Z3613⟩,⟨Z520,(R u32 Z1560 32),Z2652,Z3832⟩,⟨Z767,(R Z1866 u108 108),Z2875,Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4053 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1039,Z2060,Z3357⟩,⟨⟨Z365,Z4142,Z365,Z365⟩,(R Z1232 u96 96),Z2416,Z3656⟩,⟨Z565,(R u37 (R u1 Z1666 1) 37),Z2676,Z3879⟩,⟨(R u32 Z791 32),(R u37 Z1907 37),(R u122 (R u121 Z2975 121) 122),Z3972⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3458⟩,⟨⟨Z469,Z4166,Z469,Z469⟩,Z1440,(R (R Z2461 u44 44) u64 64),Z3715⟩,⟨Z618,Z1755,Z2697,Z3911⟩,⟨(R Z824 u96 96),(R u37 Z1959 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,(R u21 Z1143 21),(R u62 Z2341 62),Z3521⟩,⟨Z497,(R u32 Z1511 32),(R Z2590 u113 113),Z3780⟩,⟨Z710,Z1800,Z2806,Z3931⟩,⟨Z920,Z2011,Z3245,Z4016⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,Z1002,Z2047,Z3323⟩,⟨⟨(R Z270 u5 5),Z4127,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1200 32),Z2388,Z3617⟩,⟨Z539,Z1579,Z2658,Z3860⟩,⟨Z775,(R u37 Z1875 37),(R Z2885 u64 64),Z3958⟩⟩,⟨⟨⟨Z87,(R Z4057 u91 91),Z87,Z87⟩,(R u21 Z1046 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3425⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2421,Z3665⟩,⟨(R (R Z590 u28 28) u44 44),Z1712,Z2680,Z3896⟩,⟨(R u32 Z796 32),(R u37 Z1911 37),(R u122 (R u121 Z2982 121) 122),Z3978⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,(R u21 Z1083 21),(R u37 Z2278 37),Z3495⟩,⟨Z473,(R (R Z1445 u91 91) u96 96),Z2485,Z3755⟩,⟨Z648,Z1759,(R u101 (R u85 Z2742 85) 101),Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),Z3096,Z4000⟩⟩,⟨⟨⟨Z174,Z4109,Z174,Z174⟩,(R u85 Z1157 85),(R u62 Z2346 62),Z3545⟩,⟨Z502,(R u62 (R u32 Z1516 32) 62),Z2626,Z3810⟩,⟨Z722,Z1811,Z2832,Z3935⟩,⟨Z925,Z2019,(R (R Z3259 u123 123) u125 125),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
